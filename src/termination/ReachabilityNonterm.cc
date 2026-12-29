/*
 * Copyright (c) 2025, Konstantin Britikov <konstantin.britikov@usi.ch>
 *
 * SPDX-License-Identifier: MIT
 */

#include "ReachabilityNonterm.h"

#include "ChcSystem.h"
#include "ModelBasedProjection.h"
#include "QuantifierElimination.h"
#include "TermUtils.h"
#include "utils/SmtSolver.h"

#include "engine/EngineFactory.h"
#include "graph/ChcGraphBuilder.h"
#include <limits>
#include <set>

#define DNFIZATION_BOUND 500
// Maximal number of attempts to cover reachable noncovered states with the pool, before the recursive analysis
#define COVERAGE_REPAIR_BOUND 3
// Maximal number of model-based projections under-approximating a single forward image in forwardCone
#define SINK_POST_MBP_CUBES 3

namespace golem::termination {

// Function to eliminate negations, replacing "not (a = b)" with "a < b \/ a > b"
PTRef normalize(PTRef input, ArithLogic & logic, bool negated = false) {
    assert(logic.isNot(input) || logic.isAnd(input) || logic.isOr(input) || logic.isNumEq(input) || logic.isLeq(input) || logic.isBoolVar(input));
    if (logic.isAnd(input) || logic.isOr(input)) {
        // Check every junct
        auto juncts = logic.isAnd(input) ? TermUtils(logic).getTopLevelConjuncts(input)
                                         : TermUtils(logic).getTopLevelDisjuncts(input);
        vec<PTRef> subjuncts;
        for (auto junct : juncts) {
            subjuncts.push(normalize(junct, logic, negated));
        }
        if (logic.isAnd(input)) return negated ? logic.mkOr(subjuncts) : logic.mkAnd(subjuncts);
        if (logic.isOr(input)) return negated ? logic.mkAnd(subjuncts) : logic.mkOr(subjuncts);
        assert(false);
    }

    auto it = logic.getPterm(input).begin();
    if (logic.isNot(input)) { return normalize(it[0], logic, !negated); }
    if (negated && logic.isNumEq(input)) {
        // x != y <=> x <= y-1 \/  y+1 <= x
        PTRef geq = logic.mkLeq(logic.mkPlus(it[1], logic.getTerm_IntOne()), it[0]);
        PTRef leq = logic.mkLeq(it[0], logic.mkPlus(it[1], logic.getTerm_IntMinusOne()));
        return logic.mkOr(geq, leq);
    }
    if (negated && logic.isLeq(input)) {
        // !(x <= y) <=> y+1 <= x
        return logic.mkLeq(logic.mkPlus(it[1], logic.getTerm_IntOne()), it[0]);
    }

    return negated ? logic.mkNot(input) : input;
}

// This function is needed to extract specific atoms from the arithmetic formula
void extractTerms(ArithLogic & logic, std::vector<PTRef> & terms, PTRef formula) {
    assert(logic.isVar(formula) || logic.isTimes(formula) || logic.isPlus(formula));
    if (logic.isPlus(formula)) {
        Pterm const & term = logic.getPterm(formula);
        terms.insert(terms.end(), term.begin(), term.end());
    } else {
        terms.push_back(formula);
    }
}

// Builds: for every column j, sum_i weights[i] * matrix[i][j] == 0
PTRef mkZeroDotProductEqs(ArithLogic & logic, vec<PTRef> const & weights,
                          std::vector<std::vector<PTRef>> const & matrix, int numCols) {
    vec<PTRef> eqs;
    for (int j = 0; j < numCols; ++j) {
        vec<PTRef> mults;
        for (int i = 0; i < weights.size(); ++i) {
            mults.push(logic.mkTimes(weights[i], matrix[i][j]));
        }
        eqs.push(logic.mkEq(logic.mkPlus(mults), logic.getTerm_IntZero()));
    }
    return logic.mkAnd(eqs);
}

bool checkWellFounded(PTRef const formula, ArithLogic & logic, vec<PTRef> const & vars) {
    if (logic.isBoolVar(formula) || (logic.isNot(formula) && logic.isBoolVar(logic.getPterm(formula)[0]))) return false;
    assert(logic.isAnd(formula) || logic.isLeq(formula) || logic.isNumEq(formula));
    vec<PTRef> conjuncts = TermUtils(logic).getTopLevelConjuncts(formula);

    vec<PTRef> int_vars;
    vec<PTRef> next_int_vars;
    // Extract integer variables from the inequalities
    for (auto var : vars) {
        if (logic.isNumVar(var)) {
            int_vars.push(var);
            next_int_vars.push(TimeMachine(logic).sendVarThroughTime(var, 1));
        }
    }

    SMTSolver solver(logic, SMTSolver::WitnessProduction::NONE);

    // Equality check (x = x') - should be UNSAT for termination
    vec<PTRef> eq_vars;
    for (auto var : vars) {
        PTRef curr = TimeMachine(logic).sendVarThroughTime(var, 0);
        PTRef next = TimeMachine(logic).sendVarThroughTime(var, 1);
        eq_vars.push(logic.mkEq(curr, next));
    }
    solver.assertProp(logic.mkAnd(formula, logic.mkAnd(eq_vars)));
    if (solver.check() == SMTSolver::Answer::SAT) return false;

    // If two transitions in a row are UNSAT, formula is well-founded
    solver.resetSolver();
    solver.assertProp(logic.mkAnd(formula, TimeMachine(logic).sendFlaThroughTime(formula, 1)));
    if (solver.check() == SMTSolver::Answer::UNSAT) return true;

    vec<PTRef> leq_conjuncts;
    for (auto conj : conjuncts) {
        if (logic.isLeq(conj))
            leq_conjuncts.push(conj);
        else if (logic.isNumEq(conj)) {
            auto it = logic.getPterm(conj).begin();
            // x == y <=> y <= x /\ x <= y
            leq_conjuncts.push(logic.mkLeq(it[0], it[1]));
            leq_conjuncts.push(logic.mkLeq(it[1], it[0]));
        }
    }

    if (leq_conjuncts.size() == 0) return false;

    std::vector<std::vector<PTRef>> A;
    std::vector<std::vector<PTRef>> A_p;
    std::vector<PTRef> b = std::vector<PTRef>(leq_conjuncts.size(), logic.getTerm_IntZero());
    // Computation of matrices A, A_p, and vector b based on the coefficients of vars and constants
    for (auto conjunct : leq_conjuncts) {
        A.push_back(std::vector(int_vars.size(), logic.getTerm_IntZero()));
        A_p.push_back(std::vector(int_vars.size(), logic.getTerm_IntZero()));
        std::vector<PTRef> terms;
        // Extracting coefficients of the variables from the inequality
        // Formula is expected to be of form c <= a_1 * x_1 + ... + a_n * x_n.
        assert(logic.isLeq(conjunct));
        auto it = logic.getPterm(conjunct).begin();
        assert(logic.getPterm(conjunct).size() == 2);
        assert(logic.isConstant(it[0]));
        b[A.size() - 1] = logic.mkNeg(it[0]);
        extractTerms(logic, terms, it[1]);

        // Connecting coefficients to specific variables
        // Since the formula is "c <= ....", the coefficients
        // on the variables need to be negated
        for (size_t i = 0; i < terms.size(); i++) {
            assert(logic.isVar(terms[i]) || logic.isTimes(terms[i]));
            PTRef constant, subatom;
            if (logic.isVar(terms[i])) {
                constant = logic.getTerm_IntMinusOne();
                subatom = terms[i];
            } else {
                auto it = logic.getPterm(terms[i]).begin();
                assert(logic.isTimes(terms[i]));
                if (logic.isConstant(it[0])) {
                    constant = logic.mkNeg(it[0]);
                    subatom = it[1];
                } else {
                    constant = logic.mkNeg(it[1]);
                    subatom = it[0];
                }
            }

            assert(logic.isConstant(constant));
            for (int j = 0; j < int_vars.size(); j++) {
                if (subatom == int_vars[j]) {
                    A[A.size() - 1][j] = constant;
                    break;
                }
                if (subatom == next_int_vars[j]) {
                    A_p[A_p.size() - 1][j] = constant;
                    break;
                }
            }
        }
    }

    // Well-foundness check by Podelski - by synthesizing the ranking function
    vec<PTRef> lambda_1, lambda_2;
    for (size_t i = 0; i < A.size(); i++) {
        lambda_1.push(logic.mkIntVar(("lambda_1" + std::to_string(i)).c_str()));
        lambda_2.push(logic.mkIntVar(("lambda_2" + std::to_string(i)).c_str()));
    }

    // 0. Constraint on lambdas:
    PTRef ZeroIneq;
    {
        vec<PTRef> ineqs;
        for (auto i = 0; i < lambda_1.size(); ++i) {
            ineqs.push(logic.mkGeq(lambda_1[i], logic.getTerm_IntZero()));
            ineqs.push(logic.mkGeq(lambda_2[i], logic.getTerm_IntZero()));
        }
        ZeroIneq = logic.mkAnd(ineqs);
    }

    // 1. lambda_1 * A_p = 0:
    PTRef firstEq = mkZeroDotProductEqs(logic, lambda_1, A_p, int_vars.size());

    // 2. (lambda_1 - lambda_2) * A = 0
    vec<PTRef> minuses(lambda_1.size());
    for (auto i = 0; i < lambda_1.size(); i++) {
        minuses[i] = logic.mkMinus(lambda_1[i], lambda_2[i]);
    }
    PTRef secondEq = mkZeroDotProductEqs(logic, minuses, A, int_vars.size());

    // 3. lambda_2 * (A + A_p) = 0
    std::vector<std::vector<PTRef>> sumM;
    for (size_t i = 0; i < A.size(); i++) {
        sumM.push_back(std::vector(int_vars.size(), logic.getTerm_IntZero()));
        for (int j = 0; j < int_vars.size(); j++) {
            sumM[i][j] = logic.mkPlus(A[i][j], A_p[i][j]);
        }
    }
    PTRef thirdEq = mkZeroDotProductEqs(logic, lambda_2, sumM, int_vars.size());

    // 4. lambda_2 * b < 0
    PTRef constCheck;
    {
        vec<PTRef> sums;
        for (auto j = 0; j < lambda_2.size(); j++) {
            PTRef mult = logic.mkTimes(lambda_2[j], b[j]);
            sums.push(mult);
        }

        constCheck = logic.mkLt(logic.mkPlus(sums), logic.getTerm_IntZero());
    }

    // Final check:
    PTRef finalCheck = logic.mkAnd({ZeroIneq, firstEq, secondEq, thirdEq, constCheck});
    solver.resetSolver();
    solver.assertProp(finalCheck);
    return solver.check() == SMTSolver::Answer::SAT;
}

// Function is needed to construct CHC system out of TS
std::unique_ptr<ChcDirectedHyperGraph> constructHyperGraph(PTRef const init, PTRef const transition, PTRef const query,
                                                           Logic & logic, std::vector<PTRef> vars) {
    ChcSystem chcs;

    // Adding an uninterpreted predicate P
    SymRef predicate = [&]() -> SymRef {
        vec<SRef> argSorts;
        for (PTRef var : vars) {
            argSorts.push(logic.getSortRef(var));
        }
        return logic.declareFun("P", logic.getSort_bool(), std::move(argSorts));
    }();

    chcs.addUninterpretedPredicate(predicate);

    // creating P(x_1, x_2, ..., x_n)
    auto pred = [&]() -> PTRef {
        vec<PTRef> args;
        for (PTRef var : vars) {
            args.push(var);
        }
        return logic.mkUninterpFun(predicate, std::move(args));
    }();
    // creating P(x_1', x_2', ..., x_n')
    auto pred_next = [&]() -> PTRef {
        vec<PTRef> args;
        TimeMachine tm(logic);
        for (PTRef var : vars) {
            args.push(tm.sendVarThroughTime(var, 1));
        }
        return logic.mkUninterpFun(predicate, std::move(args));
    }();
    // adding clauses to CHC system
    chcs.addClause(ChcHead{UninterpretedPredicate{pred}}, ChcBody{InterpretedFla{init}, {}});
    chcs.addClause(ChcHead{UninterpretedPredicate{pred_next}},
                   ChcBody{InterpretedFla{transition}, {UninterpretedPredicate{pred}}});
    chcs.addClause(ChcHead{UninterpretedPredicate{logic.getTerm_false()}},
                   ChcBody{InterpretedFla{query}, {UninterpretedPredicate{pred}}});
    Normalizer normalizer(logic);
    auto normalizedSystem = normalizer.normalize(chcs);
    auto hypergraph = ChcGraphBuilder(logic).buildGraph(normalizedSystem);
    assert(hypergraph->isNormalGraph());
    return hypergraph;
}

// This function takes transition relation formula Tr(x,x') and shifts next Vars, making it Tr(x,x'')
PTRef shiftOnlyNextVars(PTRef formula, const std::vector<PTRef> & vars, Logic & logic) {
    TermUtils::substitutions_map varSubstitutions;
    for (auto var : vars) {
        varSubstitutions.insert(
            {TimeMachine(logic).sendVarThroughTime(var, 1), TimeMachine(logic).sendVarThroughTime(var, 2)});
    }
    return TermUtils(logic).varSubstitute(formula, varSubstitutions);
}

// This function takes a SAT formula, and based on the model of the formula it extracts
// literals that are assigned to T via given model.
void extractActiveLiterals(PTRef formula, Logic & logic, Model & model, vec<PTRef> & activeLiterals, SMTSolver & solver,
                           bool reverse = false) {
    PTRef value = model.evaluate(formula);
    if ((value == logic.getTerm_false() && reverse == false) || (value == logic.getTerm_true() && reverse == true)) {
        return;
    }

    if (logic.isAnd(formula) || logic.isOr(formula)) {
        // Check every conjunct
        Pterm const & terms = logic.getPterm(formula);
        for (int i = 0; i < terms.size(); i++) {
            extractActiveLiterals(terms[i], logic, model, activeLiterals, solver, reverse);
        }
    } else if (logic.isNot(formula)) {
        extractActiveLiterals(TermUtils(logic).simplifyMax(logic.mkNot(formula)), logic, model, activeLiterals, solver,
                              !reverse);
    } else {
        activeLiterals.push(reverse ? logic.mkNot(formula) : formula);
    }
}

// Converts formula into disjunctive normal form
// bound sets a maximal number of disjuncts in DNF if bound != 0
// If bound != 0, then function potentially would return an underapproximation
// of the original formula, instead of full DNF representation
PTRef enumerativeDNF(PTRef formula, Logic & logic, int bound = 0) {
    vec<PTRef> DNF;
    bool unlimited = bound == 0;
    SMTSolver smt_solver(logic, SMTSolver::WitnessProduction::ONLY_MODEL);
    smt_solver.assertProp(formula);
    // Loop extracts single SAT assignment, blocks satisfied literals and reruns check
    while (smt_solver.check() == SMTSolver::Answer::SAT && (unlimited || bound > 0)) {
        vec<PTRef> activeLiterals;
        auto model = smt_solver.getModel();
        extractActiveLiterals(formula, logic, *model, activeLiterals, smt_solver);
        PTRef cube = logic.mkAnd(activeLiterals);
        DNF.push(cube);
        smt_solver.push();
        smt_solver.assertProp(logic.mkNot(cube));
        bound--;
    }
    return logic.mkOr(DNF);
}

// This function extracts well-founded disjuncts from the interpolant.
// checkedCandidates caches the verdict for every inspected formula, so the (expensive) well-foundedness check is
// done once per formula. Candidates are added to the strictCandidates pool only on their first positive verdict.
// Conjunctions with sink disjuncts are still built for every not well-founded candidate, since sink differs between
// recursive analyzeTS invocations.
void ReachabilityNonterm::extractWellFoundedCandidates(PTRef itp, PTRef sink, ArithLogic & logic, const std::vector<PTRef> & vars) {
    TermUtils utils(logic);
    SMTSolver smt_solver(logic, SMTSolver::WitnessProduction::NONE);
    // Returns true if formula is well-founded. Newly detected well-founded formulas are added to the pool
    auto checkCandidate = [&](PTRef formula, bool checkSat) {
        auto [it, inserted] = checkedCandidates.insert({formula, false});
        if (not inserted) { return it->second; }
        if (checkSat) {
            smt_solver.resetSolver();
            smt_solver.assertProp(formula);
            if (smt_solver.check() != SMTSolver::Answer::SAT) { return false; }
        }
        if (checkWellFounded(formula, logic, vars)) {
            it->second = true;
            strictCandidates.push(formula);
        }
        return it->second;
    };

    auto sink_disjuncts =
        utils.getTopLevelDisjuncts(enumerativeDNF(utils.simplifyMax(normalize(logic.mkNot(sink), logic)), logic, DNFIZATION_BOUND));
    auto candidates =
        utils.getTopLevelDisjuncts(enumerativeDNF(utils.simplifyMax(normalize(itp, logic)), logic, DNFIZATION_BOUND));
    for (auto cand : candidates) {
        assert(cand != logic.getTerm_true());
        if (checkCandidate(cand, false)) { continue; }
        for (auto sink_cand : sink_disjuncts) {
            checkCandidate(utils.simplifyMax(logic.mkAnd(sink_cand, cand)), true);
        }
    }
}

// Function evaluates if Tr(x,x',a) determenistic, where a are auxiliary variables
bool determinismCheck(PTRef const transition, Logic & logic, std::vector<PTRef> const & vars,
                      std::vector<PTRef> const & auxVars) {
    SMTSolver detChecker(logic, SMTSolver::WitnessProduction::NONE);
    TermUtils::substitutions_map detSubstitutions;
    vec<PTRef> neq;
    // Constructing x' != x''
    for (uint32_t i = 0u; i < vars.size(); ++i) {
        PTRef next = TimeMachine(logic).sendVarThroughTime(vars[i], 1);
        PTRef nextNext = TimeMachine(logic).sendVarThroughTime(vars[i], 2);
        detSubstitutions.insert({next, nextNext});
        neq.push(logic.mkNot(logic.mkEq(next, nextNext)));
    }
    // Auxiliary variables must be fresh in the second copy, otherwise nondeterminism introduced through them is missed
    for (auto auxVar : auxVars) {
        PTRef substitute = TimeMachine(logic).sendVarThroughTime(auxVar,1);
        detSubstitutions.insert({auxVar, substitute});
    }
    PTRef newTransition = TermUtils(logic).varSubstitute(transition, detSubstitutions);
    // Tr(x,x',a) /\ Tr(x,x'',a') /\ ! x' = x''
    detChecker.assertProp(logic.mkAnd({transition, newTransition, logic.mkOr(neq)}));

    return detChecker.check() == SMTSolver::Answer::UNSAT;
}

// Function constructs Id relation, Id(x,x') = (x'=x)
PTRef getId(const std::vector<PTRef> & vars, Logic & logic) {
    // Start buiding the trace that reaches sink states
    vec<PTRef> eq_vars(vars.size());
    for (auto var : vars) {
        PTRef curr = TimeMachine(logic).sendVarThroughTime(var, 0);
        PTRef next = TimeMachine(logic).sendVarThroughTime(var, 1);
        eq_vars.push(logic.mkEq(curr, next));
    }
    return logic.mkAnd(eq_vars);
}

// Function extends covered states with newly covered states.
// If newly covered states are already contained in covered, covered is returned unchanged.
PTRef extendCovered(PTRef covered, PTRef newlyCovered, ArithLogic & logic) {
    SMTSolver checker(logic, SMTSolver::WitnessProduction::NONE);
    // Covered states grow only if NewlyCovered /\ not Covered is SAT
    checker.assertProp(logic.mkAnd(newlyCovered, logic.mkNot(covered)));
    if (checker.check() == SMTSolver::Answer::UNSAT) { return covered; }

    TermUtils utils(logic);
    // Old disjuncts go first, so that the ones subsumed by newly covered states are dropped
    vec<PTRef> disjuncts = utils.getTopLevelDisjuncts(covered);
    for (PTRef disjunct : utils.getTopLevelDisjuncts(normalize(newlyCovered, logic))) {
        disjuncts.push(disjunct);
    }
    std::vector<bool> kept(disjuncts.size(), true);
    for (int i = 0; i < disjuncts.size(); ++i) {
        if (disjuncts[i] == logic.getTerm_false()) {
            kept[i] = false;
            continue;
        }
        // Disjunct is not useful if D_i /\ not (remaining disjuncts) is UNSAT
        checker.resetSolver();
        checker.assertProp(disjuncts[i]);
        for (int j = 0; j < disjuncts.size(); ++j) {
            if (j != i && kept[j]) { checker.assertProp(logic.mkNot(disjuncts[j])); }
        }
        if (checker.check() == SMTSolver::Answer::UNSAT) { kept[i] = false; }
    }

    vec<PTRef> minimized;
    for (int i = 0; i < disjuncts.size(); ++i) {
        if (kept[i]) { minimized.push(disjuncts[i]); }
    }
    return utils.simplifyMax(logic.mkOr(minimized));
}

// Function computes the states, from which TrInv is not inductive until the run reaches Terminating states:
// Exists x', x''. (TrInv(x,x') \/ Id(x,x')) /\ not Terminating(x') /\ Tr(x',x'') /\ not Terminating(x'') /\
// not TrInv(x,x'')
// For a state x outside of this set every pair (x,y) of a run from x, which does not reach Terminating states, is in
// TrInv. This is sufficient if Terminating states are themselves either covered (earlier) or terminating: on an
// infinite run consider the earliest covered states visited infinitely often, every pair between them is in TrInv.
PTRef nonCoveredStates(PTRef inv, PTRef trInv, PTRef terminating, PTRef transition, ArithLogic & logic,
                       std::vector<PTRef> const & vars) {
    return QuantifierElimination(logic).keepOnly(
        logic.mkAnd({inv, logic.mkOr(trInv, getId(vars, logic)), TimeMachine(logic).sendFlaThroughTime(inv, 1),
                     logic.mkNot(TimeMachine(logic).sendFlaThroughTime(terminating, 1)),
                     TimeMachine(logic).sendFlaThroughTime(transition, 1),
                     logic.mkNot(TimeMachine(logic).sendFlaThroughTime(terminating, 2)),
                     logic.mkNot(shiftOnlyNextVars(trInv, vars, logic))}),
        vars);
}

// Function constructs the trace of the counterexample of the length num:
// Init(x) /\ Tr(x,x') /\ ... /\ Query(x^(num))
PTRef counterexampleTrace(PTRef init, PTRef transition, PTRef query, int num, Logic & logic) {
    std::vector<PTRef> formulas(num);
    for (int k = 0; k < num; k++) {
        formulas[k] = TimeMachine(logic).sendFlaThroughTime(transition, k);
    }
    return logic.mkAnd({init, logic.mkAnd(formulas), TimeMachine(logic).sendFlaThroughTime(query, num)});
}

// Function extracts the concrete state x^(num) from the model: x = model(x^(num))
PTRef concreteState(Model & model, int num, std::vector<PTRef> const & vars, Logic & logic) {
    vec<PTRef> equalities;
    for (auto var : vars) {
        equalities.push(logic.mkEq(var, model.evaluate(TimeMachine(logic).sendVarThroughTime(var, num))));
    }
    return logic.mkAnd(equalities);
}

PTRef constructTransitionInvariantCandidates(PTRef init, PTRef transition, PTRef sink, int depth, ArithLogic & logic,
                                             std::vector<PTRef> const & vars) {
    PTRef id = getId(vars, logic);
    // Sink states are treated as absorbing: no transition is taken out of them. The query below covers paths of
    // depth..2*depth-1 steps, while init only guarantees reaching Sink in exactly depth steps. Without this, a sink
    // state that still has successors (e.g. covered states added to sink in checkTermination) makes the query SAT.
    // When Sink has no successors the conjunct is redundant, so it is skipped to keep the formula small.
    PTRef transitionOrId = logic.mkOr(transition, id);
    std::vector overapproximated_trace{transition};
    for (int k = 1; k < depth; k++) {
        // For every transition deterministic trace is updated, adding an Id or Tr
        // This is needed so that Interpolant overapproximates 1 <= n <= num transitions
        overapproximated_trace.push_back(TimeMachine(logic).sendFlaThroughTime(transitionOrId, k));
    }
    PTRef trace = logic.mkAnd(overapproximated_trace);

    // States guaranteed to reach termination: Sink at exactly `depth` steps, plus (if depth > 1)
    // states reachable from `init` within 1..depth-1 steps that already satisfy the trace.
    std::vector<PTRef> checked_states;
    vec<PTRef> nonTerminating{init};
    for (int k = depth; k < 2 * depth - 1; k++) {
         nonTerminating.push(TimeMachine(logic).sendFlaThroughTime(transition, k));
    }
    nonTerminating.push(logic.mkNot(TimeMachine(logic).sendFlaThroughTime(sink, 2 * depth - 1)));

    SMTSolver smt_solver(logic, SMTSolver::WitnessProduction::ONLY_INTERPOLANTS);
    smt_solver.getConfig().setSimplifyInterpolant(4);
    smt_solver.assertProp(trace);
    smt_solver.push();
    smt_solver.assertProp(logic.mkAnd(nonTerminating));
    if (smt_solver.check() != SMTSolver::Answer::UNSAT) {
        assert(false);
        return logic.getTerm_false();
    }

    auto itpContext = smt_solver.getInterpolationContext();
    vec<PTRef> itps;
    ipartitions_t mask = 1;
    itpContext->getSingleInterpolant(itps, mask);
    assert(itps.size() == 1);
    // Extracting Itp(Tr /\ ... /\ Tr, T^n /\ not Sink) - overapproximation of 1 <= n <= num
    // transitions
    PTRef itp = itps[0];

    TermUtils::substitutions_map varSubstitutions;
    for (uint32_t i = 0u; i < vars.size(); ++i) {
        varSubstitutions.insert(
            {TimeMachine(logic).sendVarThroughTime(vars[i], depth), TimeMachine(logic).sendVarThroughTime(vars[i], 1)});
    }
    // Then interpolant is translated, so it would correspond to transition relation Itp(x,x')
    return TermUtils(logic).varSubstitute(itp, varSubstitutions);
}

std::tuple<ReachabilityNonterm::Answer, PTRef> ReachabilityNonterm::analyzeTS(PTRef init, PTRef transition, PTRef sink,
                                                                              ArithLogic & logic) {
    PTRef inv = logic.getTerm_true();
    std::cout << "Init: " << logic.pp(init) << '\n';
    std::cout << "Transition: " << logic.pp(transition) << '\n';
    std::cout << "Sink: " << logic.pp(sink) << '\n';
    while (true) {
        // TODO:  graph based instead of TS
        auto graph = constructHyperGraph(init, transition, sink, logic, vars);
        auto engine = EngineFactory(logic, options).getEngine(options.getOrDefault(Options::ENGINE, "spacer"));
        // Check if sink states are reachable within TS
        auto res = engine->solve(*graph);
        if (res.getAnswer() == VerificationAnswer::UNSAFE) {
            // When sink states are reachable, extract the number of transitions needed to reach the sink states
            uint num = res.getInvalidityWitness().getDerivation().size() - 3;
            // Construct the logical formula representing the trace:
            // Init(x) /\ Tr(x,x') /\ ... /\ Bad(x^(num))
            std::vector<PTRef> formulas;
            for (uint j = 0; j < num; j++) {
                formulas.push_back(TimeMachine(logic).sendFlaThroughTime(transition, j));
            }
            PTRef trace = logic.mkAnd(formulas);
            PTRef originalTransition = transition;
            std::tie(init, transition) = blockDeterministicPrefix(init, transition, sink, trace, num, logic);

            SMTSolver smtSolver(logic, SMTSolver::WitnessProduction::NONE);
            smtSolver.assertProp(logic.mkAnd(init, transition));
            // We check if init states are blocked (it's impossible to make a transition from initial state)
            // When it is the case, TS is terminating
            if (smtSolver.check() == SMTSolver::Answer::UNSAT) { return {Answer::YES, logic.mkOr(strictCandidates)}; }

            // This is an extension of the approach, constructing TrInv and attempting to prove termination
            // and non-termination using invariants
            if (num > 0) {
                uint originalSize = strictCandidates.size();
                if (!generateWellfoundedDisjuncts(inv, originalTransition, sink, trace, num, logic))
                    continue;
                auto [answer, res] = checkTermination(init, transition, sink, logic, inv, originalSize);
                if (answer != Answer::UNKNOWN) return {answer, res};
            }
        } else if (res.getAnswer() == VerificationAnswer::SAFE) {
            SMTSolver SMTsolver(logic, SMTSolver::WitnessProduction::NONE);
            SMTsolver.assertProp(logic.mkAnd(init, transition));
            // We check if init state is blocked (it's impossible to make a transition from initial state)
            // When it is the case, TS is terminating
            if (SMTsolver.check() == SMTSolver::Answer::UNSAT) { return {Answer::YES, logic.getTerm_false()}; }
            // In case if sink states are not reachable, we need to construct the inductive invariant and demonstrate
            // that it doesn't contain any sink states itself.
            // It is possible since we add constraints to the transition relation, which were not accounted for
            // initially.
            if (!res.hasWitness()) { return {Answer::NO, logic.getTerm_false()}; };
            auto witness = res.getValidityWitness();
            assert(witness.getDefinitions().size() == 3);
            std::vector<PTRef> repr;
            // First, we extract the invariant from the witness. It is interpretation of predicate P.
            for (auto wtn : witness.getDefinitions()) {
                if (wtn.first.x != 3 && wtn.first.x != 0) {
                    repr = graph->predicateRepresentation().getRepresentation(wtn.first);
                    inv = wtn.second;
                }
            }
            TermUtils::substitutions_map varSubstitutions;
            for (uint32_t i = 0u; i < vars.size(); ++i) {
                varSubstitutions.insert({repr[i], vars[i]});
            }
            // Then invariant is translated, so the variables correspond to the encoding of the CHC system,
            // pre-normalization
            inv = TermUtils(logic).varSubstitute(inv, varSubstitutions);

            // TODO: limit states based on the invariant
            SMTsolver.resetSolver();
            SMTsolver.assertProp(
                logic.mkAnd({inv, transition, logic.mkNot(TimeMachine(logic).sendFlaThroughTime(inv, 1))}));
            assert(SMTsolver.check() == SMTSolver::Answer::UNSAT);
            PTRef constr = logic.mkNot(QuantifierElimination(logic).keepOnly(logic.mkAnd(inv, transition), vars));
            SMTsolver.resetSolver();
            SMTsolver.assertProp(logic.mkAnd({inv, constr}));
            // We check if from any state satisfying the invariant it is possible to take a transition.
            // For this we check the reverse, if there exists a state satisfying Inv, from which it is impossible
            // to take a transition:
            // Exists x. Inv(x) /\ Does not (Exist x'.  Tr(x,x')) - right conjunct is QE-ed
            // Meaning there exists a state satisfying an invariant, such that there does not exist a SAT transition
            // from this state If it is the case, there exist a sink state in the invariant - otherwise, invariant
            // is a recurrent set
            if (SMTsolver.check() == SMTSolver::Answer::UNSAT) {
                return {Answer::NO, inv};
            } else {
                // We update the sink states by the detected sink states and rerun the verification
                sink = constr;
            }

        } else {
            assert(false && "Unreachable!");
            return {Answer::ERROR, logic.getTerm_false()};
        }
    }

    return {Answer::ERROR, logic.getTerm_false()};
}

ReachabilityNonterm::Answer ReachabilityNonterm::run(TransitionSystem const & ts) {
    vars = ts.getStateVars();
    auto aux_vars = ts.getAuxiliaryVars();
    ArithLogic & logic = dynamic_cast<ArithLogic &>(ts.getLogic());
    PTRef init = ts.getInit();
    PTRef transition = ts.getTransition();
    PTRef normTransition = enumerativeDNF(normalize(transition, logic), logic);
    std::vector<PTRef> tmp_vars = vars;
    tmp_vars.insert(tmp_vars.end(), aux_vars.begin(), aux_vars.end());
    // Transition relation is well-founded
    if (!logic.isOr(normTransition) && checkWellFounded(normTransition, logic, tmp_vars)) {
        return Answer::YES; }

    // In this case query is a set of sink states - states from which transition is not possible.
    // sink /\ transition is UNSAT
    PTRef sink = logic.mkNot(QuantifierElimination(logic).keepOnly(transition, vars));

    // if sink is false, there are no sink states in the TS, therefore it is nonterminating
    if (sink == logic.getTerm_false()) { return Answer::NO; }

    // Witness computation is required, as we need to use both counterexample traces to limit terminating states
    // and inductive invariants to prove nontermination
    DETERMINISTIC_TRANSITION = determinismCheck(transition, logic, vars, aux_vars);
    if (DETERMINISTIC_TRANSITION) std::cout << "Deterministic transition" << std::endl;
    covered = sink;
    // Safety-Based Termination Analysis
    auto [answer, trInvOrRecurringSet] = analyzeTS(init, transition, sink, logic);
    return answer;
}

// This function takes a counterexample of the length n, detects states that deterministically lead to termination
// and blocks them.
// Function returns updated blocked init
std::tuple<PTRef, PTRef> ReachabilityNonterm::blockDeterministicPrefix(PTRef init, PTRef transition, PTRef sink,
                                                                       PTRef trace, uint num, ArithLogic & logic) {
    PTRef sinkAtNum = TimeMachine(logic).sendFlaThroughTime(sink, num);
    PTRef transitions = logic.mkAnd({init, trace, sinkAtNum});

    SMTSolver SMTsolver(logic, SMTSolver::WitnessProduction::ONLY_MODEL);
    SMTsolver.assertProp(transitions);
    // Check that sink is reachable in num transitions
    assert(SMTsolver.check() == SMTSolver::Answer::SAT);

    SMTsolver.resetSolver();
    SMTsolver.assertProp(logic.mkAnd({init, trace, logic.mkNot(sinkAtNum)}));
    PTRef guaranteedTerminating = sinkAtNum;
    // Every run of length num from init ends in sink (or gets stuck earlier), so all initial states are
    // guaranteed to terminate. Blocking the whole init lets the caller report termination.
    if (SMTsolver.check() == SMTSolver::Answer::UNSAT) { return {logic.getTerm_false(), transition}; }
    uint j = 0;
    bool nondet_trace = !DETERMINISTIC_TRANSITION;
    // Traversing trace from the Bad to Init, detecting the last transition where some variables
    // were assigned nondetermenistically (Only if it is possible to reach some states other then sink in n trs)
    if (nondet_trace) {
        for (j = num; j > 0; j--) {
            vec<PTRef> prev_vars;
            // Constructing vectors of variables x^(j-1) and x^(j)
            for (auto var : vars) {
                PTRef prev = TimeMachine(logic).sendVarThroughTime(var, j - 1);
                prev_vars.push(prev);
            }
            // Base is a formula, depicting all states reachable in j-1 transitions, which can reach
            // termination in n-j+1 transitions
            SMTsolver.resetSolver();
            SMTsolver.assertProp(transitions);
            SMTsolver.check();
            auto model = SMTsolver.getModel();
            PTRef Base = ModelBasedProjection(logic).keepOnly(transitions, prev_vars, *model);
            SMTsolver.resetSolver();
            // Checking if it is possible to reach states which would not lead to termination in n-j states
            // (if j = n) it checks if it is possible to reach nontermination states from trace
            SMTsolver.assertProp(logic.mkAnd(
                {Base, TimeMachine(logic).sendFlaThroughTime(transition, j - 1), logic.mkNot(guaranteedTerminating)}));

            // It means that this transition was nondetermenistic, since
            // using transition from the states that guaranteed to reach termination in n-j+1 transitions
            // it is possible to reach states which are not guaranteed to reach termination in n-j transitions
            if (SMTsolver.check() == SMTSolver::Answer::SAT) {
                break;
            } else {
                guaranteedTerminating = Base;
            }
        }
    }

    if (j == 0) {
        // If transitions were deterministic, initial states are blocked
        init =
            nondet_trace
                ? TermUtils(logic).simplifyMax(logic.mkAnd(init, logic.mkNot(guaranteedTerminating)))
                : TermUtils(logic).simplifyMax(logic.mkAnd(
                      init, logic.mkNot(QuantifierElimination(logic).keepOnly(logic.mkAnd({trace, sinkAtNum}), vars))));
    } else {
        // Otherwise, states leading to termination are blocked from transition
        PTRef block = TimeMachine(logic).sendFlaThroughTime(guaranteedTerminating, -j + 1);
        assert(block != logic.getTerm_true());
        transition = logic.mkAnd(transition, logic.mkNot(block));
    }

    return {init, transition};
}

QEOptions ReachabilityNonterm::parseQEOptions(Options const & options) {
    auto parseLimit = [&options](std::string const & key) -> short {
        auto const value = options.getOption(key);
        if (not value.has_value()) { return 0; }
        std::size_t pos = 0;
        int parsed = -1;
        try {
            parsed = std::stoi(value.value(), &pos);
        } catch (std::exception const &) { pos = 0; }
        if (pos == 0 or pos != value->size() or parsed < 0 or parsed > std::numeric_limits<short>::max()) {
            throw std::invalid_argument("Invalid value for option " + key + ": " + value.value());
        }
        return static_cast<short>(parsed);
    };
    bool const over = options.getOrDefault(Options::NONTERM_QE_OVER, "false") == "true";
    return QEOptions(parseLimit(Options::NONTERM_QE_MAX_DISJUNCTIONS), parseLimit(Options::NONTERM_QE_MAX_MBP_PER_POLY),
                     over);
}

// This function attempts to construct well founded disjuncts to produce transition invariant, using interpolation.
// Interpolants are DNFized, and disjuncts are checked for well-foundness.
bool ReachabilityNonterm::generateWellfoundedDisjuncts(PTRef inv, PTRef transition, PTRef sink, PTRef trace, uint num,
                                                       ArithLogic & logic) {
    SMTSolver SMTsolver(logic, SMTSolver::WitnessProduction::NONE);
    // Calculate the states that are guaranteed to terminate within num transitions:
    // Tr^n(x,x') /\ not Sink(x') - is a formula, which can be satisfied by any x which can
    // reach "not Sink(x')" in n transitions:
    PTRef NT;
    if (qeOptions.compute_overapproximation) {
        // Over-approximating NT under-approximates T below, which is sound: T only has to contain states that are
        // guaranteed to reach Sink. `over` stays an over-approximation even when the configured limits are hit.
        NT = QuantifierElimination(logic)
                 .keepOnly(logic.mkAnd({trace, logic.mkNot(TimeMachine(logic).sendFlaThroughTime(sink, num))}), vars,
                           qeOptions)
                 .over;
        // Nothing is known to terminate within num steps, so no candidates can be extracted
        if (NT == logic.getTerm_true()) { return false; }
    } else {
        NT = QuantifierElimination(logic).keepOnly(
            logic.mkAnd({trace, logic.mkNot(TimeMachine(logic).sendFlaThroughTime(sink, num))}), vars);
    }
    // States that can not reach "not Sink(x')" in n transitions (therefore necesarily reach Sink(x')):
    // Under-approximated when qeOptions.compute_overapproximation is set
    PTRef T = logic.mkNot(NT);
    // The procedure to construct transition invariants is executed
    PTRef itp = constructTransitionInvariantCandidates(T, transition, sink, num, logic, vars);
    uint strictCandsBefore = strictCandidates.size();
    // Extract well-founded disjuncts from the transition invariant
    extractWellFoundedCandidates(itp, sink, logic, vars);
    // synthesizeInvariant(inv, transition, logic);
    return strictCandsBefore != strictCandidates.size();

}

void ReachabilityNonterm::synthesizeInvariant(PTRef inv, PTRef transition, ArithLogic & logic) {
    SMTSolver checker(logic, SMTSolver::WitnessProduction::NONE);
    vec<PTRef> tempCands;
    strictCandidates.copyTo(tempCands);
    std::cout << "Strict cands size before: " << strictCandidates.size() << '\n';
    // std::cout << "Cands: " << logic.pp(logic.mkOr(strictCandidates))<< '\n';;
    std::vector kept(strictCandidates.size(), true);
    auto keptWithout = [&](int skip) {
        vec<PTRef> rest;
        for (int j = 0; j < strictCandidates.size(); ++j) {
            if (j != skip && kept[j]) { rest.push(strictCandidates[j]); }
        }
        return std::move(rest);
     };


    PTRef noncoveredStates =
        nonCoveredStates(inv, logic.mkOr(strictCandidates), logic.getTerm_false(), transition, logic, vars);
    for (auto i = tempCands.size() - 1; i >= 0; i--) {
        PTRef rest = logic.mkOr(keptWithout(i));
        PTRef newNoncovered = nonCoveredStates(inv, rest, logic.getTerm_false(), transition, logic, vars);
        checker.resetSolver();
        checker.assertProp(logic.mkAnd({newNoncovered, logic.mkNot(noncoveredStates)}));
        if (checker.check() == SMTSolver::Answer::UNSAT) {
            checker.resetSolver();
            checker.assertProp(logic.mkAnd({noncoveredStates, logic.mkNot(newNoncovered)}));
            if (checker.check() == SMTSolver::Answer::SAT) {
                kept[i] = false;
                noncoveredStates = newNoncovered;
            }
        }
    }
    strictCandidates = keptWithout(-1);
    std::cout << "Strict cands size after: " << strictCandidates.size() << '\n';
    // std::cout << "Cands: " << logic.pp(logic.mkOr(strictCandidates))<< '\n';;
    // return logic.mkOr(strictCandidates);
}

// This function attempts to cover the (concrete) state using the candidates from the pool.
// It greedily constructs a subset F of the pool, such that the state is covered w.r.t. \/F:
// while (\/F \/ Id)(state,x') /\ not Terminating(x') /\ Tr(x',x'') /\ not Terminating(x'') /\ not \/F(state,x'') is
// SAT, a candidate containing the escaping pair (state,x'') is added to F. Then, coverage of \/F is added to covered.
// F is a subset of the pool, therefore \/F is disjunctively well-founded, and the coverage can be accumulated.
bool ReachabilityNonterm::coverState(PTRef state, PTRef inv, PTRef terminating, PTRef transition, ArithLogic & logic) {
    PTRef id = getId(vars, logic);
    PTRef nextTransition = logic.mkAnd({TimeMachine(logic).sendFlaThroughTime(inv, 1),
                                        logic.mkNot(TimeMachine(logic).sendFlaThroughTime(terminating, 1)),
                                        TimeMachine(logic).sendFlaThroughTime(transition, 1),
                                        logic.mkNot(TimeMachine(logic).sendFlaThroughTime(terminating, 2))});
    // SAT if Tr leads from the state through the "from" relation to the pair (state,x'') outside of trInv
    auto escapingPairs = [&](PTRef from, PTRef trInv) {
        return logic.mkAnd({state, inv, from, nextTransition, logic.mkNot(shiftOnlyNextVars(trInv, vars, logic))});
    };
    SMTSolver solver(logic, SMTSolver::WitnessProduction::ONLY_MODEL);
    SMTSolver choiceSolver(logic, SMTSolver::WitnessProduction::NONE);
    vec<PTRef> subset;
    std::vector<bool> inSubset(strictCandidates.size(), false);
    while (true) {
        PTRef subsetInv = logic.mkOr(subset);
        solver.resetSolver();
        solver.assertProp(escapingPairs(logic.mkOr(subsetInv, id), subsetInv));
        if (solver.check() == SMTSolver::Answer::UNSAT) { break; }
        auto model = solver.getModel();
        // Candidates containing the escaping pair, newest first
        std::vector<int> containing;
        for (int i = strictCandidates.size() - 1; i >= 0; --i) {
            if (not inSubset[i] &&
                model->evaluate(shiftOnlyNextVars(strictCandidates[i], vars, logic)) == logic.getTerm_true()) {
                containing.push_back(i);
            }
        }
        // No candidate of the pool can cover the escaping pair
        if (containing.empty()) { return false; }
        // Candidate, which does not introduce new escaping pairs, is preferred
        int chosen = containing[0];
        for (int i : containing) {
            choiceSolver.resetSolver();
            choiceSolver.assertProp(escapingPairs(strictCandidates[i], logic.mkOr(subsetInv, strictCandidates[i])));
            if (choiceSolver.check() == SMTSolver::Answer::UNSAT) {
                chosen = i;
                break;
            }
        }
        inSubset[chosen] = true;
        subset.push(strictCandidates[chosen]);
    }
    PTRef noncoveredSubset = nonCoveredStates(inv, logic.mkOr(subset), terminating, transition, logic, vars);
    PTRef extended = extendCovered(covered, logic.mkNot(noncoveredSubset), logic);
    if (extended == covered) { return false; }
    covered = extended;
    return true;
}

// Function extends sink states by the states reachable from Reached within sinkPostDepth transitions.
// Reached states are proven to either terminate or reach covered states (covered states are the sink of the recursive
// analysis). This property is preserved by every transition from a state outside of covered, therefore it holds for
// every state reachable from Reached by a path, which does not leave covered states:
// Cone = Reached \/ Post(Cone /\ not Covered)
// Every image is under-approximated by at most SINK_POST_MBP_CUBES model-based projections, so only states that are
// really reachable from Reached are added. An over-approximation (e.g. image under a transition invariant, or an
// over-approximating QE) is unsound here: it adds states which may be nonterminating.
PTRef ReachabilityNonterm::forwardCone(PTRef reached, PTRef transition, PTRef sink, ArithLogic & logic) {
    vec<PTRef> nextVars;
    for (auto var : vars) {
        nextVars.push(TimeMachine(logic).sendVarThroughTime(var, 1));
    }
    PTRef known = logic.mkOr({sink, reached});
    PTRef frontier = reached;
    SMTSolver solver(logic, SMTSolver::WitnessProduction::ONLY_MODEL);
    for (uint step = 0; step < sinkPostDepth; ++step) {
        // Successors of the frontier, which are not known yet:
        // Frontier(x) /\ not Covered(x) /\ Tr(x,x') /\ not (Known \/ Covered)(x')
        PTRef image = logic.mkAnd({frontier, logic.mkNot(covered), transition,
                                   logic.mkNot(TimeMachine(logic).sendFlaThroughTime(logic.mkOr(known, covered), 1))});
        solver.resetSolver();
        solver.assertProp(image);
        vec<PTRef> cubes;
        for (int i = 0; i < SINK_POST_MBP_CUBES; ++i) {
            if (solver.check() != SMTSolver::Answer::SAT) { break; }
            PTRef cube = ModelBasedProjection(logic).keepOnly(image, nextVars, *solver.getModel());
            cubes.push(cube);
            solver.assertProp(logic.mkNot(cube));
        }
        // Fixpoint: every successor of the frontier is known or covered
        if (cubes.size() == 0) { break; }
        frontier = TermUtils(logic).simplifyMax(TimeMachine(logic).sendFlaThroughTime(logic.mkOr(cubes), -1));
        known = logic.mkOr(known, frontier);
    }
    return TermUtils(logic).simplifyMax(known);
}

// This function uses transition invariants candidates, cheking termination.
// It constructs the states which are not covered by the current transition invariant candidate.
// These states are checked for reachability. If they are not reachable - TS is terminating.
// If they are reachable - TS checks the termination for these states.
std::tuple<ReachabilityNonterm::Answer, PTRef> ReachabilityNonterm::checkTermination(PTRef init, PTRef transition,
                                                                                     PTRef & sink, ArithLogic & logic,
                                                                                     PTRef inv, uint originalSize) {
    PTRef trInv = logic.mkOr(strictCandidates);
    PTRef id = getId(vars, logic);
    SMTSolver smt_checker(logic, SMTSolver::WitnessProduction::ONLY_MODEL);
    // We check if TrInv is a general transition invariant
    // (trInv \/ Id) /\ Tr => trInv
    smt_checker.assertProp(logic.mkAnd({inv, logic.mkOr(trInv, id), TimeMachine(logic).sendFlaThroughTime(inv,1), TimeMachine(logic).sendFlaThroughTime(transition, 1),
                                        logic.mkNot(shiftOnlyNextVars(trInv, vars, logic))}));
    // Check if trInv is Transition Invariant
    if (smt_checker.check() == SMTSolver::Answer::UNSAT) {
        // If trInv is Transition invariant, then Tr leads to termination on the whole state-space
        return {Answer::YES, trInv};
    }

    // States are covered until the run reaches sink or previously covered states
    PTRef noncoveredStates = nonCoveredStates(inv, trInv, logic.mkOr(sink, covered), transition, logic, vars);
    covered = extendCovered(covered, logic.mkNot(noncoveredStates), logic);
    // Coverage is not monotone in trInv: candidates from the pool can make states covered by the newly generated
    // candidates noncovered. Since covered states can be accumulated, coverage of the new candidates is added as well
    if (originalSize > 0 && originalSize < strictCandidates.size()) {
        vec<PTRef> newCandidates;
        for (int i = static_cast<int>(originalSize); i < strictCandidates.size(); ++i) {
            newCandidates.push(strictCandidates[i]);
        }
        PTRef noncoveredNew =
            nonCoveredStates(inv, logic.mkOr(newCandidates), logic.mkOr(sink, covered), transition, logic, vars);
        covered = extendCovered(covered, logic.mkNot(noncoveredNew), logic);
    }

    // We check if the states that are not covered by TrInv are reachable
    auto graph =
        constructHyperGraph(init, transition, logic.mkAnd({logic.mkNot(sink), logic.mkNot(covered)}), logic, vars);
    auto engine = EngineFactory(logic, options).getEngine(options.getOrDefault(Options::ENGINE, "spacer"));

    // If states not covered by TrInv are not reachable - then TrInv is transition invariant on all
    // reachable states, therefore it is well-founded transition invariant
    auto res = engine->solve(*graph);
    if (res.getAnswer() == VerificationAnswer::SAFE) {
        return {Answer::YES, trInv}; }
    // Before analyzing reachable noncovered states recursively, they are covered using the candidates from the pool,
    // if possible. Each successful attempt strictly extends covered, then reachability is checked again.
    for (int repair = 0; repair < COVERAGE_REPAIR_BOUND; ++repair) {
        int num = res.getInvalidityWitness().getDerivation().size() - 3;
        smt_checker.resetSolver();
        smt_checker.assertProp(counterexampleTrace(
            init, transition, logic.mkAnd({logic.mkNot(sink), logic.mkNot(covered)}), num, logic));
        if (smt_checker.check() != SMTSolver::Answer::SAT) { break; }
        PTRef state = concreteState(*smt_checker.getModel(), num, vars, logic);
        if (not coverState(state, inv, logic.mkOr(sink, covered), transition, logic)) { break; }
        graph =
            constructHyperGraph(init, transition, logic.mkAnd({logic.mkNot(sink), logic.mkNot(covered)}), logic, vars);
        engine = EngineFactory(logic, options).getEngine(options.getOrDefault(Options::ENGINE, "spacer"));
        res = engine->solve(*graph);
        // Every covered state is covered by a subset of the pool, therefore trInv covers all reachable states
        if (res.getAnswer() == VerificationAnswer::SAFE) { return {Answer::YES, trInv}; }
    }
    // Otherwise, if states not covered by TrInv are reachable, then the following procedure should
    // take place:
    // 1. Detect the states outside of TrInv that are reachable
    // 2. Check if those states are terminating or not
    PTRef reached = logic.getTerm_false();

    // Construction of reached states
    {
        int num_non = res.getInvalidityWitness().getDerivation().size() - 3;
        assert(res.getAnswer() == VerificationAnswer::UNSAFE);
        assert(num_non >= 0);
        vec<PTRef> last_vars;
        // Extract integer variables from the inequalities
        for (auto var : vars) {
            last_vars.push(TimeMachine(logic).sendVarThroughTime(var, num_non));
        }
        // Construct the logical formula representing the trace:
        // Init(x) /\ Tr(x,x') /\ ... /\ Bad(x^(num))
        smt_checker.resetSolver();
        PTRef transitions = counterexampleTrace(
            init, transition, logic.mkAnd({logic.mkNot(sink), logic.mkNot(covered)}), num_non, logic);
        smt_checker.assertProp(transitions);
        if (smt_checker.check() != SMTSolver::Answer::SAT) assert(false);
        // We get some of the reachable states
        reached = TermUtils(logic).simplifyMax(TimeMachine(logic).sendFlaThroughTime(
            ModelBasedProjection(logic).keepOnly(transitions, last_vars, *smt_checker.getModel()), -num_non));
    }

    // Sometimes Reached is init because init = true is an often initial state. Then it is reduced to "not sink"
    assert(reached != logic.getTerm_false());
    // Algorithm checks if reachable states are terminating
    // strictCandidates.clear();
    // auto currentChecked = checkedCandidates;
    // checkedCandidates.clear();
    auto [answer, subinv] =
        analyzeTS(reached, transition, covered, logic);
    // checkedCandidates.insert(currentChecked.begin(), currentChecked.end());
    //   If this nonterminates, then the whole TS nonterminates,
    //   If it terminates we can use learned covered sates and reached states terminate
    if (answer == Answer::YES) {
        // if (subinv == logic.getTerm_false()) subinv = logic.mkOr(strictCandidates);
        // Candidates are reset to the disjuncts of subinv, extended by the previous candidates where it
        // maximizes the covered states, while keeping Tr => \/ strictCandidates
        // Only the reached states are proven to terminate. The image of reached under subinv must not be added:
        // subinv is a transition invariant, i.e. an over-approximation of the transitive closure, so its image
        // contains states unreachable from reached, which are not known to terminate (and may be nonterminating).
        // Optionally, the states really reachable from reached (avoiding covered states) are added, see forwardCone.
        sink = TermUtils(logic).simplifyMax(logic.mkOr({sink, reached, subinv}));
        smt_checker.resetSolver();
        smt_checker.assertProp(
            logic.mkAnd({inv, logic.mkOr(subinv, id), TimeMachine(logic).sendFlaThroughTime(inv,1), TimeMachine(logic).sendFlaThroughTime(transition, 1),
                         logic.mkNot(shiftOnlyNextVars(subinv, vars, logic))}));
        // Check if trInv is Transition Invariant on the whole state-space
        if (smt_checker.check() == SMTSolver::Answer::UNSAT) {
            // If trInv is Transition invariant, then Tr leads to termination on the whole state-space
            return {Answer::YES, subinv};
        }
    } else if (answer == Answer::NO)
        return {Answer::NO, subinv};

    return {Answer::UNKNOWN, logic.getTerm_false()};
}

} // namespace golem::termination