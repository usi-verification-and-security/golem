/*
 * Copyright (c) 2021-2025, Martin Blicha <martin.blicha@gmail.com>
 *
 * SPDX-License-Identifier: MIT
 */

#include "ModelBasedProjection.h"

#include "TermUtils.h"
#include "utils/SmtSolver.h"

#include <memory>
#include <numeric>
#include <queue>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

namespace {
enum class BoundType { LOWER, UPPER };

struct Bound {
    BoundType type;
    PTRef val;
    bool strict;
};

PTRef substituteBound(Bound const & what, Bound const & where, ArithLogic & logic) {
    if (what.type == BoundType::UPPER and where.type == BoundType::UPPER) {
        throw std::invalid_argument("Not implemented yet for two upper bounds");
    }
    if (where.type == BoundType::LOWER and what.type == BoundType::LOWER) {
        if (where.strict and not what.strict) {
            return logic.mkLt(where.val, what.val);
        } else {
            return logic.mkLeq(where.val, what.val);
        }
    } else {
        assert(where.type == BoundType::UPPER or what.type == BoundType::UPPER);
        assert(where.type == BoundType::LOWER or what.type == BoundType::LOWER);
        auto const & upper = where.type == BoundType::UPPER ? where : what;
        auto const & lower = where.type == BoundType::UPPER ? what : where;
        if (upper.strict or lower.strict) {
            return logic.mkLt(lower.val, upper.val);
        } else {
            return logic.mkLeq(lower.val, upper.val);
        }
    }
}

vec<PTRef> substituteBound(Bound const & what, std::vector<Bound> const & where, ArithLogic & logic) {
    vec<PTRef> res;
    for (Bound const & bound : where) {
        PTRef subResult = substituteBound(what, bound, logic);
        if (logic.isNumEq(subResult)) {
            throw std::logic_error("This should not happen anymore");
        } else if (subResult != logic.getTerm_true()) {
            res.push(subResult);
        }
    }
    return res;
}

struct LinearFactor {
    PTRef var;
    PTRef coeff;
};

LinearFactor splitLinearFactorToVarAndConst(PTRef tr, ArithLogic const & logic) {
    assert(logic.isLinearFactor(tr));
    auto [var, coeff] = logic.splitTermToVarAndConst(tr);
    return {var, coeff};
}

std::vector<LinearFactor> splitLinearTermToFactors(PTRef tr, ArithLogic const & logic) {
    std::vector<LinearFactor> factors;
    assert(logic.isLinearTerm(tr));
    if (logic.isLinearFactor(tr)) { return {splitLinearFactorToVarAndConst(tr, logic)}; }

    Pterm const & t = logic.getPterm(tr);
    for (int i = 0; i < t.size(); ++i) {
        factors.push_back(splitLinearFactorToVarAndConst(t[i], logic));
    }
    return factors;
}

std::pair<LinearFactor, PTRef> separateVarFromTerm(PTRef var, PTRef term, ArithLogic & logic) {
    assert(logic.isVar(var) and logic.isLinearTerm(term));
    auto factors = splitLinearTermToFactors(term, logic);
    LinearFactor const * varFactor = nullptr;
    vec<PTRef> args;
    for (auto const & factor : factors) {
        if (factor.var == var) {
            assert(varFactor == nullptr);
            varFactor = &factor;
        } else {
            args.push(factor.var == PTRef_Undef ? factor.coeff : logic.mkTimes(factor.coeff, factor.var));
        }
    }
    assert(varFactor);
    return {*varFactor, args.size_() == 0 ? logic.getZeroForSort(logic.getSortRef(var)) : logic.mkPlus(args)};
}

template<typename TIt> void normalizeEqualities(TIt begin, TIt end, ArithLogic & logic) {
    // mod terms are not touched here: rewriting them needs the model, see purifyModAndDivTerms
    std::for_each(begin, end, [&logic](PtAsgn & lit) {
        if (logic.isEquality(lit.tr)) {
            PTRef lhs = logic.getPterm(lit.tr)[0];
            PTRef rhs = logic.getPterm(lit.tr)[1];
            PTRef zero = logic.getZeroForSort(logic.getSortRef(lhs));
            if (lhs == zero or rhs == zero or logic.isNumConst(lhs) or logic.isNumConst(rhs)) {
                // already normalized
                return;
            }
            lit.tr = logic.mkEq(logic.mkMinus(lhs, rhs), zero);
        }
    });
}
} // namespace

namespace golem {

// Build And(l | l in implicant U background)
// If overapprox is not a nullptr, also build And(l | l in implicant U background, if nnf => l)
PTRef ModelBasedProjection::get_mbp(
    implicant_t implicant,
    implicant_t const & background,
    PTRef original_fla,
    PTRef* overapprox) {
    // Helpers
    auto ptasgn_to_ptref = [&](PtAsgn literal) { return literal.sgn == l_True ? literal.tr : logic.mkNot(literal.tr); };
    auto ptasgn_to_neg_ptref = [&](PtAsgn literal) { return literal.sgn == l_True ? logic.mkNot(literal.tr) : literal.tr; };

    // Add the background
    implicant.insert(implicant.end(), background.begin(), background.end());
    auto simplified_implicant = implicant;
    postprocess(simplified_implicant, dynamic_cast<ArithLogic &>(logic));

    // Build the underapproximation as a conjunction of all literals in the implicant + background.
    vec<PTRef> under_conjuncts;
    under_conjuncts.capacity(simplified_implicant.size());
    for (PtAsgn const & lit : simplified_implicant) { under_conjuncts.push(ptasgn_to_ptref(lit)); }

    auto under = logic.mkAnd(under_conjuncts);

    if (overapprox != nullptr) {
        // Here we need to select the literals that are entailed by the original formula
        // TODO: moving this before simplification would let us find more literals.
        *overapprox = logic.mkAnd(impliedBy(std::move(under_conjuncts), original_fla, logic));
    }

    return under;
}

void ModelBasedProjection::postprocess(implicant_t & literals, ArithLogic & lalogic) {
    LATermUtils(lalogic).simplifyConjunction(literals);
}

ModelBasedProjection::implicant_t ModelBasedProjection::projectSingleVar(PTRef var, implicant_t implicant,
                                                                         Model & model) {
    assert(logic.isVar(var));
    // if the variable is boolean, simply remove it from implicant
    if (logic.hasSortBool(var)) {
        auto it = std::find_if(implicant.begin(), implicant.end(), [var](PtAsgn literal) { return literal.tr == var; });
        if (it != implicant.end()) {
            it = implicant.erase(it);
            // the same boolean variable cannot be present twice in the implicant
            assert(std::find_if(it, implicant.end(), [var](PtAsgn literal) { return literal.tr == var; }) ==
                   implicant.end());
        }
        return implicant;
    }
    ArithLogic * lalogic = dynamic_cast<ArithLogic *>(&logic);
    if (not lalogic or not lalogic->isNumVar(var)) {
        throw std::logic_error("Projection for other than Reals or Ints not supported");
    }
    // proper elimination of Real variable

    // Normalizing is necessary to avoid equalities like "x = x + y" in further analysis.
    // This could be done on OpenSMT level
    normalizeEqualities(implicant.begin(), implicant.end(), *lalogic);

    LATermUtils utils(*lalogic);
    auto containsVar = [var, &utils](PtAsgn lit) { return utils.atomContainsVar(lit.tr, var); };

    // split the literals to those containing var and those not containing var
    auto interestingEnd = std::partition(implicant.begin(), implicant.end(), containsVar);
    // preprocessing
    for (auto it = implicant.begin(); it != interestingEnd; ++it) {
        PtAsgn lit = *it;
        if (logic.isEquality(lit.tr)) {
            PTRef lhs = logic.getPterm(lit.tr)[0];
            PTRef rhs = logic.getPterm(lit.tr)[1];
            if (lit.sgn == l_True) { // if equality is present, we just use it to substitute the variable away
                assert(model.evaluate(lit.tr) == logic.getTerm_true());
                // express variable and substitute in the rest of literals
                PTRef zeroTerm = lalogic->mkMinus(lhs, rhs);
                PTRef substitutionTerm = utils.expressZeroTermFor(zeroTerm, var);
                MapWithKeys<PTRef, PTRef, PTRefHash> subst;
                subst.insert(var, substitutionTerm);
                Substitutor substitutor(logic, subst);
                for (auto it2 = implicant.begin(); it2 != interestingEnd; ++it2) {
                    it2->tr = substitutor.rewrite(it2->tr);
                }
                // remove the true terms
                assert(it->tr == logic.getTerm_true());
                auto size = implicant.size();
                for (std::size_t i = 0; i < size; /* manual control */) {
                    PtAsgn literal = implicant[i];
                    if ((literal.tr == logic.getTerm_true() and literal.sgn == l_True) or
                        (literal.tr == logic.getTerm_false() and literal.sgn == l_False)) {
                        implicant[i] = implicant.back();
                        implicant.pop_back();
                        --size;
                        assert(size == implicant.size());
                    } else {
                        ++i;
                    }
                }
                return implicant;
            } else {
                assert(lit.sgn == l_False);
                // replace the non-equality with the strict inequality that is true in the model
                PTRef lt = lalogic->mkLt(lhs, rhs);
                PTRef replacement = model.evaluate(lt) == logic.getTerm_true() ? lt : lalogic->mkLt(rhs, lhs);
                if (replacement == logic.getTerm_true()) {
                    // This could happen if the original inequality is like "x != x + 1"
                    it->tr = logic.getTerm_true();
                    it->sgn = l_True;
                } else {
                    // strict inequalities are expressed as negations of non-strict ones
                    assert(logic.isNot(replacement));
                    // we store the non-strict inequality, the sign is already set to false
                    it->tr = logic.getPterm(replacement)[0];
                    assert(it->sgn == l_False);
                }
            }
        }
    }
    // at this point we have only strict and nonstrict inequalities
    // literals with the variable that we want to eliminate are now in the front of the vector
    // "interestingEnd" points to the first literal that does not contain the var anymore
    // collect the lower and upper bounds, remember if they are strict or non-strict
    std::vector<Bound> lBounds;
    std::vector<Bound> uBounds;
    std::vector<Bound> bounds;
    for (auto it = implicant.begin(); it != interestingEnd; ++it) {
        PTRef ineq = it->tr;
        lbool sign = it->sgn;
        assert(sign == l_True || sign == l_False);
        if (ineq == logic.getTerm_true()) {
            // this is still possible if we had true disequality at the beginning (x != x + 1)
            assert(sign == l_True);
            continue;
        }
        bool isStrict = sign == l_False;
        bool isLower = sign != l_False; // inequalities are of form "c <= t" where c is constant
        PTRef constant = lalogic->getPterm(ineq)[0];
        assert(lalogic->isConstant(constant));
        PTRef linTerm = lalogic->getPterm(ineq)[1];
        assert(lalogic->isLinearTerm(linTerm));
        auto factors = splitLinearTermToFactors(linTerm, *lalogic);
        auto interestingVarIt =
            std::find_if(factors.begin(), factors.end(), [var](LinearFactor factor) { return factor.var == var; });
        assert(interestingVarIt != factors.end());
        auto coeffPTRef = interestingVarIt->coeff;
        factors.erase(interestingVarIt);
        auto coeff = lalogic->getNumConst(coeffPTRef);
        if (coeff.sign() < 0) { isLower = !isLower; }
        SRef sortRef = logic.getSortRef(constant);
        PTRef newConstant = lalogic->mkConst(sortRef, lalogic->getNumConst(constant) / coeff);
        coeff.negate();
        // update the coefficients in the factor
        vec<PTRef> boundArgs;
        for (auto & factor : factors) { // in place update
            auto newCoeff = lalogic->getNumConst(factor.coeff) / coeff;
            factor.coeff = lalogic->mkConst(sortRef, newCoeff);
            boundArgs.push(lalogic->mkTimes(factor.var, factor.coeff));
        }
        boundArgs.push(newConstant);
        PTRef bound = lalogic->mkPlus(boundArgs); // MB: no simplification should happen, could be insertTermHash
        // Remember the bound
        auto boundType = isLower ? BoundType::LOWER : BoundType::UPPER;
        bounds.push_back(Bound{.type = boundType, .val = bound, .strict = isStrict});
        auto & whereToPush = isLower ? lBounds : uBounds;
        whereToPush.push_back(bounds.back());
    }

    if (lBounds.empty() or uBounds.empty()) {
        // if we are missing either upper or lower bounds altogether, no new literals are produced and we can just return those not containing this variable
        return implicant_t(interestingEnd, implicant.end());
    }

    implicant_t newLiterals;
    // if not PICK_BEST_SIDE, always use lowerBounds as the smallSide.
    bool lBoundsIsSmallSide = not options.pick_best_side or lBounds.size() < uBounds.size();
    auto& smallSide = lBoundsIsSmallSide ? lBounds : uBounds;
    auto& largeSide = lBoundsIsSmallSide ? uBounds : lBounds;

    // If there are few bounds, use complete FM.
    if (smallSide.size() <= options.fm_bound_threshold
        or largeSide.size() <= options.fm_bound_threshold) {
        newLiterals.reserve(smallSide.size() * largeSide.size());
        for (auto& bound : smallSide) {
            // Do full elimination with single bound; This yields more general result
            auto subRes = substituteBound(bound, largeSide, *lalogic);
            assert(std::all_of(subRes.begin(), subRes.end(),
                               [&](PTRef lit) { return model.evaluate(lit) == logic.getTerm_true(); }));
            // Extend newLiterals with subRes
            std::transform(subRes.begin(), subRes.end(), std::back_inserter(newLiterals), [&](PTRef lit) {
                return lalogic->isNot(lit) ? PtAsgn(lalogic->getPterm(lit)[0], l_False) : PtAsgn(lit, l_True);
            });
        }
    } else {
        assert(lalogic->isConstant(model.evaluate(var)));

        // Scan the smallSide looking for the best bound.
        // If smallSide == lBounds, find the greatest lower bound
        // otherwise, find the least upper bound.

        // Helper
        auto get_value = [&lalogic, &model](const Bound& x) {
            PTRef value = model.evaluate(x.val);
            assert(lalogic->isConstant(value));
            return lalogic->getNumConst(value);
        };

        auto best_bound_it = smallSide.begin();
        auto best_val = get_value(*best_bound_it);

        // Helper
        auto is_better = [&](const Bound& other, const auto& other_val) {
            if (best_val < other_val) { return lBoundsIsSmallSide; }
            if (other_val < best_val) { return not lBoundsIsSmallSide; }
            // Here the two bounds have the same value.
            if (other.strict and not best_bound_it->strict) { return true; }
            // Other is better if it is both an upper and a lower bound
            return largeSide.end() !=
                std::ranges::find_if(largeSide, [&other](const Bound& x) {
                    return other.val == x.val; });
        };

        for (auto it = std::next(best_bound_it); it != smallSide.end(); ++it) {
            const auto& other_val = get_value(*it);
            if (is_better(*it, other_val)) {
                best_bound_it = it;
                best_val = other_val;
            }
        }

        // perform substitution
        auto subRes = substituteBound(*best_bound_it, bounds, *lalogic);
        assert(std::all_of(subRes.begin(), subRes.end(),
                           [&](PTRef lit) { return model.evaluate(lit) == logic.getTerm_true(); }));
        newLiterals.resize(subRes.size());
        std::transform(subRes.begin(), subRes.end(), newLiterals.begin(), [&](PTRef lit) {
            return lalogic->isNot(lit) ? PtAsgn(lalogic->getPterm(lit)[0], l_False) : PtAsgn(lit, l_True);
        });
    }
    // don't forget the literals not containing the var to eliminate
    newLiterals.insert(newLiterals.end(), interestingEnd, implicant.end());
    postprocess(newLiterals, *lalogic);
    return newLiterals;
}

namespace {
/*
 * An implicant must denote a convex region, and a disequality does not: it is a
 * hole.  Replace it with the strict inequality that the model satisfies.  That
 * is a strengthening, so the conjunction stays an implicant of the formula, and
 * it is the same case split projectSingleVar / processClassicLiterals perform
 * internally -- doing it here instead means the implicant handed to
 * `impliedBy` already records which side was taken, so the over-approximation
 * keeps it.
 *
 * Returns PTRef_Undef when `atom` is not an arithmetic equality and the literal
 * should be kept as it is.
 */
PTRef splitDisequality(Logic & logic, PTRef atom, Model & model) {
    auto * lalogic = dynamic_cast<ArithLogic *>(&logic);
    if (lalogic == nullptr or not lalogic->isNumEq(atom)) { return PTRef_Undef; }
    PTRef const lhs = logic.getPterm(atom)[0];
    PTRef const rhs = logic.getPterm(atom)[1];
    PTRef const lt = lalogic->mkLt(lhs, rhs);
    PTRef const chosen = model.evaluate(lt) == logic.getTerm_true() ? lt : lalogic->mkLt(rhs, lhs);
    assert(chosen != logic.getTerm_false());
    return chosen;
}

// Appends the literal for a false atom, splitting disequalities on the way.
void pushNegatedAtom(Logic & logic, PTRef atom, Model & model, std::vector<PtAsgn> & literals) {
    PTRef const split = splitDisequality(logic, atom, model);
    if (split == PTRef_Undef) {
        literals.push_back(PtAsgn(atom, l_False));
    } else if (split == logic.getTerm_true()) {
        // A disequality that holds outright, such as "x != x + 1": no constraint.
    } else if (logic.isNot(split)) {
        literals.push_back(PtAsgn(logic.getPterm(split)[0], l_False));
    } else {
        literals.push_back(PtAsgn(split, l_True));
    }
}

void collectImplicant(Logic & logic, PTRef fla, Model & model, std::vector<char> & processed,
                      std::vector<PtAsgn> & literals, ModelBasedProjection::VarsInfo const & varsInfo) {
    auto id = Idx(logic.getPterm(fla).getId());
    if (id >= processed.size()) { throw std::logic_error("Should not happen!"); }
    if (processed[id]) { return; }
    processed[id] = 1;

    PTRef trueTerm = logic.getTerm_true();
    assert(model.evaluate(fla) == trueTerm);
    if (logic.isAtom(fla)) {
        literals.push_back(PtAsgn(fla, l_True));
        return;
    }
    if (logic.isAnd(fla)) {
        // all children must be satisfied
        auto size = logic.getPterm(fla).size();
        for (int i = 0; i < size; ++i) {
            PTRef child = logic.getPterm(fla)[i];
            assert(model.evaluate(child) == trueTerm);
            collectImplicant(logic, child, model, processed, literals, varsInfo);
        }
        return;
    }
    if (logic.isOr(fla)) {
        bool hasInterestingVars = false;
        if (varsInfo.peek(fla, hasInterestingVars)) {
            if (not hasInterestingVars) {
                literals.push_back(PtAsgn(fla, l_True));
                return;
            }
        }
        // at least one child must be satisfied
        auto size = logic.getPterm(fla).size();
        for (int i = 0; i < size; ++i) {
            PTRef child = logic.getPterm(fla)[i];
            if (model.evaluate(child) == trueTerm) {
                collectImplicant(logic, child, model, processed, literals, varsInfo);
                return;
            }
        }
        assert(false);
        throw std::logic_error("Error in processing disjunction in collectImplicant!");
    }
    if (logic.isNot(fla)) {
        PTRef child = logic.getPterm(fla)[0];
        if (logic.isAtom(child)) {
            assert(model.evaluate(child) == logic.getTerm_false());
            pushNegatedAtom(logic, child, model, literals);
            return;
        }
        throw std::logic_error("Formula is not in NNF in collectImplicant!");
    }
    throw std::logic_error("Unexpected connective in formula in collectImplicant");
}

ModelBasedProjection::VarsInfo computeVarsInfo(PTRef fla, Logic & logic, PTRef const * const beg,
                                               PTRef const * const end) {
    Map<PTRef, bool, PTRefHash> res;
    vec<PTRef> queue;
    queue.push(fla);
    while (queue.size() != 0) {
        PTRef tr = queue.last();
        if (res.has(tr)) {
            queue.pop();
            continue;
        }
        bool unprocessed_children = false;
        for (int i = 0; i < logic.getPterm(tr).size(); i++) {
            PTRef c = logic.getPterm(tr)[i];
            if (res.has(c))
                continue;
            else {
                queue.push(c);
                unprocessed_children = true;
            }
        }
        if (unprocessed_children == true) continue;
        queue.pop();
        if (logic.isVar(tr)) {
            bool ofInterest = std::find(beg, end, tr) != end;
            res.insert(tr, ofInterest);
        } else if (logic.isConstant(tr)) {
            res.insert(tr, false);
        } else {
            bool anyChildOfInterest = false;
            for (int i = 0; i < logic.getPterm(tr).size() and not anyChildOfInterest; i++) {
                PTRef c = logic.getPterm(tr)[i];
                assert(res.has(c));
                anyChildOfInterest = res[c];
            }
            res.insert(tr, anyChildOfInterest);
        }
    }
    return res;
}

std::vector<PtAsgn>
collectImplicantWithUnsatCore(Logic & logic,
                              PTRef fla,
                              Model & model,
                              ModelBasedProjection::VarsInfo const & varsInfo) {
    std::vector<PTRef> literals;
    std::queue<PTRef> todos({fla});
    while (!todos.empty()) {
        PTRef x = todos.front();
        todos.pop();
        if (logic.isAtom(x)) {
            bool sat = model.evaluate(x) == logic.getTerm_true();
            if (sat) {
                literals.push_back(x);
            } else {
                // Same convexity argument as in collectImplicant; the split
                // literal implies the disequality, so the core still implies fla.
                PTRef const split = splitDisequality(logic, x, model);
                if (split == PTRef_Undef) {
                    literals.push_back(logic.mkNot(x));
                } else if (split != logic.getTerm_true()) {
                    literals.push_back(split);
                }
            }
            continue;
        }
        for (int i = 0; i < logic.getPterm(x).size(); i++) {
            todos.push(logic.getPterm(x)[i]);
        }
    }
    // here all literals have been collected

    SMTSolver solver(logic, SMTSolver::WitnessProduction::ONLY_UNSAT_CORE);
    solver.assertProp(logic.mkNot(fla));
    auto nr = 0;
    for (const auto& x : literals) {
        bool ok = solver.tryAssertNamedProp(x, std::to_string(++nr));
        assert(ok);
    }
    auto res = solver.check();
    if (res != SMTSolver::Answer::UNSAT) {
        throw std::logic_error("Error in unsat core extraction. Expected unsat.");
    }
    auto unsatCore = solver.getUnsatCore();
    auto& coreTerms = unsatCore->getTerms();
    std::vector<PtAsgn> implicant;
    implicant.reserve(coreTerms.size());
    // Extend newLiterals with subRes
    std::transform(coreTerms.begin(), coreTerms.end(), std::back_inserter(implicant), [&](PTRef lit) {
        return logic.isNot(lit) ? PtAsgn(logic.getPterm(lit)[0], l_False) : PtAsgn(lit, l_True);
    });

    return implicant;
}

} // namespace

ModelBasedProjection::implicant_t ModelBasedProjection::getImplicant(PTRef fla, Model & model,
                                                                     VarsInfo const & varsInfo) {
    assert(model.evaluate(fla) == logic.getTerm_true());
    if (options.use_unsat_core) {
        return collectImplicantWithUnsatCore(logic, fla, model, varsInfo);
    }
    std::vector<PtAsgn> literals;
    std::vector<char> processed;
    processed.resize(Idx(logic.getPterm(fla).getId()) + 1, 0);
    collectImplicant(logic, fla, model, processed, literals, varsInfo);
    return literals;
}

namespace {
void checkImplicant(ModelBasedProjection::implicant_t const & implicant, Logic & logic, Model & model) {
    (void)logic;
    (void)model;
    for (auto const & elem : implicant) {
        (void)elem;
        assert(elem.sgn == l_False or elem.sgn == l_True);
        assert((elem.sgn == l_False and model.evaluate(elem.tr) == logic.getTerm_false()) or
               (elem.sgn == l_True and model.evaluate(elem.tr) == logic.getTerm_true()));
    }
}
} // namespace

PTRef ModelBasedProjection::getModelBasedImplicant(PTRef fla, const vec<PTRef> & varsToEliminate, Model & model) {
    vec<PTRef> tmp;
    varsToEliminate.copyTo(tmp);
    auto boolEndIt = std::stable_partition(tmp.begin(), tmp.end(), [&](PTRef var) {
        assert(logic.isVar(var));
        return logic.hasSortBool(var);
    });

    auto original_fla = fla;

    if (boolEndIt != tmp.begin()) { // there are some booleans
        MapWithKeys<PTRef, PTRef, PTRefHash> subst;
        for (auto it = tmp.begin(); it != boolEndIt; ++it) {
            subst.insert(*it, model.evaluate(*it));
        }
        fla = Substitutor(logic, subst).rewrite(fla);
    }
    if (boolEndIt == tmp.end()) {
        return fla;
    }

    PTRef nnf = TermUtils(logic).toNNF(fla);

    // compute map to know if given term contains any variable to eliminate
    auto varsInfo = computeVarsInfo(nnf, logic, boolEndIt, tmp.end());

    auto implicant = getImplicant(nnf, model, varsInfo);
    postprocess(implicant, dynamic_cast<ArithLogic &>(logic));

    auto ptasgn_to_ptref = [&](PtAsgn literal) { return literal.sgn == l_True ? literal.tr : logic.mkNot(literal.tr); };
    vec<PTRef> implicant_conjuncts;
    implicant_conjuncts.capacity(implicant.size());
    for (PtAsgn const & lit : implicant) { implicant_conjuncts.push(ptasgn_to_ptref(lit)); }
    return logic.mkAnd(std::move(implicant_conjuncts));
}

PTRef ModelBasedProjection::keepOnly_aux(PTRef fla, const vec<PTRef> & varsToKeep, Model & model, PTRef* overapprox) {
    auto allVars = TermUtils(logic).getVars(fla);
    vec<PTRef> toEliminate;
    for (PTRef var : allVars) {
        if (std::find(varsToKeep.begin(), varsToKeep.end(), var) == varsToKeep.end()) { toEliminate.push(var); }
    }
    return project_aux(fla, toEliminate, model, overapprox);
}

PTRef ModelBasedProjection::project_aux(PTRef fla,
                                        const vec<PTRef> & varsToEliminate,
                                        Model & model,
                                        PTRef* overapprox) {
    vec<PTRef> tmp;
    varsToEliminate.copyTo(tmp);
    auto boolEndIt = std::stable_partition(tmp.begin(), tmp.end(), [&](PTRef var) {
        assert(logic.isVar(var));
        return logic.hasSortBool(var);
    });

    auto original_fla = fla;

    if (boolEndIt != tmp.begin()) { // there are some booleans
        MapWithKeys<PTRef, PTRef, PTRefHash> subst;
        for (auto it = tmp.begin(); it != boolEndIt; ++it) {
            subst.insert(*it, model.evaluate(*it));
        }
        fla = Substitutor(logic, subst).rewrite(fla);
    }
    if (boolEndIt == tmp.end()) {
        // no more variables to eliminate
        if (overapprox != nullptr) {
            *overapprox = fla;
        }
        return fla;
    }

    PTRef nnf = TermUtils(logic).toNNF(fla);

    // compute map to know if given term contains any variable to eliminate
    auto varsInfo = computeVarsInfo(nnf, logic, boolEndIt, tmp.end());

    auto implicant = getImplicant(nnf, model, varsInfo);

    // separate terms that do not contain variables of interest
    auto separator = std::stable_partition(implicant.begin(), implicant.end(), [&varsInfo](PtAsgn lit) {
        bool hasVar = true;
        if (varsInfo.peek(lit.tr, hasVar)) { return hasVar; }
        return true; // if we don't know, we pessimistically assume we need to process it
    });
    implicant_t withoutVarsToEliminate(separator, implicant.end());
    implicant.erase(separator, implicant.end());

    // dumpImplicant(std::cout, implicant);
    checkImplicant(implicant, logic, model);
    if (logic.hasIntegers()) {
        implicant = projectIntegerVars(boolEndIt, tmp.end(), std::move(implicant), model);
    } else {
        // TODO: sort variables here
        for (auto it = boolEndIt; it != tmp.end(); ++it) {
            PTRef var = *it;
            // std::cout << "Eliminating " << logic.termToSMT2String(var) << std::endl;
            implicant = projectSingleVar(var, std::move(implicant), model);
            // dumpImplicant(std::cout, implicant);
            checkImplicant(implicant, logic, model);
    }
    }
    // A leaked variable would silently make the projection wrong
    for (PtAsgn lit : implicant) {
        auto vars = TermUtils(logic).getVars(lit.tr);
        if (std::any_of(vars.begin(), vars.end(), [&](PTRef var) {
                return std::find(boolEndIt, tmp.end(), var) != tmp.end() or
                       std::string_view(logic.getSymName(var)).starts_with("MBP_LIA_");
            })) {
            throw std::logic_error("MBP failed to eliminate all variables");
        }
    }
    // Add background literals and build the formula. If requested, set *overapprox.
    return get_mbp(std::move(implicant), withoutVarsToEliminate, original_fla, overapprox);
}

void ModelBasedProjection::dumpImplicant(std::ostream & out, implicant_t const & implicant) {
    out << "Implicant:\n";
    std::for_each(implicant.begin(), implicant.end(),
                  [&](PtAsgn i) { out << logic.termToSMT2String(i.tr) << ' ' << toInt(i.sgn) << '\n'; });
    out << std::endl;
}

namespace {
/*
 * Rewrites the literals so that the variables to eliminate do not occur inside mod or div terms, except in divisibility
 * constraints (= (mod t k) 0), the one form the integer projection eliminates. termContainsVar does not look inside mod
 * and div terms, so any other literal would be copied to the result with the variable (or MBP_LIA_tmp) still in it.
 * - mod: with r the value of (mod t k) in the model, L[(mod t k)] becomes L[r] and (mod (- t r) |k|) = 0.
 * - div: with r the value of (mod t k) in the model, L[(div t k)] becomes L[q] and k * q = t - r for a fresh q, which has
 *   to be eliminated as well. Only the remainder is fixed, not the quotient, so there are finitely many projections.
 * Nested terms are replaced innermost first; terms over the remaining variables only are kept.
 * Returns the fresh variables; the model is extended with their values.
 */
std::vector<PTRef> purifyModAndDivTerms(ModelBasedProjection::implicant_t & implicant, PTRef const * beg,
                                        PTRef const * end, ArithLogic & logic, Model & originalModel,
                                        std::unique_ptr<Model> & extendedModel) {
    TermUtils utils(logic);
    std::vector<PTRef> quotients;
    auto currentModel = [&]() -> Model & { return extendedModel ? *extendedModel : originalModel; };
    auto containsVarToEliminate = [&](PTRef term) {
        auto vars = utils.getVars(term);
        return std::any_of(vars.begin(), vars.end(), [&](PTRef var) {
            return std::find(beg, end, var) != end or
                   std::find(quotients.begin(), quotients.end(), var) != quotients.end();
        });
    };
    PTRef const zero = logic.getTerm_IntZero();
    ModelBasedProjection::implicant_t purified;
    std::unordered_set<PTRef, PTRefHash> addedConstraints;
    std::unordered_map<PTRef, PTRef, PTRefHash> quotientOf;
    for (PtAsgn lit : implicant) {
        auto isModOrDiv = [&](PTRef term) {
            return logic.isMod(logic.getSymRef(term)) or logic.isIntDiv(logic.getSymRef(term));
        };
        // children before parents, so that an inner term is replaced before the one containing it
        auto terms = opensmt::matchingSubTerms(logic, lit.tr, isModOrDiv);
        TermUtils::substitutions_map subst;
        for (PTRef term : terms) {
            PTRef current = utils.varSubstitute(term, subst);
            if (not isModOrDiv(current)) { continue; }
            PTRef dividend = logic.getPterm(current)[0];
            PTRef divisor = logic.getPterm(current)[1];
            if (not containsVarToEliminate(dividend)) { continue; }
            PTRef value = currentModel().evaluate(current);
            FastRational const k = logic.getNumConst(divisor);
            if (logic.isMod(logic.getSymRef(current))) {
                PTRef shifted = value == zero ? dividend : logic.mkMinus(dividend, value);
                PTRef constraint = logic.mkEq(logic.mkMod(shifted, logic.mkIntConst(abs(k))), zero);
                if (constraint != logic.getTerm_true() and addedConstraints.insert(constraint).second) {
                    purified.emplace_back(constraint, l_True);
                }
                subst.insert({current, value});
                continue;
            }
            auto it = quotientOf.find(current);
            if (it == quotientOf.end()) {
                FastRational const r =
                    logic.getNumConst(currentModel().evaluate(dividend)) - k * logic.getNumConst(value);
                PTRef q = logic.mkIntVar(("MBP_LIA_div" + std::to_string(quotients.size())).c_str());
                extendedModel = currentModel().extend(q, value);
                quotients.push_back(q);
                it = quotientOf.insert({current, q}).first;
                PTRef definition = logic.mkEq(logic.mkTimes(divisor, q), logic.mkMinus(dividend, logic.mkIntConst(r)));
                purified.emplace_back(definition, l_True);
            }
            subst.insert({current, it->second});
        }
        if (subst.empty()) {
            purified.push_back(lit);
            continue;
        }
        PTRef rest = utils.varSubstitute(lit.tr, subst);
        if (logic.isConstant(rest)) {
            // the literal only constrained the replaced terms
            assert((rest == logic.getTerm_true()) == (lit.sgn == l_True));
            continue;
        }
        purified.emplace_back(rest, lit.sgn);
    }
    implicant = std::move(purified);
    return quotients;
}
} // namespace

ModelBasedProjection::implicant_t
ModelBasedProjection::projectIntegerVars(PTRef * beg, PTRef * end, implicant_t implicant, Model & originalModel) {
    auto & lialogic = dynamic_cast<ArithLogic &>(logic);
    assert(lialogic.hasIntegers());
    std::unique_ptr<Model> extendedModel;
    // The quotients are eliminated first
    std::vector<PTRef> toEliminate = purifyModAndDivTerms(implicant, beg, end, lialogic, originalModel, extendedModel);
    toEliminate.insert(toEliminate.end(), beg, end);
    Model & model = extendedModel ? *extendedModel : originalModel;
    checkImplicant(implicant, logic, model);
    div_constraints_t divConstraints;
    auto isDivisibilityConstraint = [&lialogic](PtAsgn lit) {
        if (lialogic.isNumEq(lit.tr)) {
            PTRef lhs = lialogic.getPterm(lit.tr)[0];
            PTRef rhs = lialogic.getPterm(lit.tr)[1];
            PTRef zero = lialogic.getTerm_IntZero();
            if (lialogic.isMod(lialogic.getSymRef(lhs))) { return lit.sgn == l_True and rhs == zero; }
            if (lialogic.isMod(lialogic.getSymRef(rhs))) { return lit.sgn == l_True and lhs == zero; }
        }
        return false;
    };
    auto toDivConstraint = [&lialogic](PtAsgn lit) {
        assert(lit.sgn == l_True);
        assert(lialogic.isNumEq(lit.tr));
        PTRef lhs = lialogic.getPterm(lit.tr)[0];
        PTRef rhs = lialogic.getPterm(lit.tr)[1];
        PTRef val = lialogic.isNumConst(lhs) ? lhs : rhs;
        PTRef mod = lialogic.isNumConst(lhs) ? rhs : lhs;
        (void)val;
        assert(val == lialogic.getTerm_IntZero());
        assert(lialogic.isMod(lialogic.getSymRef(mod)));
        PTRef term = lialogic.getPterm(mod)[0];
        PTRef constant = lialogic.getPterm(mod)[1];
        assert(lialogic.isNumConst(constant));
        return DivisibilityConstraint{.constant = constant, .term = term};
    };
    auto divConstraintsBeg = std::stable_partition(implicant.begin(), implicant.end(),
                                                   [&](PtAsgn lit) { return not isDivisibilityConstraint(lit); });
    for (auto it = divConstraintsBeg; it != implicant.end(); ++it) {
        divConstraints.push_back(toDivConstraint(*it));
    }
    implicant.erase(divConstraintsBeg, implicant.end());
    // TODO: sort variables
    for (PTRef var : toEliminate) {
        if (not(lialogic.isNumVar(lialogic.getSymRef(var)) and lialogic.getSortRef(var) == lialogic.getSort_int())) {
            throw std::logic_error("Non-integer variable encountered in MBP for integers!");
        }
        if (not divConstraints.empty()) {
            processDivConstraints(var, divConstraints, implicant, model);
        } else {
            processClassicLiterals(var, divConstraints, implicant, model);
        }
        checkImplicant(implicant, logic, model);
    }

    if (not divConstraints.empty()) {
        for (auto const & constraint : divConstraints) {
            assert(lialogic.isConstant(constraint.constant));
            PTRef mod = lialogic.mkMod(constraint.term, constraint.constant);
            PTRef modConstraint = logic.mkEq(mod, lialogic.getTerm_IntZero());
            implicant.emplace_back(modConstraint, l_True);
        }
    }
    return implicant;
}

namespace {
// TODO: replace when available in FastRationals
FastRational mbp_fastrat_fdiv_r(FastRational const & n, FastRational const & d) {
    FastRational q = fastrat_fdiv_q(n, d);
    FastRational u = n - (q * d);
    return u;
}

std::unique_ptr<Model> extendModel(Model const & model, std::pair<PTRef, PTRef> const varValPair) {
    return model.extend(varValPair.first, varValPair.second);
}

template<class ForwardIt, class Funct> ForwardIt maxElementWithProjection(ForwardIt first, ForwardIt last, Funct f) {
    if (first == last) return last;

    ForwardIt largest = first;
    auto valLargest = f(*first);
    ++first;
    for (; first != last; ++first) {
        if (auto val = f(*first); val > valLargest) {
            largest = first;
            valLargest = std::move(val);
        }
    }
    return largest;
}
} // namespace

/*
 * Projecting single integer variable in the presence of divisibility constraints.
 * Implemented according to the description from https://easychair.org/publications/paper/jmM
 * Bjorner & Janota, Playing with Quantified Satisfaction, LPAR-20, 2015
 */
void ModelBasedProjection::processDivConstraints(PTRef var, div_constraints_t & divConstraints, implicant_t & implicant,
                                                 Model & model) {
    auto & lialogic = dynamic_cast<ArithLogic &>(logic);
    assert(lialogic.hasIntegers());
    auto itInterestingEnd =
        std::partition(divConstraints.begin(), divConstraints.end(), [&](DivisibilityConstraint const & c) {
            return LATermUtils(lialogic).termContainsVar(c.term, var);
        });
    if (itInterestingEnd != divConstraints.begin()) {
        // there are some div constraints for this variable
        auto beg = divConstraints.begin();
        auto end = itInterestingEnd;
        assert(std::all_of(beg, end, [&](DivisibilityConstraint const & constraint) {
            auto const & val = lialogic.getNumConst(constraint.constant);
            return val.isInteger() and val.sign() > 0;
        }));
        FastRational d = std::accumulate(beg + 1, end, lialogic.getNumConst(beg->constant),
                                         [&](auto const & acc, DivisibilityConstraint const & next) {
                                             return lcm(acc, lialogic.getNumConst(next.constant));
                                         });
        FastRational u = mbp_fastrat_fdiv_r(lialogic.getNumConst(model.evaluate(var)), d);
        assert(u.sign() >= 0 and u.isInteger());

        // update divisibility constraints by substituting u for v (var)
        // TODO: make this more efficient
        TermUtils::substitutions_map subst;
        subst.insert({var, lialogic.mkIntConst(u)});
        TermUtils tutils(logic);
        std::for_each(beg, end, [&tutils, &subst](DivisibilityConstraint & constraint) {
            constraint.term = tutils.varSubstitute(constraint.term, subst);
        });

        // update the classic constraints and the variable that needs to be eliminated
        PTRef replacementVar = lialogic.mkIntVar("MBP_LIA_tmp");
        subst.clear();
        // v -> u + d * v_tmp
        subst.insert(
            {var, lialogic.mkPlus(lialogic.mkIntConst(u), lialogic.mkTimes(lialogic.mkIntConst(d), replacementVar))});
        // Before substitutions, compute the extended model
        FastRational replacementVarVal = (lialogic.getNumConst(model.evaluate(var)) - u) / d;
        assert(replacementVarVal.isInteger());
        auto extendedModel = extendModel(model, {replacementVar, lialogic.mkIntConst(replacementVarVal)});
        // Now we can substitute
        // TODO: only for those that contain the variable?
        std::for_each(implicant.begin(), implicant.end(), [&](PtAsgn & lit) {
            assert(model.evaluate(lit.tr) == extendedModel->evaluate(lit.tr));
            lit.tr = tutils.varSubstitute(lit.tr, subst);
        });
        // Important: before proceeding with eliminating the temporary variable, we need to make the model aware of its true value
        // Otherwise it will use default value (zero), which is not correct!
        processClassicLiterals(replacementVar, divConstraints, implicant, *extendedModel);
    } else {
        processClassicLiterals(var, divConstraints, implicant, model);
    }
}

/*
 * At this point, the var is not present in the divisibility constraints, we only need to process the proper literals in the implicant.
 * These literals might still contain equalities, disequalities or strict inequalities (TODO: verify?)
 */
void ModelBasedProjection::processClassicLiterals(PTRef var, div_constraints_t & divConstraints,
                                                  implicant_t & implicant, Model & model) {
    auto & lialogic = dynamic_cast<ArithLogic &>(logic);
    assert(lialogic.hasIntegers());
    assert(lialogic.isNumVar(var));

    // Normalizing is necessary to avoid equalities like "x = x + y" in further analysis.
    // This could be done on OpenSMT level
    normalizeEqualities(implicant.begin(), implicant.end(), lialogic);

    auto containsVar = [var, &lialogic](PtAsgn lit) { return LATermUtils(lialogic).atomContainsVar(lit.tr, var); };
    // split the literals to those containing var and those not containing var
    auto interestingEnd = std::partition(implicant.begin(), implicant.end(), containsVar);

    // search for equality, replace disequalities and strict inequalities
    std::vector<LIABound> lower;
    std::vector<LIABound> upper;
    std::vector<LIABound> equal;
    for (auto it = implicant.begin(); it != interestingEnd; ++it) {
        PtAsgn literal = *it;
        if (lialogic.isEquality(literal.tr)) {
            PTRef lhs = lialogic.getPterm(literal.tr)[0];
            PTRef rhs = lialogic.getPterm(literal.tr)[1];
            if (literal.sgn == l_True) {
                // Express as "ax = t" where "a > 0"
                PTRef zeroTerm = lialogic.mkMinus(lhs, rhs);
                auto res = separateVarFromTerm(var, zeroTerm, lialogic);
                LinearFactor factor = res.first;
                FastRational const & coeff = lialogic.getNumConst(factor.coeff);
                if (coeff.sign() < 0) {
                    equal.push_back(LIABound{.term = res.second, .coeff = lialogic.mkIntConst(-coeff)});
                } else {
                    assert(coeff.sign() > 0);
                    equal.push_back(LIABound{.term = lialogic.mkNeg(res.second), .coeff = factor.coeff});
                }
            } else {
                assert(literal.sgn == l_False);
                // replace the non-equality with the inequality that is true in the model
                PTRef zeroTerm = lialogic.mkMinus(lhs, rhs);
                PTRef valterm = model.evaluate(zeroTerm);
                assert(lialogic.getNumConst(valterm) >= 1 or lialogic.getNumConst(valterm) <= -1);
                FastRational const & val = lialogic.getNumConst(valterm);
                auto res = separateVarFromTerm(var, zeroTerm, lialogic);
                LinearFactor factor = res.first;
                FastRational const & coeff = lialogic.getNumConst(factor.coeff);
                if (val.sign() > 0) {
                    if (coeff.sign() > 0) {
                        lower.push_back(LIABound{
                            .term = lialogic.mkPlus(lialogic.getTerm_IntOne(), lialogic.mkNeg(res.second)),
                            .coeff = factor.coeff,
                            .isLower = true});
                    } else {
                        upper.push_back(
                            LIABound{
                                .term = lialogic.mkPlus(lialogic.getTerm_IntMinusOne(), res.second),
                                .coeff = lialogic.mkIntConst(-coeff),
                                .isLower = false
                            });
                    }
                } else {
                    assert(val.sign() < 0);
                    if (coeff.sign() > 0) {
                        upper.push_back(LIABound{
                            .term = lialogic.mkPlus(lialogic.getTerm_IntMinusOne(), lialogic.mkNeg(res.second)),
                            .coeff = factor.coeff,
                            .isLower = false
                            });
                    } else {
                        lower.push_back(LIABound{
                                .term = lialogic.mkPlus(lialogic.getTerm_IntOne(), res.second),
                                .coeff = lialogic.mkIntConst(-coeff),
                                .isLower = true
                            });
                    }
                }
            }
        } else {
            assert(lialogic.isLeq(literal.tr));
            if (literal.sgn == l_False) { // not (c <= t) <=> c > t <=> c - 1 >= t
                literal.sgn = l_True;
                auto sides = lialogic.leqToConstantAndTerm(literal.tr);
                assert(lialogic.isNumConst(sides.first));
                literal.tr = lialogic.mkGeq(lialogic.mkIntConst(lialogic.getNumConst(sides.first) - 1), sides.second);
            }
            assert(literal.sgn == l_True);
            auto sides = lialogic.leqToConstantAndTerm(literal.tr);
            PTRef zeroTerm = lialogic.mkMinus(sides.second, sides.first);
            auto res = separateVarFromTerm(var, zeroTerm, lialogic);
            LinearFactor factor = res.first;
            FastRational const & coeff = lialogic.getNumConst(factor.coeff);
            if (coeff.sign() > 0) {
                lower.push_back(LIABound{
                        .term = lialogic.mkNeg(res.second),
                        .coeff = factor.coeff,
                        .isLower = true,
                    });
            } else {
                upper.push_back(LIABound{
                        .term = res.second,
                        .coeff = lialogic.mkIntConst(-coeff),
                        .isLower = false
                    });
            }
        }
    } // end classification in equal, lower and upper

    if (equal.empty()) {
        // only upper and lower bounds
        if (lower.empty() or upper.empty()) { // this variable can be eliminated without any additional constraints
            implicant.erase(implicant.begin(), interestingEnd);
            return;
        }

        // if not PICK_BEST_SIDE, always use lowerBounds as the smallSide.
        bool lBoundsIsSmallSide = not options.pick_best_side or lower.size() < upper.size();
        auto& smallSide = lBoundsIsSmallSide ? lower : upper;
        auto& largeSide = lBoundsIsSmallSide ? upper : lower;

        // if there are few bounds, resolve all lower vs all upper.
        // Note: unlike with reals, this might not be the complete QE because
        // resolve depends on the model
        if (lower.size() <= options.fm_bound_threshold
            or upper.size() <= options.fm_bound_threshold) {
            implicant_t newLiterals;
            for (auto const & lowerBound : lower) {
                for (auto const & upperBound : upper) {
                    auto res = resolve(lowerBound, upperBound, model, lialogic);
                    assert(res.bounds.size() <= 2);
                    for (PTRef nBound : res.bounds) {
                        assert(nBound != lialogic.getTerm_true());
                        newLiterals.emplace_back(nBound, l_True);
                    }
                    if (res.hasDivConstraint) { divConstraints.push_back(res.constraint); }
                }
            }
            // add literals not containing the variable
            newLiterals.insert(newLiterals.end(), interestingEnd, implicant.end());
            implicant = std::move(newLiterals);
            return;
        }

        // Find best value to substitute.
        auto get_value = [&lialogic, &model](const LIABound& bound) {
            assert(lialogic.getNumConst(bound.coeff) >= 1);
            return lialogic.getNumConst(model.evaluate(bound.term)) / lialogic.getNumConst(bound.coeff);
        };

        auto best_bound_it = smallSide.begin();
        auto best_val = get_value(*best_bound_it);

        auto is_better = [&](const LIABound& other, const auto& other_val) {
            if (best_val < other_val) { return lBoundsIsSmallSide; }
            if (other_val < best_val) { return not lBoundsIsSmallSide; }
            // Other is better if it is both an upper and a lower bound
            return largeSide.end() !=
                std::ranges::find_if(largeSide, [&other](const LIABound& x) {
                    return other.term == x.term and other.coeff == x.term; });
        };

        for (auto it = std::next(best_bound_it); it != smallSide.end(); ++it) {
            const auto& other_val = get_value(*it);
            if (is_better(*it, other_val)) {
                best_bound_it = it;
                best_val = other_val;
            }
        }

        implicant_t newLiterals;
        FastRational const & glbCoeff = lialogic.getNumConst(best_bound_it->coeff);
        // handle bounds on the sime side
        for (auto it = smallSide.begin(); it != smallSide.end(); ++it) {
            if (it == best_bound_it) { continue; }
            auto const & bound = *it;
            PTRef lhs = glbCoeff.isOne() ? bound.term : lialogic.mkTimes(bound.term, best_bound_it->coeff);
            PTRef rhs = lialogic.getNumConst(bound.coeff).isOne()
                            ? best_bound_it->term
                            : lialogic.mkTimes(best_bound_it->term, bound.coeff);
            PTRef nBound = lBoundsIsSmallSide ? lialogic.mkLeq(lhs, rhs) : lialogic.mkLeq(rhs, lhs);
            if (nBound != lialogic.getTerm_true()) {
                // This can happen when we have a stronger and weaker bound on the same term
                newLiterals.emplace_back(nBound, l_True);
            }
        }
        // resolve with bounds on the other side
        for (auto const & bound : largeSide) {
            auto res = lBoundsIsSmallSide ?
                resolve(*best_bound_it, bound, model, lialogic) :
                resolve(bound, *best_bound_it, model, lialogic);
            assert(res.bounds.size() <= 2);
            for (PTRef nBound : res.bounds) {
                assert(nBound != lialogic.getTerm_true());
                newLiterals.emplace_back(nBound, l_True);
            }
            if (res.hasDivConstraint) { divConstraints.push_back(res.constraint); }
        }
        // add literals not containing the variable
        newLiterals.insert(newLiterals.end(), interestingEnd, implicant.end());
        implicant = std::move(newLiterals);
        return;
    } else {
        implicant_t newLiterals;
        LIABound const & eqBound = equal[0];
        assert(lialogic.getNumConst(eqBound.coeff).sign() > 0 and lialogic.getNumConst(eqBound.coeff).isInteger());
        // equal bounds
        for (auto it = equal.begin() + 1; it != equal.end(); ++it) {
            // ax = t; bx = s => as = bt
            LIABound const & otherBound = *it;
            assert(lialogic.getNumConst(otherBound.coeff).sign() > 0 and
                   lialogic.getNumConst(otherBound.coeff).isInteger());
            PTRef lhs = lialogic.mkTimes(otherBound.term, eqBound.coeff);
            PTRef rhs = lialogic.mkTimes(eqBound.term, otherBound.coeff);
            PTRef newLit = lialogic.mkEq(lhs, rhs);
            if (newLit != lialogic.getTerm_true()) { newLiterals.emplace_back(newLit, l_True); }
        }
        // lower bounds
        for (auto const & lowerBound : lower) {
            assert(lialogic.getNumConst(lowerBound.coeff).sign() > 0 and
                   lialogic.getNumConst(lowerBound.coeff).isInteger());
            // ax = t; s <= bx => as <= bt
            PTRef lhs = lialogic.mkTimes(lowerBound.term, eqBound.coeff);
            PTRef rhs = lialogic.mkTimes(eqBound.term, lowerBound.coeff);
            PTRef newLit = lialogic.mkLeq(lhs, rhs);
            if (newLit != lialogic.getTerm_true()) { newLiterals.emplace_back(newLit, l_True); }
        }
        // upper bounds
        for (auto const & upperBound : upper) {
            assert(lialogic.getNumConst(upperBound.coeff).sign() > 0 and
                   lialogic.getNumConst(upperBound.coeff).isInteger());
            // ax = t; s >= bx => as >= bt
            PTRef lhs = lialogic.mkTimes(upperBound.term, eqBound.coeff);
            PTRef rhs = lialogic.mkTimes(eqBound.term, upperBound.coeff);
            PTRef newLit = lialogic.mkGeq(lhs, rhs);
            if (newLit != lialogic.getTerm_true()) { newLiterals.emplace_back(newLit, l_True); }
        }
        // From the equality ax = t it also follows that t must be divisible by a
        assert(lialogic.getNumConst(eqBound.coeff).sign() > 0);
        if (eqBound.coeff != lialogic.getTerm_IntOne()) {
            divConstraints.push_back(DivisibilityConstraint{.constant = eqBound.coeff, .term = eqBound.term});
        }
        // add literals not containing the variable
        newLiterals.insert(newLiterals.end(), interestingEnd, implicant.end());
        implicant = std::move(newLiterals);
        return;
    }
    throw std::logic_error("UNREACHABLE!");
}

/*
 * Resolves the lower bound with the upper bound (on some variable) under the given model M.
 * Possibly adds new divisibility constraints.
 *
 * Given upper bound ax <= t and lower bound bx >= s, the resolvent is
 * 1. as + (a-1)(b-1) <= bt                             if (a-1)(b-1) <= M(bt - as)
 * 2. as <= bt and a(s+d) <= bt and b|(s+d)             elif a>=b and d:=M(-s) mod b
 * 3. as <= bt and as <= b(t-d) and a|(t-d)             else b>a and d:=M(t) mod a
 * */
ModelBasedProjection::ResolveResult ModelBasedProjection::resolve(LIABound const & lower,
                                                                  LIABound const & upper, Model & model,
                                                                  ArithLogic & lialogic) {
    assert(lower.isLower and not upper.isLower);
    assert(logic.hasIntegers());
    ResolveResult result;
    PTRef a_term = upper.coeff;
    PTRef b_term = lower.coeff;
    auto const & a = lialogic.getNumConst(a_term);
    auto const & b = lialogic.getNumConst(b_term);
    assert(a.isInteger() and b.isInteger());
    assert(a.sign() > 0 and b.sign() > 0);
    PTRef t_term = upper.term;
    PTRef s_term = lower.term;
    PTRef as_term = lialogic.mkTimes(a_term, s_term);
    PTRef bt_term = lialogic.mkTimes(b_term, t_term);
    auto const & t = lialogic.getNumConst(model.evaluate(t_term));
    auto const & s = lialogic.getNumConst(model.evaluate(s_term));

    FastRational mul = (a - 1) * (b - 1);
    if (mul <= (b * t - a * s)) {
        // case 1
        PTRef nBound = lialogic.mkLeq(lialogic.mkPlus(as_term, lialogic.mkIntConst(mul)), bt_term);
        if (nBound != lialogic.getTerm_true()) { result.bounds.push_back(nBound); }
        result.hasDivConstraint = false;
        return result;
    }

    PTRef firstBound = lialogic.mkLeq(as_term, bt_term);
    if (firstBound != lialogic.getTerm_true()) { result.bounds.push_back(firstBound); }
    if (a >= b) {
        // case 2
        FastRational d = mbp_fastrat_fdiv_r(-s, b);
        assert(d.isInteger());
        PTRef modified = lialogic.mkPlus(s_term, lialogic.mkIntConst(d));
        if (not d.isZero()) {
            PTRef secondBound = lialogic.mkLeq(lialogic.mkTimes(a_term, modified), bt_term);
            if (secondBound != lialogic.getTerm_true()) { result.bounds.push_back(secondBound); }
        }
        result.constraint.constant = b_term;
        result.constraint.term = modified;
        result.hasDivConstraint = true;
    } else {
        // case 3
        FastRational d = mbp_fastrat_fdiv_r(t, a);
        assert(d.isInteger());
        PTRef modified = lialogic.mkMinus(t_term, lialogic.mkIntConst(d));
        if (not d.isZero()) {
            PTRef secondBound = lialogic.mkLeq(as_term, lialogic.mkTimes(b_term, modified));
            assert(secondBound != lialogic.getTerm_true());
            result.bounds.push_back(secondBound);
        }
        result.constraint.constant = a_term;
        result.constraint.term = modified;
        result.hasDivConstraint = true;
    }
    return result;
}
} // namespace golem
