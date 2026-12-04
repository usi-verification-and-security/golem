/*
 * Copyright (c) 2021-2025, Martin Blicha <martin.blicha@gmail.com>
 *
 * SPDX-License-Identifier: MIT
 */

#include <gtest/gtest.h>

#include "ModelBasedProjection.h"

#include "TermUtils.h"
#include "pterms/PTRef.h"
#include "utils/SmtSolver.h"

using namespace golem;

namespace {
using Assignment = std::vector<std::pair<PTRef, PTRef>>;
    auto getModel(Assignment const & values, Logic & logic) {
        SMTSolver solver(logic);
        for (auto const & entry : values) {
            solver.assertProp(logic.mkEq(entry.first, entry.second));
        }
        auto const res = solver.check();
        if (res != SMTSolver::Answer::SAT) {
            throw std::logic_error("Must be consistent!");
        }
        return solver.getModel();
    }
}

class MBP_RealTest : public ::testing::Test {
protected:
    ArithLogic logic {opensmt::Logic_t::QF_LRA};
    PTRef x;
    PTRef y;
    PTRef z;
    PTRef a;
    PTRef b;
    PTRef c;
    PTRef zero;
    PTRef one;
    PTRef trueTerm;
    ModelBasedProjection mbp;
    MBP_RealTest() : mbp(logic, MBPOptions(1, false, true)) {
        x = logic.mkRealVar("x");
        y = logic.mkRealVar("y");
        z = logic.mkRealVar("z");
        a = logic.mkBoolVar("a");
        b = logic.mkBoolVar("b");
        c = logic.mkBoolVar("c");
        zero = logic.getTerm_RealZero();
        one = logic.getTerm_RealOne();
        trueTerm = logic.getTerm_true();
    }

    auto getModel(Assignment const & values) { return ::getModel(values, logic); }
};

TEST_F(MBP_RealTest, test_AllEqualBounds) {
    PTRef x0 = logic.mkRealVar("x0");
    PTRef x1 = logic.mkRealVar("x1");
    // x0 = 0 and x1 = x0 + 1
    // (and (<= x0 0) (<= 0 x0) (<= (- x1 x0) 1) (<= 1 (- x1 x0)))
    PTRef lit1 = logic.mkLeq(x0, zero);
    PTRef lit2 = logic.mkGeq(x0, zero);
    PTRef lit3 = logic.mkLeq(logic.mkMinus(x1, x0), one);
    PTRef lit4 = logic.mkGeq(logic.mkMinus(x1, x0), one);
    auto model = getModel({{x0, zero}, {x1, one}});
    PTRef result = mbp.project(logic.mkAnd({lit1, lit2, lit3, lit4}), {x0}, *model);
    // result should be equivalent to "x1 = 1"
    std::cout << logic.termToSMT2String(result) << std::endl;
    ASSERT_EQ(result, logic.mkAnd(logic.mkLeq(one, x1), logic.mkLeq(x1, one)));
}

TEST_F(MBP_RealTest, test_AllEqualBoundsTwoVars) {
    // x = y and y = z
    PTRef eq1 = logic.mkEq(x, y);
    PTRef eq2 = logic.mkEq(y, z);
    auto model = getModel({{x,zero}, {y,zero}, {z,zero}});
    PTRef result = mbp.project(logic.mkAnd(eq1, eq2), {x,y}, *model);
    // result should be equivalent to true
    std::cout << logic.termToSMT2String(result) << std::endl;
    ASSERT_EQ(result, logic.getTerm_true());
}

TEST_F(MBP_RealTest, test_SimpleDisjunction) {
    PTRef x0 = logic.mkRealVar("x0");
    PTRef x1 = logic.mkRealVar("x1");
    // (a or b) and (x0 <= 0) and (x0 >= x1))
    PTRef part1 = logic.mkOr(a,b);
    PTRef part2 = logic.mkLeq(x0, zero);
    PTRef part3 = logic.mkLeq(x1, x0);
    auto model = getModel({{x0,zero}, {x1, zero}, {a, trueTerm}, {b, trueTerm}});
    PTRef result = mbp.project(logic.mkAnd({part1, part2, part3}), {x0}, *model);
    // NOTE: Check that the result is not unnecessary strict.
    // Ideally the result should be "(a or b) and (x1 <= 0)"
    std::cout << logic.termToSMT2String(result) << std::endl;
    ASSERT_TRUE(logic.isAnd(result));
    PTRef expectedConjunct = logic.mkLeq(x1, zero);
    bool found = false;
    for (int i = 0; i < logic.getPterm(result).size(); ++i) {
        found = found or logic.getPterm(result)[i] == expectedConjunct;
    }
    ASSERT_TRUE(found);
}

TEST_F(MBP_RealTest, test_TwoInequalities_BothStrict) {
    PTRef lower = logic.mkLt(y, x);
    PTRef upper = logic.mkLt(x, zero);
    auto model = getModel({{x,logic.mkRealConst(FastRational(-1))}, {y, logic.mkRealConst(FastRational(-3,2))}});
    auto res = mbp.project(logic.mkAnd(lower, upper), {x}, *model);
    ASSERT_EQ(logic.mkLt(y, zero), res);
}

TEST_F(MBP_RealTest, test_TwoInequalities_StrictNonstrict) {
    PTRef lower = logic.mkLt(y, x);
    PTRef upper = logic.mkLeq(x, zero);
    auto model = getModel({{x,zero}, {y,logic.mkRealConst(FastRational(-3,2))}});
    auto res = mbp.project(logic.mkAnd(lower, upper), {x}, *model);
    ASSERT_EQ(logic.mkLt(y, zero), res);
}

TEST_F(MBP_RealTest, test_TwoInequalities_NonstrictStrict) {
    PTRef lower = logic.mkLeq(y, x);
    PTRef upper = logic.mkLt(x, zero);
    PTRef val = logic.mkRealConst(FastRational(-3,2));
    auto model = getModel({{x,val}, {y,val}});
    auto res = mbp.project(logic.mkAnd(lower, upper), {x}, *model);
    ASSERT_EQ(logic.mkLt(y, zero), res);
}

TEST_F(MBP_RealTest, test_TwoInequalities_NonstrictNonstrict) {
    PTRef lower = logic.mkLeq(y, x);
    PTRef upper = logic.mkLeq(x, zero);
    auto model = getModel({{x,zero}, {y,logic.mkRealConst(FastRational(-3,2))}});
    auto res = mbp.project(logic.mkAnd(lower, upper), {x}, *model);
    ASSERT_EQ(logic.mkLeq(y, zero), res);
}

TEST_F(MBP_RealTest, test_Disequality) {
    PTRef diseq = logic.mkNot(logic.mkEq(y, logic.mkPlus(y, one)));
    auto model = getModel({{y,zero}});
    auto res = mbp.project(diseq, {y}, *model);
    ASSERT_EQ(logic.getTerm_true(), res);
}

TEST_F(MBP_RealTest, test_strictInequalitiesProblem) {
    PTRef lit1 = logic.mkLeq(x, logic.mkMinus(y, one));
    PTRef lit2 = logic.mkGeq(x, logic.mkMinus(y, one));
    PTRef lit3 = logic.mkNot(logic.mkEq(y, one));
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x,one}, {y,logic.mkRealConst(FastRational(2))}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkLt(zero, x));
}

TEST_F(MBP_RealTest, test_strictNonStrictEqualitiesSameBound_1) {
    PTRef lit1 = logic.mkLeq(zero, x);
    PTRef lit2 = logic.mkLt(zero, x);
    PTRef lit3 = logic.mkLt(x,y);
    // 0 <= x and 0 < x and x < y
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x,one}, {y,logic.mkRealConst(FastRational(2))}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkLt(zero, y));
}

TEST_F(MBP_RealTest, test_strictNonStrictEqualitiesSameBound_2) {
    PTRef lit1 = logic.mkLeq(zero, x);
    PTRef lit2 = logic.mkLt(zero, x);
    PTRef lit3 = logic.mkLeq(x,y);
    // 0 <= x and 0 < x and x <= y
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x,one}, {y,logic.mkRealConst(FastRational(2))}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
//    EXPECT_EQ(res, logic.mkLt(zero, y));
    // Currently contains redundant conjuncts
    PTRef expected = logic.mkLt(zero, y);
    auto containsConjunct = [&](PTRef ref) {
        if (not logic.isAnd(ref)) { return false; }
        Pterm const& term = logic.getPterm(ref);
        for (int i = 0; i < term.size(); ++i) {
            if (term[i] == expected) { return true; }
        }
        return false;
    };
    EXPECT_TRUE(res == expected or containsConjunct(res));
}

TEST_F(MBP_RealTest, test_RegressionTest) {
    PTRef x = this->x;
    PTRef y = this->y;
    PTRef xp = logic.mkRealVar("xp");
    PTRef yp = logic.mkRealVar("yp");
    // y >= 256 and x <= 64
    PTRef part1 = logic.mkAnd(
        logic.mkLeq(x, logic.mkRealConst(FastRational(64))),
        logic.mkLeq(y, logic.mkRealConst(FastRational(256)))
    );
    // yp - y >= 0 and y - yp >= 0 and xp <= x + 256 and yp > x + 254
    PTRef diff = logic.mkMinus(y, yp);
    PTRef part2 = logic.mkAnd({
       logic.mkLeq(diff, zero),
       logic.mkLeq(zero, diff),
       logic.mkLeq(xp, logic.mkPlus(x, logic.mkRealConst(FastRational(256)))),
       logic.mkGt(yp, logic.mkPlus(x, logic.mkRealConst(FastRational(254))))
    });
    // yp != xp and yp <= xp
    PTRef part3 = logic.mkAnd(
        logic.mkLt(yp, xp),
//        logic.getTerm_true()
        logic.mkLeq(yp, xp)
    );
    PTRef fla = logic.mkAnd({part1, part2, part3});
    auto model = getModel({{x, logic.mkRealConst(FastRational(3, 2))},
                           {y, logic.mkRealConst(FastRational(256))},
                           {xp, logic.mkRealConst(FastRational(513, 2))},
                           {yp, logic.mkRealConst(FastRational(256))}
                          });
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());
    PTRef midpoint = mbp.project(fla, {xp,yp}, *model);
    std::cout << logic.termToSMT2String(midpoint) << std::endl;
    auto checker = getModel({{x,zero}, {y, logic.mkRealConst(FastRational(256))}});
    ASSERT_NE(checker->evaluate(midpoint), logic.getTerm_true());
}

TEST_F(MBP_RealTest, test_strictNonStrict_1) {
    // x >= 0 and x > y and x <= 2 and x <= z; M: y -> 0, x -> 1, z -> 1
    // y should be picked for substitution
    // result is 0 <= y < 2 and y < z
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef lit1 = logic.mkLeq(zero, x);
    PTRef lit2 = logic.mkLt(y, x);
    PTRef lit3 = logic.mkLeq(x, two);
    PTRef lit4 = logic.mkLeq(x, z);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x, one}, {y, zero}, {z, one}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(zero, y), logic.mkLt(y, two), logic.mkLt(y, z)}));
}

TEST_F(MBP_RealTest, test_strictNonStrict_2) {
    // x >= 0 and x > y and x <= 2 and x <=z; M: y -> 1/2, x -> 1, z -> 1
    // y should be picked for substitution
    // result is 0 <= y < 2 and y < z
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef half = logic.mkRealConst(FastRational(1,2));
    PTRef lit1 = logic.mkLeq(zero, x);
    PTRef lit2 = logic.mkLt(y, x);
    PTRef lit3 = logic.mkLeq(x, two);
    PTRef lit4 = logic.mkLeq(x, z);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x, one}, {y, half}, {z, one}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(zero, y), logic.mkLt(y, two), logic.mkLt(y, z)}));
}

TEST_F(MBP_RealTest, test_strictNonStrict_3) {
    // x > 0 and x >= y and x <= 2 and x <= z; M: y -> 1/2, x -> 1, z -> 1
    // y should be picked for substitution
    // result is 0 < y <= 2 and y <= z
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef half = logic.mkRealConst(FastRational(1,2));
    PTRef lit1 = logic.mkLt(zero, x);
    PTRef lit2 = logic.mkLeq(y, x);
    PTRef lit3 = logic.mkLeq(x, two);
    PTRef lit4 = logic.mkLeq(x, z);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x, one}, {y, half}, {z, one}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLt(zero, y), logic.mkLeq(y, two), logic.mkLeq(y,z)}));
}

TEST_F(MBP_RealTest, test_strictNonStrict_4) {
    // x > 0 and x > y and x <= 2 and x <= z; M: y -> 1/2, x -> 1, z -> 1
    // y should be picked for substitution
    // result is 0 <= y < 2 and y < z
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef half = logic.mkRealConst(FastRational(1,2));
    PTRef lit1 = logic.mkLt(zero, x);
    PTRef lit2 = logic.mkLt(y, x);
    PTRef lit3 = logic.mkLeq(x, two);
    PTRef lit4 = logic.mkLeq(x, z);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x, one}, {y, half}, {z, one}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(zero, y), logic.mkLt(y, two), logic.mkLt(y,z)}));
}

TEST_F(MBP_RealTest, test_avoidRedundantBounds) {
    // x <= y and y <= 0 and y <= 1 (last one is redundant)
    PTRef lit1 = logic.mkLeq(x,y);
    PTRef lit2 = logic.mkLeq(y, zero);
    PTRef lit3 = logic.mkLeq(y, one);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x, logic.getTerm_RealMinusOne()}, {y, zero}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkLeq(x, zero)); // The redundant bound x <= 1 should not appear in the projection
}

TEST_F(MBP_RealTest, test_EqualityNotNormalized) {
    // x + y = x + 1
    PTRef lhs = logic.mkPlus(x,y);
    PTRef rhs = logic.mkPlus(x, one);
    PTRef lit = logic.mkEq(lhs, rhs);
    auto model = getModel({{x,one}, {y,one}});
    PTRef res = mbp.project(lit, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    // EXPECT_EQ(res, logic.mkEq(y,one));
     EXPECT_EQ(res, logic.mkEq(logic.mkPlus(y, logic.getTerm_RealMinusOne()), zero));
}

TEST_F(MBP_RealTest, test_singleUpperBound) {
    // y <= x and z <= x and 0 <= x and x <= 1
    // Using the single upper bound for elimination is strictly more general than using any of the lower bounds
    PTRef lit1 = logic.mkLeq(y, x);
    PTRef lit2 = logic.mkLeq(z, x);
    PTRef lit3 = logic.mkLeq(zero, x);
    PTRef lit4 = logic.mkLeq(x, one);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x,zero}, {y,zero}, {z,zero}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd(logic.mkLeq(y, one), logic.mkLeq(z, one)));
}

TEST_F(MBP_RealTest, test_avoidRedundantBounds_2) {
    // y + z <= x and x <= 0 and y + z <= 1 and z = 0
    PTRef yz = logic.mkPlus(y,z);
    PTRef lit1 = logic.mkLeq(yz,x);
    PTRef lit2 = logic.mkLeq(x, zero);
    PTRef lit3 = logic.mkLeq(yz, one);
    PTRef lit4 = logic.mkEq(z, zero);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x,zero}, {y,zero}, {z,zero}});
    PTRef res = mbp.project(fla, {x,z}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(y, zero)}));
}

TEST_F(MBP_RealTest, test_avoidRedundantBounds_3) {
    // y  <= x and x <= 0 and y <= 1
    PTRef lit1 = logic.mkLeq(y,x);
    PTRef lit2 = logic.mkLeq(x, zero);
    PTRef lit3 = logic.mkLeq(y, one);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x,zero}, {y,zero}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(y, zero)}));
}

TEST_F(MBP_RealTest, test_hiddenEquality) {
    // z <= x and y  <= x and x <= y and  x <= 1
    PTRef lit3 = logic.mkLeq(z, x);
    PTRef lit1 = logic.mkLeq(y, x);
    PTRef lit2 = logic.mkLeq(x, y);
    PTRef lit4 = logic.mkLeq(x, one);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x,zero}, {y,zero}, {z,zero}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd({logic.mkLeq(z, y), logic.mkLeq(y, one)}));
}

TEST_F(MBP_RealTest, test_heuristic_1) {
    /*
      y + x < 2 and y - x <= 2
      y + x >= -2 and y - x >= -2
      y > -2

      3 lower bounds, 2 upper bounds
     */
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef minustwo = logic.mkRealConst(FastRational(-2));
    PTRef four = logic.mkRealConst(FastRational(4));
    PTRef minusfour = logic.mkRealConst(FastRational(-4));
    PTRef yplusx = logic.mkPlus(y, x);
    PTRef yminusx = logic.mkMinus(y, x);
    PTRef lit1 = logic.mkLt(yplusx, two);
    PTRef lit2 = logic.mkLeq(yminusx, two);
    PTRef lit3 = logic.mkGeq(yplusx, minustwo);
    PTRef lit4 = logic.mkGeq(yminusx, minustwo);
    PTRef lit5 = logic.mkGt(y, minustwo);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4, lit5});

    // Model: (x := 0, y := 0)
    auto model = getModel({{x, zero}, {y, zero}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());

    // Old configuration: FM_th = 1, always lb:
    // greatest lower bound: -2
    // result: x = 0 (and -4 < x < 4 redundant)
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    PTRef expected_res = logic.mkAnd({
            logic.mkLeq(zero, x), logic.mkLeq(x, zero),
            logic.mkLt(minusfour, x), logic.mkLt(x, four),
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);

    // Pick_best_side heuristic + FM_th = 1
    // Looking for the smallest upper bound. 2 - x is picked because strict.
    // Result is more general: 0 <= x < 2
    ModelBasedProjection mbp_side(logic, MBPOptions(1, true, true));
    res = mbp_side.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    expected_res = logic.mkAnd({
                logic.mkLeq(zero, x), logic.mkLt(x, two)
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);

    // FM_th = 2: complete result
    // -2 <= x < 2 (and redundant -4 < x)
    ModelBasedProjection mbp_fm(logic, MBPOptions(2, false, true));
    res = mbp_fm.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkGt(x, minusfour),
            logic.mkLeq(minustwo, x), logic.mkLt(x, two)
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
}

TEST_F(MBP_RealTest, test_heuristic_1_overapprox) {
    /*
      y + x < 2 and y - x <= 2
      y + x >= -2 and y - x >= -2
      y > -2

      3 lower bounds, 2 upper bounds
     */
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef minustwo = logic.mkRealConst(FastRational(-2));
    PTRef four = logic.mkRealConst(FastRational(4));
    PTRef minusfour = logic.mkRealConst(FastRational(-4));
    PTRef yplusx = logic.mkPlus(y, x);
    PTRef yminusx = logic.mkMinus(y, x);
    PTRef lit1 = logic.mkLt(yplusx, two);
    PTRef lit2 = logic.mkLeq(yminusx, two);
    PTRef lit3 = logic.mkGeq(yplusx, minustwo);
    PTRef lit4 = logic.mkGeq(yminusx, minustwo);
    PTRef lit5 = logic.mkGt(y, minustwo);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4, lit5});

    // Model: (x := 0, y := 0)
    auto model = getModel({{x, zero}, {y, zero}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());

    // Old configuration: FM_th = 1, always lb:
    // greatest lower bound: -2
    // result: x = 0 (and -4 < x < 4 redundant)
    // Expected over: -4 < x < 4
    PTRef res_over = PTRef_Undef;
    PTRef res = mbp.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    PTRef expected_res = logic.mkAnd({
            logic.mkLeq(zero, x), logic.mkLeq(x, zero),
            logic.mkLt(minusfour, x), logic.mkLt(x, four),
        });
    PTRef expected_over = logic.mkAnd({
            logic.mkLt(minusfour, x), logic.mkLt(x, four),
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // Pick_best_side heuristic + FM_th = 1
    // Looking for the smallest upper bound. 2 - x is picked because strict.
    // Result is more general: 0 <= x < 2
    // Expected over: x < 2
    ModelBasedProjection mbp_side(logic, MBPOptions(1, true, true));
    res = mbp_side.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
                logic.mkLeq(zero, x), logic.mkLt(x, two)
        });
    expected_over = logic.mkLt(x, two);
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // FM_th = 2: complete result
    // -2 <= x < 2 (and redundant -4 < x)
    // Expected over: -2 <= x < 2 (and redundant -4 < x)
    ModelBasedProjection mbp_fm(logic, MBPOptions(2, false, true));
    res = mbp_fm.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkGt(x, minusfour),
            logic.mkLeq(minustwo, x), logic.mkLt(x, two)
        });
    expected_over = expected_res;
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);
}

TEST_F(MBP_RealTest, test_heuristic_2_overapprox) {
    /*
      a -> (y + x < 2 and y + x >= -2)
      b -> (y - x <= 2 and y - x >= -2)

      3 lower bounds, 2 upper bounds
     */
    PTRef two = logic.mkRealConst(FastRational(2));
    PTRef minustwo = logic.mkRealConst(FastRational(-2));
    PTRef four = logic.mkRealConst(FastRational(4));
    PTRef minusfour = logic.mkRealConst(FastRational(-4));
    PTRef yplusx = logic.mkPlus(y, x);
    PTRef yminusx = logic.mkMinus(y, x);
    PTRef lit1 = logic.mkLt(yplusx, two);
    PTRef lit2 = logic.mkLeq(yminusx, two);
    PTRef lit3 = logic.mkGeq(yplusx, minustwo);
    PTRef lit4 = logic.mkGeq(yminusx, minustwo);
    PTRef lit5 = logic.mkGt(y, minustwo);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4, lit5});
    PTRef falseterm = logic.getTerm_false();

    // Model: (a:= false, x := 0, y := 0)
    auto model = getModel({{a, falseterm}, {b, falseterm}, {x, zero}, {y, zero}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());

    // Old configuration: FM_th = 1, always lb:
    // greatest lower bound: -2
    // result: x = 0 (and -4 < x < 4 redundant)
    // Expected over: -4 < x < 4
    PTRef res_over = PTRef_Undef;
    PTRef res = mbp.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    PTRef expected_res = logic.mkAnd({
            logic.mkLeq(zero, x), logic.mkLeq(x, zero),
            logic.mkLt(minusfour, x), logic.mkLt(x, four),
        });
    PTRef expected_over = logic.mkAnd({
            logic.mkLt(minusfour, x), logic.mkLt(x, four),
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // Pick_best_side heuristic + FM_th = 1
    // Looking for the smallest upper bound. 2 - x is picked because strict.
    // Result is more general: 0 <= x < 2
    // Expected over: x < 2
    ModelBasedProjection mbp_side(logic, MBPOptions(1, true, true));
    res = mbp_side.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
                logic.mkLeq(zero, x), logic.mkLt(x, two)
        });
    expected_over = logic.mkLt(x, two);
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // FM_th = 2: complete result
    // -2 <= x < 2 (and redundant -4 < x)
    // Expected over: -2 <= x < 2 (and redundant -4 < x)
    ModelBasedProjection mbp_fm(logic, MBPOptions(2, false, true));
    res = mbp_fm.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkGt(x, minusfour),
            logic.mkLeq(minustwo, x), logic.mkLt(x, two)
        });
    expected_over = expected_res;
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);
}


class MBP_IntTest : public ::testing::Test {
protected:
    ArithLogic logic {opensmt::Logic_t::QF_LIA};
    PTRef x;
    PTRef y;
    PTRef z;
    PTRef a;
    PTRef b;
    PTRef c;
    PTRef zero;
    PTRef one;
    PTRef minusOne;
    ModelBasedProjection mbp;
    MBP_IntTest() : mbp(logic, MBPOptions(0, false, true)) {
        x = logic.mkIntVar("x");
        y = logic.mkIntVar("y");
        z = logic.mkIntVar("z");
        a = logic.mkBoolVar("a");
        b = logic.mkBoolVar("b");
        c = logic.mkBoolVar("c");
        zero = logic.getTerm_IntZero();
        one = logic.getTerm_IntOne();
        minusOne = logic.getTerm_IntMinusOne();
    }

    auto getModel(Assignment const & values) { return ::getModel(values, logic); }
};

TEST_F(MBP_IntTest, test_oneLower_oneUpper) {
    PTRef lit1 = logic.mkLeq(x,y);
    PTRef lit2 = logic.mkLeq(y,zero);
    PTRef fla = logic.mkAnd(lit1, lit2);
    auto model = getModel({{x, minusOne}, {y, zero}});
    PTRef res = mbp.project(fla, {y}, *model);
    EXPECT_EQ(res, logic.mkLeq(x, zero));
}

TEST_F(MBP_IntTest, test_oneLower_oneUpper_withCoefficients_1) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef y2 = logic.mkTimes(two, y);
    PTRef lit1 = logic.mkLeq(x,y2);
    PTRef lit2 = logic.mkLt(y2,zero);
    PTRef fla = logic.mkAnd(lit1, lit2);
    auto model = getModel({{x, logic.mkIntConst(FastRational(-2))}, {y, minusOne}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res, logic.mkLeq(x, logic.mkIntConst(FastRational(-2))));
}

TEST_F(MBP_IntTest, test_oneLower_oneUpper_withCoefficients_2) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef y2 = logic.mkTimes(two, y);
    PTRef y3 = logic.mkTimes(three, y);
    PTRef lit1 = logic.mkLeq(zero,y3);
    PTRef lit2 = logic.mkLeq(y2,zero);
    PTRef fla = logic.mkAnd(lit1, lit2);
    auto model = getModel({{y, zero}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res, logic.getTerm_true());
}

TEST_F(MBP_IntTest, test_oneLower_oneUpper_withCoefficients_3) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef y2 = logic.mkTimes(two, y);
    PTRef y3 = logic.mkTimes(three, y);
    PTRef lit1 = logic.mkLeq(x,y3);
    PTRef lit2 = logic.mkLeq(y2,z);
    PTRef fla = logic.mkAnd(lit1, lit2);
    auto model = getModel({{x, three}, {y, one}, {z, two}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.pp(res) << std::endl;
    // MB: not 100% sure, but this should be the correct result
    EXPECT_EQ(res, logic.mkAnd(
        logic.mkLeq(logic.mkTimes(two,x), logic.mkTimes(three,z)),
        logic.mkEq(logic.mkMod(z, two), zero)
    ));
}

TEST_F(MBP_IntTest, test_ElimTwoVariables_withDivConstraints) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef y2 = logic.mkTimes(two, y);
    PTRef y3 = logic.mkTimes(three, y);
    PTRef lit1 = logic.mkLeq(x,y3);
    PTRef lit2 = logic.mkLeq(y2,z);
    PTRef fla = logic.mkAnd(lit1, lit2);
    auto model = getModel({{x, three}, {y, one}, {z, two}});
    PTRef res = mbp.project(fla, {y,z}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res, logic.getTerm_true());
}

TEST_F(MBP_IntTest, test_Equality) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef lit1 = logic.mkLeq(x,y);
    PTRef lit2 = logic.mkLeq(y,z);
    PTRef lit3 = logic.mkEq(y, two);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x, logic.mkIntConst(FastRational(-2))}, {y, two}, {z, two}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res, logic.mkAnd(logic.mkLeq(x, two), logic.mkLeq(two, z)));
}

TEST_F(MBP_IntTest, test_EqualityWithCoefficients) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef x2 = logic.mkTimes(x, two);
    PTRef x3 = logic.mkTimes(x, three);
    PTRef lit1 = logic.mkEq(x2,y);
    PTRef lit2 = logic.mkLeq(z,x3);
    PTRef fla = logic.mkAnd({lit1, lit2});
    auto model = getModel({{x, zero}, {y, zero}, {z, minusOne}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res,logic.mkAnd(
        logic.mkLeq(logic.mkTimes(z, two), logic.mkTimes(three, y)),
        logic.mkEq(zero, logic.mkMod(y, two))
    ));
}

TEST_F(MBP_IntTest, test_EqualityAsConjunctionOfInequalities) {
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef x2 = logic.mkTimes(x, two);
    PTRef x3 = logic.mkTimes(x, three);
    PTRef lit1 = logic.mkLeq(x2,y);
    PTRef lit2 = logic.mkLeq(y,x2);
    PTRef lit3 = logic.mkLeq(z,x3);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3});
    auto model = getModel({{x, zero}, {y, zero}, {z, minusOne}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res,logic.mkAnd(
        logic.mkLeq(logic.mkTimes(z, two), logic.mkTimes(three, y)),
        logic.mkEq(zero, logic.mkMod(y, two))
    ));
}

TEST_F(MBP_IntTest, test_AuxiliaryVarAndDisequality) {
    // Auxiliary variable is used because of divisibility constraint and its value is needed
    // in the model in order to, e.g., decide disequality.
    // Our current model silently returns a default value (0) if the variable is not known
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef y2 = logic.mkTimes(two, y);
    // x - 1 mod 2 = 0
    PTRef lit1 = logic.mkEq(logic.mkMod(logic.mkMinus(x, one), two), zero);
    // x - 2y != 0
    PTRef lit2 = logic.mkNot(logic.mkEq(logic.mkMinus(x,y2), zero));
    // x <= 3
    PTRef lit3 = logic.mkLeq(x, three);
    // x >= 3
    PTRef lit4 = logic.mkLeq(three, x);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4});
    auto model = getModel({{x, logic.mkIntConst(FastRational(3))}, {y, one}});
    PTRef res = mbp.project(fla, {x}, *model);
    std::cout << logic.pp(res) << std::endl;
    EXPECT_EQ(res, logic.getTerm_true());
}

TEST_F(MBP_IntTest, test_ResolvesToTrue) {
    PTRef five = logic.mkIntConst(FastRational(5));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef y5 = logic.mkTimes(y, five);
    // x - 3 <= 5y <= x
    PTRef lit1 = logic.mkLeq(y5, x);
    PTRef lit2 = logic.mkLeq(logic.mkMinus(x, three), y5);
    PTRef fla = logic.mkAnd({lit1, lit2});
    auto model = getModel({{x, logic.mkIntConst(FastRational(6))}, {y, one}});
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << logic.pp(res) << std::endl;
    // Because of the model x -> 6, we get that 5 divides (x - 1)
    EXPECT_EQ(res, logic.mkEq(zero, logic.mkMod(logic.mkMinus(x, one), five)));
}

TEST_F(MBP_IntTest, test_ExtendedModelForDivisibilityInThePresenceOfDisequality) {
    PTRef ten = logic.mkIntConst(10);
    PTRef neq = logic.mkNot(logic.mkEq(x, one));
    PTRef lb = logic.mkLeq(one, y);
    PTRef lb2 = logic.mkLeq(z, y);
    PTRef ub = logic.mkLeq(y, ten);
    PTRef withMod = logic.mkEq(logic.mkMod(logic.mkMinus(logic.mkPlus(vec<PTRef>{x, y, z}), one), ten), zero);
    PTRef fla = logic.mkAnd({neq, lb, lb2, ub, withMod});
    auto model = getModel({{x, zero}, {y, one}, {z, logic.mkIntConst(-10)}});
    PTRef res = mbp.project(fla, {x, y, z}, *model);
    std::cout << logic.pp(res) << std::endl;
    // Just check that it went through. Originally, this was crashing on assertion violation in MBP.
    ASSERT_EQ(res, logic.getTerm_true());
}

TEST_F(MBP_IntTest, test_heuristic_1) {
    /*
      y + x < 2 and y - x <= 2
      y + x >= -2 and y - x >= -2
      y > -2

      3 lower bounds, 2 upper bounds
     */
    PTRef minusone = logic.mkIntConst(FastRational(-1));
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef minustwo = logic.mkIntConst(FastRational(-2));
    PTRef four = logic.mkIntConst(FastRational(4));
    PTRef minusfour = logic.mkIntConst(FastRational(-4));
    PTRef yplusx = logic.mkPlus(y, x);
    PTRef yminusx = logic.mkMinus(y, x);
    PTRef lit1 = logic.mkLt(yplusx, two);
    PTRef lit2 = logic.mkLeq(yminusx, two);
    PTRef lit3 = logic.mkGeq(yplusx, minustwo);
    PTRef lit4 = logic.mkGeq(yminusx, minustwo);
    PTRef lit5 = logic.mkGt(y, minustwo);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4, lit5});

    // Model: (x := 0, y := 0)
    auto model = getModel({{x, zero}, {y, zero}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());

    // Old configuration: FM_th = 1, always lb:
    // greatest lower bound: -2, transformed into a non-strict -1
    // result: -1 <= x = 1
    PTRef res = mbp.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    PTRef expected_res = logic.mkAnd({
            logic.mkLeq(minusone, x), logic.mkLeq(x, one),
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);

    // Pick_best_side heuristic + FM_th = 1
    // Looking for the smallest upper bound. 2 - x is picked because strict.
    // Result is more general: 0 <= x <= 1
    ModelBasedProjection mbp_side(logic, MBPOptions(1, true, true));
    res = mbp_side.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    expected_res = logic.mkAnd({
                logic.mkLeq(zero, x), logic.mkLeq(x, one)
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);

    // FM_th = 2: complete result
    // -2 <= x <= 1
    ModelBasedProjection mbp_fm(logic, MBPOptions(2, false, true));
    res = mbp_fm.project(fla, {y}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkLeq(minustwo, x), logic.mkLeq(x, one)
        });
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
}

TEST_F(MBP_IntTest, test_heuristic_1_overapprox) {
    /*
      y + x < 2 and y - x <= 2
      y + x >= -2 and y - x >= -2
      y > -2

      3 lower bounds, 2 upper bounds
     */
    PTRef minusone = logic.mkIntConst(FastRational(-1));
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef minustwo = logic.mkIntConst(FastRational(-2));
    PTRef four = logic.mkIntConst(FastRational(4));
    PTRef minusthree = logic.mkIntConst(FastRational(-3));
    PTRef yplusx = logic.mkPlus(y, x);
    PTRef yminusx = logic.mkMinus(y, x);
    PTRef lit1 = logic.mkLt(yplusx, two);
    PTRef lit2 = logic.mkLeq(yminusx, two);
    PTRef lit3 = logic.mkGeq(yplusx, minustwo);
    PTRef lit4 = logic.mkGeq(yminusx, minustwo);
    PTRef lit5 = logic.mkGt(y, minustwo);
    PTRef fla = logic.mkAnd({lit1, lit2, lit3, lit4, lit5});

    // Model: (x := 0, y := 0)
    auto model = getModel({{x, zero}, {y, zero}});
    ASSERT_EQ(model->evaluate(fla), logic.getTerm_true());

    // Old configuration: FM_th = 1, always lb:
    // greatest lower bound: -2, transformed into a non-strict -1
    // result: -1 <= x <= 1
    // over: x <= 1
    PTRef res_over = PTRef_Undef;
    PTRef res = mbp.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    PTRef expected_res = logic.mkAnd({
            logic.mkLeq(minusone, x), logic.mkLeq(x, one),
        });
    PTRef expected_over = logic.mkLeq(x, one);
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // Pick_best_side heuristic + FM_th = 1
    // Looking for the smallest upper bound. 2 - x is picked because strict.
    // Result is different: 0 <= x <= 1
    // over: x <= 1
    ModelBasedProjection mbp_side(logic, MBPOptions(1, true, true));
    res = mbp_side.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkLeq(zero, x), logic.mkLeq(x, one)
        });
    expected_over = logic.mkLeq(x, one);
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);

    // FM_th = 2: complete result
    // -2 <= x <= 1
    // over = complete result
    ModelBasedProjection mbp_fm(logic, MBPOptions(2, false, true));
    res = mbp_fm.project(fla, {y}, *model, res_over);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    std::cout << "Obtained over: " << logic.termToSMT2String(res_over) << std::endl;
    expected_res = logic.mkAnd({
            logic.mkLeq(minustwo, x), logic.mkLeq(x, one)
        });
    expected_over = expected_res;
    std::cout << "Expected: " << logic.termToSMT2String(expected_res) << std::endl;
    EXPECT_EQ(res, expected_res);
    std::cout << "Expected over: " << logic.termToSMT2String(expected_over) << std::endl;
    EXPECT_EQ(res_over, expected_over);
}

// Integer MBP only recognises a divisibility constraint asserted positively with remainder 0, (= (mod t k) 0).
// - Any other literal on a mod term over an eliminated variable is opaque to LATermUtils::termContainsVar, so it is
//   copied to the result unchanged, still mentioning the variable -- or MBP_LIA_tmp, if the variable was first
//   rewritten as u + d * MBP_LIA_tmp because of a positive divisibility constraint on it.
// - (= (mod t k) c) with c != 0 is taken for a divisibility constraint (isDivisibilityConstraint does not look at c),
//   which asserts in a debug build and projects to a formula the model falsifies in a release build.
// Each test checks the MBP contract: the model satisfies the result, and the result mentions no eliminated variable.
namespace {
bool mentionsAny(Logic & logic, PTRef fla, vec<PTRef> const & vars) {
    auto flaVars = TermUtils(logic).getVars(fla);
    return std::any_of(flaVars.begin(), flaVars.end(), [&](PTRef v) {
        return std::string(logic.getSymName(v)) == "MBP_LIA_tmp" or
               std::find(vars.begin(), vars.end(), v) != vars.end();
    });
}
} // namespace

TEST_F(MBP_IntTest, test_NegatedDivisibilityOverEliminatedVar) {
    // exists x. x mod 3 != 0 /\ y <= x, model x = 1, y = 0
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkNot(logic.mkEq(logic.mkMod(x, three), zero)), logic.mkLeq(y, x));
    auto model = getModel({{x, one}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_NonDivisibilityBoundOverEliminatedVar) {
    // exists x. 1 <= x mod 3 /\ y <= x, model x = 1, y = 0
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkLeq(one, logic.mkMod(x, three)), logic.mkLeq(y, x));
    auto model = getModel({{x, one}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_NegatedDivisibilityLeaksTemporary) {
    // exists x. (x + 1) mod 2 = 0 /\ x mod 3 != 0 /\ y <= x, model x = 1, y = 0
    // x becomes 1 + 2 * MBP_LIA_tmp, and the disequality keeps (mod (+ 1 (* 2 MBP_LIA_tmp)) 3). The model is chosen so
    // that the substituted literal still holds with MBP_LIA_tmp = 0: with x = 2, checkImplicant fails in a debug build,
    // because projectIntegerVars checks the implicant against the model that does not give the temporary its value.
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd({logic.mkEq(logic.mkMod(logic.mkPlus(x, one), two), zero),
                             logic.mkNot(logic.mkEq(logic.mkMod(x, three), zero)), logic.mkLeq(y, x)});
    auto model = getModel({{x, one}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_RemainderEqualityOverEliminatedVar) {
    // exists x. x mod 3 = 1 /\ y <= x, model x = 1, y = 0
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkEq(logic.mkMod(x, three), one), logic.mkLeq(y, x));
    auto model = getModel({{x, one}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_PositiveDivisibilityOverEliminatedVar) {
    // control: exists x. x mod 3 = 0 /\ y <= x, model x = 3, y = 0 -- the one form MBP handles
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkEq(logic.mkMod(x, three), zero), logic.mkLeq(y, x));
    auto model = getModel({{x, three}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_ModTermsOnBothSides) {
    // exists x. x mod 3 = y mod 2, model x = 1, y = 3: x mod 3 becomes (x - 1) mod 3 = 0, y mod 2 (y is kept) stays
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkEq(logic.mkMod(x, three), logic.mkMod(y, two));
    auto model = getModel({{x, one}, {y, three}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
    EXPECT_EQ(res, logic.mkEq(logic.mkMod(y, two), one));
}

TEST_F(MBP_IntTest, test_ModTermConstrainsKeptVar) {
    // exists x. x = 2y /\ x mod 3 != 0 is y mod 3 != 0; with model y = 1, x = 2 the projection must imply it
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkEq(x, logic.mkTimes(two, y)), logic.mkNot(logic.mkEq(logic.mkMod(x, three), zero)));
    auto model = getModel({{x, two}, {y, one}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
    SMTSolver solver(logic);
    solver.assertProp(logic.mkAnd(res, logic.mkEq(logic.mkMod(y, three), zero)));
    EXPECT_EQ(solver.check(), SMTSolver::Answer::UNSAT);
}

TEST_F(MBP_IntTest, test_NestedModTerms) {
    // exists x. (x + x mod 2) mod 3 = 1 /\ y <= x, model x = 3, y = 0: the inner mod term is replaced first
    PTRef two = logic.mkIntConst(FastRational(2));
    PTRef three = logic.mkIntConst(FastRational(3));
    PTRef fla = logic.mkAnd(logic.mkEq(logic.mkMod(logic.mkPlus(x, logic.mkMod(x, two)), three), one), logic.mkLeq(y, x));
    auto model = getModel({{x, three}, {y, zero}});
    PTRef res = ModelBasedProjection(logic).project(fla, {x}, *model);
    std::cout << "Obtained: " << logic.termToSMT2String(res) << std::endl;
    EXPECT_EQ(model->evaluate(res), logic.getTerm_true());
    EXPECT_FALSE(mentionsAny(logic, res, {x}));
}

TEST_F(MBP_IntTest, test_DivTermsCompleteQE) {
    // y is kept, x and z are eliminated; enumerate projections until they cover the formula
    auto c = [&](int n) { return logic.mkIntConst(FastRational(n)); };
    auto div = [&](PTRef t, int k) { return logic.mkIntDiv(t, c(k)); };
    auto mod = [&](PTRef t, int k) { return logic.mkMod(t, c(k)); };
    PTRef xy = logic.mkPlus(x, y);
    PTRef range = logic.mkAnd(logic.mkLeq(y, x), logic.mkLeq(x, logic.mkPlus(y, one)));
    std::vector<std::pair<char const *, PTRef>> flas{
        {"ceil<=floor", logic.mkAnd(logic.mkLeq(zero, logic.mkPlus(div(x, 4), div(logic.mkNeg(x), 4))),
                                    logic.mkEq(x, logic.mkTimes(c(3), y)))},
        {"ceil<=floor+offset",
         logic.mkAnd(logic.mkLeq(zero, logic.mkPlus(div(xy, 4), div(logic.mkNeg(xy), 4))), range)},
        {"div=const", logic.mkAnd(logic.mkEq(div(x, 3), c(2)), logic.mkLeq(y, x))},
        {"negdivisor", logic.mkAnd(logic.mkEq(div(x, -3), y), logic.mkEq(mod(x, 2), zero))},
        {"nested", logic.mkAnd(logic.mkEq(div(logic.mkPlus(div(x, 2), y), 3), one), range)},
        {"div in mod", logic.mkAnd(logic.mkEq(mod(logic.mkPlus(div(x, 2), y), 3), one), range)},
        {"mod in div", logic.mkAnd(logic.mkLeq(one, div(logic.mkPlus(mod(x, 5), y), 3)), logic.mkLeq(x, y))},
        {"two vars", logic.mkAnd(logic.mkEq(div(logic.mkPlus(x, z), 3), y),
                                 logic.mkAnd(logic.mkLeq(x, z), logic.mkLeq(z, logic.mkPlus(x, one))))},
        {"not(div=)", logic.mkAnd(logic.mkNot(logic.mkEq(div(x, 3), y)), logic.mkEq(x, logic.mkTimes(c(3), y)))},
    };
    for (auto const & [name, fla] : flas) {
        auto sat = [&](PTRef f) {
            SMTSolver s(logic);
            s.assertProp(f);
            return s.check() == SMTSolver::Answer::SAT;
        };
        PTRef covered = logic.getTerm_false();
        int n = 0;
        bool done = false;
        for (; n < 200; ++n) {
            SMTSolver solver(logic);
            solver.assertProp(logic.mkAnd(fla, logic.mkNot(covered)));
            if (solver.check() != SMTSolver::Answer::SAT) {
                done = true;
                break;
            }
            auto model = solver.getModel();
            PTRef res = ModelBasedProjection(logic).project(fla, {x, z}, *model);
            EXPECT_EQ(model->evaluate(res), logic.getTerm_true()) << name;
            EXPECT_FALSE(mentionsAny(logic, res, {x, z})) << name;
            covered = logic.mkOr(covered, res);
        }
        std::cout << "QE " << name << ": " << (done ? "complete" : "NOT COMPLETE") << " after " << n
                  << " projections\n";
        EXPECT_TRUE(done) << name;
        for (int v = -15; v <= 15; ++v) { // covered(v) => exists x z. fla(v)
            PTRef at = logic.mkEq(y, c(v));
            if (sat(logic.mkAnd(covered, at))) {
                EXPECT_TRUE(sat(logic.mkAnd(fla, at))) << name << " unsound at y=" << v;
            }
        }
    }
}
