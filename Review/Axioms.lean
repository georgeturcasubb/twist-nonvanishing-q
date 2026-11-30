module

import Diaconu
import Diaconu.Rational.CorankEstimate

/-!
# Axiom check for the main results

Each `#print axioms` below lists every axiom on which the named result depends, through all of
the lemmas it uses. The `#guard_msgs` line in front of it makes the build fail if that list ever
changes. So `lake build Review` succeeds only if these results depend on Lean's three standard
axioms and nothing else:

* `propext` (propositional extensionality),
* `Classical.choice` (the axiom of choice),
* `Quot.sound` (soundness of quotients).

In particular none of them depends on `sorryAx`, which is what an unfinished proof would show,
and the library declares no axiom of its own. The results that the manuscript quotes from the
literature are hypotheses in the statements of the theorems. They are not axioms.
-/

open Diaconu.Rational

/-! ## The two main theorems, and the form of Theorem 1.1.5 in the remark after §4.2 -/

-- Theorem 1.1.5, relative to §1.1.4 and §2.2.1
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfGoldfeldOfPeriodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfGoldfeldOfPeriodicity

-- Theorem 1.1.6, relative to §2.2.1 and (S1)–(S3)
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs

-- Remark 4.2.1
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfHighRankEstimateOfPeriodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfHighRankEstimateOfPeriodicity

/-! ## The numbered statements of the manuscript -/

-- Lemma 2.1.3
/--
info: 'Diaconu.Rational.exists_hasAnalyticRank_ge_two_of_central_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_hasAnalyticRank_ge_two_of_central_zero

-- Lemma 3.1.1
/--
info: 'Diaconu.Rational.exists_twistParameter_mul_of_conductor_periods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_twistParameter_mul_of_conductor_periods

-- Lemma 3.2.1
/--
info: 'Diaconu.Rational.squarefree_progression_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squarefree_progression_lower_bound

-- Corollary 3.3.1
/--
info: 'Diaconu.Rational.eventually_le_positiveSignTwistsUpTo_of_conductor_periods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_le_positiveSignTwistsUpTo_of_conductor_periods

-- Lemma 4.1.1
/--
info: 'Diaconu.Rational.tendsto_card_analyticRank_ge_two_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_card_analyticRank_ge_two_div

-- Equation (5.1)
/--
info: 'Diaconu.Rational.tendsto_card_squarefree_corank_ge_two_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_card_squarefree_corank_ge_two_div

-- Proposition 5.1.1
/--
info: 'Diaconu.Rational.tendsto_positiveCentralZeros_of_selmerInputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_positiveCentralZeros_of_selmerInputs

/-! ## Twisting preserves the two geometric conditions (§2.1.1) -/

-- complex multiplication
/--
info: 'Diaconu.Rational.hasComplexMultiplication_integerQuadraticTwist_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasComplexMultiplication_integerQuadraticTwist_iff

-- abelian two-division field
/--
info: 'Diaconu.Rational.hasAbelianTwoDivisionField_integerQuadraticTwist_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasAbelianTwoDivisionField_integerQuadraticTwist_iff

-- equality of the two-division fields
/--
info: 'Diaconu.Rational.twoDivisionField_integerQuadraticTwist_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoDivisionField_integerQuadraticTwist_eq

/-! ## The analytic definitions are well posed (§2.1.2) -/

-- uniqueness of the continuation
/--
info: 'Diaconu.Rational.IsHasseWeilLFunction.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsHasseWeilLFunction.unique

-- the sign is determined by the functional equation
/--
info: 'Diaconu.Rational.hasPositiveRootNumber_iff_of_functionalEquation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasPositiveRootNumber_iff_of_functionalEquation

-- sign −1 forces a central zero (§1.1.1)
/--
info: 'Diaconu.Rational.centralValue_eq_zero_of_negative_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centralValue_eq_zero_of_negative_sign

/-! ## Square classes and the finite sign test (§§1.3 and 1.1.7) -/

-- one square-free integer in each square class
/--
info: 'Diaconu.Rational.existsUnique_twistParameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_twistParameter

-- twists in one square class are isomorphic over ℚ
/--
info: 'Diaconu.Rational.rationalQuadraticTwist_sq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalQuadraticTwist_sq_mul

-- the finite test for a common positive twist
/--
info: 'Diaconu.Rational.commonPositiveTwistTest_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commonPositiveTwistTest_eq_true_iff

-- opposite signs force a zero product
/--
info: 'Diaconu.Rational.centralProduct_eq_zero_of_opposite_signs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centralProduct_eq_zero_of_opposite_signs

/-! ## The example `y² = x³ - x` satisfies both geometric hypotheses of Theorem 1.1.6 -/

-- complex multiplication
/--
info: 'Diaconu.Rational.hasComplexMultiplication_congruentNumberCurve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasComplexMultiplication_congruentNumberCurve

-- abelian two-division field
/--
info: 'Diaconu.Rational.hasAbelianTwoDivisionField_congruentNumberCurve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasAbelianTwoDivisionField_congruentNumberCurve
