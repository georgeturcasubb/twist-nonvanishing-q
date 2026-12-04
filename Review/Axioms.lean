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

/-! ## Main theorems and related pair results -/

/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfRankZeroDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfRankZeroDensity

-- Earlier full-Goldfeld proof (retained for compatibility)
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfGoldfeldOfPeriodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfGoldfeldOfPeriodicity

-- Theorem 1.2.3, relative to §2.2.1 and (S1)–(S3)
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs

-- High-rank variant from the earlier manuscript
/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfHighRankEstimateOfPeriodicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfHighRankEstimateOfPeriodicity

/-! ## The numbered statements of the manuscript -/

-- Positive-sign central zero in the earlier manuscript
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

-- High-rank estimate from the earlier manuscript
/--
info: 'Diaconu.Rational.tendsto_card_analyticRank_ge_two_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_card_analyticRank_ge_two_div

-- Equation (4.1)
/--
info: 'Diaconu.Rational.tendsto_card_squarefree_corank_ge_two_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_card_squarefree_corank_ge_two_div

-- Proposition 4.2.1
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

/-! ## Square classes and the finite sign test (§§1.5 and 1.2.6) -/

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

/-! ## The example `y² = x³ - x` satisfies both geometric hypotheses of Theorem 1.2.3 -/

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

/-! ## Rank-zero density, finite families and local conditions -/

/--
info: 'Diaconu.Rational.tendsto_positiveCentralZeros_of_rankZeroDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_positiveCentralZeros_of_rankZeroDensity

/--
info: 'Diaconu.Rational.forall_pair_density_one_iff_rankZeroDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_pair_density_one_iff_rankZeroDensity

/--
info: 'Diaconu.Rational.finiteFamilyNonvanishingAtPlaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteFamilyNonvanishingAtPlaces

/--
info: 'Diaconu.Rational.prescribedRankDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prescribedRankDensity

/-! ## Applications of Section 6 -/

/--
info: 'Diaconu.Rational.exists_density_bothRootNumbersPositive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_density_bothRootNumbersPositive

/--
info: 'Diaconu.Rational.exists_density_simultaneousNonvanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_density_simultaneousNonvanishing

/--
info: 'Diaconu.Rational.Toric.exists_cuspidal_packet_member_with_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Toric.exists_cuspidal_packet_member_with_period

/--
info: 'Diaconu.Rational.heegnerTwistNonvanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heegnerTwistNonvanishing

/--
info: 'Diaconu.Rational.heegnerTracesInfiniteOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heegnerTracesInfiniteOrder

/--
info: 'Diaconu.Rational.rationalTwistsOverMultiquadratic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTwistsOverMultiquadratic

/--
info: 'Diaconu.Rational.tendsto_tilingResidue_density' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_tilingResidue_density

/--
info: 'Diaconu.Rational.tendsto_tilingSeven_density' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_tilingSeven_density

/--
info: 'Diaconu.Rational.tilingNumbers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilingNumbers

/--
info: 'Diaconu.Rational.finite_product_arithmetic_of_centralProductNonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_product_arithmetic_of_centralProductNonzero

/--
info: 'Diaconu.Rational.prescribedSelmerCorankDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prescribedSelmerCorankDensity

/--
info: 'Diaconu.Rational.tilingCentralValueDensity_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilingCentralValueDensity_seven

/--
info: 'Diaconu.Rational.tilingCentralValueDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilingCentralValueDensity

/--
info: 'Diaconu.Rational.nonTilingLowerDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonTilingLowerDensity

/--
info: 'Diaconu.Rational.tilingNumberDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tilingNumberDensity

/-! ## Statements checked during the independent review of the revised manuscript -/

/--
info: 'Diaconu.Rational.Toric.apConjecture13ForEllipticPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Toric.apConjecture13ForEllipticPair

/--
info: 'Diaconu.Rational.finiteFamilyNonvanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteFamilyNonvanishing

/--
info: 'Diaconu.Rational.exists_heegnerParameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_heegnerParameter

/--
info: 'Diaconu.Rational.positiveRootNumber_of_heegnerParameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveRootNumber_of_heegnerParameter

/--
info: 'Diaconu.Rational.multiquadratic_factor_consequences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multiquadratic_factor_consequences

/--
info: 'Diaconu.Rational.rootNumber_twistParameterMul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rootNumber_twistParameterMul_iff

/--
info: 'Diaconu.Rational.tendsto_diagonal_positiveSign_density' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_positiveSign_density

/--
info: 'Diaconu.Rational.tendsto_centralProduct_density_zero_of_no_common_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_centralProduct_density_zero_of_no_common_twist

/--
info: 'Diaconu.Rational.finite_badReduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_badReduction

/--
info: 'Diaconu.Rational.Toric.admissibleDiscretePlace_of_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Toric.admissibleDiscretePlace_of_real

/--
info: 'Diaconu.Rational.simultaneousNonvanishingOfGoldfeldAnalyticDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simultaneousNonvanishingOfGoldfeldAnalyticDensity
