module

public import Diaconu.Rational.CorankDistribution
public import Diaconu.Rational.Counting
public import Diaconu.Rational.UnconditionalDefinitions
import Diaconu.Rational.ComplexMultiplication
import Diaconu.Rational.CorankEstimate
import Diaconu.Rational.PositiveDensity
import Diaconu.Rational.TwoDivisionField

/-!
# Simultaneous central nonvanishing via the rank-zero Selmer converses

In §5 of `rational-twists.tex`, parity and the rank-zero converses put every
positive-sign central zero in the large-corank exceptional set. Smith's two
limits control this set even after restricting to square-free parameters.
The common positive-sign lower bound from §3 then gives the pair conclusion.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Proposition 5.1.1. Positive-sign twists with vanishing central value have
corank at least two by parity and the applicable rank-zero converse. -/
theorem tendsto_positiveCentralZeros_of_selmerInputs
    (E : RationalEllipticCurve)
    (hE : HasComplexMultiplication E ∨ HasAbelianTwoDivisionField E)
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist : CorankDistributionFor corank E)
    (hCMConverse : ∀ A : RationalEllipticCurve, HasComplexMultiplication A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E X).card : ℝ) / X) atTop (𝓝 0) := by
  let high := fun X ↦ (twistsUpTo X).filter fun d ↦
    2 ≤ corank (integerQuadraticTwist E ⟨d.val, d.property.1⟩)
  have hsub (X : ℝ) : (positiveCentralZerosUpTo E X).card ≤ (high X).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, hpos, L, hL, hzero⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd, ?_⟩
    let d' : {z : ℤ // z ≠ 0} := ⟨d.val, d.property.1⟩
    let A := integerQuadraticTwist E d'
    change 2 ≤ corank A
    -- Under the positive sign, a corank below two must be zero by (S1).
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hParity A hpos
    have hr : corank A = 0 := by omega
    -- Apply the converse to this twist. Its continued value is unique.
    have hnonzero : ∃ L' : ℂ → ℂ, IsHasseWeilLFunction A.val L' ∧ L' 1 ≠ 0 := by
      rcases hE with hCM | hAb
      · exact hCMConverse A (hasComplexMultiplication_integerQuadraticTwist E d' hCM) hr
      · exact hAbelianConverse A (hasAbelianTwoDivisionField_integerQuadraticTwist E d' hAb) hr
    obtain ⟨L', hL', hne⟩ := hnonzero
    -- The hypothesized zero and the nonzero value from (S3) are given by two witnesses.
    -- They continue the same Dirichlet series, so they agree at the center.
    have hSame : L' = L := hL'.unique hL
    exact hne (hSame ▸ hzero)
  -- Equation (5.1) bounds the larger set by o(X), hence also the central zeros inside it.
  apply squeeze_zero' (g := fun X ↦ ((high X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hsub X)) hX.le
  · exact tendsto_card_squarefree_corank_ge_two_div corank E hDist

open Classical in
/-- The §5 implication with the per-curve periods of §2.2.1 and the named
parity, distribution and rank-zero converse inputs of §2.3.1. -/
theorem simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    (E₁ E₂ : RationalEllipticCurve)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist₁ : CorankDistributionFor corank E₁) (hDist₂ : CorankDistributionFor corank E₂)
    (hCMConverse : ∀ A : RationalEllipticCurve, HasComplexMultiplication A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  -- Start the §3 sieve at the common twist d₀. Its modulus M gives the coefficient
  -- 1 / (8 M |d₀|) in the linear lower bound for the common positive-sign family.
  obtain ⟨d₀, h₀⟩ := hCommon
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  -- Apply Proposition 5.1.1 separately, so the two curves can use different converses.
  -- The counting lemma from §4.2 combines their exceptional sets.
  exact simultaneousNonvanishing_of_centralZeros E₁ E₂
    (tendsto_positiveCentralZeros_of_selmerInputs E₁ h₁ corank hParity hDist₁ hCMConverse hAbelianConverse)
    (tendsto_positiveCentralZeros_of_selmerInputs E₂ h₂ corank hParity hDist₂ hCMConverse hAbelianConverse)
    ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, hcount⟩

end Diaconu.Rational
