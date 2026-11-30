module

import Diaconu

/-!
# Exact-type application of the approved relative statement of Theorem 1.1.6

The §5 implication uses the per-curve periods of §2.2.1 and the parity,
distribution and rank-zero converse inputs of §2.3.1.
-/

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
example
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
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    E₁ E₂ hCommon h₁ h₂ hPer₁ hPer₂ corank hParity hDist₁ hDist₂ hCMConverse hAbelianConverse

end Diaconu.Rational
