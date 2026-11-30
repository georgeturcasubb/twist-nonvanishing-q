module

public import Diaconu.Rational.UnconditionalDefinitions

/-! # Open manuscript statement of Theorem 1.1.6 -/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Theorem 1.1.6. Each curve can satisfy either alternative independently. -/
theorem_wanted simultaneousNonvanishingOfCMOrAbelianTwoDivisionField
    (E₁ E₂ : RationalEllipticCurve)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}

end Diaconu.Rational
