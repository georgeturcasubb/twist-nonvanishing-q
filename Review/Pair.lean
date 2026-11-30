module

public import Diaconu.Rational.Pair

/-!
# Open manuscript statement of Theorem 1.1.5

The public proof takes root-number periodicity (§2.2.1) as an explicit input for each curve.
Proving that input for every rational elliptic curve would give the statement below.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Theorem 1.1.5, conditional on §1.1.4 for each curve. -/
theorem_wanted simultaneousNonvanishingOfGoldfeld
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}

end Diaconu.Rational
