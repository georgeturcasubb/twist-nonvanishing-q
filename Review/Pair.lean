module

public import Diaconu.Rational.RankZero

/-! # Open manuscript statement of Theorem 1.2.2

The public proof uses the functional equation (§2.1.2), periodicity and sign balance (§2.2.1).
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Theorem 1.2.2, assuming rank-zero density one half for each curve. -/
theorem_wanted simultaneousNonvanishingOfRankZero
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}

end Diaconu.Rational
