module

import Diaconu

/-! # Theorem 1.2.2 as displayed in the README -/

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
example
    (E₁ E₂ : RationalEllipticCurve)
    -- Rank-zero density one half for each curve (Theorem 1.2.2).
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    -- Positive-sign density one half, §2.2.1 (CKD, Theorem 2.13(ii)).
    (hSign₁ : PositiveRootNumberDensityFor E₁)
    (hSign₂ : PositiveRootNumberDensityFor E₂)
    -- The signed functional equation for each twist, §2.1.2 (modularity).
    (hFE₁ : TwistFunctionalEquationsFor E₁)
    (hFE₂ : TwistFunctionalEquationsFor E₂)
    -- Hypothesis of the theorem: a common twist with both root numbers +1.
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    -- Conclusion: in 𝒟⁺⁺(X) the proportion with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishingOfRankZeroDensity E₁ E₂ h₁ h₂ hPer₁ hPer₂ hSign₁ hSign₂ hFE₁ hFE₂ hCommon

end Diaconu.Rational
