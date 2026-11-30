module

import Diaconu

/-!
# Theorem 1.1.5 as it is displayed in the README

The statement below is the one printed in the repository's `README.md`, comments included. It is
proved by applying the public theorem `simultaneousNonvanishingOfGoldfeldOfPeriodicity` with no
further argument. So if the public statement and the README ever differ, this file stops
compiling and `lake build Review` fails.

The inputs are the announced density theorem of §1.1.4 and the periodicity of root numbers of
§2.2.1, for each of the two curves.
-/

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
example
    (E₁ E₂ : RationalEllipticCurve)
    -- Assumed: the announced density theorem of §1.1.4, for each curve.
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    -- Hypothesis of the theorem: a common twist at which both root numbers are +1.
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    -- Conclusion: inside 𝒟⁺⁺(X) the proportion with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishingOfGoldfeldOfPeriodicity E₁ E₂ h₁ h₂ hPer₁ hPer₂ hCommon

end Diaconu.Rational
