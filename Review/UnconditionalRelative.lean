module

import Diaconu

/-!
# Theorem 1.1.6 as it is displayed in the README

Exact-type application of the approved relative statement of Theorem 1.1.6.
The §5 implication uses the per-curve periods of §2.2.1 and the parity,
distribution and rank-zero converse inputs of §2.3.1.

The statement below is the one printed in the repository's `README.md`, comments included. It is
proved by applying the public theorem with no further argument. So if the public statement and
the README ever differ, this file stops compiling and `lake build Review` fails.
-/

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
example
    (E₁ E₂ : RationalEllipticCurve)
    -- Hypotheses of the theorem: a common twist at which both root numbers are +1,
    -- and each curve has complex multiplication or abelian two-division field.
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    -- The 2^∞-Selmer corank enters as a function on elliptic curves over ℚ.
    (corank : RationalEllipticCurve → ℕ)
    -- Assumed (S1), parity: root number +1 implies even corank.
    (hParity : ∀ A : RationalEllipticCurve,
      HasPositiveRootNumber A.val → Even (corank A))
    -- Assumed (S2), Smith: among the twists of each curve, coranks 0 and 1
    -- each have density 1/2.
    (hDist₁ : CorankDistributionFor corank E₁)
    (hDist₂ : CorankDistributionFor corank E₂)
    -- Assumed (S3), Burungale–Tian: corank 0 implies L(A, 1) ≠ 0, for a curve with
    -- complex multiplication and for a curve with abelian two-division field.
    (hCMConverse : ∀ A : RationalEllipticCurve,
      HasComplexMultiplication A → corank A = 0 →
        ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve,
      HasAbelianTwoDivisionField A → corank A = 0 →
        ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    -- Conclusion, as in Theorem 1.1.5: inside 𝒟⁺⁺(X) the proportion of twists
    -- with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    E₁ E₂ hCommon h₁ h₂ hPer₁ hPer₂ corank hParity hDist₁ hDist₂ hCMConverse hAbelianConverse

end Diaconu.Rational
