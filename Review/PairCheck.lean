module

import Diaconu

/-!
# Statement check for Theorem 1.2.2

This example applies the public theorem to the two conclusions at lines 106–110 of
`paper/rational-twists-final.tex`. The predicates below spell out the analytic functions,
the plus sign in the functional equation (lines 192–199), and the signed periodicity
input (lines 204–211).
-/

namespace Diaconu.Rational

open Filter
open scoped Topology Classical

/-- `L` is entire and is the sum of the Hasse–Weil series for `Re s > 2`.
This is the body of `IsHasseWeilLFunction`. -/
private def continuesSeries (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re →
    LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

/-- The twist `E^{(d)}` has a completed function whose functional equation has sign `+1`.
This is the body of `HasPositiveRootNumber`. -/
private def hasPlusSign (E : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ continuesSeries (quadraticTwist E d) L ∧
    Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

/-- The periodicity input of §2.2.1, written out. This is the body of `RootNumberPeriodicFor`. -/
private def hasSignedPeriod (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (hasPlusSign E d ↔ hasPlusSign E d')

/-- The product of the two continued central values is nonzero.
This is the body of `CentralProductNonzero`. -/
private def nonzeroProduct (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, continuesSeries (quadraticTwist E₁ d) L₁ ∧
    continuesSeries (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0

example (E₁ E₂ : RationalEllipticCurve)
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    (hPer₁ : hasSignedPeriod E₁) (hPer₂ : hasSignedPeriod E₂)
    (hs₁ : PositiveRootNumberDensityFor E₁) (hs₂ : PositiveRootNumberDensityFor E₂)
    (hFE₁ : TwistFunctionalEquationsFor E₁) (hFE₂ : TwistFunctionalEquationsFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, hasPlusSign E₁ d₀ ∧ hasPlusSign E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := (twistsUpTo X).filter (fun d ↦ hasPlusSign E₁ d ∧ hasPlusSign E₂ d)
      ((D.filter (nonzeroProduct E₁ E₂)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | nonzeroProduct E₁ E₂ d} := by
  obtain ⟨hdensity, hinfinite⟩ :=
    simultaneousNonvanishingOfRankZeroDensity E₁ E₂ h₁ h₂ hPer₁ hPer₂ hs₁ hs₂ hFE₁ hFE₂ hCommon
  have hfamily (X : ℝ) : positiveSignTwistsUpTo E₁ E₂ X =
      (twistsUpTo X).filter (fun d ↦ hasPlusSign E₁ d ∧ hasPlusSign E₂ d) := by
    apply Finset.filter_congr
    exact fun _ _ ↦ Iff.rfl
  have hproduct (D : Finset TwistParameter) :
      D.filter (CentralProductNonzero E₁ E₂) = D.filter (nonzeroProduct E₁ E₂) :=
    Finset.filter_congr (fun _ _ ↦ Iff.rfl)
  exact ⟨by simpa only [hfamily, hproduct] using hdensity, hinfinite⟩

end Diaconu.Rational
