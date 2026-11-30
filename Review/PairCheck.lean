module

import Diaconu

/-!
# Statement check for Theorem 1.1.5

This example applies the public theorem to the two conclusions at lines 99–103 of
`paper/rational-twists.tex`. The predicates below spell out the analytic functions,
the plus sign in the functional equation (lines 144–151), and the signed periodicity
input (lines 163–167).
-/

namespace Diaconu.Rational

open Filter
open scoped Topology Classical

private def continuesSeries (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re →
    LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

private def hasPlusSign (E : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ continuesSeries (quadraticTwist E d) L ∧
    Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

private def hasSignedPeriod (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (hasPlusSign E d ↔ hasPlusSign E d')

private def nonzeroProduct (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, continuesSeries (quadraticTwist E₁ d) L₁ ∧
    continuesSeries (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0

example (E₁ E₂ : RationalEllipticCurve)
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    (hPer₁ : hasSignedPeriod E₁) (hPer₂ : hasSignedPeriod E₂)
    (hCommon : ∃ d₀ : TwistParameter, hasPlusSign E₁ d₀ ∧ hasPlusSign E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := (twistsUpTo X).filter (fun d ↦ hasPlusSign E₁ d ∧ hasPlusSign E₂ d)
      ((D.filter (nonzeroProduct E₁ E₂)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | nonzeroProduct E₁ E₂ d} := by
  obtain ⟨hdensity, hinfinite⟩ :=
    simultaneousNonvanishingOfGoldfeldOfPeriodicity E₁ E₂ h₁ h₂ hPer₁ hPer₂ hCommon
  have hfamily (X : ℝ) : positiveSignTwistsUpTo E₁ E₂ X =
      (twistsUpTo X).filter (fun d ↦ hasPlusSign E₁ d ∧ hasPlusSign E₂ d) := by
    apply Finset.filter_congr
    exact fun _ _ ↦ Iff.rfl
  have hproduct (D : Finset TwistParameter) :
      D.filter (CentralProductNonzero E₁ E₂) = D.filter (nonzeroProduct E₁ E₂) :=
    Finset.filter_congr (fun _ _ ↦ Iff.rfl)
  exact ⟨by simpa only [hfamily, hproduct] using hdensity, hinfinite⟩

end Diaconu.Rational
