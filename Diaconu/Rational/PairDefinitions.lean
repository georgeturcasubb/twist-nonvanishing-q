module

public import Diaconu.Rational.Goldfeld
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Simultaneous non-vanishing over ℚ

Definitions for Theorem 1.1.5 (`thm:pair`, rational-twists.tex, lines 99–103).
The analytic normalization and functional equation are in lines 144–151.
-/

@[expose] public section

namespace Diaconu.Rational

/-- The entire continuation of the arithmetic Hasse–Weil series of `W`. -/
def IsHasseWeilLFunction (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

/-- The completed Hasse–Weil function has the plus sign in its functional equation.
The conductor scale is positive. Its gamma-factor formula is imposed in the half-plane
of convergence and its symmetry is imposed on the entire continuation. -/
def HasPositiveRootNumber (W : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ IsHasseWeilLFunction W L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

/-- The consequence of §2.2.1 used in Lemma 3.1.1. For square-free twists of a fixed sign,
the positive root number predicate depends only on the residue modulo a positive period. -/
def RootNumberPeriodicFor (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))

/-- The same twist parameter gives both curves root number +1. -/
def BothRootNumbersPositive (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  HasPositiveRootNumber (quadraticTwist E₁ d) ∧ HasPositiveRootNumber (quadraticTwist E₂ d)

/-- The manuscript's `𝒟⁺⁺(X)`, including both signs of the twist parameter. -/
noncomputable def positiveSignTwistsUpTo (E₁ E₂ : RationalEllipticCurve) (X : ℝ) :
    Finset TwistParameter := by
  classical
  exact (twistsUpTo X).filter (BothRootNumbersPositive E₁ E₂)

/-- The product of the two continued central values at the arithmetic centre 1 is nonzero. -/
def CentralProductNonzero (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist E₁ d) L₁ ∧
    IsHasseWeilLFunction (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0

end Diaconu.Rational
