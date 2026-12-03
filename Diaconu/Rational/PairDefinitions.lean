module

public import Diaconu.Rational.Goldfeld
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Root numbers, common positive twists and central values (§§1.2.1, 2.1.2, 2.2.1)

Definitions needed to state Theorem 1.2.2 (`thm:goldfeld`, rational-twists-final.tex, lines 106–110).
The analytic normalization and functional equation are in lines 192–199.

* `IsHasseWeilLFunction W L` says that `L` is the entire continuation of the Hasse–Weil series
  of `W`.
* `HasPositiveRootNumber W` says that the root number `w(W)` is `+1`. It is read off the
  functional equation of §2.1.2.
* `RootNumberPeriodicFor E` is the periodicity of `d ↦ w(E^{(d)})` quoted in §2.2.1. It is a
  hypothesis of both main theorems and is not proved in this library.
* `BothRootNumbersPositive` and `positiveSignTwistsUpTo` describe the family `𝒟⁺⁺(X)`.
* `CentralProductNonzero E₁ E₂ d` says that `L(E₁^{(d)}, 1) L(E₂^{(d)}, 1) ≠ 0`.
-/

@[expose] public section

namespace Diaconu.Rational

/-- `L` is the entire continuation of the arithmetic Hasse–Weil series of `W`: it is holomorphic
on all of ℂ and is the sum of the Dirichlet series `∑ aₙ n⁻ˢ` wherever `Re s > 2`. There is at
most one such function (`IsHasseWeilLFunction.unique`). -/
def IsHasseWeilLFunction (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

/-- `HasPositiveRootNumber W` says that the root number of `W` is `+1`: the completed
Hasse–Weil function has the plus sign in its functional equation.

The definition asks for a positive integer `N`, the continuation `L`, and an entire function
`Λ` with `Λ(s) = N^{s/2} (2π)^{-s} Γ(s) L(s)` for `Re s > 2` and `Λ(2 - s) = Λ(s)` for all `s`.
This is equation (2.1) of the manuscript with sign `+1`. The gamma-factor formula is imposed in
the half-plane of convergence and the symmetry on the entire continuation.

Mathlib has no conductor yet, so the scale `N` is not required to be the conductor. Nothing is
lost. Whenever `W` satisfies a functional equation of this shape, with any positive scale and a
sign `ε = ±1`, the predicate holds exactly when `ε = 1`
(`hasPositiveRootNumber_iff_of_functionalEquation`, in `FunctionalEquation.lean`). -/
def HasPositiveRootNumber (W : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ IsHasseWeilLFunction W L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

/-- **Hypothesis of both main theorems (§2.2.1), for one curve.** There is a period `P ≥ 1` such
that for square-free `d`, `d'` of the same sign with `d ≡ d' (mod P)`, the twists `E^{(d)}` and
`E^{(d')}` have root number `+1` together or not at all. This is the consequence of §2.2.1 used
in Lemma 3.1.1.

The source is Cowland Kellock–Dokchitser, Theorem 2.13(i). It gives a period dividing `4 N_E²`
and imposes no coprimality between `d` and the conductor `N_E`. The statement is not proved in
this library. `IsRootNumberPeriod E P` in `Progression.lean` is the same condition for a given
period `P`. -/
def RootNumberPeriodicFor (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))

/-- The same twist parameter gives both curves root number `+1`. The existence of one such
parameter is the hypothesis on `d₀` in Theorems 1.2.2 and 1.2.3. -/
def BothRootNumbersPositive (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  HasPositiveRootNumber (quadraticTwist E₁ d) ∧ HasPositiveRootNumber (quadraticTwist E₂ d)

/-- The manuscript's `𝒟⁺⁺(X)`: the `d ∈ 𝒟(X)`, of either sign, at which both curves have root
number `+1`. Its cardinality is the denominator of the density in both main theorems. -/
noncomputable def positiveSignTwistsUpTo (E₁ E₂ : RationalEllipticCurve) (X : ℝ) :
    Finset TwistParameter := by
  classical
  exact (twistsUpTo X).filter (BothRootNumbersPositive E₁ E₂)

/-- `L(E₁^{(d)}, 1) · L(E₂^{(d)}, 1) ≠ 0`: both twisted `L`-functions have entire continuations,
and the product of their values at the arithmetic centre `s = 1` is nonzero. The continuations
are unique, so the choice of witnesses does not matter. -/
def CentralProductNonzero (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist E₁ d) L₁ ∧
    IsHasseWeilLFunction (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0

end Diaconu.Rational
