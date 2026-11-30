module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Int.Interval

/-!
# The basic objects, and the announced density statement (§§1.1.2–1.1.4)

This file fixes the vocabulary used everywhere else in the library:

* `RationalEllipticCurve` is an elliptic curve over ℚ, given by a Weierstrass equation;
* `TwistParameter` is a nonzero square-free integer `d` of either sign (`1` and `-1` included);
* `twistsUpTo X` is the finite family `𝒟(X)` of square-free `d` with `0 < |d| ≤ X` (§1.1.2);
* `quadraticTwist E d` is the quadratic twist `E^{(d)}`;
* `HasAnalyticRank W j` says that the Hasse–Weil `L`-function of `W` vanishes to order exactly
  `j` at the central point `s = 1`.

It then states, as the proposition `GoldfeldDensityFor E`, the density theorem announced by
OpenAI and quoted in §1.1.4 of the rational-twists manuscript.

Nothing is proved or assumed in this file. `GoldfeldDensityFor E₁` and `GoldfeldDensityFor E₂`
are hypotheses of Theorem 1.1.5 (see `Diaconu/Rational/Pair.lean`). The manuscript prints the
statement of §1.1.4 in red, as a result it has not verified.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- An elliptic curve over ℚ: a Weierstrass equation with rational coefficients, together with a
proof that it is nonsingular. There is no restriction on reduction type, torsion, isogenies or
complex multiplication. -/
abbrev RationalEllipticCurve := {W : WeierstrassCurve ℚ // W.IsElliptic}

/-- A twist parameter: a nonzero square-free integer, positive or negative. Both units `1` and
`-1` are allowed, as in §1.3 of the manuscript, and `1` gives the trivial twist. -/
abbrev TwistParameter := {d : ℤ // d ≠ 0 ∧ Squarefree d}

/-- The manuscript's finite family `𝒟(X)`: the twist parameters `d` with `|d| ≤ X`, of both
signs. It is written as the square-free integers in the interval from `-⌊X⌋` to `⌊X⌋`. The lemma
`mem_twistsUpTo` confirms that membership means `|d| ≤ X`. -/
noncomputable def twistsUpTo (X : ℝ) : Finset TwistParameter := by
  classical
  exact (Finset.Icc (-⌊X⌋) ⌊X⌋).subtype _

/-- The quadratic twist `E^{(d)}`. A change of variables over ℚ first puts `E` in the short form
`y² = x³ + Ax + B`. The twist is then `y² = x³ + d²A x + d³B`. This is the manuscript's equation
`d y² = x³ + Ax + B` after the substitution `(x, y) ↦ (dx, d²y)`, and it is the model Smith uses.
Over a field containing a square root of `d` it is isomorphic to `E`
(`quadraticTwist_baseChange`). -/
noncomputable def quadraticTwist (E : RationalEllipticCurve) (d : TwistParameter) :
    WeierstrassCurve ℚ :=
  let W := E.val.toShortNF • E.val
  let t : ℚ := (d.val : ℚ)
  ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩

/-- `HasAnalyticRank W j` says that the Hasse–Weil `L`-function of `W` has an entire continuation
whose order of vanishing at the central point `s = 1` is exactly `j`. Order zero means a nonzero
central value.

Mathlib supplies the Dirichlet coefficients `W.LFunction` (arithmetic normalization, centre at
`s = 1`) but not the analytic continuation. So the definition asks for the continuation `L`
explicitly: an entire function that is the sum of the Dirichlet series wherever `Re s > 2`. By
the identity theorem there is at most one such function (`IsHasseWeilLFunction.unique`), so the
order at `1` does not depend on a choice (`HasAnalyticRank.unique`). -/
def HasAnalyticRank (W : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)) ∧
    analyticOrderAt L (1 : ℂ) = j

/-- **Hypothesis of Theorem 1.1.5 (§1.1.4), for one curve.** For `j = 0` and for `j = 1`, the
proportion of `d ∈ 𝒟(X)` for which `E^{(d)}` has analytic rank `j` tends to `1/2` as `X → ∞`.
Positive and negative `d` are counted together, ordered by `|d|`.

This is the announced Theorem 1.2 of OpenAI (manuscript of 7 October 2026) for the curve `E`.
It is not proved in this library. -/
def GoldfeldDensityFor (E : RationalEllipticCurve) : Prop := by
  classical
  exact ∀ j : Fin 2,
    Tendsto (fun X : ℝ ↦
      let D := twistsUpTo X
      ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) j.val).card : ℝ) / D.card)
      atTop (𝓝 (1 / 2 : ℝ))

/-- The density assertion of OpenAI, Theorem 1.2 (7 October 2026), as quoted in §1.1.4: the
statement `GoldfeldDensityFor E` for every elliptic curve `E` over ℚ. Theorem 1.1.5 needs only
the two instances at its chosen curves, so this global form is recorded but not used. -/
def GoldfeldAnalyticDensity : Prop :=
  ∀ E : RationalEllipticCurve, GoldfeldDensityFor E

end Diaconu.Rational
