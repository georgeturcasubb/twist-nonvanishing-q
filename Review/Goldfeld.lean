module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Int.Interval

/-!
# The external density statement over the rationals

Proposed translation of §1.1.4 of the rational-twists manuscript, for review.
The definitions below express the hypothesis. They provide no proof of it.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- A nonsingular Weierstrass equation over the rationals. -/
abbrev RationalEllipticCurve := {W : WeierstrassCurve ℚ // W.IsElliptic}

/-- Signed square-free twist parameters, including both units. -/
abbrev TwistParameter := {d : ℤ // d ≠ 0 ∧ Squarefree d}

/-- The manuscript's finite family `𝒟(X)`, ordered by absolute value. -/
noncomputable def twistsUpTo (X : ℝ) : Finset TwistParameter := by
  classical
  exact (Finset.Icc (-⌊X⌋) ⌊X⌋).subtype _

/-- In the short model `y² = x³ + Ax + B`, the twist has coefficients
`d²A` and `d³B`. The conversion to short form takes place over ℚ. -/
noncomputable def quadraticTwist (E : RationalEllipticCurve) (d : TwistParameter) :
    WeierstrassCurve ℚ :=
  let W := E.val.toShortNF • E.val
  let t : ℚ := (d.val : ℚ)
  ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩

/-- The entire continuation of the arithmetic Hasse–Weil Dirichlet series
has order `j` at 1. Agreement by actual convergence on the open half-plane
`2 < re(s)` specifies the continuation uniquely by the identity theorem. -/
def HasAnalyticRank (W : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)) ∧
    analyticOrderAt L (1 : ℂ) = j

/-- The rank-zero and rank-one density claims for a single curve. -/
def GoldfeldDensityFor (E : RationalEllipticCurve) : Prop := by
  classical
  exact ∀ j : Fin 2,
    Tendsto (fun X : ℝ ↦
      let D := twistsUpTo X
      ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) j.val).card : ℝ) / D.card)
      atTop (𝓝 (1 / 2 : ℝ))

/-- The density assertion of OpenAI, Theorem 1.2 (7 October 2026),
as quoted in §1.1.4. The general pair theorem needs only the two instances
at its chosen curves. -/
def GoldfeldAnalyticDensity : Prop :=
  ∀ E : RationalEllipticCurve, GoldfeldDensityFor E

end Diaconu.Rational
