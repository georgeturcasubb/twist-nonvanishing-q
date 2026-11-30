module

public import Diaconu.Rational.PairDefinitions
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The two geometric hypotheses of Theorem 1.1.6 over ℚ

Geometric hypotheses of `thm:unconditional` in `paper/rational-twists.tex`, lines 105–107.
The two geometric alternatives are described in §2.1.1.

Each curve in Theorem 1.1.6 has complex multiplication or abelian two-division field. Mathlib
does not yet have either notion for elliptic curves over ℚ, so both are defined here, directly
from the Weierstrass equation:

* `HasComplexMultiplication E`: over `ℚ̄` the curve has a regular map to itself that respects the
  group law and is not multiplication by an integer.
* `HasAbelianTwoDivisionField E`: the splitting field over ℚ of the two-torsion cubic is an
  abelian extension of ℚ.

The curve `y² = x³ - x` satisfies both (`CMExample.lean`, `CongruentNumberCurve.lean`), and both
are invariant under quadratic twist (`ComplexMultiplication.lean`, `TwoDivisionField.lean`).
-/

@[expose] public section

namespace Diaconu.Rational

local notation "ℚbar" => AlgebraicClosure ℚ

open WeierstrassCurve.Projective in
/-- The map `φ` of the projective curve to itself is regular. At each geometric point, three
homogeneous polynomials of the same degree give projective coordinates for the map on their
common domain of definition. This includes the point at infinity.

In detail: for every point `P` there are homogeneous polynomials `H₀, H₁, H₂` of one degree, not
all vanishing at `P`, such that `φ(Q) = [H₀(Q) : H₁(Q) : H₂(Q)]` at every point `Q` of the curve
where they do not all vanish. This is the usual definition of a morphism of projective curves. -/
def IsRegularOnGeometricCurve (W : WeierstrassCurve.Projective ℚbar)
    (φ : W.Point → W.Point) : Prop :=
  ∀ P : Fin 3 → ℚbar, W.Nonsingular P →
    ∃ (degree : ℕ) (H : Fin 3 → MvPolynomial (Fin 3) ℚbar),
      (∀ i, (H i).IsHomogeneous degree) ∧ (∃ i, MvPolynomial.eval P (H i) ≠ 0) ∧
      ∀ (Q : Fin 3 → ℚbar) (hQ : W.Nonsingular Q), (∃ i, MvPolynomial.eval Q (H i) ≠ 0) →
        (φ (.mk (point := ⟦Q⟧) hQ)).point = ⟦fun i ↦ MvPolynomial.eval Q (H i)⟧

/-- `E` has complex multiplication: the geometric endomorphism ring contains a map distinct from
every integer multiplication. Concretely, over `ℚ̄` there is a regular group homomorphism `φ`
from the curve to itself such that, for every integer `n`, some point `P` has `φ(P) ≠ nP`. -/
def HasComplexMultiplication (E : RationalEllipticCurve) : Prop :=
  let W := (E.val.baseChange ℚbar).toProjective
  ∃ φ : W.Point →+ W.Point, IsRegularOnGeometricCurve W φ ∧
    ∀ n : ℤ, ∃ P : W.Point, φ P ≠ n • P

/-- `E` has abelian two-division field: the splitting field over ℚ of the cubic of nonzero
two-torsion x-coordinates is abelian. The cubic is `4x³ + b₂x² + 2b₄x + b₆`. On a general
Weierstrass equation the point of order two with x-coordinate `x` has y-coordinate
`-(a₁x + a₃)/2`, so this splitting field is the full two-division field `ℚ(E[2])`. -/
def HasAbelianTwoDivisionField (E : RationalEllipticCurve) : Prop :=
  IsAbelianGalois ℚ E.val.twoTorsionPolynomial.toPoly.SplittingField

end Diaconu.Rational
