module

public import Diaconu.Rational.PairDefinitions
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Theorem 1.1.6 over ℚ

Geometric hypotheses of `thm:unconditional` in `paper/rational-twists.tex`, lines 105–107.
The two geometric alternatives are described in §2.1.1.
-/

@[expose] public section

namespace Diaconu.Rational

local notation "ℚbar" => AlgebraicClosure ℚ

open WeierstrassCurve.Projective in
/-- At each geometric point, three homogeneous polynomials of the same degree give projective
coordinates for the map on their common domain of definition. This includes the point at infinity. -/
def IsRegularOnGeometricCurve (W : WeierstrassCurve.Projective ℚbar)
    (φ : W.Point → W.Point) : Prop :=
  ∀ P : Fin 3 → ℚbar, W.Nonsingular P →
    ∃ (degree : ℕ) (H : Fin 3 → MvPolynomial (Fin 3) ℚbar),
      (∀ i, (H i).IsHomogeneous degree) ∧ (∃ i, MvPolynomial.eval P (H i) ≠ 0) ∧
      ∀ (Q : Fin 3 → ℚbar) (hQ : W.Nonsingular Q), (∃ i, MvPolynomial.eval Q (H i) ≠ 0) →
        (φ (.mk (point := ⟦Q⟧) hQ)).point = ⟦fun i ↦ MvPolynomial.eval Q (H i)⟧

/-- The geometric endomorphism ring contains a map distinct from every integer multiplication. -/
def HasComplexMultiplication (E : RationalEllipticCurve) : Prop :=
  let W := (E.val.baseChange ℚbar).toProjective
  ∃ φ : W.Point →+ W.Point, IsRegularOnGeometricCurve W φ ∧
    ∀ n : ℤ, ∃ P : W.Point, φ P ≠ n • P

/-- The splitting field over ℚ of the cubic of nonzero two-torsion x-coordinates is abelian. -/
def HasAbelianTwoDivisionField (E : RationalEllipticCurve) : Prop :=
  IsAbelianGalois ℚ E.val.twoTorsionPolynomial.toPoly.SplittingField

end Diaconu.Rational
