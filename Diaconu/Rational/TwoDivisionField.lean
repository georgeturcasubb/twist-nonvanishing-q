module

public import Diaconu.Rational.IntegerTwist
public import Diaconu.Rational.UnconditionalDefinitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Abelian two-division fields of quadratic twists

The nonzero two-torsion points are determined by their x-coordinates. Passing
to short form translates those coordinates, and twisting scales them by `d`.
Both operations take place over ℚ, so the twisted two-torsion polynomial splits
over the original two-division field (§2.1.1 of the rational-twists manuscript).
-/

public section

namespace Diaconu.Rational

open Polynomial

/-- Passing to the short model translates the two-torsion cubic: the cubic of the short model is
`p(x + r)`, where `p` is the cubic of `W` and `r` is rational. -/
private theorem toShortNF_twoTorsionPolynomial (W : WeierstrassCurve ℚ) :
    (W.toShortNF • W).twoTorsionPolynomial.toPoly =
      W.twoTorsionPolynomial.toPoly.comp (X + C W.toShortNF.r) := by
  -- For a short-model x-coordinate x, the original coordinate is u²x + r.
  -- The change to short form has u = 1, leaving only the rational translation.
  have hu : W.toShortNF.u = 1 := by
    simp [WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.VariableChange.mul_def]
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_add, eval_X, eval_C, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial,
    WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, hu, inv_one, Units.val_one, one_pow, one_mul]
  ring

/-- The two-torsion cubic of the twist by `d` is `d³ p(x/d)`, where `p` is the cubic of the short
model. Its roots are the roots of `p` multiplied by `d`. -/
private theorem integerQuadraticTwist_twoTorsionPolynomial (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) :
    (integerQuadraticTwist E d).val.twoTorsionPolynomial.toPoly =
      C ((d.val : ℚ) ^ 3) * ((E.val.toShortNF • E.val).twoTorsionPolynomial.toPoly.comp
        (C (d.val : ℚ)⁻¹ * X)) := by
  -- If the short model is y² = x³ + Ax + B, its twist replaces (A, B) by (d²A, d³B).
  -- The twisted two-torsion cubic is therefore d³ times the original cubic evaluated at x/d.
  let W := E.val.toShortNF • E.val
  let t : ℚ := d.val
  have ht : t ≠ 0 := by
    change (d.val : ℚ) ≠ 0
    exact_mod_cast d.property
  change (⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩ : WeierstrassCurve ℚ).twoTorsionPolynomial.toPoly =
    C (t ^ 3) * W.twoTorsionPolynomial.toPoly.comp (C t⁻¹ * X)
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_comp, eval_X, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
  rw [W.b₂_of_isShortNF, W.b₄_of_isShortNF, W.b₆_of_isShortNF]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  field_simp
  ring

/-- An abelian two-division field stays abelian after twisting by a nonzero signed integer. -/
theorem hasAbelianTwoDivisionField_integerQuadraticTwist (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) (h : HasAbelianTwoDivisionField E) :
    HasAbelianTwoDivisionField (integerQuadraticTwist E d) := by
  let L := E.val.twoTorsionPolynomial.toPoly.SplittingField
  let i := algebraMap ℚ L
  have : IsAbelianGalois ℚ L := h
  -- The inclusion into the original splitting field suffices because every
  -- intermediate extension of an abelian Galois extension is abelian.
  apply IsAbelianGalois.of_algHom (M := L)
  apply SplittingField.lift
  change (((integerQuadraticTwist E d).val.twoTorsionPolynomial.toPoly).map i).Splits
  rw [integerQuadraticTwist_twoTorsionPolynomial, toShortNF_twoTorsionPolynomial]
  simp only [Polynomial.map_mul, Polynomial.map_comp, map_C, Polynomial.map_add, map_X]
  -- Each linear factor of the original cubic stays split over L after translation
  -- and rescaling of its variable. The overall factor d³ also lies in the base field.
  apply Splits.C_mul
  apply Splits.comp_of_natDegree_le_one
  · exact (SplittingField.splits _).comp_X_add_C _
  · exact (natDegree_C_mul_le _ X).trans natDegree_X_le

/-! ## Equality of the two-division fields in §2.1.1 -/

/-- Over any field containing ℚ, the two-torsion cubic of a twist splits exactly when the
two-torsion cubic of the original curve does. -/
private theorem integerQuadraticTwist_twoTorsionPolynomial_splits_iff
    (E : RationalEllipticCurve) (d : {z : ℤ // z ≠ 0}) (K : Type*) [Field K] [Algebra ℚ K] :
    (((integerQuadraticTwist E d).val.twoTorsionPolynomial.toPoly).map (algebraMap ℚ K)).Splits ↔
      (E.val.twoTorsionPolynomial.toPoly.map (algebraMap ℚ K)).Splits := by
  have hd : (d.val : ℚ) ≠ 0 := by exact_mod_cast d.property
  have hi : algebraMap ℚ K (d.val : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hd
  -- The factor d³ is nonzero. Both substitutions are linear with nonzero slope,
  -- so a polynomial splits over K exactly when its image under the substitution splits.
  rw [integerQuadraticTwist_twoTorsionPolynomial, toShortNF_twoTorsionPolynomial]
  simp only [Polynomial.map_mul, Polynomial.map_comp, map_C, Polynomial.map_add, map_X]
  rw [map_pow, map_inv₀]
  rw [splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero 3 hi)) (Splits.C _),
    ← splits_iff_comp_splits_of_natDegree_eq_one (natDegree_C_mul_X _ (inv_ne_zero hi)),
    ← splits_iff_comp_splits_of_natDegree_eq_one (natDegree_X_add_C _)]

/-- In a common algebraic closure, a nonzero signed integer twist and the original
curve generate the same field of two-torsion x-coordinates (§2.1.1). On a general
Weierstrass equation the corresponding y-coordinate is −(a₁x + a₃)/2. -/
theorem twoDivisionField_integerQuadraticTwist_eq (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) :
    IntermediateField.adjoin ℚ
        ((integerQuadraticTwist E d).val.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure ℚ)) =
      IntermediateField.adjoin ℚ (E.val.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure ℚ)) := by
  -- Compare the subfields that contain each set of roots. Containing every root
  -- is equivalent to splitting the cubic, and the two cubics split over the same fields.
  refine eq_of_forall_ge_iff fun F ↦ ?_
  have h (p : ℚ[X]) : IntermediateField.adjoin ℚ (p.rootSet (AlgebraicClosure ℚ)) ≤ F ↔
      (p.map (algebraMap ℚ F)).Splits := by
    rw [IntermediateField.adjoin_le_iff, Set.subset_def,
      IntermediateField.splits_iff_mem (IsAlgClosed.splits _)]
    rfl
  rw [h, h]
  exact integerQuadraticTwist_twoTorsionPolynomial_splits_iff E d F

/-- Having an abelian two-division field is invariant under every nonzero
signed integer twist (§2.1.1). -/
theorem hasAbelianTwoDivisionField_integerQuadraticTwist_iff (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) :
    HasAbelianTwoDivisionField (integerQuadraticTwist E d) ↔ HasAbelianTwoDivisionField E := by
  refine ⟨?_, hasAbelianTwoDivisionField_integerQuadraticTwist E d⟩
  intro h
  -- In the reverse direction, embed the original splitting field into the twist's.
  let L := (integerQuadraticTwist E d).val.twoTorsionPolynomial.toPoly.SplittingField
  have : IsAbelianGalois ℚ L := h
  apply IsAbelianGalois.of_algHom (M := L)
  apply SplittingField.lift
  exact (integerQuadraticTwist_twoTorsionPolynomial_splits_iff E d L).mp (SplittingField.splits _)

end Diaconu.Rational
