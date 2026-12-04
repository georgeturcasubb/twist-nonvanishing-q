module

public import Diaconu.Rational.UnconditionalDefinitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
import Mathlib.Algebra.Polynomial.Splits

/-!
# The tiling-number curve and congruent triangular dissections (§6.5)

At lines 478–483 the paper fixes one curve and uses ordinary positive
square-free parameters. It defines tilings by Euclidean dissections.
The equivalence to positive Mordell–Weil rank is a separate cited input.
-/

@[expose] public section

namespace Diaconu.Rational

open Classical

/-- The elliptic curve `y² = x(x−1)(x+3)` of Corollary 6.5.2. -/
def tilingCurve : RationalEllipticCurve :=
  ⟨⟨0, 2, 0, -3, 0⟩, by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

open Polynomial in
/-- The two-division field is rational since all three roots are rational. -/
theorem hasAbelianTwoDivisionField_tilingCurve : HasAbelianTwoDivisionField tilingCurve := by
  apply IsAbelianGalois.of_algHom (M := ℚ)
  apply SplittingField.lift
  -- The roots 0, 1 and −3 account for all three nonzero two-torsion x-coordinates.
  have h : tilingCurve.val.twoTorsionPolynomial.toPoly =
      C 4 * (X * (X - C 1) * (X + C 3)) := by
    apply Polynomial.funext
    intro x
    simp [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, tilingCurve]
    ring
  rw [h]
  exact (((Splits.X.mul (Splits.X_sub_C 1)).mul (Splits.X_add_C 3)).C_mul 4).map _

/-- The denominator in §6.5 consists only of positive square-free parameters. -/
noncomputable def positiveParametersUpTo (X : ℝ) : Finset TwistParameter :=
  (twistsUpTo X).filter (fun d ↦ 0 < d.val)

/-- The five residue classes for simultaneous positive signs on positive parameters. -/
def tilingResidue (d : TwistParameter) : Prop :=
  d.val.natAbs % 24 ∈ ({1, 2, 3, 7, 14} : Finset ℕ)

/-- Some nondegenerate equilateral triangle in the Euclidean plane is a union of
`d k²` congruent triangles with pairwise disjoint interiors, for a positive `k`. -/
def IsTilingNumber (d : TwistParameter) : Prop :=
  let V := EuclideanSpace ℝ (Fin 2)
  0 < d.val ∧ ∃ (k : ℕ) (_ : 0 < k) (outer tile : Affine.Simplex ℝ V 2)
      (move : Fin (d.val.natAbs * k ^ 2) → V ≃ᵢ V),
    outer.Equilateral ∧
    (⋃ i, move i '' tile.closedInterior) = outer.closedInterior ∧
    Pairwise fun i j ↦ Disjoint (interior (move i '' tile.closedInterior))
      (interior (move j '' tile.closedInterior))

end Diaconu.Rational
