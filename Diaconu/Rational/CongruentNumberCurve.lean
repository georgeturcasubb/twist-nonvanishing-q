module

public import Diaconu.Rational.UnconditionalDefinitions
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The rational elliptic curve `y² = x³ - x` -/

@[expose] public section

namespace Diaconu.Rational

/-- The congruent-number curve for the parameter 1 has discriminant 64. -/
def congruentNumberCurve : RationalEllipticCurve :=
  ⟨⟨0, 0, 0, -1, 0⟩, by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

open Polynomial in
/-- The three nonzero two-torsion points have rational x-coordinates `0, 1, -1`. -/
theorem congruentNumberCurve_twoTorsionPolynomial_splits :
    congruentNumberCurve.val.twoTorsionPolynomial.toPoly.Splits := by
  have h : congruentNumberCurve.val.twoTorsionPolynomial.toPoly =
      C 4 * (X * (X - C 1) * (X + C 1)) := by
    apply Polynomial.funext
    intro x
    simp [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, congruentNumberCurve]
    ring
  rw [h]
  exact ((Splits.X.mul (Splits.X_sub_C 1)).mul (Splits.X_add_C 1)).C_mul 4

open Polynomial in
/-- The two-division field of `y² = x³ - x` is abelian because its cubic splits over ℚ. -/
theorem hasAbelianTwoDivisionField_congruentNumberCurve :
    HasAbelianTwoDivisionField congruentNumberCurve := by
  apply IsAbelianGalois.of_algHom (M := ℚ)
  apply SplittingField.lift
  exact congruentNumberCurve_twoTorsionPolynomial_splits.map _

end Diaconu.Rational
