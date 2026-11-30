module

public import Diaconu.Rational.Goldfeld
import Mathlib.Tactic.Ring

/-!
# Quadratic twists indexed by all nonzero integers

Smith's Theorem 1.1 counts every signed integer parameter with `0 < |d| ≤ H`.
The short Weierstrass equation makes sense for square multiples as well.
-/

@[expose] public section

namespace Diaconu.Rational

/-- The twist by a nonzero signed integer, with coefficients `d²A` and `d³B`
when the short model of `E` has coefficients `A` and `B`. -/
noncomputable def integerQuadraticTwist (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) : RationalEllipticCurve := by
  let W := E.val.toShortNF • E.val
  let t : ℚ := d.val
  let T : WeierstrassCurve ℚ := ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩
  have hΔ : T.Δ = t ^ 6 * W.Δ := by
    rw [WeierstrassCurve.Δ_of_isShortNF W]
    simp only [T, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have ht : t ≠ 0 := by
    change (d.val : ℚ) ≠ 0
    exact_mod_cast d.property
  have : E.val.IsElliptic := E.property
  refine ⟨T, ?_⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
  exact mul_ne_zero (pow_ne_zero 6 ht) W.isUnit_Δ.ne_zero

/-- Every nonzero integer twist is nonsingular. -/
theorem integerQuadraticTwist_Δ_ne_zero (E : RationalEllipticCurve) (d : {z : ℤ // z ≠ 0}) :
    (integerQuadraticTwist E d).val.Δ ≠ 0 :=
  ((WeierstrassCurve.isElliptic_iff _).mp (integerQuadraticTwist E d).property).ne_zero

/-- Restricting Smith's integer-indexed family to the manuscript's signed square-free
parameters gives the same Weierstrass equation at each parameter. -/
@[simp] theorem integerQuadraticTwist_val_of_squarefree (E : RationalEllipticCurve)
    (d : TwistParameter) :
    (integerQuadraticTwist E ⟨d.val, d.property.1⟩).val = quadraticTwist E d := rfl

end Diaconu.Rational
