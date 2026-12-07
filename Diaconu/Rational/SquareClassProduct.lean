module

public import Diaconu.Rational.SquareClass
import Diaconu.Rational.Analytic
import Mathlib.Data.Rat.Squarefree

/-!
# Multiplication on signed square-free parameters (§6.4)

The proof of Corollary 6.4.1(iii) pulls back single-curve exceptional sets along
multiplication by a fixed rational square class. The map is an involution
on the canonical representatives and enlarges heights by at most a constant.
These two facts give the required count without a density assumption on
the twists of the new curve.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology Classical

/-- The unique signed square-free representative of a nonzero integer. -/
noncomputable def squarefreeRepresentative (z : ℤ) (hz : z ≠ 0) : TwistParameter :=
  (existsUnique_twistParameter (Units.mk0 (z : ℚ) (by exact_mod_cast hz))).choose

/-- The square part removed from an integer can be taken integral. -/
theorem squarefreeRepresentative_spec (z : ℤ) (hz : z ≠ 0) :
    ∃ a : ℤ, a ≠ 0 ∧ a ^ 2 * (squarefreeRepresentative z hz).val = z := by
  obtain ⟨a, k, hk, hs⟩ := exists_sq_mul_squarefree z
  have ha : a ≠ 0 := by rintro rfl; simp_all
  let d : TwistParameter := ⟨k, hs.ne_zero, hs⟩
  let q := Units.mk0 (z : ℚ) (by exact_mod_cast hz)
  -- The square-free factor in the integer factorization is the unique rational square-class representative.
  have heq : d = squarefreeRepresentative z hz :=
    (existsUnique_twistParameter q).unique
      (show ∃ r : ℚˣ, (r : ℚ) ^ 2 * d.val = q from
        ⟨Units.mk0 (a : ℚ) (by exact_mod_cast ha), by change (a : ℚ) ^ 2 * (k : ℚ) = (z : ℚ); exact_mod_cast hk⟩)
      (existsUnique_twistParameter q).choose_spec.1
  exact ⟨a, ha, heq ▸ hk⟩

/-- Multiplication by the rational square class of `t`. -/
noncomputable def twistParameterMul (t d : TwistParameter) : TwistParameter :=
  squarefreeRepresentative (t.val * d.val) (mul_ne_zero t.property.1 d.property.1)

/-- Multiplying twice by the same square class returns the original square-free representative. -/
theorem twistParameterMul_involutive (t : TwistParameter) :
    Function.Involutive (twistParameterMul t) := by
  intro d
  let e := twistParameterMul t d
  let f := twistParameterMul t e
  obtain ⟨a, ha, h₁⟩ : ∃ a : ℤ, a ≠ 0 ∧ a ^ 2 * e.val = t.val * d.val :=
    squarefreeRepresentative_spec _ _
  obtain ⟨b, hb, h₂⟩ : ∃ b : ℤ, b ≠ 0 ∧ b ^ 2 * f.val = t.val * e.val :=
    squarefreeRepresentative_spec _ _
  -- Twice multiplying by t differs from the original parameter by a rational square.
  have hid : (a * b) ^ 2 * f.val = t.val ^ 2 * d.val := by
    linear_combination a ^ 2 * h₂ + t.val * h₁
  apply Subtype.ext
  exact Rat.sq_mul_squarefree_unique f.property.2 d.property.2 ((a * b : ℤ) : ℚ) (t.val : ℚ)
    (by exact_mod_cast mul_ne_zero ha hb) (by exact_mod_cast hid)

/-- Removing a square factor can only decrease the absolute value. -/
theorem abs_twistParameterMul_le (t d : TwistParameter) :
    |((twistParameterMul t d).val : ℝ)| ≤ |(t.val : ℝ)| * |(d.val : ℝ)| := by
  obtain ⟨a, ha, heq⟩ : ∃ a : ℤ, a ≠ 0 ∧ a ^ 2 * (twistParameterMul t d).val = t.val * d.val :=
    squarefreeRepresentative_spec _ _
  have ha' : 1 ≤ |a ^ 2| := Int.one_le_abs (pow_ne_zero 2 ha)
  have h := mul_le_mul_of_nonneg_right ha' (abs_nonneg (twistParameterMul t d).val)
  rw [one_mul, ← abs_mul, heq, abs_mul] at h
  exact_mod_cast h

/-- A fixed square class pulls back an exceptional set of size `o(X)` to
another such set. The map on representatives is injective and enlarges
the cutoff by at most the constant `|t|`. -/
theorem tendsto_exceptional_pullback (t : TwistParameter) (bad : TwistParameter → Prop)
    (hbad : Tendsto (fun X ↦ (((twistsUpTo X).filter bad).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦ bad (twistParameterMul t d))).card : ℝ) / X)
      atTop (𝓝 0) := by
  let c : ℝ := |(t.val : ℝ)|
  have hc : 0 < c := abs_pos.mpr (by exact_mod_cast t.property.1)
  -- The involution injects exceptional preimages at height X into exceptions at height |t|X.
  have hcount (X : ℝ) : ((twistsUpTo X).filter (fun d ↦ bad (twistParameterMul t d))).card ≤
      ((twistsUpTo (c * X)).filter bad).card := by
    apply Finset.card_le_card_of_injOn (twistParameterMul t) _ (twistParameterMul_involutive t).injective.injOn
    intro d hd
    obtain ⟨hX, hbad'⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨mem_twistsUpTo.mpr ((abs_twistParameterMul_le t d).trans
      (mul_le_mul_of_nonneg_left (mem_twistsUpTo.mp hX) hc.le)), hbad'⟩
  -- Evaluate the original o(X) bound at |t|X and rescale by the fixed number |t|.
  have hlim := (hbad.comp (tendsto_id.const_mul_atTop hc)).mul_const c
  apply squeeze_zero' (g := fun X ↦ (((twistsUpTo (c * X)).filter bad).card : ℝ) / (c * X) * c)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [div_mul_eq_mul_div, mul_comm c X, mul_div_mul_right _ _ hc.ne']
    rw [mul_comm X c]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount X) hX.le
  · simpa only [zero_mul, Function.comp_apply, id_eq] using hlim

end Diaconu.Rational
