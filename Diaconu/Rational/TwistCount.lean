module

public import Diaconu.Rational.Goldfeld

/-! # Counting signed integers and square-free parameters up to a real cutoff -/

public section

namespace Diaconu.Rational

open scoped Classical

/-- Nonzero signed parameters with absolute value at most the real cutoff. -/
@[expose] noncomputable def nonzeroIntegersUpTo (X : ℝ) : Finset {z : ℤ // z ≠ 0} :=
  (Finset.Icc (-⌊X⌋) ⌊X⌋).subtype _

/-- Removing zero from the symmetric integer interval leaves at most `2X` terms. -/
theorem card_nonzeroIntegersUpTo_le {X : ℝ} (hX : 0 ≤ X) :
    ((nonzeroIntegersUpTo X).card : ℝ) ≤ 2 * X := by
  let I := Finset.Icc (-⌊X⌋) ⌊X⌋
  have hf := Int.floor_nonneg.mpr hX
  have hzero : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, hf⟩
  have hI : (I.card : ℤ) = 2 * ⌊X⌋ + 1 := by
    dsimp [I]
    rw [Int.card_Icc_of_le (a := -⌊X⌋) (b := ⌊X⌋) (by omega)]
    omega
  have heq : (nonzeroIntegersUpTo X).card = (I.erase 0).card := by
    rw [nonzeroIntegersUpTo, Finset.card_subtype]
    congr 1
    ext d
    simp [I, and_comm]
  have herase := Finset.card_erase_add_one hzero
  calc
    ((nonzeroIntegersUpTo X).card : ℝ) = 2 * (⌊X⌋ : ℝ) := by
      exact_mod_cast (show ((nonzeroIntegersUpTo X).card : ℤ) = 2 * ⌊X⌋ by omega)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Int.floor_le _) (by norm_num)

/-- Forgetting square-freeness preserves the signed parameter and the real cutoff. -/
theorem card_twistsUpTo_le_two_mul {X : ℝ} (hX : 0 ≤ X) :
    ((twistsUpTo X).card : ℝ) ≤ 2 * X := by
  have hsub : (twistsUpTo X).card ≤ (nonzeroIntegersUpTo X).card := by
    apply Finset.card_le_card_of_injOn (fun d : TwistParameter ↦ (⟨d.val, d.property.1⟩ : {z : ℤ // z ≠ 0}))
    · intro d hd
      simpa only [Finset.mem_coe, twistsUpTo, nonzeroIntegersUpTo, Finset.mem_subtype] using hd
    · intro d _ e _ h
      exact Subtype.ext (congrArg (fun z : {z : ℤ // z ≠ 0} ↦ z.val) h)
  exact (Nat.cast_le.mpr hsub).trans (card_nonzeroIntegersUpTo_le hX)

end Diaconu.Rational
