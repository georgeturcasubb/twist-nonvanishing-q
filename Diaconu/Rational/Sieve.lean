module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Diaconu.Rational.SieveSum

/-!
# Square-free integers in the progression 1 modulo M

Lemma 3.2.1 of the rational-twists manuscript counts the progression up to `Y`
and subtracts an upper bound for its members divisible by a prime square.
Each excluded member is divisible by `p²` for some prime `p ≤ √Y`. Summing the
upper bounds over all integers from 2 to `⌊√Y⌋` therefore covers all exclusions.
-/

public section

namespace Diaconu.Rational

open Finset

/-- In `[1,K]` the count of one residue class modulo `r` is a difference of two
ceilings. Rounding the endpoints costs at most one element above `K/r`. -/
private theorem residueClass_card_le (K v : ℕ) {r : ℕ} (hr : 0 < r) :
    (((Icc 1 K).filter (fun x ↦ x ≡ v [MOD r])).card : ℝ) ≤ K / (r : ℝ) + 1 := by
  have hc := Nat.Ico_filter_modEq_card 1 (K + 1) hr v
  rw [Ico_add_one_right_eq_Icc] at hc
  have hq : (((Icc 1 K).filter (fun x ↦ x ≡ v [MOD r])).card : ℚ) ≤ K / (r : ℚ) + 1 := by
    have hc' := congrArg (Int.cast : ℤ → ℚ) hc
    push_cast at hc'
    rw [hc', max_le_iff]
    refine ⟨?_, by positivity⟩
    have hu := Int.ceil_lt_add_one ((K + 1 - v) / (r : ℚ))
    have hl := Int.le_ceil ((1 - v) / (r : ℚ))
    have hdiff : ((K : ℚ) + 1 - v) / r - (1 - (v : ℚ)) / r = K / (r : ℚ) := by ring
    linarith only [hu, hl, hdiff]
  simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr hq

/-- For the class of 1, the lower endpoint is itself in the progression.
The count up to `K` is `⌈K/M⌉`, hence at least `K/M`. -/
private theorem le_progression_card (K : ℕ) {M : ℕ} (hM : 0 < M) :
    K / (M : ℝ) ≤ (((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M])).card : ℝ) := by
  have hc := Nat.Ico_filter_modEq_card 1 (K + 1) hM 1
  rw [Ico_add_one_right_eq_Icc] at hc
  have hq : K / (M : ℚ) ≤ (((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M])).card : ℚ) := by
    have hc' := congrArg (Int.cast : ℤ → ℚ) hc
    push_cast at hc'
    simp only [add_sub_cancel_right, sub_self, zero_div, Int.ceil_zero, Int.cast_zero, sub_zero] at hc'
    rw [hc']
    exact (Int.le_ceil _).trans (le_max_left _ _)
  simpa only [Rat.cast_natCast, Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr hq

/-- For a fixed `p`, the members of the progression `1 mod M` up to `K` that are divisible by `p²`
number at most `K/(Mp²) + 1`. When `p` is prime to `M` they form one residue class modulo
`Mp²` (Chinese remainder theorem). Otherwise there are none. -/
private theorem squareDivisor_class_card_le (K : ℕ) {M p : ℕ} (hM : 0 < M) (hp : 0 < p) :
    (((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)).card : ℝ)
      ≤ K / ((M : ℝ) * (p : ℝ) ^ 2) + 1 := by
  -- The simultaneous congruences give one residue class when coprime and none otherwise.
  by_cases hco : M.Coprime (p ^ 2)
  · let v := Nat.chineseRemainder hco 1 0
    have hsub : ((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)) ⊆
        (Icc 1 K).filter (fun x ↦ x ≡ v.val [MOD M * p ^ 2]) := by
      intro x hx
      obtain ⟨hxI, hxM, hxp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxI, Nat.chineseRemainder_modEq_unique hco hxM
        (Nat.modEq_zero_iff_dvd.mpr hxp)⟩
    calc
      _ ≤ (((Icc 1 K).filter (fun x ↦ x ≡ v.val [MOD M * p ^ 2])).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ _ := by simpa using residueClass_card_le K v.val (Nat.mul_pos hM (pow_pos hp 2))
  · have hempty : ((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_, hxM, a, rfl⟩ := mem_filter.mp hx
      exact hco (Nat.coprime_of_mul_modEq_one a hxM).symm
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- A member of the progression up to `Y` that is not square-free is divisible by `p²` for some
prime `p ≤ √Y`. So the excluded members are covered by the classes of the previous lemma with
`2 ≤ p ≤ ⌊√Y⌋`. -/
private theorem nonSquarefree_card_le_sum (M : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ((Icc 1 ⌊Y⌋₊).filter (fun x ↦ x ≡ 1 [MOD M] ∧ ¬Squarefree x)).card ≤
      ∑ p ∈ Icc 2 ⌊Real.sqrt Y⌋₊,
        ((Icc 1 ⌊Y⌋₊).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)).card := by
  let B (p : ℕ) := (Icc 1 ⌊Y⌋₊).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)
  apply le_trans (b := ((Icc 2 ⌊Real.sqrt Y⌋₊).biUnion B).card) _ card_biUnion_le
  apply card_le_card
  intro x hx
  obtain ⟨hxI, hxM, hbad⟩ := mem_filter.mp hx
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p, hp, hd⟩ := hbad
  have hpSq : (p : ℝ) ^ 2 ≤ Y := by
    have hpn : p ^ 2 ≤ ⌊Y⌋₊ := by
      rw [pow_two]
      exact (Nat.le_of_dvd (mem_Icc.mp hxI).1 hd).trans (mem_Icc.mp hxI).2
    exact (by exact_mod_cast hpn : (p : ℝ) ^ 2 ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le hY)
  have hpR := Real.le_sqrt_of_sq_le hpSq
  exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, Nat.le_floor hpR⟩,
    mem_filter.mpr ⟨hxI, hxM, by simpa only [pow_two] using hd⟩⟩

/-- Lemma 3.2.1 bounds the number of square-free members of the progression
`1 mod M` up to a real cutoff. -/
theorem squarefree_progression_lower_bound (M : ℕ) (hM : 0 < M) (Y : ℝ) (hY : 1 ≤ Y) :
    Y / (4 * M) - Real.sqrt Y - 1 ≤
      (((Icc 1 ⌊Y⌋₊).filter (fun m : ℕ ↦ Squarefree m ∧ m ≡ 1 [MOD M])).card : ℝ) := by
  let K := ⌊Y⌋₊
  let R := ⌊Real.sqrt Y⌋₊
  let S := Icc 2 R
  let B (p : ℕ) := (Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ p ^ 2 ∣ x)
  let A := (Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M])
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hY' : 0 ≤ Y := zero_le_one.trans hY
  have hK : (K : ℝ) ≤ Y := Nat.floor_le hY'
  have hA : Y / M - 1 ≤ (A.card : ℝ) := by
    refine le_trans ?_ (le_progression_card K hM)
    apply (le_div_iff₀ hM').mpr
    rw [sub_mul, div_mul_cancel₀ _ hM'.ne', one_mul]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [Nat.lt_floor_add_one Y, hM1]
  -- Every excluded integer has a prime square divisor at most Y.
  have hbad : (((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ ¬Squarefree x)).card : ℝ) ≤
      ∑ p ∈ S, ((B p).card : ℝ) := by
    exact_mod_cast nonSquarefree_card_le_sum M hY'
  have hterm (p : ℕ) (hp : p ∈ S) :
      ((B p).card : ℝ) ≤ Y / M * (1 / (p : ℝ) ^ 2) + 1 := by
    have hpPos : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hp).1
    refine (squareDivisor_class_card_le K hM hpPos).trans ?_
    have hle : (K : ℝ) / ((M : ℝ) * (p : ℝ) ^ 2) ≤ Y / ((M : ℝ) * (p : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hK (by positivity)
    rw [one_div, ← div_eq_mul_inv, div_div]
    exact add_le_add_left hle 1
  have hScard : (S.card : ℝ) ≤ Real.sqrt Y := by
    have hc : S.card ≤ R := by simp [S, Nat.card_Icc]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  -- Summing the main terms costs at most (3/4)(Y/M). Each class also costs at most
  -- one endpoint error, and the number of classes under consideration is at most √Y.
  have hsum : (∑ p ∈ S, ((B p).card : ℝ)) ≤ Y / M * (3 / 4) + Real.sqrt Y := by
    calc
      _ ≤ ∑ p ∈ S, (Y / M * (1 / (p : ℝ) ^ 2) + 1) := sum_le_sum hterm
      _ = Y / M * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + S.card := by
        rw [sum_add_distrib, ← mul_sum]
        simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le R) (by positivity)) hScard
  have hpart := card_filter_add_card_filter_not (s := A) Squarefree
  have hparts : (((Icc 1 K).filter (fun x ↦ Squarefree x ∧ x ≡ 1 [MOD M])).card : ℝ) +
      (((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ ¬Squarefree x)).card : ℝ) = A.card := by
    exact_mod_cast (by simpa only [A, filter_filter, and_comm] using hpart :
      ((Icc 1 K).filter (fun x ↦ Squarefree x ∧ x ≡ 1 [MOD M])).card +
      ((Icc 1 K).filter (fun x ↦ x ≡ 1 [MOD M] ∧ ¬Squarefree x)).card = A.card)
  change Y / (4 * M) - Real.sqrt Y - 1 ≤
    (((Icc 1 K).filter (fun x ↦ Squarefree x ∧ x ≡ 1 [MOD M])).card : ℝ)
  rw [mul_comm (4 : ℝ), ← div_div]
  linarith only [hparts, hA, hbad, hsum]

end Diaconu.Rational
