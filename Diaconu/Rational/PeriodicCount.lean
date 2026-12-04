module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Densities of periodic sets of positive integers

Counting on `(0,N]` keeps multiples of a square bounded by `N/p²` without
an endpoint error. Each residue class of a positive modulus has density
the reciprocal of the modulus. These counts give the periodic part of the
square-free sieve in Corollary 6.1.1 (manuscript line 409). They use the
interval count from Mathlib.
-/

@[expose] public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- Count a property of the positive integers up to the integral cutoff. -/
noncomputable def positiveCount (P : ℕ → Prop) (N : ℕ) : ℕ :=
  ((Ioc 0 N).filter P).card

/-- Count by filtering the interval with any decidable test for the same predicate. -/
theorem positiveCount_eq (P : ℕ → Prop) (N : ℕ) [DecidablePred P] :
    positiveCount P N = ((Ioc 0 N).filter P).card := by
  unfold positiveCount
  congr 1
  ext n
  simp only [mem_filter]

/-- The density of one residue class on the positive integers. -/
theorem tendsto_positiveCount_modEq {M : ℕ} (hM : 0 < M) (a : ℕ) :
    Tendsto (fun N : ℕ ↦ (positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℝ) / N)
      atTop (𝓝 (1 / (M : ℝ))) := by
  have bound (N : ℕ) :
      |(positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℝ) - N / (M : ℝ)| ≤ 1 := by
    -- Subtract the endpoint floors at 0 and N to count the members of the progression.
    have hc := Nat.Ioc_filter_modEq_card 0 N hM a
    have hc' := congrArg (Int.cast : ℤ → ℚ) hc
    push_cast at hc'
    have hN := Int.floor_le (((N : ℚ) - a) / M)
    have hN' := Int.lt_floor_add_one (((N : ℚ) - a) / M)
    have ha := Int.floor_le (-(a : ℚ) / M)
    have ha' := Int.lt_floor_add_one (-(a : ℚ) / M)
    have hmono : ⌊-(a : ℚ) / M⌋ ≤ ⌊((N : ℚ) - a) / M⌋ :=
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℚ) N]) (by positivity))
    -- Each floor lies within one of its argument. Subtracting the floors gives an error at most one.
    have hcq : |(positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℚ) - N / (M : ℚ)| ≤ 1 := by
      have hc'' : (positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℚ) =
          max ((⌊((N : ℚ)-a)/M⌋ : ℚ) - ⌊(0-(a : ℚ))/M⌋) 0 := by
        dsimp only [positiveCount]
        convert! hc' using 3
        ext n
        simp only [mem_filter]
      rw [hc'', zero_sub, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hmono)), abs_le]
      simp only [sub_div, neg_div] at *
      constructor <;> linarith only [hN,hN',ha,ha']
    simpa using (Rat.cast_le (K := ℝ)).mpr hcq
  -- After division by N the absolute error is bounded by 1/N.
  have hlim : Tendsto (fun N : ℕ ↦
      (positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℝ) / N - 1 / M)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun N : ℕ ↦ 1 / (N : ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Real.norm_eq_abs, show (positiveCount _ N : ℝ) / N - 1 / M =
        ((positiveCount (fun n ↦ n ≡ a [MOD M]) N : ℝ) - N / M) / N by field_simp,
        abs_div, abs_of_pos hN']
      exact div_le_div_of_nonneg_right (bound N) hN'.le
    · exact tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_sub_nhds_zero_iff.mp hlim

/-- If a property depends only on the residue modulo `M`, its natural density
is the fraction of a complete residue system satisfying the property. -/
theorem tendsto_positiveCount_periodic (P : ℕ → Prop) {M : ℕ} (hM : 0 < M)
    (hP : ∀ {a b : ℕ}, a ≡ b [MOD M] → (P a ↔ P b)) :
    Tendsto (fun N : ℕ ↦ (positiveCount P N : ℝ) / N) atTop
      (𝓝 ((((range M).filter P).card : ℝ) / M)) := by
  -- Partition the admissible integers into fibers of the remainder map.
  let R := (range M).filter P
  have card (N : ℕ) : positiveCount P N =
      ∑ a ∈ R, positiveCount (fun n ↦ n ≡ a [MOD M]) N := by
    let A := (Ioc 0 N).filter P
    have hmap : Set.MapsTo (fun n : ℕ ↦ n % M) (↑A) (↑R) := by
      intro n hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM),
        (hP (Nat.mod_modEq n M).symm).mp (mem_filter.mp hn).2⟩
    refine (card_eq_sum_card_fiberwise hmap).trans (sum_congr rfl ?_)
    -- Periodicity says the fiber at an admissible remainder is its full residue class.
    intro a ha
    have ha' := mem_filter.mp ha
    congr 1
    ext n
    simp only [A, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha'.1)]
    constructor
    · tauto
    · rintro ⟨hn, heq⟩
      have hmod : n ≡ a [MOD M] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha'.1)] using heq
      exact ⟨⟨hn, (hP hmod).mpr ha'.2⟩, heq⟩
  -- Each admissible fiber contributes the same limit 1/M.
  have hlim := tendsto_finsetSum R fun a _ ↦ tendsto_positiveCount_modEq hM a
  simpa only [card, Nat.cast_sum, sum_div, sum_const, nsmul_eq_mul, mul_one_div, R] using hlim

end Diaconu.Rational
