module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The reciprocal-square estimate in the square-free sieve -/

public section

namespace Diaconu.Rational

/-- The term at 2 contributes `1/4`. For `n ≥ 3`, the bound
`1/n² ≤ 1/(n-1) - 1/n` gives a telescoping tail of at most `1/2 - 1/k`. -/
theorem sum_Icc_inv_sq_le (k : ℕ) :
    ∑ n ∈ Finset.Icc 2 k, 1 / (n : ℝ) ^ 2 ≤ 3 / 4 := by
  by_cases hk : 2 ≤ k
  · suffices h : ∑ n ∈ Finset.Icc 2 k, 1 / (n : ℝ) ^ 2 ≤ 3 / 4 - 1 / (k : ℝ) by
      exact h.trans (sub_le_self _ (by positivity))
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      refine (add_le_add_left ih _).trans ?_
      have hnext : (0 : ℝ) < k + 1 := by positivity
      field_simp
      nlinarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num

end Diaconu.Rational
