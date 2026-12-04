module

public import Diaconu.Rational.PeriodicCount
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Field

/-!
# The square-free sieve for natural densities

Partition the integers excluded by the sieve by their least square divisor
from a specified collection of primes. For a fixed prime this is a finite
set of congruence conditions. Its contribution up to `N`, divided by `N`,
is bounded by `1/p²`, independently of `N`. This proves the sieve step of
Corollary 6.1.1(i), manuscript line 409, by summing the densities of the
disjoint excluded sets. Mathlib supplies convergence of the inverse-square
series and dominated convergence for the sum.
-/

@[expose] public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- No square of a member of the chosen set of primes divides the integer. -/
def AvoidsSquares (T : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p, T p → ¬ p ^ 2 ∣ n

/-- The first square divisor from the sieve comes from `p`. -/
def FirstSquareDivisor (T : ℕ → Prop) (p n : ℕ) : Prop :=
  T p ∧ p ^ 2 ∣ n ∧ ∀ q < p, T q → ¬ q ^ 2 ∣ n

/-- Every rejected positive integer is counted once, at its least excluded square divisor. -/
private theorem sieve_partition (P T : ℕ → Prop) (N : ℕ) :
    positiveCount (fun n ↦ P n ∧ AvoidsSquares T n) N +
      ∑ p ∈ range (N+1), positiveCount (fun n ↦ P n ∧ FirstSquareDivisor T p n) N =
      positiveCount P N := by
  let I := Ioc 0 N
  let B := fun p ↦ I.filter (fun n ↦ P n ∧ FirstSquareDivisor T p n)
  -- Cover the rejected set using the least index whose square divides each integer.
  have heq : (range (N+1)).biUnion B = (I.filter P).filter (fun n ↦ ¬ AvoidsSquares T n) := by
    ext n
    simp only [mem_biUnion, mem_range, B, mem_filter]
    constructor
    · rintro ⟨p, _, hn, hP, hp⟩
      exact ⟨⟨hn, hP⟩, fun h ↦ h p hp.1 hp.2.1⟩
    · rintro ⟨⟨hn, hP⟩, hbad⟩
      have hex : ∃ p, T p ∧ p ^ 2 ∣ n := by simpa [AvoidsSquares] using hbad
      let p := Nat.find hex
      obtain ⟨hTp, hdvd⟩ := Nat.find_spec hex
      have hnp : p ^ 2 ≤ n := Nat.le_of_dvd (mem_Ioc.mp hn).1 hdvd
      have hpN := (mem_Ioc.mp hn).2
      refine ⟨p, by nlinarith, hn, hP, hTp, hdvd, ?_⟩
      exact fun q hq hTq hd ↦ Nat.find_min hex hq ⟨hTq,hd⟩
  -- Membership at two different indices would contradict minimality at the larger index.
  have hdis : Set.PairwiseDisjoint (↑(range (N+1))) B := by
    intro p _ q _ hne
    refine disjoint_left.mpr ?_
    intro n hp hq
    have h₁ := (mem_filter.mp hp).2.2
    have h₂ := (mem_filter.mp hq).2.2
    rcases lt_or_gt_of_ne hne with h | h
    · exact h₂.2.2 p h h₁.1 h₁.2.1
    · exact h₁.2.2 q h h₂.1 h₂.2.1
  -- Add the disjoint rejected counts back to the survivors to recover the original count.
  have hc := congrArg Finset.card heq
  rw [card_biUnion hdis] at hc
  simp only [positiveCount_eq] at *
  change _ + ∑ p ∈ range (N+1), (B p).card = _
  rw [hc]
  simpa only [positiveCount, I, filter_filter] using
    (card_filter_add_card_filter_not (s := I.filter P) (AvoidsSquares T))

/-- The density of the sifted set is the density before sieving minus the sum
of the densities excluded at successive primes. The summable bound justifies
passing to the infinite sieve in this identity. -/
theorem tendsto_positiveCount_sieved (P T : ℕ → Prop) {a : ℝ} {b : ℕ → ℝ}
    (hA : Tendsto (fun N : ℕ ↦ (positiveCount P N : ℝ) / N) atTop (𝓝 a))
    (hB : ∀ p, Tendsto (fun N : ℕ ↦ (positiveCount (fun n ↦ P n ∧ FirstSquareDivisor T p n) N : ℝ) / N)
      atTop (𝓝 (b p))) :
    Tendsto (fun N : ℕ ↦ (positiveCount (fun n ↦ P n ∧ AvoidsSquares T n) N : ℝ) / N) atTop
      (𝓝 (a - ∑' p, b p)) := by
  let c := fun N p ↦ positiveCount (fun n ↦ P n ∧ FirstSquareDivisor T p n) N
  -- Each rejected integer in the p-part is among the first floor(N/p²) multiples of p².
  have hle (N p : ℕ) : c N p ≤ N / p ^ 2 := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    dsimp only [c]
    rw [positiveCount_eq]
    exact card_le_card fun n hn ↦
      mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2.2.1⟩
  -- The series of inverse squares supplies one summable bound for every height N.
  have hts := tendsto_tsum_of_dominated_convergence
    (bound := fun p : ℕ ↦ 1 / (p : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) hB (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN p
      change ‖(c N p : ℝ) / N‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hp : p = 0
      · subst p
        have hz : c N 0 = 0 := by simpa using hle N 0
        simp [hz]
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_div_iff₀ hN' (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) 2)]
      simp only [one_mul]
      exact_mod_cast (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero hp) 2)).mp (hle N p))
  apply (hA.sub hts).congr
  intro N
  have hc := sieve_partition P T N
  -- At fixed height the infinite sum truncates, since no p larger than N can occur.
  have htail (p : ℕ) (hp : p ∉ range (N+1)) : (c N p : ℝ) / N = 0 := by
    have hpN : N < p := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hp
    have hpp : N < p ^ 2 := by nlinarith
    have hc0 : c N p = 0 := Nat.eq_zero_of_le_zero ((hle N p).trans (Nat.div_eq_of_lt hpp).le)
    simp [hc0]
  change _ - (∑' p : ℕ, (c N p : ℝ) / N) = _
  rw [tsum_eq_sum htail, ← sum_div, ← sub_div]
  congr 1
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast hc.symm

/-- A common period for the square-divisibility tests through index `p`. -/
private noncomputable def squareModulus (T : ℕ → Prop) (p : ℕ) : ℕ := by
  classical
  exact ∏ q ∈ (range (p+1)).filter T, (max q 1) ^ 2

/-- Each square in the product defining the period is positive. -/
private theorem squareModulus_pos (T : ℕ → Prop) (p : ℕ) : 0 < squareModulus T p := by
  apply Finset.prod_pos
  intro i _
  exact pow_pos (by omega) _

/-- For fixed `p`, deciding whether it gives the first excluded square involves
only congruences at primes at most `p`. -/
theorem exists_period_firstSquareDivisor (T : ℕ → Prop) (hT : ∀ p, T p → p.Prime) (p : ℕ) :
    ∃ L : ℕ, 0 < L ∧ (∀ q : ℕ, q.Prime → q ∣ L → ∃ t ≤ p, T t ∧ q = t) ∧
      ∀ {a b : ℕ}, a ≡ b [MOD L] → (FirstSquareDivisor T p a ↔ FirstSquareDivisor T p b) := by
  let A := (range (p+1)).filter T
  let f := fun q : ℕ ↦ (max q 1)^2
  refine ⟨squareModulus T p, squareModulus_pos T p, ?_, ?_⟩
  -- Prime divisors of the period are precisely among the primes used to form it.
  · intro q hq hd
    change q ∣ ∏ t ∈ A, f t at hd
    obtain ⟨t, ht, hqt⟩ := hq.prime.exists_mem_finset_dvd hd
    obtain ⟨htp, hTt⟩ := mem_filter.mp ht
    have htp' := hT t hTt
    change q ∣ (max t 1)^2 at hqt
    rw [max_eq_left htp'.one_le] at hqt
    exact ⟨t, by simpa only [mem_range, Nat.lt_succ_iff] using htp, hTt,
      (Nat.prime_dvd_prime_iff_eq hq htp').mp (hq.dvd_of_dvd_pow hqt)⟩
  -- Reduction modulo each square determines both divisibility at p and nondivisibility below p.
  · intro a b hab
    have heq (q : ℕ) (hqp : q ≤ p) (hTq : T q) : q^2 ∣ a ↔ q^2 ∣ b := by
      have hd : f q ∣ squareModulus T p :=
        Finset.dvd_prod_of_mem f (mem_filter.mpr ⟨mem_range.mpr (by omega), hTq⟩)
      simp only [f, max_eq_left (hT q hTq).one_le] at hd
      exact (hab.of_dvd hd).dvd_iff dvd_rfl
    exact ⟨fun h ↦ ⟨h.1, (heq p le_rfl h.1).mp h.2.1,
      fun q hq ht hd ↦ h.2.2 q hq ht ((heq q hq.le ht).mpr hd)⟩,
      fun h ↦ ⟨h.1, (heq p le_rfl h.1).mpr h.2.1,
      fun q hq ht hd ↦ h.2.2 q hq ht ((heq q hq.le ht).mp hd)⟩⟩

/-- Every periodic condition has a natural density on the square-free integers,
with the count first normalized by the height. -/
theorem exists_density_squarefree_periodic (P : ℕ → Prop) {M : ℕ} (hM : 0 < M)
    (hP : ∀ {a b : ℕ}, a ≡ b [MOD M] → (P a ↔ P b)) :
    ∃ δ : ℝ, Tendsto (fun N : ℕ ↦
      (positiveCount (fun n ↦ P n ∧ Squarefree n) N : ℝ) / N) atTop (𝓝 δ) := by
  -- The initial condition and the first rejected square have a common period M·L.
  have heach (p : ℕ) : ∃ x : ℝ, Tendsto (fun N : ℕ ↦
      (positiveCount (fun n ↦ P n ∧ FirstSquareDivisor Nat.Prime p n) N : ℝ)/N) atTop (𝓝 x) := by
    obtain ⟨L,hL,_,hl⟩ := exists_period_firstSquareDivisor Nat.Prime (fun _ h ↦ h) p
    exact ⟨_, tendsto_positiveCount_periodic _ (Nat.mul_pos hM hL) (fun h ↦
      and_congr (hP (h.of_dvd (dvd_mul_right _ _))) (hl (h.of_dvd (dvd_mul_left _ _))))⟩
  -- Apply the infinite sieve to the resulting limits. Avoiding every prime square is square-freeness.
  choose b hb using heach
  refine ⟨(((range M).filter P).card : ℝ) / M - ∑' p, b p, ?_⟩
  simpa only [AvoidsSquares, Nat.squarefree_iff_prime_squarefree, sq] using
    tendsto_positiveCount_sieved P Nat.Prime (tendsto_positiveCount_periodic P hM hP) hb

end Diaconu.Rational
