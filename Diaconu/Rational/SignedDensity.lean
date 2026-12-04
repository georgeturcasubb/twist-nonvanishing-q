module

public import Diaconu.Rational.SquarefreeDensity
public import Diaconu.Rational.PositiveDensity
import Mathlib.Analysis.SpecificLimits.FloorPow

/-!
# Passing from positive integers to signed square-free parameters

In the proof of Corollary 6.1.1(i) (line 409), the root numbers may depend
on the sign of the twisting parameter. Count positive and negative parameters
separately by their absolute values. The sieve in §3 gives a positive linear
lower bound, which suffices to normalize by the total number of twists.
-/

@[expose] public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- Attach the chosen sign to a natural absolute value. -/
private def signedNat (s : Bool) (n : ℕ) : ℤ := if s then n else -(n : ℤ)

/-- The selected positive or negative half of the nonzero integers. -/
private def inHalf (s : Bool) (z : ℤ) := if s then 0 < z else z < 0

/-- Count a single sign by the positive absolute value of the parameter. -/
private theorem half_count (P : TwistParameter → Prop) (s : Bool) (X : ℝ) :
    ((twistsUpTo X).filter (fun d ↦ inHalf s d.val ∧ P d)).card =
      positiveCount (fun n ↦ ∃ d : TwistParameter, d.val = signedNat s n ∧ P d) ⌊X⌋₊ := by
  rw [positiveCount_eq]
  -- On each half, absolute value maps the height bound to the natural interval up to floor(X).
  apply Finset.card_bij (fun d _ ↦ d.val.natAbs)
  · intro d hd
    obtain ⟨hdX, hsgn, hP⟩ := mem_filter.mp hd
    have hpos := Int.natAbs_pos.mpr d.property.1
    have heq : d.val = signedNat s d.val.natAbs := by
      cases s <;> simp only [inHalf, signedNat, Bool.false_eq_true, ite_false, ite_true] at *
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hsgn), neg_neg]
      · rw [Int.natAbs_of_nonneg hsgn.le]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, Nat.le_floor ?_⟩, d, heq, hP⟩
    simpa only [Nat.cast_natAbs, Int.cast_abs] using mem_twistsUpTo.mp hdX
  -- The fixed sign recovers the integer from its absolute value, giving injectivity.
  · intro a ha b hb heq
    have h₁ := (mem_filter.mp ha).2.1
    have h₂ := (mem_filter.mp hb).2.1
    apply Subtype.ext
    have hab := congrArg (Nat.cast : ℕ → ℤ) heq
    cases s <;> simp only [inHalf, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
    · simpa only [Int.ofNat_natAbs_of_nonpos h₁.le, Int.ofNat_natAbs_of_nonpos h₂.le, neg_inj] using hab
    · simpa only [Int.natAbs_of_nonneg h₁.le, Int.natAbs_of_nonneg h₂.le] using hab
  -- Conversely the signed representative of each counted magnitude lies in the original cutoff.
  · intro n hn
    obtain ⟨hnI, d, heq, hP⟩ := mem_filter.mp hn
    obtain ⟨hnPos, hnX⟩ := mem_Ioc.mp hnI
    have habs : d.val.natAbs = n := by cases s <;> simp [heq, signedNat]
    refine ⟨d, mem_filter.mpr ⟨mem_twistsUpTo.mpr ?_, ?_, hP⟩, habs⟩
    · rw [← Int.cast_abs, ← Nat.cast_natAbs, habs]
      exact (Nat.le_floor_iff' hnPos.ne').mp hnX
    · cases s <;> simp [inHalf, heq, signedNat, hnPos]

/-- Count positive square-free parameters by a predicate on their absolute value. -/
theorem positive_twists_count (P : ℕ → Prop) (X : ℝ) :
    ((twistsUpTo X).filter (fun d ↦ 0 < d.val ∧ P d.val.natAbs)).card =
      positiveCount (fun n ↦ P n ∧ Squarefree n) ⌊X⌋₊ := by
  -- For the positive half the representative of n is just its integer cast.
  have hc := half_count (fun d ↦ P d.val.natAbs) true X
  simp only [inHalf, ite_true] at hc
  rw [hc]
  apply congrArg (fun Q ↦ positiveCount Q _)
  funext n
  apply propext
  constructor
  · rintro ⟨d, hd, hp⟩
    change d.val = (n : ℤ) at hd
    simpa [hd, Int.squarefree_natAbs] using And.intro hp (Int.squarefree_natAbs.mpr d.property.2)
  · rintro ⟨hp, hs⟩
    refine ⟨⟨n, by exact_mod_cast hs.ne_zero, Int.squarefree_natAbs.mp (by simpa using hs)⟩,
      rfl, by simpa using hp⟩

/-- On one sign, count a periodic condition on the magnitudes and impose square-freeness. -/
private theorem signed_periodic_density_half (P : TwistParameter → Prop) {M : ℕ} (hM : 0 < M)
    (hP : ∀ a b : TwistParameter, a.val.sign = b.val.sign →
      a.val ≡ b.val [ZMOD (M : ℤ)] → (P a ↔ P b)) (s : Bool) :
    ∃ δ : ℝ, Tendsto (fun X : ℝ ↦
      (((twistsUpTo X).filter (fun d ↦ inHalf s d.val ∧ P d)).card : ℝ) / X) atTop (𝓝 δ) := by
  -- Extend the sign-specific condition to all magnitudes by retaining the residues it realizes.
  let Q := fun n : ℕ ↦ ∃ d : TwistParameter,
    inHalf s d.val ∧ d.val ≡ signedNat s n [ZMOD (M : ℤ)] ∧ P d
  have hQ {a b : ℕ} (hab : a ≡ b [MOD M]) : Q a ↔ Q b := by
    have hs : signedNat s a ≡ signedNat s b [ZMOD (M : ℤ)] := by
      cases s
      · exact (Int.natCast_modEq_iff.mpr hab).neg
      · exact Int.natCast_modEq_iff.mpr hab
    exact ⟨fun ⟨d,hd,h, hpd⟩ ↦ ⟨d,hd,h.trans hs,hpd⟩,
      fun ⟨d,hd,h,hpd⟩ ↦ ⟨d,hd,h.trans hs.symm,hpd⟩⟩
  -- For a square-free n in such a residue, periodicity transfers the condition to the twist ±n.
  have hcount (X : ℝ) : ((twistsUpTo X).filter (fun d ↦ inHalf s d.val ∧ P d)).card =
      positiveCount (fun n ↦ Q n ∧ Squarefree n) ⌊X⌋₊ := by
    rw [half_count]
    apply congrArg (fun f ↦ positiveCount f _)
    funext n
    apply propext
    have habs : (signedNat s n).natAbs = n := by cases s <;> simp [signedNat]
    have hsgn (hn : n ≠ 0) : inHalf s (signedNat s n) := by
      cases s <;> simp [signedNat, inHalf, Nat.pos_of_ne_zero hn]
    constructor
    · rintro ⟨d, hd,hPd⟩
      have hsf := Int.squarefree_natAbs.mpr d.property.2
      rw [hd, habs] at hsf
      exact ⟨⟨d, hd ▸ hsgn hsf.ne_zero, hd ▸ Int.ModEq.refl _, hPd⟩, hsf⟩
    · rintro ⟨⟨e, he, hc, hPe⟩, hs⟩
      have hsn := hsgn hs.ne_zero
      let d : TwistParameter := ⟨signedNat s n, by
        cases s <;> simpa [signedNat] using hs.ne_zero,
        Int.squarefree_natAbs.mp (by simpa only [habs] using hs)⟩
      refine ⟨d,rfl,(hP e d ?_ hc).mp hPe⟩
      change e.val.sign = (signedNat s n).sign
      cases s <;> simp only [inHalf, Bool.false_eq_true, ite_false, ite_true] at he hsn
      · rw [Int.sign_eq_neg_one_of_neg he, Int.sign_eq_neg_one_of_neg hsn]
      · rw [Int.sign_eq_one_of_pos he, Int.sign_eq_one_of_pos hsn]
  -- The natural-height sieve gives the limit; floor(X)/X tends to one at real height.
  obtain ⟨δ, hδ⟩ := exists_density_squarefree_periodic Q hM hQ
  refine ⟨δ, ?_⟩
  have hl := (hδ.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hN : (⌊X⌋₊ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr hX)
  rw [hcount]
  exact div_mul_div_cancel₀ hN

/-- A periodic predicate on square-free integers of each sign has a density
when counted with respect to the height `X`. No positive-sign seed is required. -/
theorem exists_density_signed_periodic (P : TwistParameter → Prop) {M : ℕ} (hM : 0 < M)
    (hP : ∀ a b : TwistParameter, a.val.sign = b.val.sign →
      a.val ≡ b.val [ZMOD (M : ℤ)] → (P a ↔ P b)) :
    ∃ δ : ℝ, Tendsto (fun X : ℝ ↦ (((twistsUpTo X).filter P).card : ℝ) / X) atTop (𝓝 δ) := by
  obtain ⟨a, ha⟩ := signed_periodic_density_half P hM hP true
  obtain ⟨b, hb⟩ := signed_periodic_density_half P hM hP false
  refine ⟨a+b,(ha.add hb).congr fun X ↦ ?_⟩
  rw [← add_div, ← Nat.cast_add]
  congr 2
  -- Zero is excluded, so the complement of the positive half is exactly the negative half.
  have hp := card_filter_add_card_filter_not (s := (twistsUpTo X).filter P)
    (fun d ↦ 0 < d.val)
  simpa only [filter_filter, inHalf, Bool.false_eq_true, ite_false, ite_true, not_lt,
    show ∀ d : TwistParameter, d.val ≤ 0 ↔ d.val < 0 from fun d ↦ le_iff_lt_or_eq.trans
      (or_iff_left d.property.1), and_comm] using hp

/-- The positive parameters alone contribute at least `X/8` eventually,
by the progression of modulus one. -/
theorem eventually_positive_twists_lower :
    ∀ᶠ X : ℝ in atTop, (1/8 : ℝ)*X ≤
      (((twistsUpTo X).filter (fun d ↦ 0 < d.val)).card : ℝ) := by
  -- Multiplying the seed 1 by the modulus-one sieve progression counts positive square-free twists.
  let d₁ : TwistParameter := ⟨1, one_ne_zero, squarefree_one⟩
  have hc := eventually_le_card_of_progression (d₀ := d₁) (M := 1) (family :=
    fun X ↦ (twistsUpTo X).filter (fun d ↦ 0 < d.val)) Nat.zero_lt_one (fun X ↦ by
      have h := positive_twists_count (fun _ ↦ True) X
      simp only [and_true, true_and] at h
      rw [h, positiveCount_eq]
      simp only [d₁, Int.natAbs_one, Nat.cast_one, div_one, Nat.modEq_one, and_true]
      exact card_le_card fun n hn ↦
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
          (mem_Icc.mp (mem_filter.mp hn).1).2⟩, (mem_filter.mp hn).2⟩)
  simpa [d₁] using hc

/-- The total number of signed parameters, divided by the height, converges
to a strictly positive constant. Its numerical value is unnecessary in §6.1. -/
theorem exists_positive_density_twists :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun X : ℝ ↦ ((twistsUpTo X).card : ℝ)/X) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := exists_density_signed_periodic (fun _ ↦ True) (M := 1)
    Nat.zero_lt_one (fun _ _ _ _ ↦ Iff.rfl)
  simp only [filter_true] at hc
  -- The full signed count dominates the positive count at every sufficiently large height.
  refine ⟨c, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (ge_of_tendsto hc ?_), hc⟩
  filter_upwards [eventually_positive_twists_lower, eventually_gt_atTop (0 : ℝ)] with X hX hp
  exact (le_div_iff₀ hp).mpr (hX.trans (Nat.cast_le.mpr (card_filter_le _ _)))

end Diaconu.Rational
