module

public import Diaconu.Rational.BadReduction
public import Diaconu.Rational.LocalTwists
public import Diaconu.Rational.FamilyProgression
public import Diaconu.Rational.FamilyCounting
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Imaginary quadratic fields satisfying the Heegner splitting condition

Lines 430–442 of Corollary 6.3.1 index the fields by their unique negative
square-free radicands. A prime splits precisely when the radicand is a square
in its completion. Dirichlet supplies a seed and the progression sieve gives
a linear lower bound in both orderings. These counts are independent of
root numbers and L-functions.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- A negative square-free radicand for which each prime in `bad` splits. -/
def IsHeegnerParameter (bad : Finset Nat.Primes) (d : TwistParameter) : Prop :=
  d.val < 0 ∧ ∀ p ∈ bad, (RationalPlace.finite p).IsSquareAt (d.val : ℚ)

/-- Dirichlet supplies a prime in the negative-one class. Its negative is an
imaginary quadratic radicand locally square at each prescribed finite place. -/
theorem exists_heegnerParameter (bad : Finset Nat.Primes) :
    ∃ d : TwistParameter, IsHeegnerParameter bad d := by
  -- At two, impose congruence modulo eight. At odd primes, reduction modulo p suffices.
  let k := fun p : Nat.Primes ↦ if p.val = 2 then 8 else p.val
  let M := ∏ p ∈ bad, k p
  have hM : 0 < M := by
    refine Finset.prod_pos fun p _ ↦ ?_
    dsimp [k]
    split
    · decide
    · exact p.property.pos
  -- A prime in the negative-one class gives an imaginary radicand in the one class.
  obtain ⟨q, hq, hp, hcong⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (a := -1) hM.ne' ⟨-1, 0, by ring⟩
  have hneg : -(q : ℤ) < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr hq)
  let d : TwistParameter := ⟨-(q : ℤ), hneg.ne, by
    rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact hp.squarefree⟩
  refine ⟨d, hneg, ?_⟩
  intro p hpb
  let _ : Fact p.val.Prime := ⟨p.property⟩
  change IsSquare ((-(q : ℤ) : ℚ) : ℚ_[p.val])
  push_cast
  -- Each local modulus divides M, so the local square criterion applies to −q.
  have hkp : (k p : ℤ) ∣ (M : ℤ) := by exact_mod_cast Finset.dvd_prod_of_mem k hpb
  have hqmod := (hcong.neg.of_dvd hkp)
  have hloc := padic_isSquare_of_modEq_one (m := -(q : ℤ)) p.property (by
    simpa [k, apply_ite Nat.cast] using hqmod)
  simpa using hloc

/-- Signed-squarefree cutoff on the fields of Corollary 6.3.1. -/
noncomputable def heegnerParametersUpTo (bad : Finset Nat.Primes) (X : ℝ) :
    Finset TwistParameter := (twistsUpTo X).filter (IsHeegnerParameter bad)

/-- Absolute discriminant of the quadratic field with square-free radicand
`d`: the absolute value of `d` if it is one modulo four and four times it otherwise.
Used here only for negative radicands. -/
def quadraticDiscriminantHeight (d : TwistParameter) : ℝ :=
  if d.val ≡ 1 [ZMOD 4] then |(d.val : ℝ)| else 4 * |(d.val : ℝ)|

/-- Cutoff by absolute discriminant on the same negative radicands. -/
noncomputable def heegnerParametersByDiscriminant (bad : Finset Nat.Primes) (X : ℝ) :
    Finset TwistParameter := (heegnerParametersUpTo bad X).filter (quadraticDiscriminantHeight · ≤ X)

/-- The splitting family has linear lower growth even before any assumptions
about the curves. The square-free sieve is applied at the Dirichlet seed. -/
theorem exists_pos_eventually_le_heegnerParameters (bad : Finset Nat.Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((heegnerParametersUpTo bad X).card : ℝ) := by
  obtain ⟨d₀, hneg, hsplit⟩ := exists_heegnerParameter bad
  -- The local modulus preserves the square class of the chosen radicand.
  let S := bad.image RationalPlace.finite
  obtain ⟨K, hK, hm⟩ := exists_modulus_agreeAtPlaces S
  have hL (m : ℕ) (hmpos : 0 < m) (hmod : m ≡ 1 [MOD K]) (d : TwistParameter)
      (hd : d.val = d₀.val * m) : IsHeegnerParameter bad d := by
    refine ⟨hd ▸ mul_neg_of_neg_of_pos hneg (Int.natCast_pos.mpr hmpos), ?_⟩
    intro p hp
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have h₀ : IsSquare ((d₀.val : ℚ) : ℚ_[p.val]) := hsplit p hp
    have hq : IsSquare (((d.val : ℚ) / d₀.val : ℚ) : ℚ_[p.val]) :=
      hm d d₀ m hd hmpos hmod (.finite p) (Finset.mem_image_of_mem _ hp)
    have hdz : ((d₀.val : ℚ) : ℚ_[p.val]) ≠ 0 := by exact_mod_cast d₀.property.1
    change IsSquare ((d.val : ℚ) : ℚ_[p.val])
    rw [Rat.cast_div] at hq
    simpa only [div_mul_cancel₀ _ hdz] using hq.mul h₀
  -- The square-free multiplier sieve counts these radicands with no sign constraint on curves.
  have hh := exists_pos_eventually_le_periodicFamily_of_multiplier
    (ι := Unit) (fun _ _ ↦ True) (fun _ ↦ ⟨1, Nat.zero_lt_one, fun _ _ _ _ ↦ Iff.rfl⟩)
    (fun _ ↦ trivial) hK (IsHeegnerParameter bad) hL
  simpa [heegnerParametersUpTo] using hh

/-- Since the discriminant lies between `|d|` and `4|d|`, the discriminant
cutoff contains the radicand cutoff at `X/4`. -/
theorem heegnerParameters_subset_byDiscriminant (bad : Finset Nat.Primes) (X : ℝ) :
    heegnerParametersUpTo bad (X / 4) ⊆ heegnerParametersByDiscriminant bad X := by
  intro d hd
  obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
  -- Both possibilities for the discriminant are at most four times the radicand height.
  have hbound := mem_twistsUpTo.mp hd
  have hle : |(d.val : ℝ)| ≤ X := by linarith only [hbound, abs_nonneg (d.val : ℝ)]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨mem_twistsUpTo.mpr hle, hs⟩, ?_⟩
  unfold quadraticDiscriminantHeight
  split
  · exact hle
  · linarith only [hbound]

/-- Linear lower growth persists in the discriminant ordering. -/
theorem exists_pos_eventually_le_heegnerDiscriminants (bad : Finset Nat.Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ≤ ((heegnerParametersByDiscriminant bad X).card : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := exists_pos_eventually_le_heegnerParameters bad
  refine ⟨c / 4, by positivity, ?_⟩
  -- Evaluate the radicand lower bound at X / 4 and compare the two cutoffs.
  have hlim : Tendsto (fun X : ℝ ↦ X / 4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hlim.eventually hcount] with X hb
  calc
    c / 4 * X = c * (X / 4) := by ring
    _ ≤ _ := hb
    _ ≤ _ := by exact_mod_cast Finset.card_le_card (heegnerParameters_subset_byDiscriminant bad X)

end Diaconu.Rational
