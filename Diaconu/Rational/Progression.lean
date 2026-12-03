module

public import Diaconu.Rational.Analytic
import Mathlib.Data.Nat.Squarefree

/-!
# A progression of twists with both signs positive

Lemma 3.1.1 uses multipliers `m ≡ 1 mod M` with `M = 4 |d₀| N₁² N₂²`.
The factor `|d₀|` preserves square-freeness of `d₀m`. The two conductor
periods divide `M`, so both signs agree with those at `d₀`. Counting these
distinct products gives the injection used in Corollary 3.3.1.
-/

public section

namespace Diaconu.Rational

/-- On square-free parameters of each sign, positivity of the root number only depends
on the residue modulo `P`. Section 2.2.1 supplies this at `P = 4 N²` for conductor `N`. -/
@[expose] def IsRootNumberPeriod (E : RationalEllipticCurve) (P : ℕ) : Prop :=
  ∀ d d' : TwistParameter, d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
    (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))

/-- The nonzero factor `d₀` ensures that distinct positive multipliers give distinct twists. -/
theorem twistParameter_mul_injective (d₀ : TwistParameter) :
    Function.Injective (fun m : ℕ ↦ d₀.val * (m : ℤ)) :=
  fun _ _ heq ↦ Int.ofNat_inj.mp (mul_left_cancel₀ d₀.property.1 heq)

/-- The core of Lemma 3.1.1, for any modulus `M` divisible by `|d₀|`. Suppose a predicate holds at every square-free `d ≡ d₀ (mod M)` with the sign of `d₀`. Then for every positive
square-free `m ≡ 1 (mod M)` the product `d₀m` is a square-free twist satisfying the predicate. -/
theorem exists_twistParameter_mul_of_period {P : TwistParameter → Prop}
    {d₀ : TwistParameter} {M : ℕ} (hdM : d₀.val.natAbs ∣ M)
    (hP : ∀ d : TwistParameter, d₀.val.sign = d.val.sign →
      d₀.val ≡ d.val [ZMOD (M : ℤ)] → P d)
    {m : ℕ} (hm : 0 < m) (hsq : Squarefree m) (hmod : m ≡ 1 [MOD M]) :
    ∃ d : TwistParameter, d.val = d₀.val * m ∧ P d := by
  -- Reducing m ≡ 1 modulo |d₀| makes m coprime to d₀. Hence their product is square-free.
  have hcop : m.Coprime d₀.val.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, (hmod.of_dvd hdM).gcd_eq, Nat.gcd_one_left]
  have hsq' : Squarefree (d₀.val * (m : ℤ)) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.squarefree_mul hcop.symm]
    exact ⟨Int.squarefree_natAbs.mpr d₀.property.2, hsq⟩
  have hpos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  let d : TwistParameter := ⟨d₀.val * m, mul_ne_zero d₀.property.1 hpos.ne', hsq'⟩
  refine ⟨d, rfl, hP d ?_ ?_⟩
  · change d₀.val.sign = (d₀.val * (m : ℤ)).sign
    rw [Int.sign_mul, Int.sign_eq_one_of_pos hpos, mul_one]
  · simpa only [Nat.cast_one, mul_one] using
      (Int.natCast_modEq_iff.mpr hmod).symm.mul_left d₀.val

/-- Lemma 3.1.1 for the manuscript's modulus. Suppose the two root numbers have the
periods `4 Nᵢ²` of §2.2.1. Each positive square-free multiplier congruent to one
modulo `4 |d₀| N₁² N₂²` gives a square-free twist with both signs positive.
Distinct multipliers give distinct parameters by `twistParameter_mul_injective`. -/
theorem exists_twistParameter_mul_of_conductor_periods {E₁ E₂ : RationalEllipticCurve}
    {N₁ N₂ : ℕ} (hPer₁ : IsRootNumberPeriod E₁ (4 * N₁ ^ 2))
    (hPer₂ : IsRootNumberPeriod E₂ (4 * N₂ ^ 2))
    {d₀ : TwistParameter} (h₀ : BothRootNumbersPositive E₁ E₂ d₀)
    {m : ℕ} (hm : 0 < m) (hsq : Squarefree m)
    (hmod : m ≡ 1 [MOD 4 * d₀.val.natAbs * N₁ ^ 2 * N₂ ^ 2]) :
    ∃ d : TwistParameter, d.val = d₀.val * m ∧ BothRootNumbersPositive E₁ E₂ d := by
  apply exists_twistParameter_mul_of_period _ _ hm hsq hmod
  · exact ⟨4 * N₁ ^ 2 * N₂ ^ 2, by ring⟩
  · intro d hs hcong
    apply And.intro
    · apply (hPer₁ d₀ d hs (hcong.of_dvd ?_)).mp h₀.1
      exact ⟨(d₀.val.natAbs * N₂ ^ 2 : ℕ), by push_cast; ring⟩
    · apply (hPer₂ d₀ d hs (hcong.of_dvd ?_)).mp h₀.2
      exact ⟨(d₀.val.natAbs * N₁ ^ 2 : ℕ), by push_cast; ring⟩

open Classical in
/-- Count the distinct parameters `d₀m` up to height `X` by counting their multipliers
up to `X/|d₀|`. -/
theorem progression_card_le_filter_of_mul {P : TwistParameter → Prop} [DecidablePred P]
    {d₀ : TwistParameter} {M : ℕ}
    (hmul : ∀ {m : ℕ}, 0 < m → Squarefree m → m ≡ 1 [MOD M] →
      ∃ d : TwistParameter, d.val = d₀.val * m ∧ P d)
    (X : ℝ) :
    ((Finset.Icc 1 ⌊X / (d₀.val.natAbs : ℝ)⌋₊).filter
      (fun m : ℕ ↦ Squarefree m ∧ m ≡ 1 [MOD M])).card ≤
    ((twistsUpTo X).filter P).card := by
  have hdpos : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  -- Count in ℤ so the injection can be written as multiplication by d₀.
  let e : TwistParameter ↪ ℤ := Function.Embedding.subtype _
  rw [← Finset.card_map (s := (twistsUpTo X).filter P) e]
  apply Finset.card_le_card_of_injOn (fun m : ℕ ↦ d₀.val * (m : ℤ))
  · intro m hm
    obtain ⟨hmI, hsq, hmod⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmpos, hmle⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨d, hd, hPd⟩ := hmul hmpos hsq hmod
    refine Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨mem_twistsUpTo.mpr ?_, hPd⟩, hd⟩
    rw [hd, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, ← Int.cast_abs,
      ← Nat.cast_natAbs, mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hdpos)).mp ((Nat.le_floor_iff' (Nat.ne_of_gt hmpos)).mp hmle)
  · exact fun _ _ _ _ heq ↦ twistParameter_mul_injective d₀ heq

open Classical in
/-- The progression count for a pair of positive root numbers (Lemma 3.1.1). -/
theorem progression_card_le_of_mul {E₁ E₂ : RationalEllipticCurve}
    {d₀ : TwistParameter} {M : ℕ}
    (hmul : ∀ {m : ℕ}, 0 < m → Squarefree m → m ≡ 1 [MOD M] →
      ∃ d : TwistParameter, d.val = d₀.val * m ∧ BothRootNumbersPositive E₁ E₂ d)
    (X : ℝ) :
    ((Finset.Icc 1 ⌊X / (d₀.val.natAbs : ℝ)⌋₊).filter
      (fun m : ℕ ↦ Squarefree m ∧ m ≡ 1 [MOD M])).card ≤
    (positiveSignTwistsUpTo E₁ E₂ X).card :=
  progression_card_le_filter_of_mul hmul X

open Classical in
/-- Multiplication by a common positive-sign twist embeds the square-free multipliers
congruent to one into the simultaneous positive-sign family at the corresponding cutoff. -/
theorem exists_progression_card_le {E₁ E₂ : RationalEllipticCurve}
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    {d₀ : TwistParameter} (h₀ : BothRootNumbersPositive E₁ E₂ d₀) :
    ∃ M : ℕ, 0 < M ∧ ∀ X : ℝ,
      ((Finset.Icc 1 ⌊X / (d₀.val.natAbs : ℝ)⌋₊).filter
        (fun m : ℕ ↦ Squarefree m ∧ m ≡ 1 [MOD M])).card ≤
      (positiveSignTwistsUpTo E₁ E₂ X).card := by
  obtain ⟨P, hP, hsigns⟩ := exists_modulus_bothRootNumbersPositive hPer₁ hPer₂ h₀
  have hdpos : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  refine ⟨d₀.val.natAbs * P, Nat.mul_pos hdpos hP, fun X ↦ progression_card_le_of_mul ?_ X⟩
  intro m hm hsq hmod
  apply exists_twistParameter_mul_of_period (dvd_mul_right _ _) _ hm hsq hmod
  intro d hs hcong
  exact hsigns d hs (hcong.of_dvd ⟨d₀.val.natAbs, by push_cast; ring⟩)

end Diaconu.Rational
