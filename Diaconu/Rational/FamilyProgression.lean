module

public import Diaconu.Rational.PositiveDensity

/-!
# A progression for a finite family of prescribed signs

Lines 333–383 of §§5.2–5.4 multiply a common seed by positive square-free
integers congruent to one modulo a common period. The root-number input
is periodicity for each curve. An extra modulus imposes the finite local
conditions while the square-free sieve counts the allowed multipliers.
-/

public section

namespace Diaconu.Rational

open Filter

variable {ι : Type*} [Fintype ι] (P : ι → TwistParameter → Prop)
  (hPer : ∀ i, ∃ n : ℕ, 0 < n ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (n : ℤ)] → (P i d ↔ P i d'))
  {d₀ : TwistParameter} (h₀ : ∀ i, P i d₀)

include hPer h₀

open Classical in
/-- The progressions in the proofs of Propositions 5.3.1 and 5.4.1.
If positive multipliers congruent to one modulo `K` ensure a condition
`L` on their products with the seed, a positive linear number of
parameters satisfy `L` and all the prescribed periodic conditions. -/
theorem exists_pos_eventually_le_periodicFamily_of_multiplier
    {K : ℕ} (hK : 0 < K) (L : TwistParameter → Prop)
    (hL : ∀ (m : ℕ), 0 < m → m ≡ 1 [MOD K] → ∀ d : TwistParameter,
      d.val = d₀.val * m → L d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ≤ (((twistsUpTo X).filter (fun d ↦ (∀ i, P i d) ∧ L d)).card : ℝ) := by
  -- Combine the finitely many periods with K and the seed, which keeps the multiplier coprime to d₀.
  choose n hn hperiod using hPer
  let M := d₀.val.natAbs * K * ∏ i, n i
  have hd := Int.natAbs_pos.mpr d₀.property.1
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hd hK) (Finset.prod_pos fun i _ ↦ hn i)
  have hdM : d₀.val.natAbs ∣ M := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hKM : K ∣ M := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnM (i : ι) : n i ∣ M :=
    (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  -- Count allowed multipliers at height X / |d₀| and inject them into the twist family.
  refine ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, ?_⟩
  apply eventually_le_card_of_progression hM
  intro X
  refine progression_card_le_filter_of_mul (d₀ := d₀) (M := M)
    (P := fun d ↦ (∀ i, P i d) ∧ L d) ?_ X
  intro m hm hsq hmod
  -- Positive multipliers preserve the sign. Congruence modulo M preserves every predicate.
  have hsigns (d : TwistParameter) (hs : d₀.val.sign = d.val.sign)
      (hcong : d₀.val ≡ d.val [ZMOD (M : ℤ)]) : ∀ i, P i d := by
    intro i
    exact (hperiod i d₀ d hs (hcong.of_dvd (by exact_mod_cast hnM i))).mp (h₀ i)
  obtain ⟨d, hmul, hPd⟩ := exists_twistParameter_mul_of_period hdM hsigns hm hsq hmod
  exact ⟨d, hmul, hPd, hL m hm (hmod.of_dvd hKM) d hmul⟩

open Classical in
/-- The lower bound in Corollary 5.2.1, for an arbitrary finite collection
of periodic conditions satisfied by one signed square-free parameter. -/
theorem exists_pos_eventually_le_periodicFamily :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ≤ (((twistsUpTo X).filter (fun d ↦ ∀ i, P i d)).card : ℝ) := by
  simpa only [and_true] using exists_pos_eventually_le_periodicFamily_of_multiplier
    P hPer h₀ (K := 1) Nat.zero_lt_one (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)

end Diaconu.Rational
