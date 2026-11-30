module

public import Diaconu.Rational.Analytic
import Mathlib.Data.Nat.Squarefree

/-!
# A progression of twists with both signs positive

Lemma 3.1.1 and the injection in Corollary 3.3.1 of `rational-twists.tex`.
Given the common period `P`, take `M = |d₀| P`. For square-free `m ≡ 1 mod M`, the factor
`|d₀|` preserves squarefreeness of `d₀m` and the factor `P` preserves both root numbers
when `m > 0`. The bound `m ≤ X/|d₀|` then puts the resulting twist in the required family.
-/

public section

namespace Diaconu.Rational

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
  refine ⟨d₀.val.natAbs * P, Nat.mul_pos hdpos hP, fun X ↦ ?_⟩
  -- Count in ℤ so the injection can be written as multiplication by d₀.
  let e : TwistParameter ↪ ℤ := Function.Embedding.subtype _
  rw [← Finset.card_map (s := positiveSignTwistsUpTo E₁ E₂ X) e]
  apply Finset.card_le_card_of_injOn (fun m : ℕ ↦ d₀.val * (m : ℤ))
  · intro m hm
    obtain ⟨hmI, hsq, hmod⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmpos, hmle⟩ := Finset.mem_Icc.mp hmI
    have hpos : (0 : ℤ) < m := Int.natCast_pos.mpr hmpos
    -- Reducing m ≡ 1 modulo |d₀| gives gcd(m, |d₀|) = gcd(1, |d₀|).
    have hcop : m.Coprime d₀.val.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one, (hmod.of_dvd (dvd_mul_right _ _)).gcd_eq,
        Nat.gcd_one_left]
    have hsq' : Squarefree (d₀.val * (m : ℤ)) := by
      rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.squarefree_mul hcop.symm]
      exact ⟨Int.squarefree_natAbs.mpr d₀.property.2, hsq⟩
    let d : TwistParameter := ⟨d₀.val * m, mul_ne_zero d₀.property.1 hpos.ne', hsq'⟩
    refine Finset.mem_map.mpr ⟨d, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_twistsUpTo.mpr
      change |((d₀.val * (m : ℤ) : ℤ) : ℝ)| ≤ X
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, ← Int.cast_abs,
        ← Nat.cast_natAbs, mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hdpos)).mp ((Nat.le_floor_iff' (Nat.ne_of_gt hmpos)).mp hmle)
    · apply hsigns d
      · change d₀.val.sign = (d₀.val * (m : ℤ)).sign
        rw [Int.sign_mul, Int.sign_eq_one_of_pos hpos, mul_one]
      · have hmP : m ≡ 1 [MOD P] := hmod.of_dvd (dvd_mul_left _ _)
        simpa only [Nat.cast_one, mul_one] using
          (Int.natCast_modEq_iff.mpr hmP).symm.mul_left d₀.val
  · intro m _ n _ heq
    exact Int.ofNat_inj.mp (mul_left_cancel₀ d₀.property.1 heq)

end Diaconu.Rational
