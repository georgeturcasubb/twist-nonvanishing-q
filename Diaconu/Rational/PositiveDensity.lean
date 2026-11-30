module

public import Diaconu.Rational.Progression
import Diaconu.Rational.Sieve

/-!
# The common positive-sign twists have positive lower density

For the progression through `d₀`, a multiplier cutoff `Y = X/|d₀|` corresponds
to a twist cutoff `X`. The sieve supplies at least `Y/(8M)` multipliers once `Y`
is large, giving the constant `1/(8M|d₀|)` in Corollary 3.3.1.
-/

public section

namespace Diaconu.Rational

open Filter

/-- For sufficiently large cutoffs, half the linear term in the sieve bound absorbs
the square-root error and the endpoint error. -/
private theorem eventually_sieve_error_le (M : ℕ) (hM : 0 < M) :
    ∀ᶠ Y : ℝ in atTop, 1 ≤ Y ∧ Y / (8 * M) ≤ Y / (4 * M) - Real.sqrt Y - 1 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- Once √Y ≥ 16M and √Y ≥ 1, the error √Y + 1 is at most 2√Y ≤ Y/(8M).
  filter_upwards [eventually_ge_atTop ((16 * (M : ℝ)) ^ 2)] with Y hY
  have hs : 16 * (M : ℝ) ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_sq (show 0 ≤ 16 * (M : ℝ) by positivity)] using Real.sqrt_le_sqrt hY
  have hY₀ : 0 ≤ Y := (sq_nonneg _).trans hY
  have hs₁ : 1 ≤ Real.sqrt Y := by linarith only [hs, hM']
  have herror : Real.sqrt Y + 1 ≤ Y / (8 * M) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (Real.sqrt Y + 1) * (8 * M) ≤ (Real.sqrt Y + Real.sqrt Y) * (8 * M) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs₁]) (by positivity)
      _ = Real.sqrt Y * (16 * M) := by ring
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = Y := Real.mul_self_sqrt hY₀
  refine ⟨Real.one_le_sqrt.mp hs₁, ?_⟩
  have hmain : Y / (4 * M) = 2 * (Y / (8 * M)) := by ring
  linarith only [hmain, herror]

/-- Corollary 3.3.1 with the explicit constant for the modulus of the chosen progression. -/
theorem exists_modulus_eventually_le_positiveSignTwistsUpTo
    {E₁ E₂ : RationalEllipticCurve}
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    {d₀ : TwistParameter} (h₀ : BothRootNumbersPositive E₁ E₂ d₀) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      (1 / (8 * (M : ℝ) * d₀.val.natAbs)) * X ≤ (positiveSignTwistsUpTo E₁ E₂ X).card := by
  obtain ⟨M, hM, hinj⟩ := exists_progression_card_le hPer₁ hPer₂ h₀
  have hd : (0 : ℝ) < d₀.val.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr d₀.property.1)
  have hcutoff : Tendsto (fun X : ℝ ↦ X / (d₀.val.natAbs : ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const hd
  refine ⟨M, hM, ?_⟩
  filter_upwards [hcutoff.eventually (eventually_sieve_error_le M hM)] with X hX
  obtain ⟨hY, herr⟩ := hX
  have hsieve := squarefree_progression_lower_bound M hM _ hY
  calc
    1 / (8 * (M : ℝ) * d₀.val.natAbs) * X = (X / d₀.val.natAbs) / (8 * M) := by ring
    _ ≤ _ := herr.trans hsieve
    _ ≤ _ := by exact_mod_cast hinj X

end Diaconu.Rational
