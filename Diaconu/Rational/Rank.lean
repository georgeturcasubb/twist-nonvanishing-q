module

public import Diaconu.Rational.Analytic
import Diaconu.Rational.LSeriesNonzero
import Diaconu.Rational.Counting

/-!
# Central zeros and twists of analytic rank at least two

Lemma 2.1.3 uses finiteness of the central order to express the conclusion as
a natural number `r ≥ 2`. Lemma 4.1.1 bounds the count of such twists by the
size of the exceptional set in the full twist family.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- Lemma 2.1.3. A central zero with positive root number has finite analytic rank
at least two. -/
theorem exists_hasAnalyticRank_ge_two_of_central_zero {W : WeierstrassCurve ℚ}
    (hpos : HasPositiveRootNumber W) {L : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) (hzero : L 1 = 0) :
    ∃ r : ℕ, 2 ≤ r ∧ HasAnalyticRank W r := by
  -- The continuation tends to 1 along the positive real axis, so its order at
  -- the centre is finite. The zero and the sign exclude orders 0 and 1.
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (hL.analyticOrderAt_ne_top 1)
  have hrank : HasAnalyticRank W r := ⟨L, hL.1, hL.2, hr.symm⟩
  obtain ⟨h₀, h₁⟩ := not_hasAnalyticRank_of_central_zero hpos hL hzero
  have hr₀ : r ≠ 0 := fun h ↦ h₀ (h ▸ hrank)
  have hr₁ : r ≠ 1 := fun h ↦ h₁ (h ▸ hrank)
  exact ⟨r, by omega, hrank⟩

open Classical in
/-- Lemma 4.1.1. Under §1.1.4, the number of twists of analytic rank at least
two up to `X`, divided by `X`, tends to zero. -/
theorem tendsto_card_analyticRank_ge_two_div {E : RationalEllipticCurve}
    (hE : GoldfeldDensityFor E) :
    Tendsto (fun X : ℝ ↦
      (((twistsUpTo X).filter fun d ↦ ∃ r : ℕ, 2 ≤ r ∧
        HasAnalyticRank (quadraticTwist E d) r).card : ℝ) / X) atTop (𝓝 0) := by
  let high := fun X ↦ (twistsUpTo X).filter (fun d ↦ ∃ r : ℕ, 2 ≤ r ∧
    HasAnalyticRank (quadraticTwist E d) r)
  let exc := fun X ↦ (twistsUpTo X).filter (fun d ↦ ¬ HasAnalyticRank (quadraticTwist E d) 0 ∧
    ¬ HasAnalyticRank (quadraticTwist E d) 1)
  have hsub (X : ℝ) : (high X).card ≤ (exc X).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, r, hr, hrank⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨hd, fun h₀ ↦ ?_, fun h₁ ↦ ?_⟩
    · have := hrank.unique h₀
      omega
    · have := hrank.unique h₁
      omega
  have hexc : Tendsto (fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card) atTop (𝓝 0) :=
    tendsto_exceptional_density hE
  change Tendsto (fun X : ℝ ↦ ((high X).card : ℝ) / X) atTop (𝓝 0)
  -- Multiplying the exceptional proportion by #𝒟(X)/X changes to the
  -- manuscript's denominator X. This factor is at most 2.
  apply squeeze_zero' (g := fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card * 2)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX' := zero_lt_one.trans_le hX
    have h1 : (⟨1, one_ne_zero, squarefree_one⟩ : TwistParameter) ∈ twistsUpTo X := by
      simpa only [mem_twistsUpTo, Int.cast_one, abs_one] using hX
    have hD : 0 < ((twistsUpTo X).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1⟩)
    calc
      ((high X).card : ℝ) / X ≤ ((exc X).card : ℝ) / X :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hsub X)) hX'.le
      _ = ((exc X).card : ℝ) / (twistsUpTo X).card * (((twistsUpTo X).card : ℝ) / X) :=
        (div_mul_div_cancel₀ hD.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hX').mpr (card_twistsUpTo_le_two_mul hX'.le))
        (div_nonneg (Nat.cast_nonneg _) hD.le)
  · simpa only [zero_mul] using hexc.mul_const 2

end Diaconu.Rational
