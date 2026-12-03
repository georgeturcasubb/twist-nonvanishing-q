module

public import Diaconu.Rational.Analytic
import Diaconu.Rational.LSeriesNonzero
import Diaconu.Rational.Counting
import Diaconu.Rational.PositiveDensity

/-!
# Central zeros and twists of analytic rank at least two

Section numbers in this module refer to the earlier manuscript `rational-twists.tex`.
The rank-zero-only argument of the final version is in `Diaconu.Rational.RankZero`.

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

open Classical in
/-- The set counted in Lemma 4.1.1, over both signs of the square-free twist parameter. -/
@[expose] noncomputable def highRankTwistsUpTo (E : RationalEllipticCurve) (X : ℝ) :
    Finset TwistParameter :=
  (twistsUpTo X).filter fun d ↦ ∃ r : ℕ, 2 ≤ r ∧ HasAnalyticRank (quadraticTwist E d) r

/-- If the twists of analytic rank at least two number `o(X)`, then so do the positive-sign
central zeros. -/
private theorem tendsto_positiveCentralZeros_of_highRank {E : RationalEllipticCurve}
    (h : Tendsto (fun X : ℝ ↦ ((highRankTwistsUpTo E X).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E X).card : ℝ) / X) atTop (𝓝 0) := by
  classical
  -- Lemma 2.1.3 puts each positive-sign central zero in the high-rank set.
  have hsub (X : ℝ) : positiveCentralZerosUpTo E X ⊆ highRankTwistsUpTo E X := by
    intro d hd
    obtain ⟨hd, hpos, L, hL, hz⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd, exists_hasAnalyticRank_ge_two_of_central_zero hpos hL hz⟩
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hsub X))) hX.le

open Classical in
/-- The remark at the end of §4.2. For each of the two curves it suffices to
bound the number of twists of analytic rank at least two by `o(X)`. -/
theorem simultaneousNonvanishingOfHighRankEstimateOfPeriodicity
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : Tendsto (fun X : ℝ ↦ ((highRankTwistsUpTo E₁ X).card : ℝ) / X) atTop (𝓝 0))
    (h₂ : Tendsto (fun X : ℝ ↦ ((highRankTwistsUpTo E₂ X).card : ℝ) / X) atTop (𝓝 0))
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  obtain ⟨d₀, h₀⟩ := hCommon
  -- The progression through d₀ gives a linear lower bound for the denominator.
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  exact simultaneousNonvanishing_of_centralZeros E₁ E₂ (tendsto_positiveCentralZeros_of_highRank h₁)
    (tendsto_positiveCentralZeros_of_highRank h₂) ⟨_, by positivity, hcount⟩

/-- The parity observation in the proof of Lemma 2.1.3. If the functional
equation has positive sign, the analytic rank at the centre is even. -/
theorem even_analyticRank_of_positiveRootNumber {W : WeierstrassCurve ℚ} {r : ℕ}
    (hpos : HasPositiveRootNumber W) (hrank : HasAnalyticRank W r) : Even r := by
  obtain ⟨N, L, Λ, hN, hL, hΛ, hformula, hsymm⟩ := hpos
  obtain ⟨L', hL', hsum, hr⟩ := hrank
  obtain rfl : L' = L := IsHasseWeilLFunction.unique ⟨hL', hsum⟩ hL
  -- The completion factor is nonzero at 1, so Λ and L have the same first
  -- nonzero Taylor coefficient index r. In particular the r-th derivative survives.
  have hord : analyticOrderAt Λ 1 = r := (analyticOrderAt_completed_eq hN hL.1 hΛ hformula).trans hr
  have hderiv := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hΛ.analyticAt 1)).mp hord).2
  -- Reflection multiplies that derivative by (−1)^r. Symmetry fixes it,
  -- so we can cancel the nonzero derivative and conclude (−1)^r = 1.
  have heq := congrFun (iteratedDeriv_comp_const_sub r Λ 2) (1 : ℂ)
  rw [funext hsymm] at heq
  simp only [show (2 : ℂ) - 1 = 1 by norm_num, smul_eq_mul] at heq
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  exact mul_right_cancel₀ hderiv (heq.symm.trans (one_mul _).symm)

end Diaconu.Rational
