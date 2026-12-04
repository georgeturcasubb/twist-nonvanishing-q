module

public import Diaconu.Rational.RankZeroDefinitions
public import Diaconu.Rational.Counting
import Diaconu.Rational.FunctionalEquation
import Diaconu.Rational.PositiveDensity

/-!
# Simultaneous non-vanishing from the rank-zero density

Lemma 4.1.1 (lines 284–296) subtracts the number of rank-zero twists from the number of
positive-sign twists. Both have density one half among all signed square-free
parameters. Theorem 1.2.2 applies the resulting estimate to the two curves.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- At the arithmetic centre, analytic rank zero is equivalent to a nonzero
value of the entire continuation. -/
theorem hasAnalyticRank_zero_iff {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) : HasAnalyticRank W 0 ↔ L 1 ≠ 0 := by
  constructor
  · rintro ⟨L', hd, hs, ho⟩
    obtain rfl : L' = L := IsHasseWeilLFunction.unique ⟨hd, hs⟩ hL
    exact (hL.1.analyticAt 1).analyticOrderAt_eq_zero.mp (by simpa only [Nat.cast_zero] using ho)
  · intro hn
    exact ⟨L, hL.1, hL.2, by simpa only [Nat.cast_zero] using
      (hL.1.analyticAt 1).analyticOrderAt_eq_zero.mpr hn⟩

/-- In a twist family satisfying the modular functional equation, a twist
of analytic rank zero has positive root number (§2.1.2). -/
theorem hasPositiveRootNumber_of_analyticRank_zero {E : RationalEllipticCurve}
    (hFE : TwistFunctionalEquationsFor E) {d : TwistParameter}
    (hr : HasAnalyticRank (quadraticTwist E d) 0) : HasPositiveRootNumber (quadraticTwist E d) := by
  obtain ⟨N, L, Λ, ε, hN, hL, hΛ, hformula, hε, hEq⟩ := hFE d
  rcases hε with rfl | rfl
  · exact ⟨N, L, Λ, hN, hL, hΛ, hformula, fun s ↦ by simpa only [one_mul] using hEq s⟩
  · exact False.elim ((hasAnalyticRank_zero_iff hL).mp hr
      (centralValue_eq_zero_of_negative_sign hN hL hΛ hformula
        (fun s ↦ by simpa only [neg_one_mul] using hEq s)))

open Classical in
/-- Within the positive-sign family, failure of analytic rank zero means
that the central value vanishes. The sign supplies the entire continuation. -/
theorem positiveCentralZerosUpTo_eq_filter (E : RationalEllipticCurve) (X : ℝ) :
    positiveCentralZerosUpTo E X = (twistsUpTo X).filter (fun d ↦
      HasPositiveRootNumber (quadraticTwist E d) ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0) := by
  ext d
  simp only [positiveCentralZerosUpTo, Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hp
  -- The positive functional equation supplies one continuation. Uniqueness
  -- identifies its central value with that of any witness in the zero count.
  obtain ⟨_, L, _, _, hL, _⟩ := hp
  rw [hasAnalyticRank_zero_iff hL, not_not]
  constructor
  · rintro ⟨L', hL', hz⟩
    exact hL'.unique hL ▸ hz
  · exact fun hz ↦ ⟨L, hL, hz⟩

open Classical in
/-- The subtraction common to Lemma 4.1.1 and Proposition 5.4.1. If all
twists of a given rank have the specified sign and both sets have density
one half, the count with that sign outside the rank class is `o(X)`. -/
theorem tendsto_signExceptions_of_half_densities
    {sign rank : TwistParameter → Prop} (hsub : ∀ d, rank d → sign d)
    (hs : Tendsto (fun X ↦ (((twistsUpTo X).filter sign).card : ℝ) / (twistsUpTo X).card)
      atTop (𝓝 (1 / 2 : ℝ)))
    (hr : Tendsto (fun X ↦ (((twistsUpTo X).filter rank).card : ℝ) / (twistsUpTo X).card)
      atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦ sign d ∧ ¬ rank d)).card : ℝ) / X)
      atTop (𝓝 0) := by
  let exc := fun X ↦ (twistsUpTo X).filter (fun d ↦ sign d ∧ ¬ rank d)
  -- Nesting makes the difference of the two counts a count of actual exceptions.
  have hcount (X : ℝ) : ((twistsUpTo X).filter rank).card + (exc X).card =
      ((twistsUpTo X).filter sign).card := by
    have hrank : (((twistsUpTo X).filter sign).filter rank) = (twistsUpTo X).filter rank := by
      ext d
      simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ ↦ and_iff_right_of_imp (hsub d)
    rw [← hrank]
    simpa only [Finset.filter_filter, exc] using
      Finset.card_filter_add_card_filter_not (s := (twistsUpTo X).filter sign) rank
  have hdiff := hs.sub hr
  rw [sub_self] at hdiff
  have hdensity : Tendsto (fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card) atTop (𝓝 0) := by
    apply hdiff.congr
    intro X
    rw [← sub_div, ← hcount, Nat.cast_add, add_sub_cancel_left]
  -- There are at most 2X nonzero signed parameters, so relative density zero
  -- implies the absolute exceptional estimate needed in the pair argument.
  apply squeeze_zero' (g := fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card * 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX' := zero_lt_one.trans_le hX
    have h1 : (⟨1, one_ne_zero, squarefree_one⟩ : TwistParameter) ∈ twistsUpTo X := by
      simpa only [mem_twistsUpTo, Int.cast_one, abs_one] using hX
    have hD : 0 < ((twistsUpTo X).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1⟩)
    calc
      _ = ((exc X).card : ℝ) / (twistsUpTo X).card *
          ((twistsUpTo X).card / X) := (div_mul_div_cancel₀ hD.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hX').mpr (card_twistsUpTo_le_two_mul hX'.le))
        (div_nonneg (Nat.cast_nonneg _) hD.le)
  · simpa only [zero_mul] using hdensity.mul_const 2

/-- **Lemma 4.1.1.** If the rank-zero twists have density one half, the count
of positive-sign central zeros is `o(X)`. The other inputs are the root-number
density of §2.2.1 and the functional equation of §2.1.2. -/
theorem tendsto_positiveCentralZeros_of_rankZeroDensity {E : RationalEllipticCurve}
    (hrank : AnalyticRankDensityFor E 0) (hsign : PositiveRootNumberDensityFor E)
    (hFE : TwistFunctionalEquationsFor E) :
    Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E X).card : ℝ) / X) atTop (𝓝 0) := by
  simp_rw [positiveCentralZerosUpTo_eq_filter]
  exact tendsto_signExceptions_of_half_densities
    (fun _ ↦ hasPositiveRootNumber_of_analyticRank_zero hFE) hsign hrank

open Classical in
/-- The negative-sign subtraction used in Proposition 5.4.1. Under the
arithmetic functional equation the complement of the positive sign is the
negative sign. Analytic rank one itself excludes the positive sign. -/
theorem tendsto_negativeRankExceptions_of_rankOneDensity {E : RationalEllipticCurve}
    (hrank : AnalyticRankDensityFor E 1) (hsign : PositiveRootNumberDensityFor E) :
    Tendsto (fun X : ℝ ↦ (((twistsUpTo X).filter (fun d ↦
      ¬ HasPositiveRootNumber (quadraticTwist E d) ∧
      ¬ HasAnalyticRank (quadraticTwist E d) 1)).card : ℝ) / X) atTop (𝓝 0) := by
  let pos := fun d ↦ HasPositiveRootNumber (quadraticTwist E d)
  have hneg : Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦ ¬ pos d)).card : ℝ) /
      (twistsUpTo X).card) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hs : Tendsto (fun X ↦ (((twistsUpTo X).filter pos).card : ℝ) / (twistsUpTo X).card)
        atTop (𝓝 (1 / 2 : ℝ)) := hsign
    have hdiff := (tendsto_const_nhds (x := (1 : ℝ))).sub hs
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdiff
    apply hdiff.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have h1 : (⟨1, one_ne_zero, squarefree_one⟩ : TwistParameter) ∈ twistsUpTo X := by
      simpa only [mem_twistsUpTo, Int.cast_one, abs_one] using hX
    have hD : ((twistsUpTo X).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, h1⟩).ne'
    have hpart : (((twistsUpTo X).filter pos).card : ℝ) +
        ((twistsUpTo X).filter (fun d ↦ ¬ pos d)).card = (twistsUpTo X).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := twistsUpTo X) pos
    rw [← div_self hD, ← sub_div, ← hpart, add_sub_cancel_left]

  -- A positive-sign continuation vanishing at the center cannot have a simple zero.
  -- If it is nonzero, its analytic order is already zero.
  have hsub (d : TwistParameter) (h1 : HasAnalyticRank (quadraticTwist E d) 1) : ¬ pos d := by
    intro hp
    obtain ⟨_, L, _, _, hL, _⟩ := (show HasPositiveRootNumber _ from hp)
    by_cases hz : L 1 = 0
    · exact (not_hasAnalyticRank_of_central_zero hp hL hz).2 h1
    · exact Nat.zero_ne_one (((hasAnalyticRank_zero_iff hL).mpr hz).unique h1)
  convert tendsto_signExceptions_of_half_densities hsub (by
    convert hneg using 1
    congr! 5) hrank using 1
  congr! 5

open Classical in
/-- **Theorem 1.2.2** (`thm:goldfeld`, final manuscript, lines 106–110).
Assume rank-zero density one half for each curve and a single common
positive-sign twist. The functional equations (§2.1.2), periodicity and
positive-sign densities (§2.2.1) are explicit literature inputs. -/
theorem simultaneousNonvanishingOfRankZeroDensity
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (hSign₁ : PositiveRootNumberDensityFor E₁) (hSign₂ : PositiveRootNumberDensityFor E₂)
    (hFE₁ : TwistFunctionalEquationsFor E₁) (hFE₂ : TwistFunctionalEquationsFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  obtain ⟨d₀, h₀⟩ := hCommon
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd := Int.natAbs_pos.mpr d₀.property.1
  exact simultaneousNonvanishing_of_centralZeros E₁ E₂
    (tendsto_positiveCentralZeros_of_rankZeroDensity h₁ hSign₁ hFE₁)
    (tendsto_positiveCentralZeros_of_rankZeroDensity h₂ hSign₂ hFE₂)
    ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, hcount⟩

/-- Remark 1.2.4 uses the rank-zero instance of the announced one-curve densities. -/
theorem GoldfeldDensityFor.rankZero {E : RationalEllipticCurve} (h : GoldfeldDensityFor E) :
    AnalyticRankDensityFor E 0 := h 0

/-- The rank-one instance in Remark 1.2.4 supplies the negative-sign branch
of Proposition 5.4.1. -/
theorem GoldfeldDensityFor.rankOne {E : RationalEllipticCurve} (h : GoldfeldDensityFor E) :
    AnalyticRankDensityFor E 1 := h 1

open Classical in
/-- Remark 1.2.4 (lines 116–122). Granting the announced densities for all
curves supplies the rank-zero hypotheses of Theorem 1.2.2 for any pair. -/
theorem simultaneousNonvanishingOfGoldfeldAnalyticDensity (h : GoldfeldAnalyticDensity)
    (E₁ E₂ : RationalEllipticCurve)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (hSign₁ : PositiveRootNumberDensityFor E₁) (hSign₂ : PositiveRootNumberDensityFor E₂)
    (hFE₁ : TwistFunctionalEquationsFor E₁) (hFE₂ : TwistFunctionalEquationsFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishingOfRankZeroDensity E₁ E₂ (h E₁).rankZero (h E₂).rankZero
    hPer₁ hPer₂ hSign₁ hSign₂ hFE₁ hFE₂ hCommon

end Diaconu.Rational
