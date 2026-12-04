module

public import Diaconu.Rational.SignedDensity
public import Diaconu.Rational.FamilyInputs

/-!
# The absolute density of simultaneous non-vanishing

Corollary 6.1.1 (lines 398–412) uses all signed square-free parameters in its denominator.
The periodic signs give a density for the simultaneous positive signs even
when that family is empty. Under the three alternatives, the non-vanishing
and simultaneous-positive counts differ by only `o(X)`.
-/

public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- Corollary 6.1.1(i). The limiting fraction of the full signed family
having the two positive root numbers exists for arbitrary pairs. -/
theorem exists_density_bothRootNumbersPositive (E₁ E₂ : RationalEllipticCurve)
    (h₁ : RootNumberPeriodicFor E₁) (h₂ : RootNumberPeriodicFor E₂) :
    ∃ δ : ℝ, Tendsto (fun X : ℝ ↦
      ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ) / (twistsUpTo X).card) atTop (𝓝 δ) := by
  obtain ⟨P,hP,hp⟩ := h₁
  obtain ⟨Q,hQ,hq⟩ := h₂
  -- The product modulus preserves both root numbers on each signed half-line.
  obtain ⟨s,hs⟩ := exists_density_signed_periodic (BothRootNumbersPositive E₁ E₂)
    (Nat.mul_pos hP hQ) (fun d e hsign hmod ↦ by
      exact and_congr (hp d e hsign (hmod.of_dvd (by exact_mod_cast dvd_mul_right P Q)))
        (hq d e hsign (hmod.of_dvd (by exact_mod_cast dvd_mul_left Q P))))
  obtain ⟨c,hc,hD⟩ := exists_positive_density_twists
  refine ⟨s/c, (hs.div hD hc.ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact div_div_div_cancel_right₀ hX.ne' _ _

/-- The product is nonzero exactly when each of the two analytic orders is zero. -/
private theorem product_iff_rankZero (E₁ E₂ : RationalEllipticCurve)
    (d : TwistParameter) :
    CentralProductNonzero E₁ E₂ d ↔
      HasAnalyticRank (quadraticTwist E₁ d) 0 ∧ HasAnalyticRank (quadraticTwist E₂ d) 0 := by
  constructor
  · rintro ⟨L₁,L₂,h₁,h₂,h⟩
    exact ⟨(hasAnalyticRank_zero_iff h₁).mpr (left_ne_zero_of_mul h),
      (hasAnalyticRank_zero_iff h₂).mpr (right_ne_zero_of_mul h)⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨L₁, hL₁, hn₁⟩ := (hasAnalyticRank_zero_iff_exists_central_nonzero _).mp h₁
    obtain ⟨L₂, hL₂, hn₂⟩ := (hasAnalyticRank_zero_iff_exists_central_nonzero _).mp h₂
    exact ⟨L₁, L₂, hL₁, hL₂, mul_ne_zero hn₁ hn₂⟩

/-- The non-vanishing count differs from the simultaneous-positive count by `o(X)`
independently of whether a common positive twist exists. -/
theorem tendsto_pair_count_difference (E₁ E₂ : RationalEllipticCurve)
    {corank} (hg₁ : PositiveTwistAlternativeWith corank E₁) (hg₂ : PositiveTwistAlternativeWith corank E₂)
    (hf₁ : TwistFunctionalEquationsFor E₁) (hf₂ : TwistFunctionalEquationsFor E₂) :
    Tendsto (fun X : ℝ ↦ (((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ) -
      ((twistsUpTo X).filter (CentralProductNonzero E₁ E₂)).card) / X) atTop (𝓝 0) := by
  let Z := fun E X ↦ (twistsUpTo X).filter fun d ↦
    HasPositiveRootNumber (quadraticTwist E d) ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0
  let D := positiveSignTwistsUpTo E₁ E₂
  let P := CentralProductNonzero E₁ E₂
  -- The functional equation puts every nonvanishing factor in the positive-sign family.
  have hp (X : ℝ) : (D X).filter P = (twistsUpTo X).filter P := by
    ext d
    simp only [D, positiveSignTwistsUpTo, mem_filter, and_assoc]
    apply and_congr_right
    intro _
    apply and_iff_right_of_imp
    intro hd
    have hr := (product_iff_rankZero _ _ d).mp hd
    exact ⟨hasPositiveRootNumber_of_analyticRank_zero hf₁ hr.1,
      hasPositiveRootNumber_of_analyticRank_zero hf₂ hr.2⟩
  have hid (X : ℝ) : ((D X).card : ℝ) - ((twistsUpTo X).filter P).card =
      ((D X).filter (fun d ↦ ¬ P d)).card := by
    rw [← hp, sub_eq_iff_eq_add', ← Nat.cast_add]
    exact_mod_cast (card_filter_add_card_filter_not (s := D X) P).symm
  -- A zero of the product with both signs positive is exceptional for at least one curve.
  have hcount (X : ℝ) : ((D X).filter (fun d ↦ ¬ P d)).card ≤ (Z E₁ X).card + (Z E₂ X).card := by
    apply (card_le_card (t := Z E₁ X ∪ Z E₂ X) ?_).trans (card_union_le _ _)
    intro d hd
    obtain ⟨hd,hbad⟩ := mem_filter.mp hd
    obtain ⟨hX, hsgn⟩ := mem_filter.mp (show d ∈ (twistsUpTo X).filter _ from hd)
    have hnot := mt (product_iff_rankZero _ _ d).mpr hbad
    rcases not_and_or.mp hnot with hn | hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,hsgn.1,hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hX,hsgn.2,hn⟩)
  have hz₁ := tendsto_positiveRankExceptions_of_alternatives hg₁
  have hz₂ := tendsto_positiveRankExceptions_of_alternatives hg₂
  change Tendsto (fun X : ℝ ↦ (((D X).card : ℝ) - ((twistsUpTo X).filter P).card) / X) _ _
  simp_rw [hid]
  apply squeeze_zero' (g := fun X ↦ ((Z E₁ X).card : ℝ)/X + ((Z E₂ X).card : ℝ)/X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount X) hX.le
  · simpa only [zero_add] using hz₁.add hz₂

/-- Corollary 6.1.1(i,ii). The two limits coincide, with the three alternatives
chosen separately for the curves. The common density may be zero. -/
theorem exists_density_simultaneousNonvanishing (E₁ E₂ : RationalEllipticCurve)
    {corank} (hg₁ : PositiveTwistAlternativeWith corank E₁) (hg₂ : PositiveTwistAlternativeWith corank E₂)
    (hper₁ : RootNumberPeriodicFor E₁) (hper₂ : RootNumberPeriodicFor E₂)
    (hf₁ : TwistFunctionalEquationsFor E₁) (hf₂ : TwistFunctionalEquationsFor E₂) :
    ∃ δ : ℝ,
      Tendsto (fun X : ℝ ↦ ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ) / (twistsUpTo X).card)
        atTop (𝓝 δ) ∧
      Tendsto (fun X : ℝ ↦ (((twistsUpTo X).filter (CentralProductNonzero E₁ E₂)).card : ℝ) /
        (twistsUpTo X).card) atTop (𝓝 δ) := by
  obtain ⟨δ,hδ⟩ := exists_density_bothRootNumbersPositive _ _ hper₁ hper₂
  obtain ⟨c,hc,hD⟩ := exists_positive_density_twists
  have hz := tendsto_pair_count_difference _ _ hg₁ hg₂ hf₁ hf₂
  -- Convert the error measured against X to one measured against all signed parameters.
  have h := hδ.sub (hz.div hD hc.ne')
  simp only [zero_div, sub_zero] at h
  refine ⟨δ,hδ,h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hX.ne', ← sub_div, sub_sub_cancel]

end Diaconu.Rational
