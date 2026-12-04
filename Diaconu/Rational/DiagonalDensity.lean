module

public import Diaconu.Rational.PairDensity
public import Diaconu.Rational.DensityComparison

/-!
# The diagonal pair and the converse to Theorem 1.2.2 (Remark 5.1.1)

On two copies of one curve, simultaneous nonvanishing means rank zero.
The relative proportion on positive signs is multiplied by their signed
half-density to recover the absolute density in Remark 5.1.1 (lines 325–326).
-/

public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- On the diagonal, the simultaneous-positive family has density one half
in the full signed family (§6.1.2). -/
theorem tendsto_diagonal_positiveSign_density (E : RationalEllipticCurve)
    (h : PositiveRootNumberDensityFor E) :
    Tendsto (fun X : ℝ ↦ ((positiveSignTwistsUpTo E E X).card : ℝ) / (twistsUpTo X).card)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  apply h.congr
  intro X
  have hh : positiveSignTwistsUpTo E E X =
      (twistsUpTo X).filter (fun d ↦ HasPositiveRootNumber (quadraticTwist E d)) := by
    ext d
    simp [positiveSignTwistsUpTo, BothRootNumbersPositive]
  rw [hh]

/-- In the absence of a common positive sign the central product vanishes
for every parameter, so its density is zero (§§1.2.6, 6.1.2). -/
theorem tendsto_centralProduct_density_zero_of_no_common_twist (E₁ E₂ : RationalEllipticCurve)
    (hf₁ : TwistFunctionalEquationsFor E₁) (hf₂ : TwistFunctionalEquationsFor E₂)
    (h : ¬∃ d : TwistParameter, BothRootNumbersPositive E₁ E₂ d) :
    Tendsto (proportion twistsUpTo (CentralProductNonzero E₁ E₂)) atTop (𝓝 0) := by
  -- A nonzero product would give two rank-zero twists, hence a common positive sign.
  have hn (d : TwistParameter) : ¬ CentralProductNonzero E₁ E₂ d := by
    rintro ⟨L₁,L₂,h₁,h₂,hp⟩
    exact h ⟨d,hasPositiveRootNumber_of_analyticRank_zero hf₁
      ((hasAnalyticRank_zero_iff h₁).mpr (left_ne_zero_of_mul hp)),
      hasPositiveRootNumber_of_analyticRank_zero hf₂
        ((hasAnalyticRank_zero_iff h₂).mpr (right_ne_zero_of_mul hp))⟩
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr
  intro X
  simp only [proportion, filter_false_of_mem (fun d _ ↦ hn d), card_empty, Nat.cast_zero, zero_div]

/-- The density-one assertion for every compatible pair is equivalent to the
rank-zero half-density for every curve. In the converse direction it suffices to
apply the assumption to two copies of the same curve. -/
theorem forall_pair_density_one_iff_rankZeroDensity
    (hPer : ∀ E, RootNumberPeriodicFor E) (hSign : ∀ E, PositiveRootNumberDensityFor E)
    (hFE : ∀ E, TwistFunctionalEquationsFor E) :
    (∀ E₁ E₂, (∃ d : TwistParameter, BothRootNumbersPositive E₁ E₂ d) →
      Tendsto (proportion (positiveSignTwistsUpTo E₁ E₂) (CentralProductNonzero E₁ E₂))
        atTop (𝓝 1)) ↔ ∀ E, AnalyticRankDensityFor E 0 := by
  constructor
  · intro hpair E
    let D := positiveSignTwistsUpTo E E
    have hD := tendsto_diagonal_positiveSign_density E (hSign E)
    -- Half-density guarantees an actual common seed for the diagonal pair.
    have hpos : ∀ᶠ X : ℝ in atTop, 0 < ((D X).card : ℝ) := by
      filter_upwards [hD.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX
      exact (div_pos_iff.mp hX |>.resolve_right (fun h ↦ not_lt_of_ge (Nat.cast_nonneg _) h.1)).1
    obtain ⟨X,hX⟩ := hpos.exists
    obtain ⟨d,hd⟩ := card_pos.mp (Nat.cast_pos.mp hX)
    have hg := hpair E E ⟨d,(mem_filter.mp (show d ∈ (twistsUpTo X).filter _ from hd)).2⟩
    have hc (X : ℝ) : (D X).filter (CentralProductNonzero E E) =
        (twistsUpTo X).filter (fun d ↦ HasAnalyticRank (quadraticTwist E d) 0) := by
      ext d
      simp only [D, positiveSignTwistsUpTo, BothRootNumbersPositive, and_self, mem_filter, and_assoc]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨_,L,_,hL,_,hp⟩
        exact (hasAnalyticRank_zero_iff hL).mpr (left_ne_zero_of_mul hp)
      · intro hr
        have hsign := hasPositiveRootNumber_of_analyticRank_zero (hFE E) hr
        refine ⟨hsign, ?_⟩
        obtain ⟨_,L,_,_,hL,_⟩ := hsign
        have hn := (hasAnalyticRank_zero_iff hL).mp hr
        exact ⟨L,L,hL,hL,mul_ne_zero hn hn⟩
    -- Multiply the density inside the sign class by its density in the full signed family.
    have hl := hg.mul hD
    rw [one_mul] at hl
    apply hl.congr'
    filter_upwards [hpos] with X hp
    change (((D X).filter _).card : ℝ) / (D X).card * ((D X).card / (twistsUpTo X).card) = _
    rw [div_mul_div_cancel₀ hp.ne', hc]
  · intro hr E₁ E₂ hcommon
    exact (simultaneousNonvanishingOfRankZeroDensity E₁ E₂ (hr E₁) (hr E₂) (hPer E₁) (hPer E₂)
      (hSign E₁) (hSign E₂) (hFE E₁) (hFE E₂) hcommon).1

end Diaconu.Rational
