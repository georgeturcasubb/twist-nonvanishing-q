module

public import Diaconu.Rational.TilingCurve
public import Diaconu.Rational.FamilyInputs
public import Diaconu.Rational.DensityComparison
import Diaconu.Rational.SignedDensity

/-!
# The negligible exceptions in the tiling application (§6.5)

In Corollary 6.5.2 the rank estimates count signed parameters. The tiling
criterion uses a positive d greater than three and both twists d and −d.
Negation preserves the height, and the initial three parameters have density zero.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- The parameter of the second twist in §6.5 is the negative of the first. -/
def oppositeParameter (d : TwistParameter) : TwistParameter :=
  ⟨-d.val, neg_ne_zero.mpr d.property.1, Int.squarefree_natAbs.mp
    (by simpa only [Int.natAbs_neg] using Int.squarefree_natAbs.mpr d.property.2)⟩

/-- A positive parameter is typical if neither signed twist is exceptional and `d > 3`.
The last inequality is the range of the geometric tiling criterion. -/
def TilingExceptional (Z : TwistParameter → Prop) (d : TwistParameter) : Prop :=
  Z d ∨ Z (oppositeParameter d) ∨ d.val ≤ 3

/-- The finite initial range and the two copies of a signed exceptional set
have density zero among the positive square-free parameters. -/
theorem tendsto_tilingExceptional {Z : TwistParameter → Prop}
    (hZ : Tendsto (fun X ↦ (((twistsUpTo X).filter Z).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (proportion positiveParametersUpTo (TilingExceptional Z)) atTop (𝓝 0) := by
  apply tendsto_proportion_zero_of_card_div _ ⟨1/8, by norm_num, eventually_positive_twists_lower⟩
  let B := fun X ↦ (twistsUpTo X).filter Z
  let F := twistsUpTo 3
  apply squeeze_zero' (g := fun X ↦ ((B X).card : ℝ) / X + (B X).card / X + F.card / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hX.le
    let D := positiveParametersUpTo X
    let neg := D.filter (fun d ↦ Z (oppositeParameter d))
    -- Negation injects the exceptional opposite twists into the original signed count.
    have hneg : neg.card ≤ (B X).card := by
      apply Finset.card_le_card_of_injOn oppositeParameter
      · intro d hd
        obtain ⟨hd,hz⟩ := Finset.mem_filter.mp (show d ∈ D.filter _ from hd)
        obtain ⟨hdX, _⟩ := Finset.mem_filter.mp (show d ∈ (twistsUpTo X).filter _ from hd)
        apply Finset.mem_filter.mpr ⟨mem_twistsUpTo.mpr ?_, hz⟩
        simpa only [oppositeParameter, Int.cast_neg, abs_neg] using mem_twistsUpTo.mp hdX
      · intro d _ e _ h
        exact Subtype.ext (neg_inj.mp (congrArg Subtype.val h))
    -- The only other failures are already exceptional at d, or lie in the fixed initial range.
    have hsub : D.filter (TilingExceptional Z) ⊆ (B X ∪ neg) ∪ F := by
      intro d hd
      obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdX, hp⟩ := Finset.mem_filter.mp (show d ∈ (twistsUpTo X).filter _ from hd)
      rcases h with hz | hz | hsmall
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdX,hz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,hz⟩))
      · apply Finset.mem_union_right _ (mem_twistsUpTo.mpr ?_)
        rw [abs_of_pos (by exact_mod_cast hp)]
        exact_mod_cast hsmall
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hneg _)) _))
    exact_mod_cast hc
  · simpa only [B, id_eq, zero_add, add_zero] using
      (hZ.add hZ).add ((tendsto_const_nhds (x := (F.card : ℝ))).div_atTop tendsto_id)

end Diaconu.Rational
