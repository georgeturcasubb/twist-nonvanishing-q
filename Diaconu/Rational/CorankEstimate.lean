module

public import Diaconu.Rational.CorankDistribution
import Diaconu.Rational.TwistCount

/-!
# Large Selmer coranks among square-free twists

For the argument of §4.2, the rank-zero and rank-one classes exhaust Smith's
integer family up to an error of size `o(X)`. Forgetting the square-free
condition embeds the twists of larger corank into this same error set.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology Classical

/-- Equation (4.1) of the manuscript. The corank distribution is assumed on all nonzero
integer parameters. The resulting upper bound is for the signed square-free subfamily. -/
theorem tendsto_card_squarefree_corank_ge_two_div (corank : RationalEllipticCurve → ℕ)
    (E : RationalEllipticCurve) (hDist : CorankDistributionFor corank E) :
    Tendsto (fun X : ℝ ↦ (((twistsUpTo X).filter fun d ↦
      2 ≤ corank (integerQuadraticTwist E ⟨d.val, d.property.1⟩)).card : ℝ) / X) atTop (𝓝 0) := by
  let rank := fun d ↦ corank (integerQuadraticTwist E d)
  let count := fun (r : ℕ) (X : ℝ) ↦ (((nonzeroIntegersUpTo X).filter fun d ↦ rank d = r).card : ℝ)
  let large := fun X ↦ (nonzeroIntegersUpTo X).filter fun d ↦ 2 ≤ rank d
  let sq := fun X ↦ (twistsUpTo X).filter fun d ↦ 2 ≤ rank ⟨d.val, d.property.1⟩
  have hzero : Tendsto (fun X ↦ count 0 X / (2 * X)) atTop (𝓝 (1 / 2 : ℝ)) := hDist 0
  have hone : Tendsto (fun X ↦ count 1 X / (2 * X)) atTop (𝓝 (1 / 2 : ℝ)) := hDist 1
  -- Subtract both disjoint classes before passing to square-free parameters.
  -- The factor 2 converts Smith's normalization by 2X to the desired count divided by X.
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero |>.sub hone).const_mul 2
  norm_num at hlim
  change Tendsto (fun X : ℝ ↦ ((sq X).card : ℝ) / X) atTop (𝓝 0)
  apply squeeze_zero' (g := fun X ↦ 2 * (1 - count 0 X / (2 * X) - count 1 X / (2 * X)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    -- Forgetting the square-free condition keeps the signed integer d itself.
    -- Thus each square-free twist of corank ≥ 2 contributes a distinct integer to the remainder.
    have hinj : (sq X).card ≤ (large X).card := by
      apply Finset.card_le_card_of_injOn (fun d : TwistParameter ↦ (⟨d.val, d.property.1⟩ : {z : ℤ // z ≠ 0}))
      · intro d hd
        obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_filter.mpr ⟨?_, hge⟩
        simpa only [nonzeroIntegersUpTo, twistsUpTo, Finset.mem_subtype] using hmem
      · intro d _ e _ h
        exact Subtype.ext (congrArg (fun z : {z : ℤ // z ≠ 0} ↦ z.val) h)
    let D := nonzeroIntegersUpTo X
    -- Partition the full interval by corank. Removing 0 and then 1 leaves exactly corank ≥ 2.
    have hpart : (D.filter (fun d ↦ rank d = 0)).card +
        (D.filter (fun d ↦ rank d = 1)).card + (large X).card = D.card := by
      rw [← Finset.card_filter_add_card_filter_not (p := fun d ↦ rank d = 0) (s := D), add_assoc]
      congr 1
      rw [← Finset.card_filter_add_card_filter_not (p := fun d ↦ rank d = 1)
        (s := D.filter fun d ↦ ¬ rank d = 0)]
      congr 1 <;> apply congrArg Finset.card <;> ext d <;>
        simp only [large, D, Finset.mem_filter]
      all_goals
        by_cases hd : d ∈ nonzeroIntegersUpTo X <;> simp only [hd, true_and, false_and, iff_self]
        omega
    have hpartR : count 0 X + count 1 X + ((large X).card : ℝ) = (D.card : ℝ) := by
      dsimp only [count, D]
      exact_mod_cast hpart
    have hbound := card_nonzeroIntegersUpTo_le hX.le
    change (D.card : ℝ) ≤ _ at hbound
    -- Even for a nonintegral cutoff, the full interval contains at most 2X nonzero integers.
    -- Subtracting the two known counts gives an upper bound for the square-free remainder.
    have hnum : ((sq X).card : ℝ) ≤ 2 * X - count 0 X - count 1 X := by
      linarith only [hpartR, hbound, Nat.cast_le (α := ℝ) |>.mpr hinj]
    calc
      _ ≤ (2 * X - count 0 X - count 1 X) / X := div_le_div_of_nonneg_right hnum hX.le
      _ = _ := by field_simp
  · exact hlim

end Diaconu.Rational
