module

public import Diaconu.Rational.FamilyCounting

/-!
# Comparing properties away from a negligible exceptional set

For the density computations of §§6.1 and 6.5, the denominator is a finite
family at each cutoff. Two conditions with density-zero symmetric difference
have the same limiting proportion in that family.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

variable {α : Type*} (D : ℝ → Finset α)

/-- Proportion of a finite cutoff satisfying a predicate. -/
@[expose] noncomputable def proportion (P : α → Prop) (X : ℝ) : ℝ :=
  (((D X).filter P).card : ℝ) / (D X).card

/-- Both cardinalities are nonnegative, including at an empty cutoff. -/
theorem proportion_nonneg (P : α → Prop) (X : ℝ) : 0 ≤ proportion D P X := by
  unfold proportion
  positivity

/-- Filtering cannot select more elements than the denominator contains. -/
theorem proportion_le_one (P : α → Prop) (X : ℝ) : proportion D P X ≤ 1 := by
  unfold proportion
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- A linearly growing denominator absorbs an exceptional count of size o(X). -/
theorem tendsto_proportion_zero_of_card_div {P : α → Prop}
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((D X).card : ℝ))
    (hbad : Tendsto (fun X ↦ (((D X).filter P).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (proportion D P) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcount⟩ := hpos
  apply squeeze_zero' (Eventually.of_forall (proportion_nonneg D P))
    (g := fun X ↦ (((D X).filter P).card : ℝ) / X / c)
  · filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hlow hX
    rw [div_div, mul_comm X c]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc hX) hlow
  · simpa only [zero_div] using hbad.div_const c

/-- It suffices that the implication hold on the cutoff itself. -/
theorem proportion_le_add_of_imp {P Q bad : α → Prop} {X : ℝ}
    (h : ∀ d ∈ D X, P d → Q d ∨ bad d) :
    proportion D P X ≤ proportion D Q X + proportion D bad X := by
  unfold proportion
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hc : ((D X).filter P).card ≤ ((D X).filter Q).card + ((D X).filter bad).card := by
    apply (Finset.card_le_card (t := (D X).filter Q ∪ (D X).filter bad) ?_).trans (Finset.card_union_le _ _)
    intro d hd
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hd
    simpa only [Finset.mem_union, Finset.mem_filter, hd, true_and] using h d hd hp
  exact_mod_cast hc

/-- Two properties agreeing off a density-zero set have the same limiting proportion. -/
theorem tendsto_proportion_congr_off {P Q bad : α → Prop} {r : ℝ}
    (h : ∀ X, ∀ d ∈ D X, ¬bad d → (P d ↔ Q d))
    (hbad : Tendsto (proportion D bad) atTop (𝓝 0))
    (hQ : Tendsto (proportion D Q) atTop (𝓝 r)) :
    Tendsto (proportion D P) atTop (𝓝 r) := by
  -- The two counts can differ in either direction by at most the exceptional count.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun X ↦ proportion D Q X - proportion D bad X)
    (h := fun X ↦ proportion D Q X + proportion D bad X)
  · simpa only [sub_zero] using hQ.sub hbad
  · simpa only [add_zero] using hQ.add hbad
  · intro X
    apply sub_le_iff_le_add.mpr (proportion_le_add_of_imp D ?_)
    exact fun d hd hq ↦ or_iff_not_imp_right.mpr (fun hb ↦ (h X d hd hb).mpr hq)
  · intro X
    apply proportion_le_add_of_imp D
    exact fun d hd hp ↦ or_iff_not_imp_right.mpr (fun hb ↦ (h X d hd hb).mp hp)

/-- On eventually nonempty cutoffs the complementary proportion tends to one minus the density. -/
theorem tendsto_proportion_not {P : α → Prop} {r : ℝ}
    (hne : ∀ᶠ X : ℝ in atTop, (D X).Nonempty)
    (h : Tendsto (proportion D P) atTop (𝓝 r)) :
    Tendsto (proportion D (fun d ↦ ¬ P d)) atTop (𝓝 (1-r)) := by
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr'
  filter_upwards [hne] with X hn
  -- Once the denominator is positive, the two complementary proportions add to one.
  have hc : ((D X).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
  have hpart : (((D X).filter P).card : ℝ) + ((D X).filter (fun d ↦ ¬P d)).card = (D X).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := D X) P
  dsimp only [proportion]
  rw [← div_self hc, ← sub_div, ← hpart, add_sub_cancel_left]
  congr! 5

end Diaconu.Rational
