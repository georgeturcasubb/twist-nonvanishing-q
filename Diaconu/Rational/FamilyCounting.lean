module

public import Diaconu.Rational.Counting

/-!
# Removing a finite union of exceptional sets (§§5.2–5.4)

The same size argument applies to a pair, a fixed finite family or a
family with prescribed local conditions. Only the linear lower bound and
the size estimates on exceptions are used (lines 319–389).
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- Finitely many sets of size `o(X)` have union of size `o(X)`. -/
theorem tendsto_card_biUnion_div {ι α : Type*} [Fintype ι] [DecidableEq α]
    (Z : ι → ℝ → Finset α)
    (hZ : ∀ i, Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X ↦ ((Finset.univ.biUnion fun i ↦ Z i X).card : ℝ) / X) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun X ↦ ∑ i, ((Z i X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hX.le
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := fun i ↦ Z i X))
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hZ i)

/-- In a family of at least `cX` twists, removing `o(X)` exceptions leaves relative density one. -/
theorem relativeDensityOne_of_fewExceptions {α : Type*} (D : ℝ → Finset α) (good : α → Prop)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((D X).card : ℝ))
    (hbad : Tendsto (fun X ↦ (((D X).filter fun d ↦ ¬good d).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X ↦ (((D X).filter good).card : ℝ) / (D X).card) atTop (𝓝 1) := by
  obtain ⟨c, hc, hcount⟩ := hpos
  -- The lower bound cX converts a little-o estimate in X into a relative estimate.
  have hratio : Tendsto (fun X ↦ (((D X).filter fun d ↦ ¬good d).card : ℝ) / (D X).card)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (g := fun X ↦ (((D X).filter fun d ↦ ¬good d).card : ℝ) / X / c)
    · filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hlow hX
      rw [div_div, mul_comm X c]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc hX) hlow
    · simpa only [zero_div] using hbad.div_const c
  -- Subtract the exceptional fraction from one, once the denominator is positive.
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hlow hX
  have hD := (mul_pos hc hX).trans_le hlow
  have hpart : (((D X).filter good).card : ℝ) + ((D X).filter fun d ↦ ¬good d).card =
      (D X).card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := D X) good
  field_simp [hD.ne']
  linarith only [hpart]

/-- A set containing a density-one subfamily of a linearly growing family is infinite. -/
theorem infinite_of_relativeDensityOne {α : Type*} (D : ℝ → Finset α) (good : α → Prop)
    {A : Set α} (hA : ∀ X, ∀ d ∈ D X, good d → d ∈ A)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((D X).card : ℝ))
    (hgood : Tendsto (fun X ↦ (((D X).filter good).card : ℝ) / (D X).card) atTop (𝓝 1)) :
    A.Infinite := by
  intro hfin
  obtain ⟨c, hc, hcount⟩ := hpos
  -- If the target set were finite, choose a cutoff where half the family already exceeds it.
  have hhalf := hgood.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨X, hlarge, hX, hlow, hratio⟩ :=
    ((eventually_gt_atTop (2 * hfin.toFinset.card / c : ℝ)).and
      ((eventually_gt_atTop (0 : ℝ)).and (hcount.and hhalf))).exists
  have hupper : ((D X).filter good).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro d hd
    exact hfin.mem_toFinset.mpr (hA X d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
  have h₁ := (div_lt_iff₀ hc).mp hlarge
  have h₂ := (lt_div_iff₀ ((mul_pos hc hX).trans_le hlow)).mp hratio
  have h₃ : (((D X).filter good).card : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast hupper
  linarith only [h₁, h₂, hlow, h₃]

end Diaconu.Rational
