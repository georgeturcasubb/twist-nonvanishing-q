module

public import Diaconu.Rational.FiniteFamily
import Diaconu.Rational.CorankEstimate
import Diaconu.Rational.FamilyCounting

/-!
# Prescribed Selmer coranks in realized sign classes (Remark 5.4.2)

The final paragraph of §5.4 uses parity in both directions. Once Smith
removes coranks at least two, the sign distinguishes zero from one.
Each input concerns Selmer coranks, so this argument applies to arbitrary curves.
-/

public section

namespace Diaconu.Rational

open Filter Classical
open scoped Topology

attribute [-instance] Fintype.decidableForallFintype in
/-- Remark 5.4.2, lines 386–390. For arbitrary curves, Smith's distribution
and Monsky's parity force corank zero at positive signs and corank one at
negative signs for almost every twist in each realized class. The same proof
allows finite local restrictions; use `S = ∅` for the sign class alone. -/
theorem prescribedSelmerCorankDensity {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (positive : ι → Bool) (S : Finset RationalPlace) (d₀ : TwistParameter)
    (hPer : ∀ i, RootNumberPeriodicFor (E i)) (h₀ : ∀ i, MatchesRootNumber (E i) (positive i) d₀)
    (corank : RationalEllipticCurve → ℕ)
    (parity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val ↔ Even (corank A))
    (hDist : ∀ i, CorankDistributionFor corank (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E positive S d₀ X
      ((D.filter (fun d ↦ ∀ i, corank (integerQuadraticTwist (E i) ⟨d.val, d.property.1⟩) =
        if positive i then 0 else 1)).card : ℝ) / D.card) atTop (𝓝 1) := by
  let r := fun i (d : TwistParameter) ↦ corank (integerQuadraticTwist (E i) ⟨d.val, d.property.1⟩)
  -- Count large coranks in the unrestricted signed family for each curve first.
  let Z := fun i X ↦ (twistsUpTo X).filter (fun d ↦ 2 ≤ r i d)
  have hZ (i : ι) : Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_card_squarefree_corank_ge_two_div corank (E i) (hDist i)
  refine relativeDensityOne_of_fewExceptions _ (fun d ↦ ∀ i, r i d = if positive i then 0 else 1)
    (exists_pos_eventually_le_prescribedTwistsUpTo E positive S d₀ hPer h₀) ?_
  apply squeeze_zero' (g := fun X ↦ ((Finset.univ.biUnion fun i ↦ Z i X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    apply div_le_div_of_nonneg_right _ hx.le
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro d hd
    obtain ⟨hD, hbad⟩ := Finset.mem_filter.mp hd
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hbad
    rw [prescribedTwistsUpTo, Finset.mem_filter] at hD
    obtain ⟨hdX, hsign, _⟩ := hD
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hdX, ?_⟩⟩
    -- A wrong corank at this coordinate must be at least two, by its prescribed parity.
    have hp : HasPositiveRootNumber (quadraticTwist (E i) d) ↔ Even (r i d) :=
      parity (integerQuadraticTwist (E i) ⟨d.val, d.property.1⟩)
    have h := hsign i
    cases he : positive i <;> simp only [MatchesRootNumber, he, Bool.false_eq_true, ite_false, ite_true] at h hi
    · have hnot := hp.not.mp h
      by_contra! hsmall
      exact hnot ⟨0, by omega⟩
    · obtain ⟨k, hk⟩ := hp.mp h
      omega
  · exact tendsto_card_biUnion_div Z hZ

end Diaconu.Rational
