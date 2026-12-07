module

public import Diaconu.Rational.TilingExceptions
import Diaconu.Rational.TilingResidueDensity

/-!
# Central values and triangular dissections (Corollary 6.5.2)

Corollary 6.5.2 uses the FLPT root-number table to single out five residue classes for which both
twists, by `d` and by `-d`, have positive sign. Smith, Monsky and the
abelian-two-division converse give rank zero for both twists away from an
exceptional set of density zero. Kolyvagin's theorem then excludes a tiling.
With the additional rank-one density, Gross–Zagier and Kolyvagin also give
the converse on the complementary classes, through the FLPT tiling criterion.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- Both central values in §6.5.2(i) are nonzero. -/
def TilingCentralValuesNonzero (d : TwistParameter) : Prop :=
  ∀ e ∈ ({d, oppositeParameter d} : Finset TwistParameter),
    ∃ L : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist tilingCurve e) L ∧ L 1 ≠ 0

/-- Positive Mordell–Weil rank, expressed by an actual rational point of infinite order. -/
def HasPointOfInfiniteOrder (W : WeierstrassCurve ℚ) : Prop :=
  ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P

/-- Both central values are nonzero exactly when both twists have analytic rank zero. -/
private theorem both_values_iff (d : TwistParameter) :
    TilingCentralValuesNonzero d ↔
      HasAnalyticRank (quadraticTwist tilingCurve d) 0 ∧
      HasAnalyticRank (quadraticTwist tilingCurve (oppositeParameter d)) 0 := by
  simp [TilingCentralValuesNonzero, ← hasAnalyticRank_zero_iff_exists_central_nonzero]

/-- The linear lower bound for positive square-free parameters makes the denominator eventually positive. -/
private theorem eventually_positiveParameters_nonempty :
    ∀ᶠ X : ℝ in atTop, (positiveParametersUpTo X).Nonempty := by
  filter_upwards [eventually_positive_twists_lower, eventually_gt_atTop (0 : ℝ)] with X hl hx
  exact Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hx).trans_le hl))

local notation "curveAt" => quadraticTwist tilingCurve

/-- A positive-sign twist missed by the rank-zero conclusion of Proposition 4.2.1. -/
private def positiveException (d : TwistParameter) : Prop :=
  HasPositiveRootNumber (curveAt d) ∧ ¬ HasAnalyticRank (curveAt d) 0

/-- The tiling curve has rational two-torsion of full rank, so the abelian converse applies to its twists. -/
private theorem positiveException_small {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter positiveException).card : ℝ) / X) atTop (𝓝 0) := by
  have h := tendsto_positiveRankExceptions_of_alternatives (E := tilingCurve)
    (Or.inl (Or.inr ⟨hasAbelianTwoDivisionField_tilingCurve, selmer⟩))
  convert h using 1
  congr! 5

variable (table : ∀ d : TwistParameter, 0 < d.val → (tilingResidue d ↔
  HasPositiveRootNumber (curveAt d) ∧ HasPositiveRootNumber (curveAt (oppositeParameter d))))

include table

/-- Nonvanishing of both factors forces the two positive signs in the FLPT table. -/
private theorem residue_of_nonzero (hFE : TwistFunctionalEquationsFor tilingCurve)
    (d : TwistParameter) (hd : 0 < d.val) (hg : TilingCentralValuesNonzero d) : tilingResidue d :=
  (table d hd).mpr ⟨hasPositiveRootNumber_of_analyticRank_zero hFE ((both_values_iff d).mp hg).1,
    hasPositiveRootNumber_of_analyticRank_zero hFE ((both_values_iff d).mp hg).2⟩

/-- In a selected residue class, both signs are positive. Removing the exceptions
for each of the two twist parameters then gives rank zero at both. -/
private theorem both_ranks_of_typical (d : TwistParameter) (hd : 0 < d.val)
    (hr : tilingResidue d) (hz : ¬TilingExceptional positiveException d) :
    HasAnalyticRank (curveAt d) 0 ∧ HasAnalyticRank (curveAt (oppositeParameter d)) 0 := by
  obtain ⟨h₁, h₂⟩ := (table d hd).mp hr
  exact ⟨Classical.byContradiction (fun h ↦ hz (Or.inl ⟨h₁, h⟩)),
    Classical.byContradiction (fun h ↦ hz (Or.inr (Or.inl ⟨h₂, h⟩)))⟩

omit table in
/-- The five residue classes of FLPT have density `7/24` among positive square-free parameters. -/
private theorem residueDensity : Tendsto (proportion positiveParametersUpTo tilingResidue)
    atTop (𝓝 (7/24 : ℝ)) := by
  unfold proportion
  exact tendsto_tilingResidue_density

/-- Corollary 6.5.2(i), using the two-sign table of FLPT, Lemma A.4. -/
theorem tilingCentralValueDensity (hFE : TwistFunctionalEquationsFor tilingCurve)
    {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField) :
    Tendsto (proportion (fun X ↦ (positiveParametersUpTo X).filter tilingResidue)
      TilingCentralValuesNonzero) atTop (𝓝 1) ∧
    (∀ d : TwistParameter, 0 < d.val → ¬ tilingResidue d → ¬ TilingCentralValuesNonzero d) ∧
    Tendsto (proportion positiveParametersUpTo TilingCentralValuesNonzero) atTop (𝓝 (7/24 : ℝ)) := by
  have hg := tendsto_proportion_congr_off positiveParametersUpTo (P := TilingCentralValuesNonzero)
    (bad := TilingExceptional positiveException) (fun _ d hd hz ↦
      ⟨residue_of_nonzero table hFE d (Finset.mem_filter.mp hd).2, fun hr ↦
        (both_values_iff d).mpr (both_ranks_of_typical table d (Finset.mem_filter.mp hd).2 hr hz)⟩)
    (tendsto_tilingExceptional (positiveException_small selmer)) residueDensity
  -- Divide the absolute nonvanishing density by the density of the five classes.
  have hrel := hg.div residueDensity (by norm_num : (7/24 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (7/24 : ℝ) ≠ 0)] at hrel
  refine ⟨hrel.congr' ?_, fun d hp hn h ↦ hn (residue_of_nonzero table hFE d hp h), hg⟩
  filter_upwards [eventually_positiveParameters_nonempty] with X hn
  have hc : ((positiveParametersUpTo X).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
  simp only [Pi.div_apply, proportion, div_div_div_cancel_right₀ hc]
  congr 3
  ext d
  simp only [Finset.mem_filter, and_assoc]
  exact and_congr_right (fun hd ↦ (and_iff_right_of_imp (residue_of_nonzero table hFE d
    (Finset.mem_filter.mp hd).2)).symm)

omit table in
/-- Inclusion on the positive square-free parameters is sufficient to compare their proportions. -/
private theorem proportion_mono_on (P Q : TwistParameter → Prop) (X : ℝ)
    (h : ∀ d ∈ positiveParametersUpTo X, P d → Q d) :
    proportion positiveParametersUpTo P X ≤ proportion positiveParametersUpTo Q X := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨hd,hP⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd,h d hd hP⟩

variable (geometry : ∀ d : TwistParameter, 3 < d.val → (IsTilingNumber d ↔
    HasPointOfInfiniteOrder (curveAt d) ∨ HasPointOfInfiniteOrder (curveAt (oppositeParameter d))))
  (kolyvagin : ∀ A : RationalEllipticCurve, HasAnalyticRank A.val 0 → ¬HasPointOfInfiniteOrder A.val)

include geometry kolyvagin

/-- Corollary 6.5.2(ii). The two rank-zero twists rule out a dissection for a
typical parameter in the five residue classes, by the geometric criterion. -/
theorem nonTilingLowerDensity {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField) :
    7/24 ≤ liminf (proportion positiveParametersUpTo (fun d ↦ ¬IsTilingNumber d)) atTop := by
  let Q := fun d ↦ tilingResidue d ∧ ¬TilingExceptional positiveException d
  have hQ : Tendsto (proportion positiveParametersUpTo Q) atTop (𝓝 (7/24 : ℝ)) :=
    tendsto_proportion_congr_off _ (fun _ _ _ hn ↦ and_iff_left hn)
      (tendsto_tilingExceptional (positiveException_small selmer)) residueDensity
  -- On these classes, a dissection would force an infinite-order point on one
  -- of two rank-zero twists. Removing the three small parameters permits FLPT.
  have hsub (X : ℝ) : proportion positiveParametersUpTo Q X ≤
      proportion positiveParametersUpTo (fun d ↦ ¬IsTilingNumber d) X := by
    apply proportion_mono_on
    intro d hd hQd ht
    obtain ⟨hr, hz⟩ := hQd
    have hlarge : 3 < d.val := lt_of_not_ge (fun h ↦ hz (Or.inr (Or.inr h)))
    have ranks := both_ranks_of_typical table d (Finset.mem_filter.mp hd).2 hr hz
    rcases (geometry d hlarge).mp ht with h | h
    · exact kolyvagin (integerQuadraticTwist tilingCurve ⟨d.val,d.property.1⟩) ranks.1 h
    · exact kolyvagin (integerQuadraticTwist tilingCurve ⟨_,(oppositeParameter d).property.1⟩) ranks.2 h
  rw [← hQ.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hsub)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (proportion_nonneg _ Q)))
    (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall (proportion_le_one _ _)))

/-- A negative-sign twist missed by the rank-one conclusion of Proposition 5.4.1. -/
private def negativeException (d : TwistParameter) : Prop :=
  ¬ HasPositiveRootNumber (curveAt d) ∧ ¬ HasAnalyticRank (curveAt d) 1

/-- Either failure of the rank predicted by the sign, before restricting to positive parameters. -/
private def mixedException (d : TwistParameter) : Prop := positiveException d ∨ negativeException d

omit table geometry kolyvagin in
/-- Combine the geometric exceptional estimate at positive signs with analytic rank-one subtraction at negative signs. -/
private theorem mixedExceptions_small {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField)
    (h1 : AnalyticRankDensityFor tilingCurve 1) (hs : PositiveRootNumberDensityFor tilingCurve) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter mixedException).card : ℝ)
      / X) atTop (𝓝 0) := by
  -- The rank-one density and sign balance give o(X) exceptions on the complementary sign.
  have hn : Tendsto (fun X ↦ (((twistsUpTo X).filter negativeException).card : ℝ) / X)
      atTop (𝓝 0) := by
    convert tendsto_negativeRankExceptions_of_rankOneDensity h1 hs using 1
    congr! 5
  -- The union bound adds the exceptions for the two signs.
  apply squeeze_zero' (g := fun X ↦ (((twistsUpTo X).filter positiveException).card : ℝ)/X +
    (((twistsUpTo X).filter negativeException).card : ℝ)/X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    rw [← add_div]
    have heq : (twistsUpTo X).filter mixedException =
        (twistsUpTo X).filter positiveException ∪ (twistsUpTo X).filter negativeException := by
      ext d
      simp only [mixedException, Finset.mem_filter, Finset.mem_union, and_or_left]
    rw [heq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) hx.le
  · simpa only [add_zero] using (positiveException_small selmer).add hn

variable (grossZagierKolyvagin : ∀ A : RationalEllipticCurve, HasAnalyticRank A.val 1 →
  HasPointOfInfiniteOrder A.val)

include grossZagierKolyvagin

omit table geometry in
/-- Off the exceptions, rank zero precludes a rational point of infinite order
by Kolyvagin, while rank one gives such a point by Gross–Zagier and Kolyvagin. -/
private theorem hasPoint_iff_negative (e : TwistParameter) (he : ¬(positiveException e ∨ negativeException e)) :
    HasPointOfInfiniteOrder (curveAt e) ↔ ¬HasPositiveRootNumber (curveAt e) := by
  let A := integerQuadraticTwist tilingCurve ⟨e.val,e.property.1⟩
  constructor
  · intro hpoint hs
    apply kolyvagin A _ hpoint
    exact Classical.byContradiction (fun h ↦ he (Or.inl ⟨hs,h⟩))
  · intro hs
    apply grossZagierKolyvagin A
    exact Classical.byContradiction (fun h ↦ he (Or.inr ⟨hs,h⟩))

/-- For typical parameters greater than three, FLPT gives a tiling when either
twist has positive Mordell–Weil rank. Its two signs therefore determine the answer. -/
private theorem tilingNumber_iff_outside_residues (d : TwistParameter)
    (hp : 0 < d.val) (hz : ¬TilingExceptional mixedException d) :
    IsTilingNumber d ↔ ¬tilingResidue d := by
  have hlarge : 3 < d.val := lt_of_not_ge (fun h ↦ hz (Or.inr (Or.inr h)))
  have h₁ := hasPoint_iff_negative kolyvagin grossZagierKolyvagin d
    (fun h ↦ hz (Or.inl h))
  have h₂ := hasPoint_iff_negative kolyvagin grossZagierKolyvagin (oppositeParameter d)
    (fun h ↦ hz (Or.inr (Or.inl h)))
  exact (geometry d hlarge).trans ((or_congr h₁ h₂).trans
    (not_and_or.symm.trans (not_congr (table d hp)).symm))

/-- Corollary 6.5.2(iii). Rank-one density enters on the negative-sign twists. -/
theorem tilingNumberDensity {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField)
    (h1 : AnalyticRankDensityFor tilingCurve 1) (hs : PositiveRootNumberDensityFor tilingCurve) :
    Tendsto (proportion positiveParametersUpTo IsTilingNumber) atTop (𝓝 (17/24 : ℝ)) := by
  -- The unconditional five-class density gives the density of its complement.
  -- Under the rank-one input, the tiling indicator agrees there off o(X) exceptions.
  have hn := tendsto_proportion_not positiveParametersUpTo eventually_positiveParameters_nonempty residueDensity
  rw [show (1 : ℝ) - 7/24 = 17/24 by norm_num] at hn
  apply tendsto_proportion_congr_off positiveParametersUpTo (P := IsTilingNumber)
    (Q := fun d ↦ ¬tilingResidue d) (bad := TilingExceptional mixedException) _
    (tendsto_tilingExceptional (mixedExceptions_small selmer h1 hs)) hn
  exact fun _ d hd ↦ tilingNumber_iff_outside_residues table geometry kolyvagin
    grossZagierKolyvagin d (Finset.mem_filter.mp hd).2

/-- **Corollary 6.5.2**. The square-free count giving `7/24` is proved in the
library. The root-number table, the tiling criterion, modularity and the
cited arithmetic rank theorems are explicit inputs. -/
theorem tilingNumbers (hs : PositiveRootNumberDensityFor tilingCurve) (hFE : TwistFunctionalEquationsFor tilingCurve)
    {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField) :
    Tendsto (proportion (fun X ↦ (positiveParametersUpTo X).filter tilingResidue)
      TilingCentralValuesNonzero) atTop (𝓝 1) ∧
    (∀ d : TwistParameter, 0 < d.val → ¬ tilingResidue d → ¬ TilingCentralValuesNonzero d) ∧
    Tendsto (proportion positiveParametersUpTo TilingCentralValuesNonzero) atTop (𝓝 (7/24 : ℝ)) ∧
    7/24 ≤ liminf (proportion positiveParametersUpTo (fun d ↦ ¬IsTilingNumber d)) atTop ∧
    (AnalyticRankDensityFor tilingCurve 1 →
      Tendsto (proportion positiveParametersUpTo IsTilingNumber) atTop (𝓝 (17/24 : ℝ))) := by
  obtain ⟨hrel, hout, hall⟩ := tilingCentralValueDensity table hFE selmer
  exact ⟨hrel, hout, hall, nonTilingLowerDensity table geometry kolyvagin selmer,
    fun h ↦ tilingNumberDensity table geometry kolyvagin grossZagierKolyvagin selmer h hs⟩

end Diaconu.Rational
