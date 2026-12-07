module

public import Diaconu.Rational.HeegnerFamily
public import Diaconu.Rational.FiniteFamily
import Mathlib.Algebra.Ring.Int.Units

/-!
# Non-vanishing for almost all imaginary quadratic auxiliary fields

Corollary 6.3.1(i), relative to the arithmetic inputs. The cited sign identity
for a curve whose bad primes split implies positive twist sign throughout
the family when the original curve has negative sign.
-/

@[expose] public section

namespace Diaconu.Rational

open Classical Filter
open scoped Topology

/-- The arithmetic sign, using the positive functional equation to distinguish
the two possibilities. Modularity supplies a signed equation. -/
noncomputable def rootSignUnit (W : WeierstrassCurve ℚ) : ℤˣ :=
  if HasPositiveRootNumber W then 1 else -1

/-- The arithmetic sign input in the proof of Corollary 6.3.1(i). The bad primes
of this curve split, so the two signs above each of them agree (Cowland
Kellock–Dokchitser, Lemma 2.8). Good finite places contribute one and the
complex place contributes minus one. The base-change factorization therefore
gives the following identity for the two rational signs. -/
def HeegnerSignFor (E : RationalEllipticCurve) : Prop :=
  ∀ d : TwistParameter, IsHeegnerParameter (badReductionPrimes E) d →
    rootSignUnit E.val * rootSignUnit (quadraticTwist E d) = -1

/-- On the splitting family of a negative-sign curve, its quadratic twist has positive sign. -/
theorem positiveRootNumber_of_heegnerParameter {E : RationalEllipticCurve}
    (hneg : ¬ HasPositiveRootNumber E.val) (signs : HeegnerSignFor E)
    {d : TwistParameter} (hd : IsHeegnerParameter (badReductionPrimes E) d) :
    HasPositiveRootNumber (quadraticTwist E d) := by
  have heq := signs d hd
  by_contra ht
  simp [rootSignUnit, hneg, ht] at heq

/-- A field that splits all bad primes of a family satisfies each curve's splitting condition. -/
theorem IsHeegnerParameter.of_family {ι : Type*} [Fintype ι] {E : ι → RationalEllipticCurve}
    {d : TwistParameter} (hd : IsHeegnerParameter (familyBadReductionPrimes E) d) (i : ι) :
    IsHeegnerParameter (badReductionPrimes (E i)) d :=
  ⟨hd.1, fun p hp ↦ hd.2 p (mem_familyBadReductionPrimes.mpr ⟨i, mem_badReductionPrimes.mp hp⟩)⟩

/-- The two orderings in Corollary 6.3.1(i). -/
inductive QuadraticFieldOrdering
  | radicand
  | discriminant

/-- Imaginary quadratic radicands in the splitting family up to the selected height. -/
noncomputable def heegnerFieldsUpTo (bad : Finset Nat.Primes) (ordering : QuadraticFieldOrdering) :
    ℝ → Finset TwistParameter :=
  match ordering with
  | .radicand => heegnerParametersUpTo bad
  | .discriminant => heegnerParametersByDiscriminant bad

/-- The same count of single-curve exceptions controls both orderings. -/
theorem heegnerDensity_of_nonvanishing {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val) (signs : ∀ i, HeegnerSignFor (E i))
    {corank} (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i))
    (good : TwistParameter → Prop)
    (hgood : ∀ d, IsHeegnerParameter (familyBadReductionPrimes E) d → AllCentralValuesNonzero E d → good d)
    (ordering : QuadraticFieldOrdering) :
    Tendsto (fun X ↦ let D := heegnerFieldsUpTo (familyBadReductionPrimes E) ordering X
      ((D.filter good).card : ℝ) / D.card) atTop (𝓝 1) := by
  -- For either ordering, the family has at least cX members for some positive c.
  let bad := familyBadReductionPrimes E
  let D := heegnerFieldsUpTo bad ordering
  have hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((D X).card : ℝ) := by
    cases ordering with
    | radicand => exact exists_pos_eventually_le_heegnerParameters bad
    | discriminant => exact exists_pos_eventually_le_heegnerDiscriminants bad
  apply relativeDensityOne_of_fewExceptions D good hpos
  -- Within this family, failure of a central value lies in a single-curve exceptional set.
  let Z := fun i X ↦ (twistsUpTo X).filter (fun d ↦
    HasPositiveRootNumber (quadraticTwist (E i) d) ∧ ¬ HasAnalyticRank (quadraticTwist (E i) d) 0)
  have hZ (i : ι) : Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_positiveRankExceptions_of_alternatives (hcurve i)
  apply squeeze_zero' (g := fun X ↦ ((Finset.univ.biUnion fun i ↦ Z i X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    apply div_le_div_of_nonneg_right _ hX.le
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro d hd
    obtain ⟨hd, hbad⟩ := Finset.mem_filter.mp hd
    have hmem : d ∈ heegnerParametersUpTo bad X := by
      cases ordering with
      | radicand => exact hd
      | discriminant => exact (Finset.mem_filter.mp hd).1
    -- A field in the family splits every bad prime of Eᵢ. The cited identity then fixes its twist sign.
    obtain ⟨hdD, hsplit⟩ := Finset.mem_filter.mp hmem
    by_contra hnone
    apply hbad (hgood d hsplit (fun i ↦ ?_))
    have hsign := positiveRootNumber_of_heegnerParameter (hneg i) (signs i) (hsplit.of_family i)
    apply (hasAnalyticRank_zero_iff_exists_central_nonzero _).mp
    by_contra h
    exact hnone (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hdD, hsign, h⟩⟩)
  -- Summing finitely many o(X) bounds still gives o(X).
  · exact tendsto_card_biUnion_div Z hZ

/-- **Corollary 6.3.1(i)** in the negative square-free parametrization,
relative to the signed base-change and single-curve inputs. The finite set
`bad` consists of the prime divisors of the product of the conductors. -/
theorem heegnerTwistNonvanishing {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val) (signs : ∀ i, HeegnerSignFor (E i))
    {corank} (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    let bad := familyBadReductionPrimes E
    Set.Infinite {d : TwistParameter | IsHeegnerParameter bad d} ∧
    ∀ ordering : QuadraticFieldOrdering,
      Tendsto (fun X ↦ let D := heegnerFieldsUpTo bad ordering X
        ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) := by
  let bad := familyBadReductionPrimes E
  have h := heegnerDensity_of_nonvanishing E hneg signs hcurve
    (AllCentralValuesNonzero E) (fun _ _ h ↦ h)
  refine ⟨?_, h⟩
  apply infinite_of_relativeDensityOne (heegnerParametersUpTo bad) (AllCentralValuesNonzero E)
    _ (exists_pos_eventually_le_heegnerParameters bad) (h .radicand)
  exact fun _ _ hd _ ↦ (Finset.mem_filter.mp hd).2

end Diaconu.Rational
