module

public import Diaconu.Rational.FamilyInputs
public import Diaconu.Rational.LocalTwists
import Diaconu.Rational.FamilyCounting
import Diaconu.Rational.FamilyProgression

/-!
# Finite families with prescribed signs and local conditions (§§5.2–5.4)

At lines 333–353 and 365–375, one twist realizing the prescribed signs
gives a progression on which all
signs and local characters agree. Its square-free parameters give the
linear lower bound in the denominator of Proposition 5.4.1. For the
numerator, a twist with a wrong rank belongs to the exceptional set of at
least one curve. Summing their individual `o(X)` estimates proves density one.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical


/-- True denotes the positive sign, false the negative sign. Under §2.1.2
every twist has exactly one of these two signs. -/
def MatchesRootNumber (E : RationalEllipticCurve) (positive : Bool) (d : TwistParameter) : Prop :=
  if positive then HasPositiveRootNumber (quadraticTwist E d)
  else ¬ HasPositiveRootNumber (quadraticTwist E d)

/-- The twists satisfying every prescribed sign and local character at once. -/
noncomputable def prescribedTwistsUpTo {ι : Type*} (E : ι → RationalEllipticCurve)
    (positive : ι → Bool) (S : Finset RationalPlace) (d₀ : TwistParameter) (X : ℝ) :=
  (twistsUpTo X).filter fun d ↦ (∀ i, MatchesRootNumber (E i) (positive i) d) ∧ AgreeAtPlaces S d d₀

variable {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
  (positive : ι → Bool) (S : Finset RationalPlace) (d₀ : TwistParameter)

/-- A realized pattern retains positive lower density after local restrictions. -/
theorem exists_pos_eventually_le_prescribedTwistsUpTo (hPer : ∀ i, RootNumberPeriodicFor (E i))
    (h₀ : ∀ i, MatchesRootNumber (E i) (positive i) d₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((prescribedTwistsUpTo E positive S d₀ X).card : ℝ) := by
  -- Local square classes and the root-number periods of each curve give
  -- congruences that can be imposed on the same square-free multiplier.
  obtain ⟨K, hK, hlocal⟩ := exists_modulus_agreeAtPlaces S
  have per (i : ι) : ∃ n : ℕ, 0 < n ∧ ∀ d d' : TwistParameter,
      d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (n : ℤ)] →
      (MatchesRootNumber (E i) (positive i) d ↔ MatchesRootNumber (E i) (positive i) d') := by
    obtain ⟨P, hP, hp⟩ := hPer i
    refine ⟨P, hP, fun d d' hs hc ↦ ?_⟩
    cases positive i <;> simp only [MatchesRootNumber, Bool.false_eq_true, ite_false, ite_true]
    · exact not_congr (hp d d' hs hc)
    · exact hp d d' hs hc
  unfold prescribedTwistsUpTo
  convert exists_pos_eventually_le_periodicFamily_of_multiplier
    (fun i ↦ MatchesRootNumber (E i) (positive i)) per h₀ hK (fun d ↦ AgreeAtPlaces S d d₀)
    (fun m hm hc d he ↦ hlocal d d₀ m he hm hc) using 1
  congr! 8

attribute [-instance] Fintype.decidableForallFintype in
/-- Proposition 5.4.1. The target ranks are zero for positive signs and one
for negative signs. Taking the empty set of places gives the unrestricted assertion. -/
theorem prescribedRankDensity (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, MatchesRootNumber (E i) (positive i) d₀)
    (hcurve : ∀ i, if positive i then PositiveTwistAlternativeWith corank (E i)
      else AnalyticRankDensityFor (E i) 1 ∧ PositiveRootNumberDensityFor (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E positive S d₀ X
      ((D.filter (fun d ↦ ∀ i, HasAnalyticRank (quadraticTwist (E i) d) (if positive i then 0 else 1))).card : ℝ)
        / D.card) atTop (𝓝 1) := by
  -- The exceptional twist sets are counted in the full signed family.
  -- Each uses only the one-curve result for its prescribed sign.
  let rank := fun i d ↦ HasAnalyticRank (quadraticTwist (E i) d) (if positive i then 0 else 1)
  let Z := fun i X ↦ (twistsUpTo X).filter fun d ↦ MatchesRootNumber (E i) (positive i) d ∧ ¬ rank i d
  have hZ (i : ι) : Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0) := by
    have hi := hcurve i
    cases he : positive i <;> simp only [he, Bool.false_eq_true, ite_false, ite_true] at hi
    · simpa only [Z, rank, he, MatchesRootNumber, Bool.false_eq_true, ite_false] using
        tendsto_negativeRankExceptions_of_rankOneDensity hi.1 hi.2
    · simpa only [Z, rank, he, MatchesRootNumber, ite_true] using
        tendsto_positiveRankExceptions_of_alternatives hi
  -- Inside the prescribed family the wrong-rank set lies in the same finite union.
  -- Positive lower density of that family absorbs the o(X) error.
  refine relativeDensityOne_of_fewExceptions _ (fun d ↦ ∀ i, rank i d)
    (exists_pos_eventually_le_prescribedTwistsUpTo E positive S d₀ hPer h₀) ?_
  apply squeeze_zero' (g := fun X ↦ ((Finset.univ.biUnion fun i ↦ Z i X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    apply div_le_div_of_nonneg_right _ hX.le
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro d hd
    obtain ⟨hD, hbad⟩ := Finset.mem_filter.mp hd
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hbad
    rw [prescribedTwistsUpTo, Finset.mem_filter] at hD
    obtain ⟨hd, hpattern, _⟩ := hD
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hd, hpattern i, hi⟩⟩
  · exact tendsto_card_biUnion_div Z hZ

/-- All the factors in the product of Corollary 5.2.1 have nonzero central value. -/
def AllCentralValuesNonzero (E : ι → RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∀ i, ∃ L : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist (E i) d) L ∧ L 1 ≠ 0

attribute [-instance] Fintype.decidableForallFintype in
/-- Proposition 5.3.1, including infinitely many locally matching twists.
With an empty set of places the same statement is Corollary 5.2.1. -/
theorem finiteFamilyNonvanishingAtPlaces (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d₀))
    (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E (fun _ ↦ true) S d₀ X
      ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | d.val ≠ 1 ∧ AgreeAtPlaces S d d₀ ∧
      (∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)) ∧ AllCentralValuesNonzero E d} := by
  have equiv (d : TwistParameter) : (∀ i, HasAnalyticRank (quadraticTwist (E i) d) 0) ↔ AllCentralValuesNonzero E d := by
    apply forall_congr'
    intro i
    exact hasAnalyticRank_zero_iff_exists_central_nonzero _
  have hdens := prescribedRankDensity E (fun _ ↦ true) S d₀ hPer h₀ hcurve
  simp only [ite_true] at hdens
  simp_rw [equiv] at hdens
  refine ⟨hdens, ?_⟩
  let A : Set TwistParameter := {d | AgreeAtPlaces S d d₀ ∧
    (∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)) ∧ AllCentralValuesNonzero E d}
  have hinf : A.Infinite := infinite_of_relativeDensityOne _ _ (fun _ d hd hg ↦ by
    rw [prescribedTwistsUpTo, Finset.mem_filter] at hd
    obtain ⟨_, hsign, hlocal⟩ := hd
    exact ⟨hlocal, hsign, hg⟩)
    (exists_pos_eventually_le_prescribedTwistsUpTo E (fun _ ↦ true) S d₀ hPer h₀) hdens
  -- Removing the trivial character preserves infinitude.
  let one : TwistParameter := ⟨1, one_ne_zero, squarefree_one⟩
  apply (hinf.sdiff (Set.finite_singleton one)).mono
  intro d hd
  exact ⟨fun he ↦ hd.2 (Subtype.ext he), hd.1⟩

attribute [-instance] Fintype.decidableForallFintype in
/-- **Corollary 5.2.1** (lines 333–344). Among the twists where every
root number is positive, almost all have nonzero central value for every
curve. Infinitely many of these twists are nontrivial. -/
theorem finiteFamilyNonvanishing (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d₀))
    (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    Tendsto (fun X ↦
      let D := (twistsUpTo X).filter fun d ↦ ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)
      ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | d.val ≠ 1 ∧ AllCentralValuesNonzero E d} := by
  obtain ⟨hrel, hinf⟩ := finiteFamilyNonvanishingAtPlaces E ∅ d₀ hPer h₀ hcurve
  refine ⟨?_, hinf.mono ?_⟩
  · convert hrel using 4 with X
    simp [prescribedTwistsUpTo, MatchesRootNumber, AgreeAtPlaces]
  · intro d hd
    exact ⟨hd.1, hd.2.2.2⟩

end Diaconu.Rational
