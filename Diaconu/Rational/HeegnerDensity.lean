module

public import Diaconu.Rational.HeegnerFamily
public import Diaconu.Rational.FiniteFamily
import Mathlib.Algebra.Ring.Int.Units

/-!
# Non-vanishing for almost all imaginary quadratic auxiliary fields

Corollary 6.3.1(i), relative to the arithmetic inputs. The local sign formula
is given on the pair of places above each split prime. Equal local signs cancel,
so a base curve with negative sign has positive twist sign throughout the family.
-/

@[expose] public section

namespace Diaconu.Rational

open Classical Filter
open scoped Topology

/-- The arithmetic sign, using the positive functional equation to distinguish
the two possibilities. Modularity supplies a signed equation. -/
noncomputable def rootSignUnit (W : WeierstrassCurve ℚ) : ℤˣ :=
  if HasPositiveRootNumber W then 1 else -1

/-- Inputs of the local sign computation at line 440 of the manuscript.
The factorization of the base-change L-function gives the product on the
left. The unique complex place contributes minus one and good finite places
contribute one. The remaining places come in split pairs with equal signs
(Cowland Kellock–Dokchitser, Lemma 2.8). -/
structure QuadraticBaseChangeSignData (E : RationalEllipticCurve) (bad : Finset Nat.Primes) where
  localSign : TwistParameter → Nat.Primes → Bool → ℤˣ
  product_eq : ∀ d, IsHeegnerParameter bad d →
    rootSignUnit E.val * rootSignUnit (quadraticTwist E d) =
      -(∏ p ∈ bad, localSign d p false * localSign d p true)
  split_eq : ∀ d, IsHeegnerParameter bad d → ∀ p ∈ bad, localSign d p false = localSign d p true

theorem positiveRootNumber_of_heegnerParameter {E : RationalEllipticCurve} {bad : Finset Nat.Primes}
    (hneg : ¬ HasPositiveRootNumber E.val) (data : QuadraticBaseChangeSignData E bad)
    {d : TwistParameter} (hd : IsHeegnerParameter bad d) :
    HasPositiveRootNumber (quadraticTwist E d) := by
  have heq := data.product_eq d hd
  rw [Finset.prod_eq_one (fun p hp ↦ by rw [data.split_eq d hd p hp, Int.units_mul_self])] at heq
  by_contra ht
  simp [rootSignUnit, hneg, ht] at heq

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
    (bad : Finset Nat.Primes) (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val)
    (signs : ∀ i, QuadraticBaseChangeSignData (E i) bad)
    (hcurve : ∀ i, PositiveTwistAlternative (E i)) (hs : ∀ i, PositiveRootNumberDensityFor (E i))
    (hFE : ∀ i, TwistFunctionalEquationsFor (E i)) {corank} (selmer : SelmerInputs corank)
    (good : TwistParameter → Prop)
    (hgood : ∀ d, IsHeegnerParameter bad d → AllCentralValuesNonzero E d → good d)
    (ordering : QuadraticFieldOrdering) :
    Tendsto (fun X ↦ let D := heegnerFieldsUpTo bad ordering X
      ((D.filter good).card : ℝ) / D.card) atTop (𝓝 1) := by
  let D := heegnerFieldsUpTo bad ordering
  have hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤ ((D X).card : ℝ) := by
    cases ordering with
    | radicand => exact exists_pos_eventually_le_heegnerParameters bad
    | discriminant => exact exists_pos_eventually_le_heegnerDiscriminants bad
  apply relativeDensityOne_of_fewExceptions D good hpos
  let Z := fun i X ↦ (twistsUpTo X).filter (fun d ↦
    HasPositiveRootNumber (quadraticTwist (E i) d) ∧ ¬ HasAnalyticRank (quadraticTwist (E i) d) 0)
  have hZ (i : ι) : Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_positiveRankExceptions_of_alternatives (hcurve i) (hs i) (hFE i) selmer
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
    obtain ⟨hdD, hsplit⟩ := Finset.mem_filter.mp hmem
    by_contra hnone
    apply hbad (hgood d hsplit (fun i ↦ ?_))
    have hsign := positiveRootNumber_of_heegnerParameter (hneg i) (signs i) hsplit
    obtain ⟨_, L, _, _, hL, _⟩ := hsign
    refine ⟨L, hL, (hasAnalyticRank_zero_iff hL).mp ?_⟩
    by_contra h
    exact hnone (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hdD, positiveRootNumber_of_heegnerParameter (hneg i) (signs i) hsplit, h⟩⟩)
  · exact tendsto_card_biUnion_div Z hZ

/-- **Corollary 6.3.1(i)** in the negative square-free parametrization,
relative to the signed base-change and single-curve inputs. The finite set
`bad` consists of the prime divisors of the product of the conductors. -/
theorem heegnerTwistNonvanishing {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (N : ι → ℕ) (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val)
    (signs : ∀ i, QuadraticBaseChangeSignData (E i) (primeDivisors (∏ j, N j)))
    (hcurve : ∀ i, PositiveTwistAlternative (E i)) (hs : ∀ i, PositiveRootNumberDensityFor (E i))
    (hFE : ∀ i, TwistFunctionalEquationsFor (E i)) {corank} (selmer : SelmerInputs corank) :
    let bad := primeDivisors (∏ i, N i)
    Set.Infinite {d : TwistParameter | IsHeegnerParameter bad d} ∧
    ∀ ordering : QuadraticFieldOrdering,
      Tendsto (fun X ↦ let D := heegnerFieldsUpTo bad ordering X
        ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) := by
  let bad := primeDivisors (∏ i, N i)
  have h := heegnerDensity_of_nonvanishing E bad hneg signs hcurve hs hFE selmer
    (AllCentralValuesNonzero E) (fun _ _ h ↦ h)
  refine ⟨?_, h⟩
  apply infinite_of_relativeDensityOne (heegnerParametersUpTo bad) (AllCentralValuesNonzero E)
    _ (exists_pos_eventually_le_heegnerParameters bad) (h .radicand)
  exact fun _ _ hd _ ↦ (Finset.mem_filter.mp hd).2

end Diaconu.Rational
