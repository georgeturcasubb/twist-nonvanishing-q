module

import Diaconu

/-!
# Specializing Corollary 5.2.1 and its one-curve inputs

Each curve supplies the rank-zero density and the cited functional equation,
sign balance and periodicity. The choice of corank function is immaterial
on this branch, so the example uses the constantly zero function. Two further
examples check that each geometric branch works with its own rank-zero converse.
-/

namespace Diaconu.Rational

open Filter
open scoped Topology Classical

attribute [-instance] Fintype.decidableForallFintype in
example {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (d₀ : TwistParameter) (hPer : ∀ i, RootNumberPeriodicFor (E i))
    (hRank : ∀ i, AnalyticRankDensityFor (E i) 0)
    (hSign : ∀ i, PositiveRootNumberDensityFor (E i))
    (hFE : ∀ i, TwistFunctionalEquationsFor (E i))
    (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d₀)) :
    Tendsto (fun X ↦
      let D := (twistsUpTo X).filter fun d ↦ ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)
      ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | d.val ≠ 1 ∧ AllCentralValuesNonzero E d} :=
  finiteFamilyNonvanishing E d₀ hPer (corank := fun _ ↦ 0) h₀
    (fun i ↦ Or.inr ⟨hRank i, hSign i, hFE i⟩)

section Geometric

variable {E : RationalEllipticCurve} {corank : RationalEllipticCurve → ℕ}

/-- The one-curve exceptional count of Proposition 4.2.1, used in both checks. -/
private def FewPositiveExceptions (E : RationalEllipticCurve) : Prop :=
  Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦
    HasPositiveRootNumber (quadraticTwist E d) ∧ ¬HasAnalyticRank (quadraticTwist E d) 0)).card : ℝ)
    / X) atTop (𝓝 0)

example (hcm : HasComplexMultiplication E) (h : SelmerInputsAt corank E HasComplexMultiplication) :
    FewPositiveExceptions E :=
  tendsto_positiveRankExceptions_of_alternatives (Or.inl (Or.inl ⟨hcm, h⟩))

example (hab : HasAbelianTwoDivisionField E) (h : SelmerInputsAt corank E HasAbelianTwoDivisionField) :
    FewPositiveExceptions E :=
  tendsto_positiveRankExceptions_of_alternatives (Or.inl (Or.inr ⟨hab, h⟩))

end Geometric

end Diaconu.Rational
