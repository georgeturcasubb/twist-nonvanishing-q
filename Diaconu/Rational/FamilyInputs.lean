module

public import Diaconu.Rational.RankZero
public import Diaconu.Rational.Unconditional

/-! # The single-curve alternatives of §§5–6 -/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- The three alternatives in Corollary 5.2.1, chosen separately for each curve. -/
def PositiveTwistAlternative (E : RationalEllipticCurve) : Prop :=
  HasComplexMultiplication E ∨ HasAbelianTwoDivisionField E ∨ AnalyticRankDensityFor E 0

/-- The results cited in §2.3.1, with the same Selmer corank throughout. -/
structure SelmerInputs (corank : RationalEllipticCurve → ℕ) : Prop where
  parity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A)
  distribution : ∀ E, CorankDistributionFor corank E
  cmConverse : ∀ A, HasComplexMultiplication A → corank A = 0 →
    ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0
  abelianConverse : ∀ A, HasAbelianTwoDivisionField A → corank A = 0 →
    ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0

/-- Combine Lemma 4.1.1 and Proposition 4.2.1 for one member of a mixed family. -/
theorem tendsto_positiveRankExceptions_of_alternatives {E : RationalEllipticCurve}
    (h : PositiveTwistAlternative E) (hs : PositiveRootNumberDensityFor E)
    (hFE : TwistFunctionalEquationsFor E) {corank} (selmer : SelmerInputs corank) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦
      HasPositiveRootNumber (quadraticTwist E d) ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0)).card : ℝ)
      / X) atTop (𝓝 0) := by
  simp_rw [← positiveCentralZerosUpTo_eq_filter]
  have geom (hg : HasComplexMultiplication E ∨ HasAbelianTwoDivisionField E) :=
    tendsto_positiveCentralZeros_of_selmerInputs E hg corank selmer.parity (selmer.distribution E)
      selmer.cmConverse selmer.abelianConverse
  rcases h with h | h | h
  · exact geom (Or.inl h)
  · exact geom (Or.inr h)
  · exact tendsto_positiveCentralZeros_of_rankZeroDensity h hs hFE

end Diaconu.Rational
