module

public import Diaconu.Rational.RankZero
public import Diaconu.Rational.Unconditional
import Diaconu.Rational.CorankEstimate
import Diaconu.Rational.ComplexMultiplication
import Diaconu.Rational.TwoDivisionField

/-!
# The single-curve alternatives in §§5–6

Each member of a finite family chooses a hypothesis independently in Corollary 5.2.1.
On a geometric branch, Proposition 4.2.1 combines Smith's distribution for that
curve with parity and the applicable rank-zero converse for its twists. On the
analytic branch, Lemma 4.1.1 uses the rank-zero density and the two cited facts
about signs that identify the rank-zero twists among positive-sign twists.
-/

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

/-- The portion of (S1)–(S3) needed when a particular geometry applies to a
curve. The distribution is over the integer twists of `E` as in Smith's
theorem. Parity and the specified converse are used only at its square-free
twists, after transporting the geometric property from `E`. -/
structure SelmerInputsAt (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve)
    (geometry : RationalEllipticCurve → Prop) : Prop where
  parity : ∀ d : TwistParameter, let A := integerQuadraticTwist E ⟨d.val, d.property.1⟩
    HasPositiveRootNumber A.val → Even (corank A)
  distribution : CorankDistributionFor corank E
  converse : ∀ d : TwistParameter, let A := integerQuadraticTwist E ⟨d.val, d.property.1⟩
    geometry A → corank A = 0 → ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0

/-- Restrict a global collection of cited Selmer results to one twist family
and select the Burungale–Tian converse for its geometric hypothesis. -/
theorem SelmerInputs.at {corank} (h : SelmerInputs corank) (E : RationalEllipticCurve)
    {G : RationalEllipticCurve → Prop} (hG : G = HasComplexMultiplication ∨ G = HasAbelianTwoDivisionField) :
    SelmerInputsAt corank E G where
  parity d := h.parity _
  distribution := h.distribution E
  converse d := by
    rcases hG with rfl | rfl
    · exact h.cmConverse _
    · exact h.abelianConverse _

/-- The three alternatives of Corollary 5.2.1 with the literature inputs
used by each proof. The two geometric branches use their respective
rank-zero converse. The analytic branch uses sign balance (§2.2.1) and
the functional equation (§2.1.2) together with the rank-zero density. -/
def PositiveTwistAlternativeWith (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve) : Prop :=
  ((HasComplexMultiplication E ∧ SelmerInputsAt corank E HasComplexMultiplication) ∨
    (HasAbelianTwoDivisionField E ∧ SelmerInputsAt corank E HasAbelianTwoDivisionField)) ∨
  (AnalyticRankDensityFor E 0 ∧ PositiveRootNumberDensityFor E ∧ TwistFunctionalEquationsFor E)

/-- Supply branch-specific inputs from the former global collection. -/
theorem PositiveTwistAlternative.withInputs {corank E}
    (h : PositiveTwistAlternative E) (selmer : SelmerInputs corank)
    (hs : PositiveRootNumberDensityFor E) (hFE : TwistFunctionalEquationsFor E) :
    PositiveTwistAlternativeWith corank E := by
  rcases h with h | h | h
  · exact Or.inl (Or.inl ⟨h, selmer.at E (Or.inl rfl)⟩)
  · exact Or.inl (Or.inr ⟨h, selmer.at E (Or.inr rfl)⟩)
  · exact Or.inr ⟨h, hs, hFE⟩

/-- The rank-zero predicate already supplies a continuation. Order zero is
equivalent to a nonzero central value of this continuation, on any curve. -/
theorem hasAnalyticRank_zero_iff_exists_central_nonzero (W : WeierstrassCurve ℚ) :
    HasAnalyticRank W 0 ↔ ∃ L : ℂ → ℂ, IsHasseWeilLFunction W L ∧ L 1 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨L, hd, hs, _⟩ := id h
    have hL : IsHasseWeilLFunction W L := ⟨hd, hs⟩
    exact ⟨L, hL, (hasAnalyticRank_zero_iff hL).mp h⟩
  · rintro ⟨L, hL, hn⟩
    exact (hasAnalyticRank_zero_iff hL).mpr hn

/-- Proposition 4.2.1 in the geometric branch selected for `E`. The twists
of corank at least two contain every positive-sign twist of nonzero rank. -/
theorem tendsto_positiveRankExceptions_of_selmerInputsAt {E corank G}
    (selmer : SelmerInputsAt corank E G)
    (htwist : ∀ d : TwistParameter, G (integerQuadraticTwist E ⟨d.val, d.property.1⟩)) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦
      HasPositiveRootNumber (quadraticTwist E d) ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0)).card : ℝ)
      / X) atTop (𝓝 0) := by
  let high := fun (X : ℝ) ↦ (twistsUpTo X).filter fun d ↦
    2 ≤ corank (integerQuadraticTwist E ⟨d.val, d.property.1⟩)
  apply squeeze_zero' (g := fun X ↦ ((high X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    apply div_le_div_of_nonneg_right _ hX.le
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro d hd
    obtain ⟨hd, hpos, hr⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd, ?_⟩
    -- A positive sign forces even corank. Below two this means corank zero.
    obtain ⟨k, hk⟩ := selmer.parity d hpos
    by_contra! hsmall
    have hz : corank (integerQuadraticTwist E ⟨d.val, d.property.1⟩) = 0 := by omega
    -- The chosen converse and the twist invariance of the geometry now give rank zero.
    exact hr ((hasAnalyticRank_zero_iff_exists_central_nonzero _).mpr (selmer.converse d (htwist d) hz))
  -- Smith's distribution bounds the larger exceptional set by o(X).
  · exact tendsto_card_squarefree_corank_ge_two_div corank E selmer.distribution

/-- Combine Lemma 4.1.1 and Proposition 4.2.1 for one member of a mixed family. -/
theorem tendsto_positiveRankExceptions_of_alternatives {corank E}
    (h : PositiveTwistAlternativeWith corank E) :
    Tendsto (fun X ↦ (((twistsUpTo X).filter (fun d ↦
      HasPositiveRootNumber (quadraticTwist E d) ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0)).card : ℝ)
      / X) atTop (𝓝 0) := by
  rcases h with (⟨hcm, selmer⟩ | ⟨hab, selmer⟩) | ⟨hr, hs, hFE⟩
  · exact tendsto_positiveRankExceptions_of_selmerInputsAt selmer
      (fun d ↦ hasComplexMultiplication_integerQuadraticTwist E _ hcm)
  · exact tendsto_positiveRankExceptions_of_selmerInputsAt selmer
      (fun d ↦ hasAbelianTwoDivisionField_integerQuadraticTwist E _ hab)
  · simp_rw [← positiveCentralZerosUpTo_eq_filter]
    exact tendsto_positiveCentralZeros_of_rankZeroDensity hr hs hFE

end Diaconu.Rational
