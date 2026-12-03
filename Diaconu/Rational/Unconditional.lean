module

public import Diaconu.Rational.CorankDistribution
public import Diaconu.Rational.Counting
public import Diaconu.Rational.UnconditionalDefinitions
import Diaconu.Rational.ComplexMultiplication
import Diaconu.Rational.CorankEstimate
import Diaconu.Rational.PositiveDensity
import Diaconu.Rational.TwoDivisionField

/-!
# Theorem 1.2.3: simultaneous central nonvanishing via the rank-zero Selmer converses

In §4.2 of `rational-twists-final.tex`, parity and the rank-zero converses put every
positive-sign central zero in the large-corank exceptional set. Smith's two
limits control this set even after restricting to square-free parameters.
The common positive-sign lower bound from §3 then gives the pair conclusion.

The manuscript calls Theorem 1.2.3 unconditional because it does not use the density theorem
discussed in Remark 1.2.4. It does quote results from the literature: periodicity (§2.2.1) and the
Selmer inputs (S1)–(S3) of §2.3.1. None of them is available in Mathlib, so here they are
explicit hypotheses. They are stated for one function `corank` on elliptic curves over ℚ, whose
intended value is the `ℤ₂`-corank of the `2^∞`-Selmer group. The statement with the manuscript's
hypotheses alone is kept as an open target in `Review/Unconditional.lean`.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- **Proposition 4.2.1, relative to (S1)–(S3).** Let `E` have complex multiplication or abelian
two-division field. Then the number of square-free `d` with `|d| ≤ X` for which `E^{(d)}` has
root number `+1` and `L(E^{(d)}, 1) = 0` is `o(X)`.

Positive-sign twists with vanishing central value have corank at least two by parity and the
applicable rank-zero converse. In detail: at a positive-sign twist of corank at most one, (S1)
forces corank zero. The twist inherits complex multiplication or the abelian two-division field
from `E` (§2.1.1, proved in `ComplexMultiplication.lean` and `TwoDivisionField.lean`), so (S3)
gives a nonzero central value. By (S2) the twists of corank at least two number `o(X)`
(equation (4.1), `tendsto_card_squarefree_corank_ge_two_div`). -/
theorem tendsto_positiveCentralZeros_of_selmerInputs
    (E : RationalEllipticCurve)
    (hE : HasComplexMultiplication E ∨ HasAbelianTwoDivisionField E)
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist : CorankDistributionFor corank E)
    (hCMConverse : ∀ A : RationalEllipticCurve, HasComplexMultiplication A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E X).card : ℝ) / X) atTop (𝓝 0) := by
  let high := fun X ↦ (twistsUpTo X).filter fun d ↦
    2 ≤ corank (integerQuadraticTwist E ⟨d.val, d.property.1⟩)
  have hsub (X : ℝ) : (positiveCentralZerosUpTo E X).card ≤ (high X).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, hpos, L, hL, hzero⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd, ?_⟩
    let d' : {z : ℤ // z ≠ 0} := ⟨d.val, d.property.1⟩
    let A := integerQuadraticTwist E d'
    change 2 ≤ corank A
    -- Under the positive sign, a corank below two must be zero by (S1).
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hParity A hpos
    have hr : corank A = 0 := by omega
    -- Apply the converse to this twist. Its continued value is unique.
    have hnonzero : ∃ L' : ℂ → ℂ, IsHasseWeilLFunction A.val L' ∧ L' 1 ≠ 0 := by
      rcases hE with hCM | hAb
      · exact hCMConverse A (hasComplexMultiplication_integerQuadraticTwist E d' hCM) hr
      · exact hAbelianConverse A (hasAbelianTwoDivisionField_integerQuadraticTwist E d' hAb) hr
    obtain ⟨L', hL', hne⟩ := hnonzero
    -- The hypothesized zero and the nonzero value from (S3) are given by two witnesses.
    -- They continue the same Dirichlet series, so they agree at the center.
    have hSame : L' = L := hL'.unique hL
    exact hne (hSame ▸ hzero)
  -- Equation (4.1) bounds the larger set by o(X), hence also the central zeros inside it.
  apply squeeze_zero' (g := fun X ↦ ((high X).card : ℝ) / X)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hsub X)) hX.le
  · exact tendsto_card_squarefree_corank_ge_two_div corank E hDist

open Classical in
/-- **Theorem 1.2.3 of the manuscript, relative to its cited inputs.** This is the §5.1
implication with the per-curve periods of §2.2.1 and the named parity, distribution and
rank-zero converse inputs of §2.3.1.

Let `E₁`, `E₂` be elliptic curves over ℚ.

Hypotheses of the theorem itself:
* `hCommon`: some square-free `d₀` gives both `E₁^{(d₀)}` and `E₂^{(d₀)}` root number `+1`.
* `h₁`, `h₂`: each curve has complex multiplication or abelian two-division field. The two
  curves may satisfy different alternatives.

Assumed, as explicit hypotheses that are not proved in this library:
* `hPer₁`, `hPer₂`: periodicity of root numbers for `E₁` and for `E₂`, from §2.2.1
  (Cowland Kellock–Dokchitser, Theorem 2.13(i)).
* `hParity`: (S1), one direction of Monsky's parity theorem. Root number `+1` implies even
  corank.
* `hDist₁`, `hDist₂`: (S2), Smith's distribution of coranks in the twist families of `E₁` and
  of `E₂`. Coranks `0` and `1` each occur for half of all nonzero integers `d`.
* `hCMConverse`, `hAbelianConverse`: (S3), the rank-zero `2`-converse theorems of
  Burungale–Tian. For a curve with complex multiplication, respectively with abelian
  two-division field, corank zero implies `L(A, 1) ≠ 0`.

Here `corank` is an arbitrary function on elliptic curves over ℚ, and the same function appears
in (S1), (S2) and (S3). The intended reading is `corank A = corank_{ℤ₂} Sel_{2^∞}(A/ℚ)`, for
which these hypotheses are the cited theorems.

Conclusion, as in Theorem 1.2.2: inside `𝒟⁺⁺(X)` the proportion of `d` with
`L(E₁^{(d)}, 1) L(E₂^{(d)}, 1) ≠ 0` tends to `1`, and the product is nonzero for infinitely many
square-free `d`. The announced density theorem in Remark 1.2.4 is not used. -/
theorem simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    (E₁ E₂ : RationalEllipticCurve)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist₁ : CorankDistributionFor corank E₁) (hDist₂ : CorankDistributionFor corank E₂)
    (hCMConverse : ∀ A : RationalEllipticCurve, HasComplexMultiplication A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  -- Start the §3 sieve at the common twist d₀. Its modulus M gives the coefficient
  -- 1 / (8 M |d₀|) in the linear lower bound for the common positive-sign family.
  obtain ⟨d₀, h₀⟩ := hCommon
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  -- Apply Proposition 4.2.1 separately, so the two curves can use different converses.
  -- The counting lemma from §5.1 combines their exceptional sets.
  exact simultaneousNonvanishing_of_centralZeros E₁ E₂
    (tendsto_positiveCentralZeros_of_selmerInputs E₁ h₁ corank hParity hDist₁ hCMConverse hAbelianConverse)
    (tendsto_positiveCentralZeros_of_selmerInputs E₂ h₂ corank hParity hDist₂ hCMConverse hAbelianConverse)
    ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, hcount⟩

end Diaconu.Rational
