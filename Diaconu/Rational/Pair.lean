module

public import Diaconu.Rational.PairDefinitions
import Diaconu.Rational.Counting
import Diaconu.Rational.PositiveDensity

/-!
# Theorem 1.1.5: simultaneous non-vanishing, given the announced density theorem

Section numbers in this module refer to the earlier manuscript `rational-twists.tex`.
The rank-zero-only argument of the final version is in `Diaconu.Rational.RankZero`.

Theorem 1.1.5 (`thm:pair`, lines 99–103 of `rational-twists.tex`) starts
with one twist `d₀` giving both signs positive. Periodicity and the square-free
sieve give at least `X / (8 M |d₀|)` common positive-sign twists for all large
`X`. Section 4.2 uses the rank densities for the two curves to show that
simultaneous nonvanishing has relative density one in this growing family.

The theorem below is proved relative to two results that the manuscript quotes and this
library does not prove. Both are explicit hypotheses. The current manuscript target is in `Review/Pair.lean`.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- **Theorem 1.1.5 of the manuscript, relative to its two cited inputs.**

Let `E₁`, `E₂` be elliptic curves over ℚ.

Assumed, as explicit hypotheses that are not proved in this library:
* `h₁`, `h₂`: the announced analytic density theorem of §1.1.4 for `E₁` and for `E₂`
  (OpenAI, Theorem 1.2, manuscript of 7 October 2026, unrefereed). See `GoldfeldDensityFor`.
* `hPer₁`, `hPer₂`: periodicity of the root number in the twist family of `E₁` and of `E₂`,
  from §2.2.1 (Cowland Kellock–Dokchitser, Theorem 2.13(i)). See `RootNumberPeriodicFor`.

Hypothesis of the theorem itself:
* `hCommon`: some square-free `d₀` gives both `E₁^{(d₀)}` and `E₂^{(d₀)}` root number `+1`.

Conclusion: among the square-free `d` with `|d| ≤ X` at which both root numbers are `+1` (the
family `𝒟⁺⁺(X)`), the proportion with `L(E₁^{(d)}, 1) L(E₂^{(d)}, 1) ≠ 0` tends to `1` as
`X → ∞`. Moreover the product is nonzero for infinitely many square-free `d`.

The manuscript states the theorem assuming §1.1.4 only, and quotes §2.2.1 from the literature
in the proof of Lemma 3.1.1. Here both appear as hypotheses. -/
theorem simultaneousNonvanishingOfGoldfeldOfPeriodicity
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  obtain ⟨d₀, h₀⟩ := hCommon
  -- §3, Corollary 3.3.1. Periodicity and the square-free sieve, started at the common twist d₀,
  -- give #𝒟⁺⁺(X) ≥ X / (8 M |d₀|) for all large X.
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  -- §4. For each curve the density hypothesis leaves o(X) positive-sign central zeros
  -- (Lemmas 2.1.3 and 4.1.1). The counting argument of §4.2 then gives both conclusions.
  exact simultaneousNonvanishing_of_positive_count E₁ E₂ h₁ h₂
    ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, hcount⟩

end Diaconu.Rational
