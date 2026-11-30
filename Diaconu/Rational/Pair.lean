module

public import Diaconu.Rational.PairDefinitions
import Diaconu.Rational.Counting
import Diaconu.Rational.PositiveDensity

/-!
# Simultaneous non-vanishing over ℚ

Theorem 1.1.5 (`thm:pair`, lines 99–103 of `rational-twists.tex`) starts
with one twist `d₀` giving both signs positive. Periodicity and the square-free
sieve give at least `X / (8 M |d₀|)` common positive-sign twists for all large
`X`. Section 4.2 uses the rank densities for the two curves to show that
simultaneous nonvanishing has relative density one in this growing family.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- Theorem 1.1.5 over ℚ with §1.1.4 (Goldfeld density) and §2.2.1
(Cowland Kellock–Dokchitser, Theorem 2.13(i)) supplied for each curve. -/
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
  obtain ⟨M, hM, hcount⟩ := exists_modulus_eventually_le_positiveSignTwistsUpTo hPer₁ hPer₂ h₀
  have hd : 0 < d₀.val.natAbs := Int.natAbs_pos.mpr d₀.property.1
  exact simultaneousNonvanishing_of_positive_count E₁ E₂ h₁ h₂
    ⟨1 / (8 * (M : ℝ) * d₀.val.natAbs), by positivity, hcount⟩

end Diaconu.Rational
