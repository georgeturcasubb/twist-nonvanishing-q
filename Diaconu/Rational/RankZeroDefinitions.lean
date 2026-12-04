module

public import Diaconu.Rational.PairDefinitions

/-!
# The densities and functional equations used in Theorem 1.2.2

The revised theorem assumes the rank-zero density for each of its two curves.
The proof also uses modularity (§2.1.2) and the two root-number results of §2.2.1.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- The signed square-free twists of analytic rank `r` have density one half
when ordered by absolute value. Theorem 1.2.2 uses `r = 0`. -/
def AnalyticRankDensityFor (E : RationalEllipticCurve) (r : ℕ) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) r).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))

open Classical in
/-- Positive root numbers have density one half in the full signed family
(§2.2.1, Cowland Kellock–Dokchitser, Theorem 2.13(ii)). -/
def PositiveRootNumberDensityFor (E : RationalEllipticCurve) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasPositiveRootNumber (quadraticTwist E d)).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))

/-- The arithmetic functional equation supplied by modularity (§2.1.2) for
each twist. The positive scale `N` is witnessed by the conductor. -/
def TwistFunctionalEquationsFor (E : RationalEllipticCurve) : Prop :=
  ∀ d : TwistParameter, ∃ (N : ℕ) (L Λ : ℂ → ℂ) (ε : ℂ),
    0 < N ∧ IsHasseWeilLFunction (quadraticTwist E d) L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    (ε = 1 ∨ ε = -1) ∧ ∀ s : ℂ, Λ (2 - s) = ε * Λ s

end Diaconu.Rational
