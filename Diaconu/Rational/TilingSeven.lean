module

public import Diaconu.Rational.TilingNumbers
import Diaconu.Rational.TilingResidueDensity
import Diaconu.Rational.CorankEstimate
import Diaconu.Rational.TwoDivisionField

/-! # The single residue class in §6.5.1

The two twists have positive sign throughout the progression by FLPT's
root-number calculation. Smith's corank estimate for the one curve controls
both the parameter and its negative. Counting the three admissible lifts
modulo 72 gives this progression positive density in the size ordering.
This proves the ordinary density-one assertion of §6.5.1 using parity and the
rank-zero converse for this curve. FLPT give relative density 0.144394… within
this congruence class for twists with both analytic Tate–Shafarevich orders odd.
They first take the size limit at a fixed number of prime factors, then let
that number tend to infinity.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology
open Classical

/-- §6.5.1. Among the positive square-free parameters congruent to seven
modulo 24, ordered by size, both central values are nonzero with density one.
The sign input is the restriction of FLPT's table to this progression. -/
theorem tilingCentralValueDensity_seven
    (hsign : ∀ d : TwistParameter, 0 < d.val → d.val.natAbs % 24 = 7 →
      HasPositiveRootNumber (quadraticTwist tilingCurve d) ∧
      HasPositiveRootNumber (quadraticTwist tilingCurve (oppositeParameter d)))
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist : CorankDistributionFor corank tilingCurve)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A →
      corank A = 0 → ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (proportion (fun X ↦ (positiveParametersUpTo X).filter
      (fun d ↦ d.val.natAbs % 24 = 7)) TilingCentralValuesNonzero) atTop (𝓝 1) := by
  let A (e : TwistParameter) := integerQuadraticTwist tilingCurve ⟨e.val, e.property.1⟩
  let high := fun e ↦ 2 ≤ corank (A e)
  let seven := fun d : TwistParameter ↦ d.val.natAbs % 24 = 7
  -- The high-corank exceptions for d and −d are negligible by the one signed distribution.
  have hsmall := tendsto_tilingExceptional (Z := high) (by
    convert tendsto_card_squarefree_corank_ge_two_div corank tilingCurve hDist using 1
    congr! 5)
  -- Positive sign gives even corank. Outside the exceptional set this forces corank zero.
  have nonzero (e : TwistParameter) (hs : HasPositiveRootNumber (quadraticTwist tilingCurve e))
      (hr : ¬high e) : ∃ L : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist tilingCurve e) L ∧ L 1 ≠ 0 := by
    obtain ⟨k, hk⟩ := hParity (A e) hs
    change ¬2 ≤ corank (A e) at hr
    exact hAbelianConverse (A e) (hasAbelianTwoDivisionField_integerQuadraticTwist tilingCurve _
      hasAbelianTwoDivisionField_tilingCurve) (by omega)
  have hseven : Tendsto (proportion positiveParametersUpTo seven) atTop (𝓝 (1/16 : ℝ)) := by
    unfold proportion
    convert tendsto_tilingSeven_density using 1
    congr! 5
  -- FLPT gives both signs on the progression. The abelian converse therefore applies twice.
  have hboth := tendsto_proportion_congr_off positiveParametersUpTo
    (P := fun d ↦ seven d ∧ TilingCentralValuesNonzero d) (Q := seven)
    (bad := TilingExceptional high) (fun _ d hd htyp ↦ by
      refine ⟨And.left, fun h7 ↦ ⟨h7, ?_⟩⟩
      obtain ⟨h₁, h₂⟩ := hsign d (Finset.mem_filter.mp hd).2 h7
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact nonzero _ h₁ (fun h ↦ htyp (Or.inl h))
      · exact nonzero _ h₂ (fun h ↦ htyp (Or.inr (Or.inl h)))) hsmall hseven
  -- Divide the density of successful parameters by the positive density 1/16 of the progression.
  have hratio := hboth.div hseven (by norm_num : (1/16 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (1/16 : ℝ) ≠ 0)] at hratio
  apply hratio.congr'
  filter_upwards [hseven.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with X hX
  have hden : ((positiveParametersUpTo X).card : ℝ) ≠ 0 := by
    intro h
    simp [proportion, h] at hX
  simp only [Pi.div_apply, proportion, div_div_div_cancel_right₀ hden, Finset.filter_filter, seven]
  congr! 4

end Diaconu.Rational
