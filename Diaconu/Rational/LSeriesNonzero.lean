module

public import Diaconu.Rational.PairDefinitions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Nontriviality of the Hasse–Weil continuation

The constant term of each reciprocal local polynomial is one. The resulting Dirichlet
series therefore tends to one as its real argument tends to infinity.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- The arithmetic function of a power series with constant term one, supported on the powers of
the cardinality of a field, is multiplicative. For a finite field the cardinality is a prime
power. For an infinite field it is the junk value zero and the statement is trivial. -/
private theorem isMultiplicative_ofPowerSeries_card (k : Type*) [Field k]
    (f : PowerSeries ℤ) (hf : f.constantCoeff = 1) :
    (ArithmeticFunction.ofPowerSeries (Nat.card k) f).IsMultiplicative := by
  classical
  cases finite_or_infinite k with
  | inl hfin =>
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (FiniteField.isPrimePow_card k) f hf
  | inr hinf =>
    -- For an infinite field the cardinal in ℕ is zero, where ofPowerSeries returns
    -- the scalar given by the constant coefficient.
    simp [Nat.card_eq_zero_of_infinite, ArithmeticFunction.ofPowerSeries, hf]

/-- The first Dirichlet coefficient of the actual Euler product is one. -/
theorem lFunction_apply_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 := by
  apply ArithmeticFunction.IsMultiplicative.map_one
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  apply isMultiplicative_ofPowerSeries_card
  simp [WeierstrassCurve.localPowerSeries]

/-- On the real axis the continued series tends to its first coefficient at infinity. -/
theorem IsHasseWeilLFunction.tendsto_one {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) :
    Tendsto (fun x : ℝ ↦ L (x : ℂ)) atTop (𝓝 1) := by
  have h₃ := (hL.2 (3 : ℂ) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le
  have hlim := LSeries.tendsto_atTop (h₃.trans_lt (EReal.coe_lt_top _))
  simp only [lFunction_apply_one, Int.cast_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  exact (hL.2 x hx).LSeries_eq

/-- Some real argument in the half-plane of absolute convergence has nonzero value. -/
theorem IsHasseWeilLFunction.exists_gt_two_ne_zero {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) : ∃ x : ℝ, 2 < x ∧ L (x : ℂ) ≠ 0 :=
  ((eventually_gt_atTop (2 : ℝ)).and (hL.tendsto_one.eventually_ne one_ne_zero)).exists

/-- The analytic order of the continuation is finite at every point. -/
theorem IsHasseWeilLFunction.analyticOrderAt_ne_top {W : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) (s : ℂ) : analyticOrderAt L s ≠ ⊤ := by
  intro htop
  have h := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s hL.1.analyticAt).mp htop
  obtain ⟨x, _, hx⟩ := hL.exists_gt_two_ne_zero
  exact hx (congrFun h (x : ℂ))

end Diaconu.Rational
