module

public import Diaconu.Rational.Analytic
import Diaconu.Rational.LSeriesNonzero
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The sign of a Hasse–Weil functional equation

In §2.1.2 of the rational-twists manuscript the conductor supplies the scale
of the completed function. The sign is determined even when the scale in
`HasPositiveRootNumber` is allowed to be any positive natural number.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- Two completions `Λ`, `Λ'` of the same `L`-function, with scales `N` and `M`, satisfy
`M^{x/2} Λ(x) = N^{x/2} Λ'(x)` for every real `x`. The identity holds for `Re s > 2` by the
gamma-factor formulas, and the identity theorem extends it to the whole plane. -/
private theorem scale_mul_completion_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {Λ Λ' : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hΛ' : Differentiable ℂ Λ')
    (h : ∀ s : ℂ, 2 < s.re →
      (M : ℂ) ^ (s / 2) * Λ s = (N : ℂ) ^ (s / 2) * Λ' s) :
    ∀ x : ℝ, (((M : ℝ) ^ (x / 2) : ℝ) : ℂ) * Λ x =
      (((N : ℝ) ^ (x / 2) : ℝ) : ℂ) * Λ' x := by
  have hscale {k : ℕ} (hk : 0 < k) : Differentiable ℂ (fun s : ℂ ↦ (k : ℂ) ^ (s / 2)) :=
    fun s ↦ (differentiableAt_id.div_const 2).const_cpow (Or.inl (by exact_mod_cast hk.ne'))
  have h₁ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (M : ℂ) ^ (s / 2) * Λ s) Set.univ :=
    fun s _ ↦ ((hscale hM).mul hΛ).analyticAt s
  have h₂ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2) * Λ' s) Set.univ :=
    fun s _ ↦ ((hscale hN).mul hΛ').analyticAt s
  have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h3 : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by norm_num
  have heq := h₁.eq_of_eventuallyEq h₂ (z₀ := 3) (by
    filter_upwards [hopen.mem_nhds h3] with s hs using h s hs)
  intro x
  simpa only [Complex.ofReal_cpow (Nat.cast_nonneg M), Complex.ofReal_cpow (Nat.cast_nonneg N),
    Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat] using congrFun heq (x : ℂ)

/-- A curve whose functional equation has sign `-1` does not satisfy `HasPositiveRootNumber`.
Compare the two completions at a real `x > 2` with `L(x) ≠ 0` and at the reflected point `2 - x`. -/
private theorem not_hasPositiveRootNumber_of_negative_sign {W : WeierstrassCurve ℚ}
    {N : ℕ} (hN : 0 < N) {L Λ : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) (hΛ : Differentiable ℂ Λ)
    (hformula : ∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)
    (hneg : ∀ s : ℂ, Λ (2 - s) = -Λ s)
    {x : ℝ} (hx : 2 < x) (hLx : L (x : ℂ) ≠ 0) : ¬ HasPositiveRootNumber W := by
  rintro ⟨M, L', Λ', hM, hL', hΛ', hformula', hpos⟩
  obtain rfl : L' = L := hL'.unique hL
  have hreal := scale_mul_completion_eq hN hM hΛ hΛ' (fun s hs ↦ by
    rw [hformula s hs, hformula' s hs]
    ring)
  -- The scale factors are strictly positive on the real axis. At the two
  -- reflected arguments the functional equations give opposite signs.
  have hx' := hreal x
  have hreflect := hreal (2 - x)
  simp only [Complex.ofReal_sub, Complex.ofReal_ofNat, hneg, hpos] at hreflect
  let a := fun (k : ℕ) (y : ℝ) ↦ (k : ℝ) ^ (y / 2)
  change (a M x : ℂ) * Λ x = (a N x : ℂ) * Λ' x at hx'
  change (a M (2 - x) : ℂ) * -Λ x = (a N (2 - x) : ℂ) * Λ' x at hreflect
  have hap {k : ℕ} (hk : 0 < k) (y : ℝ) : 0 < a k y :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  have hcoef : 0 < a M x * a N (2 - x) + a N x * a M (2 - x) :=
    add_pos (mul_pos (hap hM _) (hap hN _)) (mul_pos (hap hN _) (hap hM _))
  have hz : ((a M x * a N (2 - x) + a N x * a M (2 - x) : ℝ) : ℂ) * Λ x = 0 := by
    push_cast
    linear_combination (a N (2 - x) : ℂ) * hx' - (a N x : ℂ) * hreflect
  have hΛzero := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hcoef.ne')
  rw [hformula x hx] at hΛzero
  have h₁ : (N : ℂ) ^ ((x : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hN.ne'))
  have h₂ : (2 * (Real.pi : ℂ)) ^ (-(x : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
  have hΓ : Complex.Gamma (x : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (lt_trans (by norm_num) hx)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) hΓ) hLx hΛzero

/-- Given the arithmetic functional equation of §2.1.2, its sign is positive
exactly when the curve satisfies `HasPositiveRootNumber`. The latter predicate
may use its own conductor scale and witnesses for the two entire functions. -/
theorem hasPositiveRootNumber_iff_of_functionalEquation {W : WeierstrassCurve ℚ}
    {N : ℕ} (hN : 0 < N) {L Λ : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) (hΛ : Differentiable ℂ Λ)
    (hformula : ∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (hFE : ∀ s : ℂ, Λ (2 - s) = ε * Λ s) :
    HasPositiveRootNumber W ↔ ε = 1 := by
  constructor
  · intro hpos
    rcases hε with hplus | rfl
    · exact hplus
    · obtain ⟨x, hx, hLx⟩ := hL.exists_gt_two_ne_zero
      have hneg : ∀ s : ℂ, Λ (2 - s) = -Λ s := by simpa only [neg_one_mul] using hFE
      exact False.elim (not_hasPositiveRootNumber_of_negative_sign hN hL hΛ hformula hneg hx hLx hpos)
  · rintro rfl
    exact ⟨N, L, Λ, hN, hL, hΛ, hformula, fun s ↦ by simpa only [one_mul] using hFE s⟩

/-- Manuscript §1.1.1. A negative sign in the arithmetic functional equation forces
the Hasse–Weil function to vanish at the centre. -/
theorem centralValue_eq_zero_of_negative_sign {W : WeierstrassCurve ℚ}
    {N : ℕ} (hN : 0 < N) {L Λ : ℂ → ℂ}
    (hL : IsHasseWeilLFunction W L) (hΛ : Differentiable ℂ Λ)
    (hformula : ∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)
    (hneg : ∀ s : ℂ, Λ (2 - s) = -Λ s) : L 1 = 0 := by
  -- The reflection fixes 1, so at the centre the completed value equals its own negative.
  have hcentre : Λ 1 = -Λ 1 := by simpa only [show (2 : ℂ) - 1 = 1 by norm_num] using hneg 1
  have hzero : Λ 1 = 0 := by linear_combination (1 / 2 : ℂ) * hcentre
  -- The completion factor has order zero at 1. Thus a nonzero L(1) would
  -- force the completed function to have order zero there as well.
  by_contra hne
  have hord := (hL.1.analyticAt 1).analyticOrderAt_eq_zero.mpr hne
  rw [← analyticOrderAt_completed_eq hN hL.1 hΛ hformula] at hord
  exact (hΛ.analyticAt 1).analyticOrderAt_eq_zero.mp hord hzero

end Diaconu.Rational
