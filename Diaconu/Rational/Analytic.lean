module

public import Diaconu.Rational.PairDefinitions
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic rank and root numbers in quadratic twist families

Section numbers in this module refer to the earlier manuscript `rational-twists.tex`.
The rank-zero-only argument of the final version is in `Diaconu.Rational.RankZero`.

A twist with positive sign and vanishing central value lies outside both
rank classes counted by §1.1.4. The central zero rules out rank zero, and
symmetry of the completed function about 1 rules out a simple zero.
The two disjoint rank classes each have density one half, so their complement
has density zero in the full twist family.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-! ## The quadratic twist

`quadraticTwist E d` passes to the short model
`y² = x³ + Ax + B` of `E` and returns `y² = x³ + d²A x + d³B`. This model is
nonsingular and becomes isomorphic to `E` over a field containing a square root of `d`. -/

/-- The discriminant of the twist is `d⁶` times that of the short model of `E`. -/
theorem quadraticTwist_Δ (E : RationalEllipticCurve) (d : TwistParameter) :
    (quadraticTwist E d).Δ = (d.val : ℚ) ^ 6 * (E.val.toShortNF • E.val).Δ := by
  rw [WeierstrassCurve.Δ_of_isShortNF (E.val.toShortNF • E.val)]
  simp only [quadraticTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Since `d ≠ 0`, multiplying the discriminant by `d⁶` preserves nonsingularity. -/
theorem quadraticTwist_isElliptic (E : RationalEllipticCurve) (d : TwistParameter) :
    (quadraticTwist E d).IsElliptic := by
  have : E.val.IsElliptic := E.property
  rw [WeierstrassCurve.isElliptic_iff, quadraticTwist_Δ, isUnit_iff_ne_zero]
  have hd : (d.val : ℚ) ≠ 0 := by exact_mod_cast d.property.1
  exact mul_ne_zero (pow_ne_zero 6 hd) (E.val.toShortNF • E.val).isUnit_Δ.ne_zero

/-- Twisting a short Weierstrass model by `t` (coefficients `t² a₄`, `t³ a₆`) is, over any field
`K ⊇ ℚ` containing a square root `δ` of `t`, a change of variables with `u = δ⁻¹`. -/
theorem shortTwist_baseChange (W : WeierstrassCurve ℚ) [W.IsShortNF] (t : ℚ)
    {K : Type*} [Field K] [Algebra ℚ K] (δ : Kˣ) (hδ : (δ : K) ^ 2 = (t : K)) :
    (⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩ : WeierstrassCurve ℚ).baseChange K =
      (⟨δ⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • W.baseChange K := by
  have h4 : (δ : K) ^ 4 = (t : K) ^ 2 := by rw [← hδ]; ring
  have h6 : (δ : K) ^ 6 = (t : K) ^ 3 := by rw [← hδ]; ring
  -- `K` is a `ℚ`-algebra and a field, hence of characteristic zero (needed to move casts around)
  have : CharZero K := algebraRat.charZero K
  -- compare the five Weierstrass coefficients one by one
  ext
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def, h4]
  · simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def, h6]

/-- Over any field `K ⊇ ℚ` that contains a square root `δ` of `d`, the twist `E^{(d)}` is obtained
from (the short model of) `E` by a change of variables. So `quadraticTwist E d` is a twist of `E`
that becomes trivial over `ℚ(√d)`, as in §2.1.1. -/
theorem quadraticTwist_baseChange (E : RationalEllipticCurve) (d : TwistParameter)
    {K : Type*} [Field K] [Algebra ℚ K] (δ : Kˣ) (hδ : (δ : K) ^ 2 = ((d.val : ℚ) : K)) :
    (quadraticTwist E d).baseChange K =
      (⟨δ⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) •
        (E.val.toShortNF • E.val).baseChange K :=
  shortTwist_baseChange (E.val.toShortNF • E.val) (d.val : ℚ) δ hδ

/-! ## The family `𝒟(X)` -/

/-- For an integral twist parameter, the real cutoff `|d| ≤ X` of §1.1.2 is equivalent
to membership in the integer interval `[-⌊X⌋, ⌊X⌋]`. -/
theorem mem_twistsUpTo {X : ℝ} {d : TwistParameter} :
    d ∈ twistsUpTo X ↔ |(d.val : ℝ)| ≤ X := by
  classical
  simp only [twistsUpTo, Finset.mem_subtype, Finset.mem_Icc]
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Int.le_floor.mp h2⟩
    have h := Int.le_floor.mp (show -d.val ≤ ⌊X⌋ by omega)
    push_cast at h
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Int.le_floor.mpr h2⟩
    have h : (-d.val : ℤ) ≤ ⌊X⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega

/-! ## Uniqueness of the continued central value -/

/-- Two entire functions that both continue the Hasse–Weil series of `W` are equal.
Uniqueness of the series sum gives equality for `Re s > 2`. The identity theorem
extends that equality to all of ℂ, so their central values and central orders agree. -/
theorem IsHasseWeilLFunction.unique {W : WeierstrassCurve ℚ} {L L' : ℂ → ℂ}
    (h : IsHasseWeilLFunction W L) (h' : IsHasseWeilLFunction W L') : L = L' := by
  have hL : AnalyticOnNhd ℂ L Set.univ := fun z _ ↦ h.1.analyticAt z
  have hL' : AnalyticOnNhd ℂ L' Set.univ := fun z _ ↦ h'.1.analyticAt z
  have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h3 : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by simp; norm_num
  -- the two functions agree near `s = 3`, hence everywhere
  refine hL.eq_of_eventuallyEq hL' (z₀ := 3) ?_
  filter_upwards [hopen.mem_nhds h3] with s hs
  exact HasSum.unique (h.2 s hs) (h'.2 s hs)

/-! ## Central order for a positive root number (Lemma 2.1.3) -/

/-- A function that is symmetric about `s = 1` cannot vanish to order exactly one there.

If the order were one, write `Λ(z) = (z - 1) g(z)` near `1` with `g(1) ≠ 0`. The symmetry
gives `(z - 1) (g(z) + g(2 - z)) = 0` near `1`, so `g(z) + g(2 - z) = 0` for `z ≠ 1` near `1`.
But `g(z) + g(2 - z)` is continuous at `1` with value `2 g(1) ≠ 0`. -/
theorem analyticOrderAt_ne_one_of_symm {Λ : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1)
    (hFE : ∀ s : ℂ, Λ (2 - s) = Λ s) : analyticOrderAt Λ 1 ≠ 1 := by
  intro hord
  -- local factorisation `Λ z = (z - 1) • g z` with `g 1 ≠ 0`
  obtain ⟨g, hgan, hg1, hg⟩ :=
    (hΛ.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using hord)
  have h21 : (2 : ℂ) - 1 = 1 := by norm_num
  -- the reflection `z ↦ 2 - z` fixes `1`, so the factorisation also holds at `2 - z`
  have hrefl : Tendsto (fun z : ℂ ↦ 2 - z) (𝓝 1) (𝓝 1) := by
    have : Tendsto (fun z : ℂ ↦ 2 - z) (𝓝 1) (𝓝 (2 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rwa [h21] at this
  have hg' : ∀ᶠ z in 𝓝 (1 : ℂ), Λ (2 - z) = (2 - z - 1) ^ 1 • g (2 - z) := hrefl.eventually hg
  -- `z ↦ g z + g (2 - z)` is continuous at `1`, where it equals `2 g 1 ≠ 0`
  have hcont : ContinuousAt (fun z : ℂ ↦ g z + g (2 - z)) 1 := by
    have hc : ContinuousAt g (2 - 1) := by rw [h21]; exact hgan.continuousAt
    exact hgan.continuousAt.add (ContinuousAt.comp (f := fun z : ℂ ↦ 2 - z) hc
      (continuous_const.sub continuous_id).continuousAt)
  have hval : (fun z : ℂ ↦ g z + g (2 - z)) 1 ≠ 0 := by
    simp only [h21]
    intro h
    have h2 : (2 : ℂ) * g 1 = 0 := by rw [two_mul]; exact h
    exact hg1 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hne : ∀ᶠ z in 𝓝 (1 : ℂ), g z + g (2 - z) ≠ 0 := hcont.eventually_ne hval
  -- on a punctured neighbourhood of `1` the symmetry forces `g z + g (2 - z) = 0`
  have hfalse : ∀ᶠ z in 𝓝[≠] (1 : ℂ), False := by
    have hz1 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ 1 := eventually_mem_nhdsWithin
    filter_upwards [hg.filter_mono nhdsWithin_le_nhds, hg'.filter_mono nhdsWithin_le_nhds,
      hne.filter_mono nhdsWithin_le_nhds, hz1] with z hz hz' hzne hz1
    have hsym : Λ (2 - z) = Λ z := hFE z
    rw [hz, hz'] at hsym
    simp only [pow_one, smul_eq_mul] at hsym
    have hzero : (z - 1) * (g z + g (2 - z)) = 0 := by linear_combination -hsym
    exact (mul_ne_zero (sub_ne_zero.mpr hz1) hzne) hzero
  obtain ⟨_, hF⟩ := hfalse.exists
  exact hF

/-- The completed function and the `L`-function vanish to the same order at `s = 1`.

The completion formula is given on `Re s > 2`. The half-plane `Re s > 0`
contains the centre and avoids the poles of `Γ`, so the identity theorem
continues the formula there. Its factor multiplying `L` has order zero at 1. -/
theorem analyticOrderAt_completed_eq {N : ℕ} (hN : 0 < N) {L Λ : ℂ → ℂ}
    (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hΛeq : ∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) :
    analyticOrderAt Λ 1 = analyticOrderAt L 1 := by
  -- the archimedean factor
  set G : ℂ → ℂ := fun s ↦ (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s
    with hG
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  -- the right half-plane: open, connected, contains `1` and `3`, and `Γ` is holomorphic on it
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have h3U : (3 : ℂ) ∈ U := by simp [U]
  have hGdiff : DifferentiableOn ℂ G U := by
    intro s hs
    have hΓ : DifferentiableAt ℂ Complex.Gamma s := by
      -- `s` is not a pole of `Γ`: the poles `0, -1, -2, …` have real part `≤ 0`
      refine Complex.differentiableAt_Gamma s fun m hm ↦ ?_
      have : (0 : ℝ) < (-(m : ℂ)).re := hm ▸ hs
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) s :=
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hN0)
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-s)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl hpi0)
    exact ((h1.mul h2).mul hΓ).differentiableWithinAt
  have hGan : AnalyticAt ℂ G 1 := hGdiff.analyticAt (hUopen.mem_nhds h1U)
  -- `G 1 = √N / (2π) ≠ 0`
  have hG1 : G 1 ≠ 0 := by
    simp only [hG, Complex.Gamma_one, mul_one]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hN0))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0))
  -- `Λ = G * L` on the whole right half-plane, by the identity theorem
  have hEq : Set.EqOn Λ (G * L) U := by
    have hΛan : AnalyticOnNhd ℂ Λ U := fun z _ ↦ hΛ.analyticAt z
    have hGLan : AnalyticOnNhd ℂ (G * L) U :=
      (hGdiff.mul hL.differentiableOn).analyticOnNhd hUopen
    refine hΛan.eqOn_of_preconnected_of_eventuallyEq hGLan hUpre h3U ?_
    have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by simp; norm_num)]
      with s hs
    simpa [hG] using hΛeq s hs
  -- orders add under multiplication, and `G` has order zero at `1`
  rw [analyticOrderAt_congr (hEq.eventuallyEq_of_mem (hUopen.mem_nhds h1U)),
    analyticOrderAt_mul hGan (hL.analyticAt 1), hGan.analyticOrderAt_eq_zero.mpr hG1, zero_add]

/-- **Lemma 2.1.3**, in the form in which §4.2 uses it: at a curve with root number `+1` whose
central value vanishes, the analytic rank is neither `0` nor `1`.

This puts the twist in the complement of the rank-zero and rank-one sets
estimated in §4.1. -/
theorem not_hasAnalyticRank_of_central_zero {W : WeierstrassCurve ℚ}
    (hW : HasPositiveRootNumber W) {L : ℂ → ℂ} (hL : IsHasseWeilLFunction W L) (h0 : L 1 = 0) :
    ¬ HasAnalyticRank W 0 ∧ ¬ HasAnalyticRank W 1 := by
  obtain ⟨N, L₀, Λ, hN, hL₀, hΛ, hΛeq, hFE⟩ := hW
  -- the `L`-function hidden in `HasPositiveRootNumber` is the given one
  obtain rfl : L₀ = L := hL₀.unique hL
  have hord : analyticOrderAt Λ 1 = analyticOrderAt L₀ 1 :=
    analyticOrderAt_completed_eq hN hL.1 hΛ hΛeq
  have heven : analyticOrderAt Λ 1 ≠ 1 := analyticOrderAt_ne_one_of_symm (hΛ.analyticAt 1) hFE
  constructor
  · -- analytic rank `0` would mean `L 1 ≠ 0`
    rintro ⟨L', hL'd, hL's, h⟩
    obtain rfl : L' = L₀ := IsHasseWeilLFunction.unique ⟨hL'd, hL's⟩ hL
    rw [Nat.cast_zero] at h
    exact ((hL.1.analyticAt 1).analyticOrderAt_eq_zero.mp h) h0
  · -- analytic rank `1` is excluded by the symmetry of `Λ`
    rintro ⟨L', hL'd, hL's, h⟩
    obtain rfl : L' = L₀ := IsHasseWeilLFunction.unique ⟨hL'd, hL's⟩ hL
    rw [Nat.cast_one] at h
    exact heven (hord.trans h)

/-! ## Simultaneous sign transport (Lemma 3.1.1) -/

/-- The step of Lemma 3.1.1 that uses §2.2.1. Given periodicity for both curves and one twist
`d₀` with both root numbers `+1`, there is a modulus `M` such that every square-free `d` of the
same sign as `d₀` with `d ≡ d₀ mod M` has both root numbers `+1`.

The product of the two periods suffices for sign transport. In the progression
`d = d₀ m`, the proof of square-freeness will additionally impose `m ≡ 1 mod |d₀|`. -/
theorem exists_modulus_bothRootNumbersPositive {E₁ E₂ : RationalEllipticCurve}
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    {d₀ : TwistParameter} (h₀ : BothRootNumbersPositive E₁ E₂ d₀) :
    ∃ M : ℕ, 0 < M ∧ ∀ d : TwistParameter, d₀.val.sign = d.val.sign →
      d₀.val ≡ d.val [ZMOD (M : ℤ)] → BothRootNumbersPositive E₁ E₂ d := by
  obtain ⟨P₁, hP₁, per₁⟩ := hPer₁
  obtain ⟨P₂, hP₂, per₂⟩ := hPer₂
  refine ⟨P₁ * P₂, Nat.mul_pos hP₁ hP₂, fun d hs hd ↦ ⟨?_, ?_⟩⟩
  · refine (per₁ d₀ d hs (hd.of_dvd ?_)).mp h₀.1
    exact ⟨P₂, by push_cast; ring⟩
  · refine (per₂ d₀ d hs (hd.of_dvd ?_)).mp h₀.2
    exact ⟨P₁, by push_cast; ring⟩

/-! ## The exceptional set in Lemma 4.1.1 -/

/-- Uniqueness of continuation makes its order of vanishing at `s = 1` unique. -/
theorem HasAnalyticRank.unique {W : WeierstrassCurve ℚ} {i j : ℕ}
    (hi : HasAnalyticRank W i) (hj : HasAnalyticRank W j) : i = j := by
  obtain ⟨L, hLd, hLs, hLo⟩ := hi
  obtain ⟨L', hL'd, hL's, hL'o⟩ := hj
  obtain rfl : L = L' := IsHasseWeilLFunction.unique ⟨hLd, hLs⟩ ⟨hL'd, hL's⟩
  exact_mod_cast hLo.symm.trans hL'o

open Classical in
/-- Under §1.1.4 the complement of the rank-zero and rank-one twists has density
zero in `𝒟(X)`. This complement contains every positive-sign twist with a central zero.
The estimate normalized by `X` in Lemma 4.1.1 is `tendsto_card_analyticRank_ge_two_div`. -/
theorem tendsto_exceptional_density {E : RationalEllipticCurve} (h : GoldfeldDensityFor E) :
    Tendsto (fun X : ℝ ↦
      (((twistsUpTo X).filter fun d ↦ ¬ HasAnalyticRank (quadraticTwist E d) 0 ∧
          ¬ HasAnalyticRank (quadraticTwist E d) 1).card : ℝ) / (twistsUpTo X).card)
      atTop (𝓝 0) := by
  -- the two limits `1/2` given by the hypothesis, for rank `0` and for rank `1`
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  -- so `1 - (proportion of rank 0) - (proportion of rank 1)` tends to `1 - 1/2 - 1/2 = 0`
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub h0 |>.sub h1
  have hzero : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by norm_num
  rw [hzero] at hlim
  -- and for `X ≥ 1` this quantity is the proportion we are after
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  set D := twistsUpTo X with hD
  -- `𝒟(X)` is not empty: it contains `d = 1`
  have hne : (D.card : ℝ) ≠ 0 := by
    have h1mem : (⟨1, one_ne_zero, squarefree_one⟩ : TwistParameter) ∈ D := by
      rw [hD, mem_twistsUpTo]; simpa using hX
    exact_mod_cast (Finset.card_pos.mpr ⟨_, h1mem⟩).ne'
  -- "rank 0", "rank 1" and "neither" partition `𝒟(X)`
  have hpart : (D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) 0).card +
      (D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) 1).card +
      (D.filter fun d ↦ ¬ HasAnalyticRank (quadraticTwist E d) 0 ∧
          ¬ HasAnalyticRank (quadraticTwist E d) 1).card = D.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (p := fun d ↦ HasAnalyticRank (quadraticTwist E d) 0) (s := D), add_assoc]
    congr 1
    rw [← Finset.card_filter_add_card_filter_not
      (p := fun d ↦ HasAnalyticRank (quadraticTwist E d) 1)
      (s := D.filter fun d ↦ ¬ HasAnalyticRank (quadraticTwist E d) 0)]
    simp only [Finset.filter_filter]
    congr 2
    ext d
    simp only [Finset.mem_filter, and_congr_right_iff, iff_and_self]
    -- rank `1` excludes rank `0`
    intro _ h1 h0
    exact absurd (h0.unique h1) (by norm_num)
  have hpartR : ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) 0).card : ℝ) +
      (D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) 1).card +
      (D.filter fun d ↦ ¬ HasAnalyticRank (quadraticTwist E d) 0 ∧
          ¬ HasAnalyticRank (quadraticTwist E d) 1).card = D.card := by
    exact_mod_cast hpart
  field_simp
  linarith

end Diaconu.Rational
