module

public import Diaconu.Rational.Analytic
public import Diaconu.Rational.TwistCount

/-!
# Counting simultaneous nonvanishing twists

Section 5.1 of the rational-twists manuscript starts with exceptional sets
measured in the full family `𝒟(X)`. A vanishing product in `𝒟⁺⁺(X)` puts the
twist in at least one of those sets. The bounds `#𝒟(X) ≤ 2X` and
`#𝒟⁺⁺(X) ≥ cX` allow us to change the denominator to `#𝒟⁺⁺(X)`.
-/

public section

namespace Diaconu.Rational

open Filter
open scoped Topology

open Classical in
/-- The positive-sign central zeros up to `X`, as counted in Proposition 4.2.1. -/
@[expose] noncomputable def positiveCentralZerosUpTo (E : RationalEllipticCurve) (X : ℝ) :
    Finset TwistParameter :=
  (twistsUpTo X).filter fun d ↦ HasPositiveRootNumber (quadraticTwist E d) ∧
    ∃ L : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist E d) L ∧ L 1 = 0

open Classical in
/-- The union bound in the proof of Theorem 1.2.2 (§5.1). A twist in `𝒟⁺⁺(X)` at which the
product of the two central values vanishes is a positive-sign central zero for `E₁` or for `E₂`. -/
private theorem card_central_product_exceptions_le (E₁ E₂ : RationalEllipticCurve) (X : ℝ) :
    ((positiveSignTwistsUpTo E₁ E₂ X).filter fun d ↦ ¬ CentralProductNonzero E₁ E₂ d).card ≤
      (positiveCentralZerosUpTo E₁ X).card + (positiveCentralZerosUpTo E₂ X).card := by
  apply le_trans (Finset.card_le_card (t := positiveCentralZerosUpTo E₁ X ∪ positiveCentralZerosUpTo E₂ X) ?_)
    (Finset.card_union_le _ _)
  intro d hd
  obtain ⟨hpos, hbad⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd, hsign⟩ := Finset.mem_filter.mp (show d ∈ (twistsUpTo X).filter _ from hpos)
  -- The two positive-sign witnesses supply continuations for this particular twist.
  obtain ⟨_, L₁, _, _, hL₁, _⟩ := hsign.1
  obtain ⟨_, L₂, _, _, hL₂, _⟩ := hsign.2
  have hzero : L₁ 1 * L₂ 1 = 0 := by
    by_contra hne
    exact hbad ⟨L₁, L₂, hL₁, hL₂, hne⟩
  apply Finset.mem_union.mpr
  rcases mul_eq_zero.mp hzero with h₁ | h₂
  · exact Or.inl (Finset.mem_filter.mpr ⟨hd, hsign.1, L₁, hL₁, h₁⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hd, hsign.2, L₂, hL₂, h₂⟩)

open Classical in
/-- The Goldfeld input in §4 implies the exceptional-set estimate used for both pair theorems. -/
theorem tendsto_positiveCentralZeros_of_goldfeld {E : RationalEllipticCurve}
    (h : GoldfeldDensityFor E) :
    Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E X).card : ℝ) / X) atTop (𝓝 0) := by
  let exc := fun X ↦ (twistsUpTo X).filter fun d ↦
    ¬ HasAnalyticRank (quadraticTwist E d) 0 ∧ ¬ HasAnalyticRank (quadraticTwist E d) 1
  have hexc : Tendsto (fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card) atTop (𝓝 0) :=
    tendsto_exceptional_density h
  -- A positive-sign central zero has neither rank zero nor rank one.
  have hsub (X : ℝ) : (positiveCentralZerosUpTo E X).card ≤ (exc X).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, hsign, L, hL, hzero⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd, not_hasAnalyticRank_of_central_zero hsign hL hzero⟩
  -- Goldfeld measures exceptions relative to the whole square-free family. To divide
  -- by X instead, multiply that proportion by the size of the family divided by X, at most 2.
  apply squeeze_zero' (g := fun X ↦ ((exc X).card : ℝ) / (twistsUpTo X).card * 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX' := zero_lt_one.trans_le hX
    -- The parameter 1 belongs to every family with X ≥ 1, so its cardinality can be cancelled.
    have h1 : (⟨1, one_ne_zero, squarefree_one⟩ : TwistParameter) ∈ twistsUpTo X := by
      simpa only [mem_twistsUpTo, Int.cast_one, abs_one] using hX
    have hD : 0 < ((twistsUpTo X).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, h1⟩)
    calc
      _ ≤ ((exc X).card : ℝ) / X := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hsub X)) hX'.le
      _ = ((exc X).card : ℝ) / (twistsUpTo X).card * (((twistsUpTo X).card : ℝ) / X) :=
        (div_mul_div_cancel₀ hD.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hX').mpr (card_twistsUpTo_le_two_mul hX'.le))
        (div_nonneg (Nat.cast_nonneg _) hD.le)
  · simpa only [zero_mul] using hexc.mul_const 2

open Classical in
/-- The counting argument shared by §§4–5. Positive-sign central zeros on each curve
number `o(X)`, while the common positive-sign family has at least `cX` members. -/
theorem simultaneousNonvanishing_of_centralZeros
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E₁ X).card : ℝ) / X) atTop (𝓝 0))
    (h₂ : Tendsto (fun X : ℝ ↦ ((positiveCentralZerosUpTo E₂ X).card : ℝ) / X) atTop (𝓝 0))
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ≤ ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ)) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  obtain ⟨c, hc, hcount⟩ := hpos
  let P := positiveSignTwistsUpTo E₁ E₂
  let good := fun X ↦ (P X).filter (CentralProductNonzero E₁ E₂)
  let bad := fun X ↦ (P X).filter (fun d ↦ ¬ CentralProductNonzero E₁ E₂ d)
  -- Periodicity and the sieve enter this argument through the lower bound in hpos.
  -- It gives an eventually positive denominator even when the small cutoffs contain no twists.
  have hbound : ∀ᶠ X : ℝ in atTop, 0 < ((P X).card : ℝ) := by
    filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hlow hX
    exact (mul_pos hc hX).trans_le hlow
  -- Divide the union bound by cX. The two exceptional sets can overlap.
  let Z := fun E X ↦ ((positiveCentralZerosUpTo E X).card : ℝ)
  have hbad : Tendsto (fun X ↦ ((bad X).card : ℝ) / (P X).card) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (g := fun X ↦ (Z E₁ X / X + Z E₂ X / X) / c)
    · filter_upwards [hcount, eventually_gt_atTop (0 : ℝ)] with X hlow hX
      have hB : ((bad X).card : ℝ) ≤ Z E₁ X + Z E₂ X := by
        dsimp only [Z, bad, P]
        exact_mod_cast card_central_product_exceptions_le E₁ E₂ X
      calc
        _ ≤ ((bad X).card : ℝ) / (c * X) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc hX) hlow
        _ ≤ (Z E₁ X + Z E₂ X) / (c * X) := div_le_div_of_nonneg_right hB (mul_pos hc hX).le
        _ = _ := by ring
    · simpa only [zero_add, zero_div] using (h₁.add h₂).div_const c
  -- The good and bad twists partition the common positive-sign family.
  have hgood : Tendsto (fun X ↦ ((good X).card : ℝ) / (P X).card) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hbound] with X hP
    have hpartition : ((good X).card : ℝ) + (bad X).card = (P X).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := P X) (CentralProductNonzero E₁ E₂)
    field_simp [hP.ne']
    linarith only [hpartition]
  refine ⟨hgood, ?_⟩
  intro hfin
  -- If only B twists worked in total, their number up to any cutoff would be
  -- at most B. Eventually it exceeds half of cX, which can be larger than B.
  have hhalf := hgood.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨X, hlarge, hlow, hratio, hP⟩ :=
    ((eventually_gt_atTop (2 * hfin.toFinset.card / c : ℝ)).and
      (hcount.and (hhalf.and hbound))).exists
  have hgoodBound : (good X).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro d hd
    exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hd).2
  have hlarge' := (div_lt_iff₀ hc).mp hlarge
  have hratio' := (lt_div_iff₀ hP).mp hratio
  change c * X ≤ ((P X).card : ℝ) at hlow
  have hupper : ((good X).card : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast hgoodBound
  linarith only [hlarge', hratio', hlow, hupper]

open Classical in
/-- The earlier full-Goldfeld route with a given lower bound. -/
theorem simultaneousNonvanishing_of_positive_count
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * X ≤ ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ)) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} :=
  simultaneousNonvanishing_of_centralZeros E₁ E₂ (tendsto_positiveCentralZeros_of_goldfeld h₁)
    (tendsto_positiveCentralZeros_of_goldfeld h₂) hpos

end Diaconu.Rational
