module

public import Diaconu.Rational.MultiquadraticDefinitions
import Diaconu.Rational.RankZero
import Diaconu.Rational.FunctionalEquation

/-!
# The factors of the base-change L-function in Corollary 6.4.1

The proof of Corollary 6.4.1 uses the splitting hypotheses and CKD locality to equate
the rational root numbers. Their product is positive because the field
degree is even. Artin factorization identifies the product of the rational
factors with the continuation of the base change.
-/

public section

namespace Diaconu.Rational

open Finset
open scoped Classical

variable {F : Type*} [Field F] [NumberField F]

/-- Uniqueness of the entire continuation over a number field. -/
theorem IsNumberFieldLFunction.unique {W : WeierstrassCurve F} {L L' : ℂ → ℂ}
    (h : IsNumberFieldLFunction W L) (h' : IsNumberFieldLFunction W L') : L = L' := by
  have hL : AnalyticOnNhd ℂ L Set.univ := fun z _ ↦ h.1.analyticAt z
  have hL' : AnalyticOnNhd ℂ L' Set.univ := fun z _ ↦ h'.1.analyticAt z
  have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine hL.eq_of_eventuallyEq hL' (z₀ := 3) ?_
  filter_upwards [hopen.mem_nhds (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num)] with s hs
  exact HasSum.unique (h.2 s hs) (h'.2 s hs)

/-- The order at the central point of a product of entire factors is the sum of their orders. -/
private theorem analyticOrderAt_finsetProd {ι : Type*} (I : Finset ι) (L : ι → ℂ → ℂ)
    (hL : ∀ i, Differentiable ℂ (L i)) :
    analyticOrderAt (fun s ↦ ∏ i ∈ I, L i s) 1 = ∑ i ∈ I, analyticOrderAt (L i) 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    change analyticOrderAt (L i * (fun s ↦ ∏ j ∈ I, L j s)) 1 = _
    rw [analyticOrderAt_mul ((hL i).analyticAt 1)
      ((Differentiable.fun_finsetProd (fun j (_ : j ∈ I) ↦ hL j)).analyticAt 1), ih]

/-- Multiplication of the arithmetic scale factors under completion. -/
private theorem prod_scales {ι : Type*} (I : Finset ι) (N : ι → ℕ) (s : ℂ) :
    (∏ i ∈ I, (N i : ℂ) ^ s) = ((∏ i ∈ I, N i : ℕ) : ℂ) ^ s := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [prod_insert hi, prod_insert hi, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

variable [NumberField.IsTotallyReal F] {E : RationalEllipticCurve}
  (B : MultiquadraticBasis F) (hlocal : RootNumberLocalityFor E)
  (hsplit : ∀ p : Nat.Primes, (p.val = 2 ∨ HasBadReductionAt E p) → SplitsInMultiquadraticField F p)

include hlocal hsplit

/-- Complete splitting at the bad places makes all character factors have
the same sign as the original rational twist. -/
theorem rootNumber_twistParameterMul_iff (I : Finset (Fin B.n)) (d : TwistParameter) :
    HasPositiveRootNumber (quadraticTwist E (twistParameterMul (B.parameter I) d)) ↔
      HasPositiveRootNumber (quadraticTwist E d) := by
  -- Total reality and complete splitting supply the embeddings at all the required places.
  let v : NumberField.InfinitePlace F := Classical.choice inferInstance
  apply hlocal
  · exact B.ratio_isSquare (NumberField.InfinitePlace.embedding_of_isReal
      (NumberField.IsTotallyReal.isReal v)) I d
  · intro p hp
    let _ : Fact p.val.Prime := ⟨p.property⟩
    change IsSquare (((_ : ℚ) : ℚ_[p.val]))
    simpa only [Rat.cast_div, Rat.cast_intCast] using B.ratio_isSquare (Classical.choice (hsplit p hp)) I d

/-- The arithmetic factorization yields the base-change sign, the order
bound at a negative rational twist, and the criterion for non-vanishing. -/
theorem multiquadratic_factor_consequences (hdegree : 1 < Module.finrank ℚ F)
    (hFE : TwistFunctionalEquationsFor E) (artin : MultiquadraticArtinFactorization E B)
    (d : TwistParameter) :
    HasPositiveRootNumberOver ((quadraticTwist E d).baseChange F) ∧
    (¬ HasPositiveRootNumber (quadraticTwist E d) → ∀ L : ℂ → ℂ,
      IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) L →
        (Module.finrank ℚ F : ℕ∞) ≤ analyticOrderAt L 1) ∧
    (BaseChangeCentralNonzero E F d ↔ ∀ I : Finset (Fin B.n),
      HasAnalyticRank (quadraticTwist E (twistParameterMul (B.parameter I) d)) 0) := by
  let J := Finset (Fin B.n)
  let e (i : J) := twistParameterMul (B.parameter i) d
  choose scale L Λ ε hN hL hΛ hformula hε hEq using fun i : J ↦ hFE (e i)
  -- The regular representation has 2ⁿ characters. Nontriviality makes this number even.
  have hc : Fintype.card J = Module.finrank ℚ F := by
    simp only [J, Fintype.card_finset, Fintype.card_fin, B.degree_eq]
  have evenDegree : Even (Fintype.card J) := by
    rw [hc, B.degree_eq, Nat.even_pow]
    refine ⟨by decide, ?_⟩
    intro hn
    simp only [B.degree_eq, hn, pow_zero, lt_self_iff_false] at hdegree
  -- All completed rational factors transform with the same sign as the original twist.
  let rationalSign : ℂ := if HasPositiveRootNumber (quadraticTwist E d) then 1 else -1
  have hequal (i : J) : ε i = rationalSign := by
    have hpos := (rootNumber_twistParameterMul_iff B hlocal hsplit i d).symm.trans
      (hasPositiveRootNumber_iff_of_functionalEquation (hN i) (hL i) (hΛ i) (hformula i) (hε i) (hEq i))
    by_cases h : HasPositiveRootNumber (quadraticTwist E d)
    · simpa only [rationalSign, h, ↓reduceIte] using hpos.mp h
    · simpa only [rationalSign, h, ↓reduceIte] using (hε i).resolve_left (hpos.not.mp h)
  let LF : ℂ → ℂ := fun s ↦ ∏ i, L i s
  have hLF : IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) LF := artin d L hL
  refine ⟨⟨∏ i, scale i, LF, fun s ↦ ∏ i, Λ i s, prod_pos (fun i _ ↦ hN i), hLF,
    Differentiable.fun_finsetProd (fun i _ ↦ hΛ i), ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    -- Multiply the scale and gamma factors to obtain the completion for the base change.
    calc
      _ = ∏ i, ((scale i : ℂ) ^ (s / 2) *
          ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s)) * L i s :=
        prod_congr rfl fun i _ ↦ (hformula i s hs).trans (by ring)
      _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_scales, prod_const, card_univ, hc]
  · intro s
    simp_rw [hEq, hequal, prod_mul_distrib, prod_const, card_univ]
    have hpow : rationalSign ^ Fintype.card J = 1 := by
      unfold rationalSign
      split
      · exact one_pow _
      · exact evenDegree.neg_one_pow
    rw [hpow, one_mul]
  · intro hminus L' hL'
    -- Each negative-sign factor vanishes, contributing at least one to the order of the product.
    rw [hL'.unique hLF]
    have hone (i : J) : 1 ≤ analyticOrderAt (L i) 1 := by
      have hz := centralValue_eq_zero_of_negative_sign (hN i) (hL i) (hΛ i) (hformula i)
        (fun s ↦ by simpa only [hequal, rationalSign, hminus, ↓reduceIte, neg_one_mul] using hEq i s)
      exact Order.one_le_iff_ne_zero.mpr ((hL i).1.analyticAt 1 |>.analyticOrderAt_ne_zero.mpr hz)
    change _ ≤ analyticOrderAt (fun s ↦ ∏ i, L i s) 1
    rw [analyticOrderAt_finsetProd _ _ (fun i ↦ (hL i).1), ← hc]
    simpa only [sum_const, card_univ, nsmul_one] using sum_le_sum (fun i (_ : i ∈ univ) ↦ hone i)
  -- A product has nonzero central value precisely when every factor has order zero.
  · constructor
    · rintro ⟨L', hL', hn⟩ i
      rw [hL'.unique hLF] at hn
      exact (hasAnalyticRank_zero_iff (hL i)).mpr ((prod_ne_zero_iff.mp hn) i (mem_univ i))
    · intro hr
      exact ⟨LF, hLF, prod_ne_zero_iff.mpr (fun i _ ↦ (hasAnalyticRank_zero_iff (hL i)).mp (hr i))⟩

end Diaconu.Rational
