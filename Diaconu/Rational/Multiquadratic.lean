module

public import Diaconu.Rational.MultiquadraticFactors
public import Diaconu.Rational.FamilyInputs
import Diaconu.Rational.FamilyCounting
import Diaconu.Rational.FamilyProgression

/-!
# Rational twists over a multiquadratic field (Corollary 6.4.1)

In the proof of Corollary 6.4.1, every character factor has the same rational root number
by CKD locality. Artin factorization identifies their product with the
base-change L-function. The field degree
is even. At a positive rational twist, the exceptions for each character
are pulled back along multiplication by its square class. The finite union
still has size `o(X)`.
-/

public section

namespace Diaconu.Rational

open Finset Filter
open scoped Topology Classical

/-- Among all signed square-free parameters, the positive-sign twists for a
single curve with balanced root numbers have an eventual linear lower bound. -/
private theorem positive_signs_linear {E : RationalEllipticCurve} (hs : PositiveRootNumberDensityFor E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ≤
      (((twistsUpTo X).filter (fun d ↦ HasPositiveRootNumber (quadraticTwist E d))).card : ℝ) := by
  -- Apply the square-free sieve to the whole family, using the parameter one as seed.
  let d₁ : TwistParameter := ⟨1, one_ne_zero, squarefree_one⟩
  have hall := exists_pos_eventually_le_periodicFamily (P := fun (_ : Unit) (_ : TwistParameter) ↦ True)
    (fun _ ↦ ⟨1, Nat.zero_lt_one, fun _ _ _ _ ↦ Iff.rfl⟩) (d₀ := d₁) (fun _ ↦ trivial)
  simp only [forall_const, filter_true] at hall
  obtain ⟨c, hc, hcount⟩ := hall
  refine ⟨(1 / 4) * c, by positivity, ?_⟩
  -- A proportion tending to one half eventually exceeds one quarter.
  filter_upwards [hcount, hs.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with X hX hr hX'
  have hD := (mul_pos hc hX').trans_le hX
  have hr' := (lt_div_iff₀ hD).mp hr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hX (by norm_num)).trans hr'.le

/-- **Corollary 6.4.1.** Over a nontrivial totally real multiquadratic field
splitting the primes above `2N`, every rational twist has positive sign, a
negative rational sign forces order at least the degree, and non-vanishing
has relative density one on positive rational signs and absolute density
one half. The hypotheses specify the one-curve argument, modularity, sign balance,
root-number locality and Artin factorization. -/
theorem rationalTwistsOverMultiquadratic (E : RationalEllipticCurve)
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (B : MultiquadraticBasis F) (hdegree : 1 < Module.finrank ℚ F)
    (hlocal : RootNumberLocalityFor E)
    (hsplit : ∀ p : Nat.Primes, (p.val = 2 ∨ HasBadReductionAt E p) → SplitsInMultiquadraticField F p)
    {corank} (hcurve : PositiveTwistAlternativeWith corank E) (hs : PositiveRootNumberDensityFor E)
    (hFE : TwistFunctionalEquationsFor E)
    (artin : MultiquadraticArtinFactorization E B) :
    (∀ d, HasPositiveRootNumberOver ((quadraticTwist E d).baseChange F)) ∧
    (∀ d, ¬ HasPositiveRootNumber (quadraticTwist E d) → ∀ L : ℂ → ℂ,
      IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) L →
        (Module.finrank ℚ F : ℕ∞) ≤ analyticOrderAt L 1) ∧
    Tendsto (fun X ↦ let D := (twistsUpTo X).filter (fun d ↦ HasPositiveRootNumber (quadraticTwist E d))
      ((D.filter (BaseChangeCentralNonzero E F)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Tendsto (fun X ↦ (((twistsUpTo X).filter (BaseChangeCentralNonzero E F)).card : ℝ) /
      (twistsUpTo X).card) atTop (𝓝 (1 / 2 : ℝ)) := by
  have factors := multiquadratic_factor_consequences B hlocal hsplit hdegree hFE artin
  refine ⟨fun d ↦ (factors d).1, fun d ↦ (factors d).2.1, ?_⟩
  let pos := fun d ↦ HasPositiveRootNumber (quadraticTwist E d)
  let P := fun X ↦ (twistsUpTo X).filter pos
  let good := BaseChangeCentralNonzero E F
  let bad := fun d ↦ pos d ∧ ¬ HasAnalyticRank (quadraticTwist E d) 0
  -- Pull the single-curve exceptional set back along each of the finitely many character twists.
  let Z := fun (i : Finset (Fin B.n)) X ↦
    (twistsUpTo X).filter (fun d ↦ bad (twistParameterMul (B.parameter i) d))
  have hr : Tendsto (fun X ↦ (((twistsUpTo X).filter bad).card : ℝ) / X) atTop (𝓝 0) := by
    exact tendsto_positiveRankExceptions_of_alternatives hcurve
  have hZ (i : Finset (Fin B.n)) : Tendsto (fun X ↦ ((Z i X).card : ℝ) / X) atTop (𝓝 0) := by
    convert tendsto_exceptional_pullback (B.parameter i) bad (by
      convert hr using 1
      congr! 5) using 1
    congr! 5
  -- Failure of nonvanishing at a positive-sign parameter forces one of these exceptions.
  have hsub (X : ℝ) : (P X).filter (fun d ↦ ¬good d) ⊆ univ.biUnion (fun i ↦ Z i X) := by
    intro d hd
    obtain ⟨hP, hbad⟩ := mem_filter.mp hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hP
    obtain ⟨i, hi⟩ := not_forall.mp ((factors d).2.2.not.mp hbad)
    apply mem_biUnion.mpr
    exact ⟨i, mem_univ _, mem_filter.mpr ⟨hd, (rootNumber_twistParameterMul_iff B hlocal hsplit i d).mpr hp, hi⟩⟩
  have hbad : Tendsto (fun X ↦ (((P X).filter (fun d ↦ ¬good d)).card : ℝ) / X) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun X ↦ ((univ.biUnion (fun i ↦ Z i X)).card : ℝ) / X)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX using by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hsub X))) hX.le
    · exact tendsto_card_biUnion_div Z hZ
  -- A linear lower bound for the positive signs turns the o(X) exception bound into density one.
  have hg := relativeDensityOne_of_fewExceptions P good (positive_signs_linear hs) hbad
  refine ⟨hg, ?_⟩
  have h := hg.mul hs
  rw [one_mul] at h
  apply h.congr'
  obtain ⟨c, hc, hlower⟩ := positive_signs_linear hs
  filter_upwards [hlower, eventually_gt_atTop (0 : ℝ)] with X hX hX'
  have hn : (0 : ℝ) < (P X).card := (mul_pos hc hX').trans_le hX
  -- Nonzero base-change value forces a positive rational sign, so these count all the good twists.
  have hfilter : (P X).filter good = (twistsUpTo X).filter good := by
    ext d
    simp only [P, mem_filter, and_assoc]
    apply and_congr_right
    intro _
    apply and_iff_right_of_imp
    intro hg
    have hr := ((factors d).2.2.mp hg) ∅
    exact (rootNumber_twistParameterMul_iff B hlocal hsplit ∅ d).mp
      (hasPositiveRootNumber_of_analyticRank_zero hFE hr)
  change (((P X).filter good).card : ℝ) / (P X).card * ((P X).card / (twistsUpTo X).card) = _
  rw [div_mul_div_cancel₀ hn.ne', hfilter]

end Diaconu.Rational
