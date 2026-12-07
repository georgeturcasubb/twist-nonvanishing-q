module

public import Diaconu.Rational.SquareClassProduct
public import Diaconu.Rational.BadReduction
public import Diaconu.Rational.LocalTwists
public import Diaconu.Rational.RankZeroDefinitions
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Rational twists over a multiquadratic field (§6.4)

A presentation lists independent rational square roots whose square-free
monomials form a basis of the number field. Each subset of the generators
indexes the corresponding product of quadratic characters in the Artin factorization of Corollary 6.4.1.
The field presentation, root-number locality from CKD and Artin factorization
are inputs. The local square-class comparison follows from the basis.
-/

@[expose] public section

namespace Diaconu.Rational

open scoped Classical

/-- A radical basis presenting `F` as a multiquadratic field over ℚ. -/
structure MultiquadraticBasis (F : Type*) [Field F] [NumberField F] where
  n : ℕ
  radicand : Fin n → TwistParameter
  root : Fin n → F
  root_sq : ∀ i, root i ^ 2 = ((radicand i).val : F)
  basis : Module.Basis (Finset (Fin n)) ℚ F
  basis_apply : ∀ I, basis I = ∏ i ∈ I, root i

namespace MultiquadraticBasis

variable {F : Type*} [Field F] [NumberField F] (B : MultiquadraticBasis F)

/-- The signed square-free parameter of the character indexed by `I`. -/
noncomputable def parameter (I : Finset (Fin B.n)) : TwistParameter :=
  squarefreeRepresentative (∏ i ∈ I, (B.radicand i).val)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (B.radicand i).property.1)

/-- The number of character factors equals the degree. -/
theorem degree_eq : Module.finrank ℚ F = 2 ^ B.n := by
  simpa only [Fintype.card_finset, Fintype.card_fin] using Module.finrank_eq_card_basis B.basis

/-- The parameter of every character is a square in the multiquadratic field. -/
theorem parameter_isSquare (I : Finset (Fin B.n)) : IsSquare ((B.parameter I).val : F) := by
  obtain ⟨a, ha, heq⟩ : ∃ a : ℤ, a ≠ 0 ∧ a ^ 2 * (B.parameter I).val =
      ∏ i ∈ I, (B.radicand i).val := squarefreeRepresentative_spec _ _
  -- The basis monomial squares to the product of the radicands; remove its integral square factor.
  have hx : (B.basis I) ^ 2 = (a : F) ^ 2 * ((B.parameter I).val : F) := by
    rw [B.basis_apply, ← Finset.prod_pow]
    simp_rw [B.root_sq]
    exact_mod_cast heq.symm
  refine ⟨B.basis I / (a : F), ?_⟩
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  field_simp
  linear_combination -hx

/-- Multiplication by a character parameter preserves the square class at
any completion into which the multiquadratic field embeds. -/
theorem ratio_isSquare {K : Type*} [Field K] [CharZero K] (φ : F →+* K)
    (I : Finset (Fin B.n)) (d : TwistParameter) :
    IsSquare (((twistParameterMul (B.parameter I) d).val : K) / (d.val : K)) := by
  let t := B.parameter I
  let e := twistParameterMul t d
  obtain ⟨a, ha, heq⟩ : ∃ a : ℤ, a ≠ 0 ∧ a ^ 2 * e.val = t.val * d.val :=
    squarefreeRepresentative_spec _ _
  -- Map a square root of t from the number field into the completion.
  obtain ⟨b, hb⟩ := B.parameter_isSquare I
  have ht : (t.val : K) = φ b * φ b := by simpa only [map_intCast, map_mul] using congrArg φ hb
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have hd' : (d.val : K) ≠ 0 := by exact_mod_cast d.property.1
  have heq' : (a : K) ^ 2 * (e.val : K) = (t.val : K) * (d.val : K) := by exact_mod_cast heq
  -- Dividing this root by a recovers a square root of the ratio of twist parameters.
  rw [ht] at heq'
  refine ⟨φ b / (a : K), ?_⟩
  change (e.val : K) / d.val = _
  field_simp
  linear_combination heq'

end MultiquadraticBasis

/-- A prime splits completely in a multiquadratic (hence Galois) extension
precisely when the field admits an embedding in the rational p-adic field. -/
def SplitsInMultiquadraticField (F : Type*) [Field F] (p : Nat.Primes) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Nonempty (F →+* ℚ_[p.val])

/-- Cowland Kellock–Dokchitser, proof of Theorem 2.13(i), as used in Remark
5.3.2 and Corollary 6.4.1. The root number depends only on the square classes at
infinity, at two and at primes of bad reduction of this particular curve.
These finite primes are exactly those dividing twice its conductor. -/
def RootNumberLocalityFor (E : RationalEllipticCurve) : Prop :=
  ∀ d e : TwistParameter, IsSquare ((d.val : ℝ) / e.val) →
    (∀ p : Nat.Primes, (p.val = 2 ∨ HasBadReductionAt E p) →
      (RationalPlace.finite p).IsSquareAt ((d.val : ℚ) / e.val)) →
    (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E e))

/-- The actual Hasse–Weil continuation for a curve over a number field,
in arithmetic normalization and with coefficients from Mathlib's Euler factors. -/
def IsNumberFieldLFunction {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re →
    LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

/-- Artin factorization over the indicated multiquadratic field. The product
of the rational character factors continues the series of the base change. -/
def MultiquadraticArtinFactorization {F : Type*} [Field F] [NumberField F]
    (E : RationalEllipticCurve) (B : MultiquadraticBasis F) : Prop :=
  ∀ (d : TwistParameter) (L : Finset (Fin B.n) → ℂ → ℂ),
    (∀ I, IsHasseWeilLFunction (quadraticTwist E (twistParameterMul (B.parameter I) d)) (L I)) →
    IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) (fun s ↦ ∏ I, L I s)

/-- A positive arithmetic root number over a totally real number field.
The completion includes one real-place elliptic gamma factor per embedding. -/
def HasPositiveRootNumberOver {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (W : WeierstrassCurve F) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ IsNumberFieldLFunction W L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re → Λ s = (N : ℂ) ^ (s / 2) *
      ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s) ^ Module.finrank ℚ F * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

/-- A nonzero central value of the Hasse–Weil function of the base change. -/
def BaseChangeCentralNonzero (E : RationalEllipticCurve) (F : Type*) [Field F] [NumberField F]
    (d : TwistParameter) : Prop :=
  ∃ L : ℂ → ℂ, IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) L ∧ L 1 ≠ 0

end Diaconu.Rational
