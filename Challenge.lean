module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-!
# Simultaneous non-vanishing for pairs of quadratic twists over ℚ

This is the statement of record for the relative forms of Theorems 1.2.2 and 1.2.3
of Adrian Diaconu's *Goldfeld's conjecture implies simultaneous non-vanishing*.
Each theorem concerns a pair of rational elliptic curves admitting a common twist
of positive root number. The family contains signed square-free integers ordered
by absolute value. The density in the conclusion is relative to the twists with
both signs positive. All arithmetic inputs from the literature appear as hypotheses.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter
open scoped Topology

/-- An elliptic curve over ℚ, given by a nonsingular Weierstrass equation. -/
abbrev RationalEllipticCurve := {W : WeierstrassCurve ℚ // W.IsElliptic}

/-- A nonzero signed square-free integer, including both units. -/
abbrev TwistParameter := {d : ℤ // d ≠ 0 ∧ Squarefree d}

/-- The finite family of twist parameters of absolute value at most X. -/
noncomputable def twistsUpTo (X : ℝ) : Finset TwistParameter := by
  classical
  exact (Finset.Icc (-⌊X⌋) ⌊X⌋).subtype _

/-- The quadratic twist with short Weierstrass coefficients d²A and d³B. -/
noncomputable def quadraticTwist (E : RationalEllipticCurve) (d : TwistParameter) :
    WeierstrassCurve ℚ :=
  let W := E.val.toShortNF • E.val
  let t : ℚ := (d.val : ℚ)
  ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩

/-- The entire continuation of the arithmetic Hasse–Weil series has order j at s = 1. -/
def HasAnalyticRank (W : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)) ∧
    analyticOrderAt L (1 : ℂ) = j

/- Separate source modules give Lean's proof for the numeral 2 a different local
name in each module. Pin those three names to the same arithmetic proof so the
combined Challenge reproduces the kernel terms of the published definitions. -/
section

@[local instance] theorem IsHasseWeilLFunction._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  Nat.instAtLeastTwoHAddOfNat 1

/-- An entire continuation of the Hasse–Weil Dirichlet series from Re(s) > 2. -/
def IsHasseWeilLFunction (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)

/-- The completed L-function satisfies the positive-sign functional equation at a positive scale N. -/
def HasPositiveRootNumber (W : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ IsHasseWeilLFunction W L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s

/-- For twists of fixed sign, the root number depends only on the residue class modulo a period. -/
def RootNumberPeriodicFor (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))

/-- The same quadratic twist gives both curves positive root number. -/
def BothRootNumbersPositive (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  HasPositiveRootNumber (quadraticTwist E₁ d) ∧ HasPositiveRootNumber (quadraticTwist E₂ d)

/-- The twists up to X with both root numbers positive. -/
noncomputable def positiveSignTwistsUpTo (E₁ E₂ : RationalEllipticCurve) (X : ℝ) :
    Finset TwistParameter := by
  classical
  exact (twistsUpTo X).filter (BothRootNumbersPositive E₁ E₂)

end

/-- The product of the two continued L-functions at the arithmetic center s = 1 is nonzero. -/
def CentralProductNonzero (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist E₁ d) L₁ ∧
    IsHasseWeilLFunction (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0

section

@[local instance] theorem AnalyticRankDensityFor._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  Nat.instAtLeastTwoHAddOfNat 1

open Classical in
/-- Half of the signed square-free twists have analytic rank r. -/
def AnalyticRankDensityFor (E : RationalEllipticCurve) (r : ℕ) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) r).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))

open Classical in
/-- Half of the signed square-free twists have positive root number. -/
def PositiveRootNumberDensityFor (E : RationalEllipticCurve) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasPositiveRootNumber (quadraticTwist E d)).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))

/-- Each twist has an entire completed L-function satisfying a signed functional equation. -/
def TwistFunctionalEquationsFor (E : RationalEllipticCurve) : Prop :=
  ∀ d : TwistParameter, ∃ (N : ℕ) (L Λ : ℂ → ℂ) (ε : ℂ),
    0 < N ∧ IsHasseWeilLFunction (quadraticTwist E d) L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    (ε = 1 ∨ ε = -1) ∧ ∀ s : ℂ, Λ (2 - s) = ε * Λ s

end

local notation "ℚbar" => AlgebraicClosure ℚ

open WeierstrassCurve.Projective in
/-- Near each geometric point, homogeneous coordinates of one degree give the map. -/
def IsRegularOnGeometricCurve (W : WeierstrassCurve.Projective ℚbar)
    (φ : W.Point → W.Point) : Prop :=
  ∀ P : Fin 3 → ℚbar, W.Nonsingular P →
    ∃ (degree : ℕ) (H : Fin 3 → MvPolynomial (Fin 3) ℚbar),
      (∀ i, (H i).IsHomogeneous degree) ∧ (∃ i, MvPolynomial.eval P (H i) ≠ 0) ∧
      ∀ (Q : Fin 3 → ℚbar) (hQ : W.Nonsingular Q), (∃ i, MvPolynomial.eval Q (H i) ≠ 0) →
        (φ (.mk (point := ⟦Q⟧) hQ)).point = ⟦fun i ↦ MvPolynomial.eval Q (H i)⟧

/-- Over the algebraic closure, a regular group endomorphism differs from every integer
multiplication. -/
def HasComplexMultiplication (E : RationalEllipticCurve) : Prop :=
  let W := (E.val.baseChange ℚbar).toProjective
  ∃ φ : W.Point →+ W.Point, IsRegularOnGeometricCurve W φ ∧
    ∀ n : ℤ, ∃ P : W.Point, φ P ≠ n • P

/-- The splitting field of the two-torsion polynomial is abelian over ℚ. -/
def HasAbelianTwoDivisionField (E : RationalEllipticCurve) : Prop :=
  IsAbelianGalois ℚ E.val.twoTorsionPolynomial.toPoly.SplittingField

/-- The elliptic curve twisted by any nonzero signed integer, including integers with square
factors. -/
noncomputable def integerQuadraticTwist (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) : RationalEllipticCurve := by
  let W := E.val.toShortNF • E.val
  let t : ℚ := d.val
  let T : WeierstrassCurve ℚ := ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩
  have hΔ : T.Δ = t ^ 6 * W.Δ := by
    rw [WeierstrassCurve.Δ_of_isShortNF W]
    simp only [T, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have ht : t ≠ 0 := by
    change (d.val : ℚ) ≠ 0
    exact_mod_cast d.property
  have : E.val.IsElliptic := E.property
  refine ⟨T, ?_⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
  exact mul_ne_zero (pow_ne_zero 6 ht) W.isUnit_Δ.ne_zero

section

@[local instance] theorem CorankDistributionFor._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  Nat.instAtLeastTwoHAddOfNat 1

open Classical in
/-- For each of r = 0 and r = 1, the corank-r count among all signed nonzero integer twists up to
H, divided by 2H, tends to one half. -/
def CorankDistributionFor (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve) :
    Prop :=
  ∀ r : Fin 2, Tendsto (fun H : ℝ ↦
    let D := (Finset.Icc (-⌊H⌋) ⌊H⌋).subtype fun z : ℤ ↦ z ≠ 0
    ((D.filter fun d ↦ corank (integerQuadraticTwist E d) = r.val).card : ℝ) / (2 * H))
    atTop (𝓝 (1 / 2 : ℝ))

end

open Classical in
/-- Theorem 1.2.2 relative to the signed functional equations and the periodicity and balance
of root numbers. If rank-zero twists have density one half for each curve and a common
positive-sign twist exists, then simultaneous non-vanishing has density one among common
positive-sign twists and occurs infinitely often. -/
theorem simultaneousNonvanishingOfRankZeroDensity
    (E₁ E₂ : RationalEllipticCurve)
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (hSign₁ : PositiveRootNumberDensityFor E₁) (hSign₂ : PositiveRootNumberDensityFor E₂)
    (hFE₁ : TwistFunctionalEquationsFor E₁) (hFE₂ : TwistFunctionalEquationsFor E₂)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  sorry

open Classical in
/-- Theorem 1.2.3 relative to root-number periodicity and the arithmetic inputs (S1)–(S3).
Each curve has complex multiplication or abelian two-division field. A single function on
rational elliptic curves represents the intended 2-power Selmer corank. Assuming its parity,
distribution, and the two rank-zero converses, a common positive-sign twist implies the same
relative density-one and infinitude conclusions. -/
theorem simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    (E₁ E₂ : RationalEllipticCurve)
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂)
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist₁ : CorankDistributionFor corank E₁) (hDist₂ : CorankDistributionFor corank E₂)
    (hCMConverse : ∀ A : RationalEllipticCurve, HasComplexMultiplication A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A → corank A = 0 →
      ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d} := by
  sorry

end Diaconu.Rational
