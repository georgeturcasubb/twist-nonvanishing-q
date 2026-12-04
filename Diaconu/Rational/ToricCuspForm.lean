module

public import Diaconu.Rational.ToricPeriod

/-!
# Cuspidal automorphic functions in the quaternionic realization

For a function in the supplied classical realization, the predicate below
tests rational invariance, trivial central character and vanishing constant
terms. Smoothness and moderate growth come from that realization.
Grobner–Žunar, Theorem 4.31, describes the adelic smooth cuspidal
representation and the continuous representatives of its vectors.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open MeasureTheory

noncomputable section

/-- Rational quaternionic elements embed in the adelic quaternion algebra. -/
def diagonalQuaternion (m : TwistParameter) (b : ℚˣ) : D ℚ m b →+* D Adeles m b where
  toFun x := ⟨algebraMap ℚ Adeles x.re, algebraMap ℚ Adeles x.imI,
    algebraMap ℚ Adeles x.imJ, algebraMap ℚ Adeles x.imK⟩
  map_zero' := by ext <;> exact map_zero _
  map_one' := by ext <;> first | exact map_one _ | exact map_zero _
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- The adelic point `1 + aX` of the rational unipotent subgroup generated
by a square-zero quaternion `X`. Its inverse is `1 - aX`. -/
def unipotentPoint (m : TwistParameter) (b : ℚˣ) (x : D ℚ m b) (hx : x * x = 0)
    (a : Adeles) : (D Adeles m b)ˣ := by
  -- Scalar extension preserves the square-zero relation, so the two factors below are inverses.
  let y := a • diagonalQuaternion m b x
  have hy : y * y = 0 := by
    change (a • _) * (a • _) = _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← map_mul, hx, map_zero, smul_zero, smul_zero]
  exact ⟨1 + y, 1 - y, by noncomm_ring [hy], by noncomm_ring [hy]⟩

/-- The compact additive quotient ℚ ∖ 𝔸 parametrizing a unipotent constant term. -/
abbrev AdditiveQuotient := Adeles ⧸ (algebraMap ℚ Adeles).range.toAddSubgroup

/-- The Borel sets of the rational adele ring. -/
noncomputable instance : MeasurableSpace Adeles := borel _

/-- Left rational invariance, trivial central character, and the vanishing
of every constant term of a cuspidal automorphic vector. A nonzero rational
square-zero direction parameterizes a unipotent radical in the split case.
A division algebra has no such directions. -/
def IsCuspidalAutomorphic (m : TwistParameter) (b : ℚˣ) (μ : Measure AdditiveQuotient)
    (f : (D Adeles m b)ˣ → ℂ) : Prop :=
  (∀ (q : (D ℚ m b)ˣ) g, f ((Units.map (diagonalQuaternion m b).toMonoidHom q) * g) = f g) ∧
  (∀ (a : Adelesˣ) g, f ((Units.map (algebraMap Adeles (D Adeles m b)).toMonoidHom a) * g) = f g) ∧
  ∀ (x : D ℚ m b) (_ : x ≠ 0) (hx : x * x = 0) (g : (D Adeles m b)ˣ),
    ∃ c : AdditiveQuotient → ℂ,
      (∀ a : Adeles, c (QuotientAddGroup.mk a) = f (unipotentPoint m b x hx a * g)) ∧
      Integrable c μ ∧ ∫ y, c y ∂μ = 0

end

end Diaconu.Rational.Toric
