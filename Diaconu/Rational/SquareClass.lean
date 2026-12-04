module

public import Diaconu.Rational.Goldfeld
import Diaconu.Rational.Analytic
import Mathlib.Data.Rat.Squarefree
import Mathlib.RingTheory.Localization.NumDen

/-!
# Rational square classes and quadratic twists

The manuscript counts signed square-free integers. Its convention in §1.5 identifies each
such parameter with the class of a nonzero rational modulo rational squares. Section 2.1.1
uses the corresponding change of variables to identify the twists over ℚ.
-/

@[expose] public section

namespace Diaconu.Rational

/-- Every nonzero rational is a rational square times exactly one signed square-free
integer. The square root of the factor may be chosen with either sign. -/
theorem existsUnique_twistParameter (q : ℚˣ) :
    ∃! d : TwistParameter, ∃ r : ℚˣ, (r : ℚ) ^ 2 * d.val = q := by
  obtain ⟨r, d, heq, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ (q : ℚ)
  change r ^ 2 * (d : ℚ) = q at heq
  have hr : r ≠ 0 := by
    rintro rfl
    exact q.ne_zero (by simpa using heq.symm)
  refine ⟨⟨d, hd.ne_zero, hd⟩, ⟨Units.mk0 r hr, heq⟩, ?_⟩
  rintro d' ⟨r', heq'⟩
  exact Subtype.ext (Rat.sq_mul_squarefree_unique d'.property.2 hd r' r r'.ne_zero
    (heq'.trans heq.symm))

/-- Given the short form of E with coefficients A and B, the twist by a nonzero rational q
has coefficients q²A and q³B. -/
noncomputable def rationalQuadraticTwist (E : RationalEllipticCurve) (q : ℚˣ) :
    WeierstrassCurve ℚ :=
  let W := E.val.toShortNF • E.val
  ⟨0, 0, 0, (q : ℚ) ^ 2 * W.a₄, (q : ℚ) ^ 3 * W.a₆⟩

/-- At the signed square-free representative, this equation is the one used for counting. -/
theorem rationalQuadraticTwist_of_twistParameter (E : RationalEllipticCurve) (d : TwistParameter) :
    rationalQuadraticTwist E (Units.mk0 (d.val : ℚ) (by exact_mod_cast d.property.1)) =
      quadraticTwist E d := rfl

/-- Twisting by r²q gives a model isomorphic over ℚ to the twist by q. The displayed
Weierstrass change takes points of the r²q model to the q model. -/
theorem rationalQuadraticTwist_sq_mul (E : RationalEllipticCurve) (q r : ℚˣ) :
    rationalQuadraticTwist E (r ^ 2 * q) =
      (⟨r⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • rationalQuadraticTwist E q := by
  let W := rationalQuadraticTwist E q
  let : W.IsShortNF := ⟨rfl, rfl, rfl⟩
  -- The change u = 1/r multiplies the short coefficients by r⁴ and r⁶.
  have h := shortTwist_baseChange W ((r : ℚ) ^ 2) r (by simp)
  change (⟨0, 0, 0, (r.val ^ 2) ^ 2 * W.a₄, (r.val ^ 2) ^ 3 * W.a₆⟩ : WeierstrassCurve ℚ) =
    (⟨r⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • W at h
  rw [← h]
  ext <;> simp [W, rationalQuadraticTwist, mul_pow, mul_assoc]

end Diaconu.Rational
