module

public import Diaconu.Rational.GeometricCoordinateChange
public import Diaconu.Rational.CoordinateChange
public import Diaconu.Rational.IntegerTwist
import Diaconu.Rational.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Invariance of geometric complex multiplication under twisting

A Weierstrass coordinate change and its inverse are projective linear maps. Conjugation by
their additive equivalences preserves regularity and commutes with integer multiplication.
-/

@[expose] public section

namespace Diaconu.Rational

open WeierstrassCurve WeierstrassCurve.Projective MvPolynomial
local notation "K" => AlgebraicClosure ℚ
local notation "Curve" => WeierstrassCurve K
local notation "Change" => WeierstrassCurve.VariableChange K

noncomputable local instance : DecidableEq K := Classical.decEq _

/-- The projective linear substitution corresponding to an admissible coordinate change. -/
noncomputable def projectiveCoordinates (C : Change) (Q : Fin 3 → K) : Fin 3 → K :=
  ![(C.u : K) ^ 2 * Q 0 + C.r * Q 2,
    (C.u : K) ^ 3 * Q 1 + (C.u : K) ^ 2 * C.s * Q 0 + C.t * Q 2, Q 2]

/-- The three linear forms of `projectiveCoordinates`, as polynomials in the variables
`X = X 0`, `Y = X 1`, `Z = X 2`. -/
private noncomputable def coordinatePolynomials (c : Change) : Fin 3 → MvPolynomial (Fin 3) K :=
  ![C ((c.u : K) ^ 2) * X 0 + C c.r * X 2,
    C ((c.u : K) ^ 3) * X 1 + C ((c.u : K) ^ 2 * c.s) * X 0 + C c.t * X 2, X 2]

/-- Evaluating the three linear forms at `Q` gives the substituted coordinates of `Q`. -/
private theorem eval_coordinatePolynomials (c : Change) (Q : Fin 3 → K) (i : Fin 3) :
    eval Q (coordinatePolynomials c i) = projectiveCoordinates c Q i := by
  fin_cases i <;> simp [coordinatePolynomials, projectiveCoordinates]

/-- The substituted coordinates of a point of the curve do not all vanish. -/
private theorem exists_coordinate_ne_zero (C : Change) {W : Curve} {Q : Fin 3 → K}
    (hQ : W.toProjective.Nonsingular Q) : ∃ i, projectiveCoordinates C Q i ≠ 0 := by
  -- The last coordinate stays Z. At infinity X = Z = 0, and the remaining
  -- coordinate is u³Y, which is nonzero. Thus these linear forms work globally.
  by_cases hz : Q 2 = 0
  · have hx := X_eq_zero_of_Z_eq_zero hQ.1 hz
    have hy := Y_ne_zero_of_Z_eq_zero hQ hz
    refine ⟨1, ?_⟩
    change (C.u : K) ^ 3 * Q 1 + (C.u : K) ^ 2 * C.s * Q 0 + C.t * Q 2 ≠ 0
    simpa [hz, hx] using mul_ne_zero (pow_ne_zero 3 C.u.ne_zero) hy
  · exact ⟨2, hz⟩

/-- A map that is given at every point by the linear substitution of a coordinate change is
regular: the same three linear forms serve as a chart around every point. -/
private theorem regular_of_coordinates (c : Change) {W V : Curve}
    (f : W.toProjective.Point → V.toProjective.Point)
    (hf : ∀ (Q : Fin 3 → K) (hQ : W.toProjective.Nonsingular Q),
      (f (.mk (point := ⟦Q⟧) hQ)).point = ⟦projectiveCoordinates c Q⟧) :
    IsRegularGeometricMap W.toProjective V.toProjective f := by
  intro P hP
  refine ⟨1, coordinatePolynomials c, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 2).C_mul _)
    · exact (((isHomogeneous_X K 1).C_mul _).add ((isHomogeneous_X K 0).C_mul _)).add
        ((isHomogeneous_X K 2).C_mul _)
    · exact isHomogeneous_X K 2
  · simpa only [eval_coordinatePolynomials] using exists_coordinate_ne_zero c hP
  · intro Q hQ _
    simpa only [eval_coordinatePolynomials] using hf Q hQ

/-- If an additive equivalence acts on affine points by the substitution formulas of `C`, then on
projective representatives it acts by `projectiveCoordinates C`, also at infinity. -/
private theorem point_of_affine_coordinates (C : Change) {W V : Curve}
    (f : W.toAffine.Point ≃+ V.toAffine.Point)
    (hf : ∀ {a b : K} (h : W.toAffine.Nonsingular a b),
      ∃ (h' : V.toAffine.Nonsingular (C.affineX a) (C.affineY a b)),
        f (.some a b h) = .some _ _ h')
    (Q : Fin 3 → K) (hQ : W.toProjective.Nonsingular Q) :
    (Point.fromAffine (f (Point.toAffineLift (.mk (point := ⟦Q⟧) hQ)))).point =
      ⟦projectiveCoordinates C Q⟧ := by
  -- At infinity the image is a nonzero multiple of [0:1:0]. On the affine
  -- chart, divide by Z and use the two coordinate formulas for f.
  by_cases hz : Q 2 = 0
  · erw [Point.toAffineLift_of_Z_eq_zero (W := W) hQ hz, map_zero, Point.fromAffine_zero, Point.zero_point]
    have hx := X_eq_zero_of_Z_eq_zero hQ.1 hz
    have hy := Y_ne_zero_of_Z_eq_zero hQ hz
    have h : projectiveCoordinates C Q = ((C.u : K) ^ 3 * Q 1) • ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp [projectiveCoordinates, hz, hx]
    rw [h, smul_eq _ (mul_ne_zero (pow_ne_zero 3 C.u.ne_zero) hy).isUnit]
  · erw [Point.toAffineLift_of_Z_ne_zero (W := W) (hP := hQ) hz]
    obtain ⟨_, h⟩ := hf ((nonsingular_of_Z_ne_zero hz).mp hQ)
    rw [h, Point.fromAffine_some, Point.mk_point]
    apply Quotient.sound
    apply equiv_of_X_eq_of_Y_eq (P := ![_, _, 1]) (Q := projectiveCoordinates C Q) one_ne_zero hz
    · change C.affineX (Q 0 / Q 2) * Q 2 = ((C.u : K) ^ 2 * Q 0 + C.r * Q 2) * 1
      simp only [VariableChange.affineX, mul_one]
      field_simp
    · change C.affineY (Q 0 / Q 2) (Q 1 / Q 2) * Q 2 =
        ((C.u : K) ^ 3 * Q 1 + (C.u : K) ^ 2 * C.s * Q 0 + C.t * Q 2) * 1
      simp only [VariableChange.affineY, mul_one]
      field_simp

/-- The additive equivalence in homogeneous coordinates, from the changed equation to the original. -/
noncomputable def projectiveCoordinateEquiv (C : Change) (W : Curve) [W.IsElliptic] :
    (C • W).toProjective.Point ≃+ W.toProjective.Point :=
  (Point.toAffineAddEquiv _).trans ((C.affinePointAddEquiv W).trans (Point.toAffineAddEquiv _).symm)

/-- The coordinate equivalence acts by a linear substitution on projective representatives. -/
theorem projectiveCoordinateEquiv_point (C : Change) (W : Curve) [W.IsElliptic]
    (Q : Fin 3 → K) (hQ : (C • W).toProjective.Nonsingular Q) :
    (projectiveCoordinateEquiv C W (.mk (point := ⟦Q⟧) hQ)).point = ⟦projectiveCoordinates C Q⟧ :=
  point_of_affine_coordinates C (C.affinePointAddEquiv W)
    (fun h ↦ ⟨_, C.affinePointAddEquiv_some W h⟩) Q hQ

/-- The projective change of variables is regular everywhere on the curve. -/
theorem isRegular_projectiveCoordinateEquiv (C : Change) (W : Curve) [W.IsElliptic] :
    IsRegularGeometricMap (C • W).toProjective W.toProjective (projectiveCoordinateEquiv C W) :=
  regular_of_coordinates C _ (projectiveCoordinateEquiv_point C W)

/-- The inverse projective change of variables is regular everywhere as well. -/
theorem isRegular_projectiveCoordinateEquiv_symm (C : Change) (W : Curve) [W.IsElliptic] :
    IsRegularGeometricMap W.toProjective (C • W).toProjective (projectiveCoordinateEquiv C W).symm :=
  regular_of_coordinates C⁻¹ _ (point_of_affine_coordinates C⁻¹ (C.affinePointAddEquiv W).symm
    (fun h ↦ ⟨_, C.affinePointAddEquiv_symm_some W h⟩))

/-- Identifying two equal equations identifies their projective point groups. -/
noncomputable def projectivePointCongr {W V : Curve} (h : W = V) :
    W.toProjective.Point ≃+ V.toProjective.Point := h ▸ AddEquiv.refl _

/-- Transport along an equality of equations does not change projective coordinates. -/
private theorem projectivePointCongr_point {W V : Curve} (h : W = V) (P : W.toProjective.Point) :
    (projectivePointCongr h P).point = P.point := by cases h; rfl

/-- The projective automorphism of an equation preserved by a change of variables. -/
noncomputable def projectiveCoordinateEnd (C : Change) (W : Curve) [W.IsElliptic] (h : C • W = W) :
    W.toProjective.Point ≃+ W.toProjective.Point :=
  (projectivePointCongr h.symm).trans (projectiveCoordinateEquiv C W)

/-- The homogeneous coordinates for the automorphism of a fixed equation. -/
theorem projectiveCoordinateEnd_point (C : Change) (W : Curve) [W.IsElliptic] (h : C • W = W)
    (Q : Fin 3 → K) (hQ : W.toProjective.Nonsingular Q) :
    (projectiveCoordinateEnd C W h (.mk (point := ⟦Q⟧) hQ)).point = ⟦projectiveCoordinates C Q⟧ := by
  have hQ' : (C • W).toProjective.Nonsingular Q := h.symm ▸ hQ
  have heq : projectivePointCongr h.symm (.mk (point := ⟦Q⟧) hQ) = .mk (point := ⟦Q⟧) hQ' :=
    Point.ext (projectivePointCongr_point h.symm _)
  exact (congrArg (fun P ↦ (projectiveCoordinateEquiv C W P).point) heq).trans
    (projectiveCoordinateEquiv_point C W Q hQ')

/-- The induced self-map on the fixed equation satisfies the geometric regularity predicate. -/
theorem isRegular_projectiveCoordinateEnd (C : Change) (W : Curve) [W.IsElliptic] (h : C • W = W) :
    IsRegularOnGeometricCurve W.toProjective (projectiveCoordinateEnd C W h) :=
  regular_of_coordinates C _ (projectiveCoordinateEnd_point C W h)

/-- The complex multiplication condition for a Weierstrass equation over `ℚ̄`. This is the body of
`HasComplexMultiplication`, stated for an arbitrary geometric equation so that it can be moved
along coordinate changes. -/
private def geometricCM (W : Curve) : Prop :=
  ∃ φ : W.toProjective.Point →+ W.toProjective.Point, IsRegularOnGeometricCurve W.toProjective φ ∧
    ∀ n : ℤ, ∃ P : W.toProjective.Point, φ P ≠ n • P

/-- Complex multiplication transfers along an isomorphism of curves that is regular in both
directions: conjugate the extra endomorphism by the isomorphism. -/
private theorem geometricCM_of_regularEquiv {V W : Curve}
    (e : V.toProjective.Point ≃+ W.toProjective.Point)
    (he : IsRegularGeometricMap V.toProjective W.toProjective e)
    (he' : IsRegularGeometricMap W.toProjective V.toProjective e.symm)
    (h : geometricCM W) : geometricCM V := by
  obtain ⟨φ, hφ, hns⟩ := h
  -- The isomorphism e goes from V to W. Travel to W, apply its extra
  -- endomorphism φ, then travel back. All three maps are regular.
  let ψ := e.symm.toAddMonoidHom.comp (φ.comp e.toAddMonoidHom)
  refine ⟨ψ, ?_, ?_⟩
  · exact he'.comp ((show IsRegularGeometricMap _ _ φ from hφ).comp he)
  · intro n
    obtain ⟨P, hP⟩ := hns n
    -- Test the conjugate at e⁻¹(P). Equality with multiplication by n there
    -- would give φ(P) = nP after applying the additive map e.
    refine ⟨e.symm P, fun h ↦ hP ?_⟩
    simpa [ψ] using congrArg e h

/-- A nonzero integer twist has geometric complex multiplication if and only if the original
curve does (manuscript §2.1.1). -/
theorem hasComplexMultiplication_integerQuadraticTwist_iff (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) :
    HasComplexMultiplication (integerQuadraticTwist E d) ↔ HasComplexMultiplication E := by
  have : E.val.IsElliptic := E.property
  have : (E.val.baseChange K).IsElliptic := inferInstanceAs (E.val.map (algebraMap ℚ K)).IsElliptic
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((d.val : ℚ) : K) zero_lt_two
  have hd : ((d.val : ℚ) : K) ≠ 0 := by exact_mod_cast d.property
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hd (by simpa only [zero_pow two_ne_zero] using hs.symm)
  let δ : Kˣ := Units.mk0 s hs0
  -- In the changed equation the short coefficients scale by u⁻⁴ and u⁻⁶.
  -- Taking u = 1/s with s² = d gives the twist coefficients d²A and d³B.
  let c : Change := ⟨δ⁻¹, 0, 0, 0⟩
  let b := E.val.toShortNF.map (algebraMap ℚ K)
  -- First put the original equation in short form, then apply the dilation
  -- supplied by the square root of the twist parameter.
  have heq : (integerQuadraticTwist E d).val.baseChange K =
      (c * b) • (E.val.baseChange K) := by
    rw [mul_smul]
    change _ = c • ((E.val.toShortNF.map (algebraMap ℚ K)) • E.val.map (algebraMap ℚ K))
    rw [map_variableChange]
    exact shortTwist_baseChange (E.val.toShortNF • E.val) (d.val : ℚ) δ hs
  change geometricCM ((integerQuadraticTwist E d).val.baseChange K) ↔ geometricCM (E.val.baseChange K)
  rw [heq]
  let e := projectiveCoordinateEquiv (c * b) (E.val.baseChange K)
  have he := isRegular_projectiveCoordinateEquiv (c * b) (E.val.baseChange K)
  have he' := isRegular_projectiveCoordinateEquiv_symm (c * b) (E.val.baseChange K)
  exact ⟨geometricCM_of_regularEquiv e.symm he' he, geometricCM_of_regularEquiv e he he'⟩

/-- CM passes from the base curve to its twist in the proof of manuscript Proposition 5.1.1. -/
theorem hasComplexMultiplication_integerQuadraticTwist (E : RationalEllipticCurve)
    (d : {z : ℤ // z ≠ 0}) (h : HasComplexMultiplication E) :
    HasComplexMultiplication (integerQuadraticTwist E d) :=
  (hasComplexMultiplication_integerQuadraticTwist_iff E d).mpr h

end Diaconu.Rational
