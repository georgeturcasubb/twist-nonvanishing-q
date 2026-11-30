module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Changes of Weierstrass coordinates on affine points

For an admissible change `C = (u,r,s,t)`, the substitution defining `C • W`
takes its points to those of `W`. Its linear part sends a nonvertical line
of slope `m` to a line of slope `u*m + s`, including tangent lines.
-/

@[expose] public section

namespace WeierstrassCurve.VariableChange

variable {F : Type*} [Field F] (C : VariableChange F) (W : WeierstrassCurve F)

/-- The old x-coordinate as a function of the new x-coordinate. -/
def affineX (x : F) : F := (C.u : F) ^ 2 * x + C.r

/-- The old y-coordinate as a function of the two new coordinates. -/
def affineY (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

/-- The x-substitution is injective, because `u` is a unit. -/
private theorem affineX_injective : Function.Injective C.affineX := by
  intro x x' h
  exact (mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero)) (add_right_cancel h)

/-- For a fixed x-coordinate, the y-substitution is injective. -/
private theorem affineY_injective (x : F) : Function.Injective (C.affineY x) := by
  intro y y' h
  exact mul_left_cancel₀ (pow_ne_zero 3 C.u.ne_zero) (add_right_cancel (add_right_cancel h))

/-- A pair `(x, y)` satisfies the changed equation `C • W` exactly when its image under the
substitution satisfies the original equation `W`. -/
private theorem affineEquation (x y : F) :
    W.toAffine.Equation (C.affineX x) (C.affineY x y) ↔ (C • W).toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  -- Substitution multiplies the Weierstrass polynomial by u⁶. Since u is a unit,
  -- the two polynomials vanish at exactly the corresponding pairs of coordinates.
  have heq : (C.affineY x y) ^ 2 + W.a₁ * C.affineX x * C.affineY x y +
      W.a₃ * C.affineY x y - ((C.affineX x) ^ 3 + W.a₂ * (C.affineX x) ^ 2 +
      W.a₄ * C.affineX x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
      (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [affineX, affineY, variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [heq, mul_eq_zero]
  simp only [pow_ne_zero 6 C.u.ne_zero, false_or]

/-- An admissible change of variables sends nonsingular affine points to nonsingular ones. -/
theorem affineNonsingular [W.IsElliptic] {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (C.affineX x) (C.affineY x y) :=
  Affine.equation_iff_nonsingular.mp ((C.affineEquation W x y).mpr h.1)

/-- The substitution commutes with negation: it takes the y-coordinate of `-P` on the changed
curve to that of the negative of the image point. -/
private theorem affine_negY (x y : F) :
    W.toAffine.negY (C.affineX x) (C.affineY x y) = C.affineY x ((C • W).toAffine.negY x y) := by
  simp only [Affine.negY, affineX, affineY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- The substitution commutes with the x-coordinate of a sum. A line of slope `m` on the changed
curve corresponds to a line of slope `u * m + s` on the original curve. -/
private theorem affine_addX (x₁ x₂ m : F) :
    W.toAffine.addX (C.affineX x₁) (C.affineX x₂) ((C.u : F) * m + C.s) =
      C.affineX ((C • W).toAffine.addX x₁ x₂ m) := by
  simp only [Affine.addX, affineX, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- The substitution commutes with the y-coordinate of a sum, for corresponding slopes. -/
private theorem affine_addY (x₁ x₂ y₁ m : F) :
    W.toAffine.addY (C.affineX x₁) (C.affineX x₂) (C.affineY x₁ y₁) ((C.u : F) * m + C.s) =
      C.affineY ((C • W).toAffine.addX x₁ x₂ m) ((C • W).toAffine.addY x₁ x₂ y₁ m) := by
  -- The third intersection of the line with the cubic is −(P + Q). Negating
  -- it gives the sum. The identity for negY says C commutes with this last step.
  simp only [Affine.addY, Affine.negAddY, C.affine_addX W]
  rw [← C.affine_negY W]
  congr 1
  simp only [affineX, affineY]
  ring

/-- Composing a coordinate change with its inverse restores the x-coordinate. -/
@[simp] theorem affineX_inv (x : F) : C.affineX (C⁻¹.affineX x) = x := by
  simp only [affineX, inv_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Composing a coordinate change with its inverse restores the y-coordinate. -/
@[simp] theorem affineY_inv (x y : F) :
    C.affineY (C⁻¹.affineX x) (C⁻¹.affineY x y) = y := by
  simp only [affineX, affineY, inv_def, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Nonsingularity is preserved by the inverse coordinate substitution. -/
theorem affineNonsingularInv [W.IsElliptic] {x y : F} (h : W.toAffine.Nonsingular x y) :
    (C • W).toAffine.Nonsingular (C⁻¹.affineX x) (C⁻¹.affineY x y) := by
  apply Affine.equation_iff_nonsingular.mp
  apply (C.affineEquation W _ _).mp
  simpa only [C.affineX_inv, C.affineY_inv] using h.1

variable [DecidableEq F]

/-- The slope of the chord through two points, or of the tangent at a point, transforms by
`m ↦ u * m + s` under the substitution. -/
private theorem affine_slope {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (C.affineX x₁) (C.affineX x₂) (C.affineY x₁ y₁) (C.affineY x₂ y₂) =
      (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  -- The slope becomes u*m + s. Equal x-coordinates give the tangent formula
  -- since the hypothesis already excludes a vertical line.
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hy' : C.affineY x₁ y₁ ≠ W.toAffine.negY (C.affineX x₁) (C.affineY x₁ y₁) := by
      rw [C.affine_negY]
      exact fun h ↦ hy (C.affineY_injective x₁ h)
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
    have hden := sub_ne_zero.mpr hy
    have hden' := sub_ne_zero.mpr hy'
    field_simp [hden, hden']
    simp only [affineX, affineY, Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hx' := fun h ↦ hx (C.affineX_injective h)
    -- For a secant, the changes in y and x are u³Δy + u²sΔx and u²Δx,
    -- respectively. Distinct x-coordinates allow division by either x-difference.
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx']
    simp only [affineX, affineY]
    ring

variable [W.IsElliptic]

/-- The coordinate substitution on affine points, fixing infinity. -/
def affinePointMap : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some _ _ h => .some _ _ (C.affineNonsingular W h)

/-- The coordinate substitution preserves the chord-and-tangent addition law. -/
theorem affinePointMap_add (P Q : (C • W).toAffine.Point) :
    C.affinePointMap W (P + Q) = C.affinePointMap W P + C.affinePointMap W Q := by
  cases P with
  | zero =>
    change C.affinePointMap W (0 + Q) = 0 + C.affinePointMap W Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      -- A vertical chord gives the origin on both curves. Otherwise its slope and
      -- the coordinates of the third intersection determine the sum.
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · obtain ⟨rfl, hy⟩ := hxy
        rw [Affine.Point.add_of_Y_eq rfl hy]
        exact (Affine.Point.add_of_Y_eq rfl ((congrArg (C.affineY x₁) hy).trans
          (C.affine_negY W x₁ y₂).symm)).symm
      · have hxy' : ¬ (C.affineX x₁ = C.affineX x₂ ∧
            C.affineY x₁ y₁ = W.toAffine.negY (C.affineX x₂) (C.affineY x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl : x₁ = x₂ := C.affineX_injective hx
          rw [C.affine_negY] at hy
          exact hxy ⟨rfl, C.affineY_injective _ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [affinePointMap, Affine.Point.add_some hxy', Affine.Point.some.injEq]
        rw [C.affine_slope W h₁.1 h₂.1 hxy, C.affine_addX W, C.affine_addY W]
        exact ⟨rfl, rfl⟩

/-- The admissible substitution from the changed equation to the original equation,
as an additive equivalence on their affine points (including the origin). -/
def affinePointAddEquiv : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun := affinePointMap C W
  invFun
    | 0 => 0
    | .some _ _ h => .some _ _ (C.affineNonsingularInv W h)
  left_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [affinePointMap, Affine.Point.some.injEq]
      exact ⟨by simpa only [inv_inv] using C⁻¹.affineX_inv x,
        by simpa only [inv_inv] using C⁻¹.affineY_inv x y⟩
  right_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [affinePointMap, Affine.Point.some.injEq]
      exact ⟨C.affineX_inv x, C.affineY_inv x y⟩
  map_add' := affinePointMap_add C W

/-- The equivalence fixes the point at infinity. -/
@[simp] theorem affinePointAddEquiv_zero : C.affinePointAddEquiv W 0 = 0 := rfl

/-- On an affine point the equivalence is the substitution `(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
@[simp] theorem affinePointAddEquiv_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    C.affinePointAddEquiv W (.some x y h) =
      .some (C.affineX x) (C.affineY x y) (C.affineNonsingular W h) := rfl

/-- The inverse equivalence fixes the point at infinity. -/
@[simp] theorem affinePointAddEquiv_symm_zero : (C.affinePointAddEquiv W).symm 0 = 0 := rfl

/-- On an affine point the inverse equivalence is the substitution of the inverse change `C⁻¹`. -/
@[simp] theorem affinePointAddEquiv_symm_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    (C.affinePointAddEquiv W).symm (.some x y h) =
      .some (C⁻¹.affineX x) (C⁻¹.affineY x y) (C.affineNonsingularInv W h) := rfl

end WeierstrassCurve.VariableChange
