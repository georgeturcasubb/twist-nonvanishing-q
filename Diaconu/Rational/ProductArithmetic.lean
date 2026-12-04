module

public import Diaconu.Rational.PairDensity
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The arithmetic of the product surface (§6.1.2)

The Tate–Shafarevich set is the carrier of the group of locally trivial
continuous Galois one-cocycles modulo global coboundaries. Local triviality
uses points over the algebraic closure of the completion, at every place of ℚ.
For a product both the point group and the cocycle conditions are componentwise.
The input at manuscript line 415 is Kolyvagin for each individual factor.
-/

@[expose] public section

namespace Diaconu.Rational

open WeierstrassCurve
open Classical
noncomputable section

/-- Use one classical equality decision for point coordinates under base change. -/
local instance (priority := high) productPointsDecidableEq {K : Type*} [Field K] :
    DecidableEq K := Classical.decEq K

/-- Geometric points over the algebraic closure of the indicated field. -/
abbrev GeometricPoints (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K] :=
  (W.toAffine.baseChange (AlgebraicClosure K)).Point

/-- Galois acts on both coordinates of the point. -/
def geometricAction (W : WeierstrassCurve ℚ) {K : Type*} [Field K] [CharZero K]
    (g : Field.absoluteGaloisGroup K) : GeometricPoints W K →+ GeometricPoints W K :=
  Affine.Point.map (W' := W.toAffine)
    ((show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g).toAlgHom.restrictScalars ℚ)

/-- Global one-cocycles with the discrete topology on geometric points. -/
structure PointCocycle (W : WeierstrassCurve ℚ) where
  value : Field.absoluteGaloisGroup ℚ → GeometricPoints W ℚ
  locallyConstant : IsLocallyConstant value
  cocycle : ∀ g h, value (g*h) = value g + geometricAction W g (value h)

/-- The restriction to each choice of decomposition group is a local coboundary.
Compatibility on the embedded global algebraic closure specifies restriction of automorphisms. -/
def PointCocycle.TrivialOver {W} (z : PointCocycle W) (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ emb : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K, ∃ P : GeometricPoints W K,
    ∀ (g : Field.absoluteGaloisGroup K) (σ : Field.absoluteGaloisGroup ℚ),
      (∀ a, (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g) (emb a) =
        emb ((show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) a)) →
      Affine.Point.map (W' := W.toAffine) emb (z.value σ) = geometricAction W g P - P

/-- A representative of a Tate–Shafarevich class of the elliptic curve over ℚ. -/
def PointCocycle.EverywhereLocallyTrivial {W} (z : PointCocycle W) : Prop :=
  z.TrivialOver ℝ ∧ ∀ (p : ℕ) [Fact p.Prime], z.TrivialOver ℚ_[p]

/-- Globally cohomologous representatives differ by a principal one-cocycle. -/
def coboundarySetoid (W : WeierstrassCurve ℚ) : Setoid {z : PointCocycle W // z.EverywhereLocallyTrivial} where
  r z w := ∃ P : GeometricPoints W ℚ, ∀ g, z.val.value g - w.val.value g = geometricAction W g P - P
  iseqv := {
    refl := fun z ↦ ⟨0, by simp⟩
    symm := by
      rintro x y ⟨P,hP⟩
      refine ⟨-P, fun g ↦ ?_⟩
      calc
        _ = -(x.val.value g - y.val.value g) := by abel
        _ = _ := by rw [hP g, map_neg]; abel
    trans := by
      rintro x y z ⟨P,hP⟩ ⟨Q,hQ⟩
      refine ⟨P+Q, fun g ↦ ?_⟩
      calc
        _ = (x.val.value g - y.val.value g) + (y.val.value g - z.val.value g) := by abel
        _ = _ := by rw [hP g, hQ g, map_add]; abel }

/-- The classes in the kernel of global-to-local first cohomology. -/
abbrev TateShafarevichClasses (W : WeierstrassCurve ℚ) := Quotient (coboundarySetoid W)

/-- Locally soluble cocycles of the product are pairs of locally soluble cocycles.
The global coboundary must be witnessed by a single point of the product. -/
def productCoboundarySetoid (V W : WeierstrassCurve ℚ) : Setoid
    ({z : PointCocycle V // z.EverywhereLocallyTrivial} × {z : PointCocycle W // z.EverywhereLocallyTrivial}) :=
  Setoid.prod (coboundarySetoid V) (coboundarySetoid W)

/-- For every twist with nonzero central product, Kolyvagin's theorem on the two
factors gives finite rational points and finite Tate–Shafarevich group for the surface. -/
theorem finite_product_arithmetic_of_centralProductNonzero
    (kolyvagin : ∀ (A : RationalEllipticCurve) (L : ℂ → ℂ),
      IsHasseWeilLFunction A.val L → L 1 ≠ 0 → Finite A.val.toAffine.Point ∧ Finite (TateShafarevichClasses A.val))
    {E₁ E₂ : RationalEllipticCurve} {d : TwistParameter} (hd : CentralProductNonzero E₁ E₂ d) :
    let V := quadraticTwist E₁ d
    let W := quadraticTwist E₂ d
    Finite (V.toAffine.Point × W.toAffine.Point) ∧ Finite (Quotient (productCoboundarySetoid V W)) := by
  -- Each central value is nonzero, so Kolyvagin applies independently to the two twists.
  obtain ⟨L, M, hL, hM, hprod⟩ := hd
  obtain ⟨h₁, s₁⟩ := kolyvagin (integerQuadraticTwist E₁ ⟨d.val,d.property.1⟩) L hL (left_ne_zero_of_mul hprod)
  obtain ⟨h₂, s₂⟩ := kolyvagin (integerQuadraticTwist E₂ ⟨d.val,d.property.1⟩) M hM (right_ne_zero_of_mul hprod)
  change Finite ((quadraticTwist E₁ d).toAffine.Point × (quadraticTwist E₂ d).toAffine.Point) ∧ _
  let : Finite (quadraticTwist E₁ d).toAffine.Point := h₁
  let : Finite (quadraticTwist E₂ d).toAffine.Point := h₂
  let : Finite (TateShafarevichClasses (quadraticTwist E₁ d)) := s₁
  let : Finite (TateShafarevichClasses (quadraticTwist E₂ d)) := s₂
  -- The quotient by componentwise coboundaries is equivalent to the product of the quotients.
  exact ⟨inferInstance, Finite.of_equiv _ (Setoid.prodQuotientEquiv (coboundarySetoid _) (coboundarySetoid _))⟩

end
end Diaconu.Rational
