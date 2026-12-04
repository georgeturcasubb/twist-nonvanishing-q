module

public import Diaconu.Rational.ToricPeriod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Local representation-theoretic hypotheses in §6.2

The definitions describe local distinction, square-integrability,
supercuspidality and occurrence of the chosen local factors in the adelic
representation. In the classical tensor product, fixing vectors away from
one place gives the map in `OccursAt`. Grobner–Žunar, Theorem 3.15, gives
the restricted tensor product topology and identifies its local factors.
AP's distinction and sign lemmas enter the period argument in `Toric.lean`
as hypotheses.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open MeasureTheory

noncomputable section

/-- The completion attached to a place of ℚ. -/
def Completion : RationalPlace → Type
  | .real => ℝ
  | .finite p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    ℚ_[p.val]

/-- Use the field operations of the real or p-adic completion. -/
instance (v : RationalPlace) : Field (Completion v) := by
  cases v with
  | real => exact (inferInstance : Field ℝ)
  | finite p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : Field ℚ_[p.val])

/-- Each completion of ℚ has characteristic zero. -/
instance (v : RationalPlace) : CharZero (Completion v) := by
  cases v with
  | real => exact (inferInstance : CharZero ℝ)
  | finite p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : CharZero ℚ_[p.val])

/-- Give each completion its real or p-adic topology. -/
instance (v : RationalPlace) : TopologicalSpace (Completion v) := by
  cases v with
  | real => exact (inferInstance : TopologicalSpace ℝ)
  | finite p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : TopologicalSpace ℚ_[p.val])

/-- The norm-one group of the quaternion algebra over the completion at `v`. -/
abbrev LocalGroup (m : TwistParameter) (b : ℚˣ) (v : RationalPlace) :=
  unitary (D (Completion v) m b)

/-- A norm-one quaternion inherits its topology from its four coefficients. -/
instance (m : TwistParameter) (b : ℚˣ) (v : RationalPlace) : TopologicalSpace (LocalGroup m b v) :=
  TopologicalSpace.induced (fun x : LocalGroup m b v ↦ (x.val.re, x.val.imI, x.val.imJ, x.val.imK)) inferInstance

/-- Borel sets on the local norm-one group, for the Haar measure on matrix coefficients. -/
instance (m : TwistParameter) (b : ℚˣ) (v : RationalPlace) : MeasurableSpace (LocalGroup m b v) :=
  borel _

/-- The subspace fixed by a subgroup. For admissibility the subgroup is open and compact. -/
def FunctionRepresentation.fixedSpace {G : Type*} [Group G] (π : FunctionRepresentation G)
    (H : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ π.space ∧ ∀ h ∈ H, ∀ g, f (g * h) = f g}
  zero_mem' := ⟨π.space.zero_mem, fun _ _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨π.space.add_mem hf.1 hg.1, fun h hh g ↦ by
    simp only [Pi.add_apply, hf.2 h hh g, hg.2 h hh g]⟩
  smul_mem' := fun c _ hf ↦ ⟨π.space.smul_mem c hf.1, fun h hh g ↦ by
    simp only [Pi.smul_apply, hf.2 h hh g]⟩

/-- Smoothness and admissibility in the finite-place realization. Every
vector has open stabilizer and every compact open subgroup fixes a
finite-dimensional space. -/
def FunctionRepresentation.SmoothAdmissible {G : Type*} [Group G] [TopologicalSpace G]
    (π : FunctionRepresentation G) : Prop :=
  (∀ f : π.space, IsOpen {g : G | π.translate g f = f}) ∧
  ∀ H : Subgroup G, IsOpen (H : Set G) → IsCompact (H : Set G) →
    FiniteDimensional ℂ (π.fixedSpace H)

/-- The unit group has its topology in the adelic or local quaternion algebra
together with inversion. -/
instance {R : Type*} [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    (m : TwistParameter) (b : ℚˣ) : TopologicalSpace (D R m b)ˣ :=
  let coords := QuaternionAlgebra.equivProd (m.val : R) (0 : R) (algebraMap ℚ R (b : ℚ))
  TopologicalSpace.induced (fun x : (D R m b)ˣ ↦ (coords x.val, coords x.inv)) inferInstance

/-- Continuity of orbit maps in the given vector-space topology. -/
def FunctionRepresentation.ContinuousOrbits {G : Type*} [Group G] [TopologicalSpace G]
    (π : FunctionRepresentation G) : Prop :=
  let _ := π.topology
  ∀ f : π.space, Continuous (fun g ↦ π.translate g f)

/-- The actual local component of an adele of ℚ, expressed in the usual
real or p-adic field. -/
def coordinate (v : RationalPlace) (x : Adeles) : Completion v :=
  match v with
  | .real => NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace (x.1 Rat.infinitePlace)
  | .finite p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    (Padic.adicCompletionEquiv ℤ p).symm (x.2 ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p))

/-- The local quaternion represented by the four coordinates at `v`. -/
def localQuaternion (m : TwistParameter) (b : ℚˣ) (v : RationalPlace) (q : D Adeles m b) :
    D (Completion v) m b :=
  ⟨coordinate v q.re, coordinate v q.imI, coordinate v q.imJ, coordinate v q.imK⟩

/-- A local component occurs in the global representation restricted to
the embedded local group. The embedding is required to have its actual
components at every place, the identity away from its own place. -/
def OccursAt {m : TwistParameter} {b : ℚˣ} (W : FunctionRepresentation (D Adeles m b)ˣ)
    (v : RationalPlace) (π : FunctionRepresentation (D (Completion v) m b)ˣ) : Prop :=
  let _ := π.topology
  let _ := W.topology
  ∃ j : (D (Completion v) m b)ˣ →* (D Adeles m b)ˣ,
    (∀ g, localQuaternion m b v (j g).val = g.val) ∧
    (∀ w, w ≠ v → ∀ g, localQuaternion m b w (j g).val = 1) ∧
    ∃ Φ : π.space →L[ℂ] W.space, Function.Injective Φ ∧
      ∀ g f, Φ (π.translate g f) = W.translate (j g) (Φ f)

/-- A local norm-one torus admits a nonzero invariant functional on the given component. -/
def LocallyDistinguished {m : TwistParameter} {b : ℚˣ} {v : RationalPlace}
    (π : FunctionRepresentation (LocalGroup m b v)) : Prop :=
  let _ := π.topology
  ∃ ℓ : π.space →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (t : unitary (K (Completion v) m)) (f : π.space),
    ℓ (π.translate (normOneInclusion m b (Completion v) t) f) = ℓ f

/-- A quadratic character with the norm subgroup for its kernel.
Over a local field this character is the character of the square class `d`.
The equations also cover the split quadratic algebra. -/
def IsLocalCharacter (v : RationalPlace) (d : TwistParameter) (χ : (Completion v)ˣ →* ℂˣ) : Prop :=
  (∀ a, χ a ^ 2 = 1) ∧ ∀ a, χ a = 1 ↔ ∃ z : (K (Completion v) d)ˣ,
    Units.map QuadraticAlgebra.norm z = a

/-- Local `K_v×` distinction of the lifted representation by `χ ∘ Nm`. -/
def FullLocalDistinction {m : TwistParameter} {b : ℚˣ} {v : RationalPlace}
    (π : FunctionRepresentation (D (Completion v) m b)ˣ) (χ : (Completion v)ˣ →* ℂˣ) : Prop :=
  let _ := π.topology
  ∃ ℓ : π.space →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (t : (K (Completion v) m)ˣ) (f : π.space),
    ℓ (π.translate ((Units.map (inclusion m b (Completion v)).toMonoidHom) t) f) =
      (χ ((Units.map QuadraticAlgebra.norm) t) : ℂ) * ℓ f

/-- Square integrability of an irreducible unitary component as detected by
a nonzero square-integrable matrix coefficient for its local Haar measure. -/
def SquareIntegrableComponent {m : TwistParameter} {b : ℚˣ} {v : RationalPlace}
    (π : FunctionRepresentation (LocalGroup m b v)) (μ : Measure (LocalGroup m b v)) : Prop :=
  let _ := π.topology
  ∃ H : InnerProductSpace.Core ℂ π.space, Continuous (fun xy : π.space × π.space ↦ H.inner xy.1 xy.2) ∧
    (∀ g x y, H.inner (π.translate g x) (π.translate g y) = H.inner x y) ∧
    ∃ x y : π.space, H.inner x y ≠ 0 ∧ MemLp (fun g ↦ H.inner x (π.translate g y)) 2 μ

/-- Supercuspidality at a finite place in terms of compact support of the
matrix coefficients of smooth vectors and smooth contragredient vectors.
The centre of the norm-one group is finite. -/
def SupercuspidalComponent {m : TwistParameter} {b : ℚˣ} {v : RationalPlace}
    (π : FunctionRepresentation (LocalGroup m b v)) : Prop :=
  let _ := π.topology
  ∀ (f : π.space) (ℓ : π.space →L[ℂ] ℂ),
    IsOpen {g : LocalGroup m b v | π.translate g f = f} →
    IsOpen {g : LocalGroup m b v | ∀ w : π.space, ℓ (π.translate g w) = ℓ w} →
      HasCompactSupport (fun g ↦ ℓ (π.translate g f))

/-- The discrete-series place required by AP Theorem 1.4. At a finite place
where the quadratic algebra is a field and the quaternion algebra is split,
AP Lemma 10.5 (p. 985) uses the local field-extension condition, which
includes ramified quadratic fields. In this case AP additionally require
odd residue characteristic and supercuspidality. -/
def AdmissibleDiscretePlace {m : TwistParameter} {b : ℚˣ}
    (π : ∀ v, FunctionRepresentation (LocalGroup m b v))
    (μ : ∀ v, Measure (LocalGroup m b v)) : Prop :=
  ∃ v₀, SquareIntegrableComponent (π v₀) (μ v₀) ∧
    ∀ p : Nat.Primes, v₀ = .finite p → ¬ IsSquare (m.val : Completion v₀) →
      Nonempty (D (Completion v₀) m b ≃ₐ[Completion v₀] Matrix (Fin 2) (Fin 2) (Completion v₀)) →
      Odd p.val ∧ SupercuspidalComponent (π v₀)

/-- A square-integrable component at the real place witnesses AP's discrete-place
condition. In the classical elliptic transfer this is provided by the weight-two
discrete series in the split case and by compactness of the norm-one group in
the Hamiltonian case. The real representation is supplied in the Lean model. -/
theorem admissibleDiscretePlace_of_real {m : TwistParameter} {b : ℚˣ}
    {π : ∀ v, FunctionRepresentation (LocalGroup m b v)}
    {μ : ∀ v, Measure (LocalGroup m b v)}
    (hreal : SquareIntegrableComponent (π .real) (μ .real)) :
    AdmissibleDiscretePlace π μ := by
  -- Real and finite places are different constructors, so the extra finite-place clause is vacuous.
  exact ⟨.real, hreal, fun _ h ↦ nomatch h⟩

/-- The quadratic idelic character of `d`, characterized by its kernel
`ℚ× Nm(𝔸_{ℚ(√d)}×)`. -/
def IsGlobalCharacter (d : TwistParameter) (χ : Adelesˣ →* ℂˣ) : Prop :=
  (∀ a, χ a ^ 2 = 1) ∧ ∀ a, χ a = 1 ↔ ∃ (q : ℚˣ) (t : (K Adeles d)ˣ),
    a = Units.map (algebraMap ℚ Adeles).toMonoidHom q * Units.map QuadraticAlgebra.norm t

end

end Diaconu.Rational.Toric
