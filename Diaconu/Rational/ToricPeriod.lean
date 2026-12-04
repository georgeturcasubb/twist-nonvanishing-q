module

public import Diaconu.Rational.LocalTwists
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The two period integrals in §6.2

In a presentation `D=(m,b)`, the quadratic algebra `K=ℚ(√m)` embeds as the
span of `1,i`. Both inclusions below use this same embedding after adelic
base change. Conjugation on the quadratic algebra and on the quaternion
algebra gives their norm-one groups.

The two integration domains are those in Anandavardhanan–Prasad (AP),
Proposition 3.3, p. 967. For classical smooth cusp forms, the torus
restrictions descend to these compact quotients. The topology of each
function space comes from the chosen realization. Grobner–Žunar,
Theorem 4.31, realizes smooth cuspidal vectors as functions with their
adelic LF topology. The elliptic input to AP's argument is proved in
`Toric.lean`.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open MeasureTheory

noncomputable section

/-- The adeles of ℚ, with diagonal rational scalars. -/
abbrev Adeles := NumberField.AdeleRing ℤ ℚ

/-- The quadratic algebra over the coefficient ring, with generator squaring to `m`. -/
abbrev K (R : Type*) [CommRing R] [Algebra ℚ R] (m : TwistParameter) :=
  QuadraticAlgebra R ((m.val : ℤ) : R) 0

/-- The quaternion algebra with anticommuting generators of squares `m` and `b`. -/
abbrev D (R : Type*) [CommRing R] [Algebra ℚ R] (m : TwistParameter) (b : ℚˣ) :=
  QuaternionAlgebra R ((m.val : ℤ) : R) 0 (algebraMap ℚ R (b : ℚ))

variable (m : TwistParameter) (b : ℚˣ)

/-- The inclusion of the quadratic algebra in its quaternion presentation. -/
def inclusion (R : Type*) [CommRing R] [Algebra ℚ R] : K R m →+* D R m b where
  toFun x := ⟨x.re, x.im, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- The embedding of norm-one elements of `K` into `SL₁(D)`. -/
def normOneInclusion (R : Type*) [CommRing R] [Algebra ℚ R] : unitary (K R m) →* unitary (D R m b) :=
  (Unitary.map ({ (inclusion m b R).toMonoidHom with
    map_star' := fun x ↦ by ext <;> simp [inclusion] } : K R m →⋆* D R m b)).toMonoidHom

/-- The diagonal embedding of the quadratic field in its adelic algebra. -/
def diagonal : K ℚ m →+* K Adeles m where
  toFun x := ⟨algebraMap ℚ Adeles x.re, algebraMap ℚ Adeles x.im⟩
  map_one' := by
    ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- The diagonal embedding on rational norm-one points. -/
def diagonalNormOne : unitary (K ℚ m) →* unitary (K Adeles m) :=
  (Unitary.map ({ (diagonal m).toMonoidHom with
    map_star' := fun x ↦ by ext <;> simp [diagonal] } :
      K ℚ m →⋆* K Adeles m)).toMonoidHom

/-- The compact quotient `K¹(ℚ) ∖ K¹(𝔸)`. -/
abbrev NormOneQuotient := unitary (K Adeles m) ⧸ (diagonalNormOne m).range

/-- The compact quotient `K× 𝔸ℚ× ∖ 𝔸K×` occurring in Waldspurger's period. -/
abbrev FullQuotient := (K Adeles m)ˣ ⧸
  ((Units.map (diagonal m).toMonoidHom).range ⊔
    (Units.map (algebraMap Adeles (K Adeles m)).toMonoidHom).range)

/-- The Borel structure on the torus comes from its two adelic coordinates. -/
noncomputable instance : MeasurableSpace (unitary (K Adeles m)) :=
  MeasurableSpace.comap (fun x : unitary (K Adeles m) ↦
    ((x.val.re, x.val.im) : Adeles × Adeles)) (borel _)

/-- The idelic topology on units remembers both an element and its inverse. -/
noncomputable instance : MeasurableSpace (K Adeles m)ˣ :=
  MeasurableSpace.comap (fun x : (K Adeles m)ˣ ↦
    ((x.val.re, x.val.im, (↑x⁻¹ : K Adeles m).re, (↑x⁻¹ : K Adeles m).im) :
      Adeles × Adeles × Adeles × Adeles)) (borel _)

/-- The supplied smooth realization of an automorphic representation. Its
Hausdorff vector-space topology makes point evaluation and each right
translation continuous. At the real place the intended realization is the
smooth moderate-growth globalization, at a finite place the smooth
admissible representation with its inductive-limit topology. -/
structure FunctionRepresentation (G : Type*) [Group G] where
  /-- Vectors are complex-valued functions in a linear subspace. -/
  space : Submodule ℂ (G → ℂ)
  /-- Right translation by any group element preserves the vector space. -/
  stable : ∀ f ∈ space, ∀ h : G, (fun x ↦ f (x * h)) ∈ space
  /-- The supplied topology of the chosen function realization. -/
  topology : TopologicalSpace space
  /-- Distinct vectors can be separated by open neighborhoods. -/
  hausdorff : let _ := topology; T2Space space
  /-- The additive group operations are continuous. -/
  groupTopology : let _ := topology; IsTopologicalAddGroup space
  /-- Complex scalar multiplication is continuous. -/
  scalarTopology : let _ := topology; ContinuousSMul ℂ space
  /-- Point evaluation is continuous in the vector-space topology. -/
  eval_continuous : let _ := topology; ∀ x : G, Continuous (fun f : space ↦ f.val x)
  /-- For each group element, right translation is continuous in the vector. -/
  translate_continuous : let _ := topology; ∀ g : G,
    Continuous (fun f : space ↦ (⟨fun x ↦ f.val (x * g), stable f.val f.property g⟩ : space))

/-- The right-regular action on the chosen translation-invariant space of functions. -/
def FunctionRepresentation.translate {G : Type*} [Group G] (π : FunctionRepresentation G)
    (h : G) (f : π.space) : π.space :=
  ⟨fun x ↦ f.val (x * h), π.stable f.val f.property h⟩

/-- Topological irreducibility of the specified smooth realization. -/
def FunctionRepresentation.Irreducible {G : Type*} [Group G] (π : FunctionRepresentation G) : Prop :=
  let _ := π.topology
  π.space ≠ ⊥ ∧ ∀ U ≤ π.space,
    IsClosed {f : π.space | f.val ∈ U} →
    (∀ f ∈ U, ∀ h : G, (fun x ↦ f (x * h)) ∈ U) → U = ⊥ ∨ U = π.space

/-- A function-space realization of a constituent of the restriction in AP §10.
The map `Φ` chooses a closed equivariant subspace of the quaternion-unit
representation on which pointwise restriction recovers the constituent.
This choice is part of the comparison with the classical packet. -/
def PacketMemberOver (R : Type*) [CommRing R] [Algebra ℚ R]
    (W : FunctionRepresentation (D R m b)ˣ)
    (V : FunctionRepresentation (unitary (D R m b))) : Prop :=
  let _ := V.topology
  let _ := W.topology
  V.Irreducible ∧ ∃ Φ : V.space →L[ℂ] W.space, Topology.IsClosedEmbedding Φ ∧
    (∀ f x, f.val x = (Φ f).val (Unitary.toUnits x)) ∧
    ∀ x f, Φ (V.translate x f) = W.translate (Unitary.toUnits x) (Φ f)

/-- The global packet of the supplied cuspidal representation. -/
abbrev PacketMember := PacketMemberOver m b Adeles

/-- A nonzero norm-one toric period of a vector in `V`. The integrand on the
quotient pulls back to the restriction of the vector to the embedded torus. -/
def HasNormOnePeriod (μ : Measure (NormOneQuotient m))
    (V : Submodule ℂ (unitary (D Adeles m b) → ℂ)) : Prop :=
  ∃ f ∈ V, ∃ g : NormOneQuotient m → ℂ,
    (∀ t : unitary (K Adeles m), g (QuotientGroup.mk t) = f (normOneInclusion m b Adeles t)) ∧
    (∫ x, g x ∂μ) ≠ 0

/-- A nonzero full toric period after twisting by a quadratic idelic
character `χ` through the norm from the quadratic algebra. -/
def HasTwistedFullPeriod (μ : Measure (FullQuotient m))
    (W : Submodule ℂ ((D Adeles m b)ˣ → ℂ)) (χ : Adelesˣ →* ℂˣ) : Prop :=
  ∃ f ∈ W, ∃ g : FullQuotient m → ℂ,
    (∀ t : (K Adeles m)ˣ, g (QuotientGroup.mk t) =
      f ((Units.map (inclusion m b Adeles).toMonoidHom) t) *
        (χ ((Units.map QuadraticAlgebra.norm) t) : ℂ)) ∧
    (∫ x, g x ∂μ) ≠ 0

end

end Diaconu.Rational.Toric
