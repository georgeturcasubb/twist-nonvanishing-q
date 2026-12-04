module

public import Diaconu.Rational.ToricLocal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The elliptic transfer at good primes

At almost every prime the quaternion algebra splits. The unramified
representation attached to the elliptic curve has a spherical vector on
which the unnormalized degree-`p+1` Hecke operator acts by the coefficient
`a_p` of the arithmetic Hasse–Weil series. This records the identification
used in §6.2 in the unramified characterization of Jacquet–Langlands and
strong multiplicity one.

With the unitary normalization the spherical sum has eigenvalue
`p^(1/2) (αₚ + βₚ)` for the normalized Satake parameters. For the
elliptic transfer this is the arithmetic coefficient `aₚ`. The definition
below asks for that identity at almost every prime. Modularity and the
Jacquet–Langlands correspondence supply the classical transfer.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open Matrix

noncomputable section

/-- The `p + 1` right coset representatives of the standard unramified Hecke double coset.
The `none` case corresponds to the point at infinity on the residue projective line. -/
def heckeRepresentative (p : Nat.Primes) [Fact p.val.Prime] (a : Option (Fin p.val)) :
    GL (Fin 2) ℚ_[p.val] :=
  match a with
  | none => GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p.val : ℚ_[p.val])]
      (by simp [Matrix.det_fin_two, p.property.ne_zero])
  | some i => GeneralLinearGroup.mkOfDetNeZero !![(p.val : ℚ_[p.val]), i.val; 0, 1]
      (by simp [Matrix.det_fin_two, p.property.ne_zero])

/-- At almost all finite places the spherical Hecke eigenvalue agrees with
the actual coefficient of the curve. A split quaternion chart at that place
identifies the local representation with one of `GL₂(ℚ_p)`. -/
def HasEllipticTransfer (E : RationalEllipticCurve) {m : TwistParameter} {b : ℚˣ}
    (π : ∀ v, FunctionRepresentation (D (Completion v) m b)ˣ) : Prop :=
  ∀ᶠ p : Nat.Primes in Filter.cofinite,
    let _ : Fact p.val.Prime := ⟨p.property⟩
    ∃ (e : D ℚ_[p.val] m b ≃ₐ[ℚ_[p.val]] Matrix (Fin 2) (Fin 2) ℚ_[p.val])
        (f : (π (.finite p)).space), f ≠ 0 ∧
      (∀ k : GL (Fin 2) ℤ_[p.val],
        (π (.finite p)).translate ((Units.mapEquiv e.toMulEquiv).symm
          (GeneralLinearGroup.map (algebraMap ℤ_[p.val] ℚ_[p.val]) k)) f = f) ∧
      (∑ i : Option (Fin p.val), (π (.finite p)).translate
        ((Units.mapEquiv e.toMulEquiv).symm (heckeRepresentative p i)) f) =
          (E.val.LFunction p.val : ℂ) • f

end

end Diaconu.Rational.Toric
