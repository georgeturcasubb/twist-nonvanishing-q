module

public import Diaconu.Rational.Goldfeld
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Real.Sqrt

/-!
# Local conditions on quadratic twists

In Proposition 5.3.1 the characters of two square classes agree at a place
exactly when their quotient is a square in the corresponding completion of ℚ.
A positive multiplier congruent to one modulo the odd primes in the prescribed
set and modulo eight at the prime two is a square at all the prescribed places.
The proof of Proposition 5.3.1 uses the p-adic Hensel lemma proved in Mathlib.
-/

@[expose] public section

namespace Diaconu.Rational

/-- The real place and the finite places of the rationals. -/
inductive RationalPlace where
  | real
  | finite (p : Nat.Primes)
  deriving DecidableEq

/-- A rational number is a square at a place if its image in the completion is a square. -/
def RationalPlace.IsSquareAt (v : RationalPlace) (a : ℚ) : Prop :=
  match v with
  | .real => IsSquare (a : ℝ)
  | .finite p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    IsSquare (a : ℚ_[p.val])

/-- Agreement of the twisting characters at every place in the finite set `S`,
expressed by the local square class of their nonzero quotient. -/
def AgreeAtPlaces (S : Finset RationalPlace) (d d₀ : TwistParameter) : Prop :=
  ∀ v ∈ S, v.IsSquareAt ((d.val : ℚ) / d₀.val)

/-- At the multiplier one the two twisting characters agree at every place. -/
theorem agreeAtPlaces_self (S : Finset RationalPlace) (d : TwistParameter) :
    AgreeAtPlaces S d d := by
  intro v _
  rw [div_self (by exact_mod_cast d.property.1 : (d.val : ℚ) ≠ 0)]
  cases v <;> simp [RationalPlace.IsSquareAt]

/-- Apply Hensel at `1` to `X² - m`. The bound on its value uses the square
of the norm of the derivative, so the same lift works at two and at odd primes. -/
private theorem padic_isSquare_of_norm_lt {p : ℕ} {m : ℤ} [Fact p.Prime]
    (h : ‖1 - (m : ℤ_[p])‖ < ‖(2 : ℤ_[p])‖ ^ 2) : IsSquare (m : ℚ_[p]) := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (m : ℤ)
  have heval (a : ℤ_[p]) : F.aeval a = a ^ 2 - m := by simp [F]
  have hderiv : F.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [F, map_ofNat]
  obtain ⟨z, hz, _⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[p])) (by simpa [heval, hderiv] using h)
  have hz' : z * z = (m : ℤ_[p]) := by simpa [heval, sq, sub_eq_zero] using hz
  exact ⟨(z : ℚ_[p]), by simpa only [PadicInt.coe_intCast, PadicInt.coe_mul] using congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) hz'.symm⟩

/-- An integer congruent to one modulo eight at two, or modulo an odd prime,
is a square in the corresponding completion. -/
theorem padic_isSquare_of_modEq_one {p : ℕ} {m : ℤ} (hp : p.Prime) [Fact p.Prime]
    (hm : m ≡ 1 [ZMOD (if p = 2 then 8 else (p : ℤ))]) : IsSquare (m : ℚ_[p]) := by
  apply padic_isSquare_of_norm_lt
  -- At two the derivative has norm 1/2, so the error must be strictly smaller than 1/4.
  by_cases htwo : p = 2
  · subst p
    have hdiv : (2 ^ 3 : ℤ) ∣ 1 - (m : ℤ) := by simpa using hm.dvd
    have hnorm := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv
    have h₂ : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    rw [h₂]
    push_cast at hnorm
    norm_num at hnorm ⊢
    linarith
  · have hdiv : (p : ℤ) ∣ 1 - (m : ℤ) := by simpa [htwo] using hm.dvd
    have hnorm := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (1 - (m : ℤ))).mpr hdiv
    have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h ↦
      htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have h₂ : ‖(2 : ℤ_[p])‖ = 1 := by exact_mod_cast (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
    simpa [h₂] using hnorm

/-- Positivity handles the real place. Hensel uses modulus eight at two and p at odd p. -/
private def placeModulus : RationalPlace → ℕ
  | .real => 1
  | .finite p => if p.val = 2 then 8 else p.val

/-- The local part of the progression in Proposition 5.3.1. The factor `K`
depends only on the finite set of places. Multiplying any square-free parameter
`d₀` by a positive `m ≡ 1 mod K` preserves its local characters, even at
primes dividing `d₀`, whenever the product is a twist parameter. -/
theorem exists_modulus_agreeAtPlaces (S : Finset RationalPlace) :
    ∃ K : ℕ, 0 < K ∧ ∀ (d d₀ : TwistParameter) (m : ℕ),
      d.val = d₀.val * (m : ℤ) → 0 < m → m ≡ 1 [MOD K] → AgreeAtPlaces S d d₀ := by
  refine ⟨∏ v ∈ S, placeModulus v, Finset.prod_pos ?_, ?_⟩
  · intro v _
    cases v with
    | real => exact Nat.zero_lt_one
    | finite p =>
      dsimp [placeModulus]
      split
      · decide
      · exact p.property.pos
  · intro d d₀ m hd _ hmod v hv
    -- Cancelling the seed first also covers a prime that divides the seed itself.
    have hratio : (d.val : ℚ) / d₀.val = m := by
      rw [hd, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀]
      exact_mod_cast d₀.property.1
    rw [hratio]
    cases v with
    | real =>
      change IsSquare ((m : ℚ) : ℝ)
      rw [Rat.cast_natCast]
      exact ⟨Real.sqrt m, (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm⟩
    | finite p =>
      let _ : Fact p.val.Prime := ⟨p.property⟩
      change IsSquare ((m : ℚ) : ℚ_[p.val])
      rw [Rat.cast_natCast]
      exact padic_isSquare_of_modEq_one p.property (by
        have h := Int.natCast_modEq_iff.mpr (hmod.of_dvd (Finset.dvd_prod_of_mem placeModulus hv))
        simpa [placeModulus, apply_ite Nat.cast] using h)

end Diaconu.Rational
