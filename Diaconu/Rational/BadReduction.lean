module

public import Diaconu.Rational.Goldfeld
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
# Bad reduction at rational primes

Corollaries 6.3.1 and 6.4.1 (lines 431 and 454) use the prime support of a
conductor. A prime belongs to this support exactly when the minimal model
over its completion has bad reduction. We prove that only finitely many
primes occur by bounding the denominators of the coefficients and of the
discriminant and its inverse. The resulting finite set determines the
splitting families directly from the given curves.
-/

@[expose] public section

namespace Diaconu.Rational

open Filter WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

/-- The minimal model of `E` over the p-adic integers has bad reduction. -/
def HasBadReductionAt (E : RationalEllipticCurve) (p : Nat.Primes) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ¬ ((E.val.baseChange ℚ_[p.val]).minimal ℤ_[p.val]).HasGoodReduction ℤ_[p.val]

/-- If an integral equation already has unit discriminant, the minimal equation
has unit discriminant too. Its valuation is maximal among integral equations. -/
private theorem goodReduction_minimal_of_unit {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    [IsIntegral ℤ_[p] W] (hΔ : ∃ u : ℤ_[p], IsUnit u ∧ algebraMap ℤ_[p] ℚ_[p] u = W.Δ) :
    (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
  obtain ⟨u, hu, heq⟩ := hΔ
  let v := IsDiscreteValuationRing.maximalIdeal ℤ_[p]
  have hunit : (W.valuation_Δ_aux ℤ_[p]).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, ← heq]
    exact (v.valuation_eq_one_iff_notMem).mpr (IsLocalRing.notMem_maximalIdeal.mpr hu)
  -- The inverse minimalizing change presents the original integral equation
  -- as a competitor in the defining maximality property of the minimal model.
  let C := (W.exists_isMinimal ℤ_[p]).choose
  have hcancel : C⁻¹ • W.minimal ℤ_[p] = W := inv_smul_smul C W
  have hmax := (IsMinimal.val_Δ_maximal (R := ℤ_[p]) (W := W.minimal ℤ_[p])).2 (j := C⁻¹)
  simp only [one_smul, hcancel] at hmax
  have hbound := ((W.minimal ℤ_[p]).valuation_Δ_aux ℤ_[p]).property
  have hle : (W.minimal ℤ_[p]).valuation_Δ_aux ℤ_[p] ≤ W.valuation_Δ_aux ℤ_[p] :=
    hbound.trans hunit.ge
  have hrev := hmax inferInstance hle
  refine ⟨?_⟩
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  exact (congrArg Subtype.val (le_antisymm hle hrev)).trans hunit

/-- Every rational number belongs to the p-adic integers away from the finite
set of prime divisors of its denominator. -/
private theorem eventually_padic_integral (q : ℚ) : ∀ᶠ p : Nat.Primes in cofinite,
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ a : ℤ_[p.val], algebraMap ℤ_[p.val] ℚ_[p.val] a = (q : ℚ_[p.val]) := by
  have h : ∀ᶠ p : Nat.Primes in cofinite, ¬p.val ∣ q.den := by
    apply eventually_cofinite.mpr
    apply (q.den.primeFactors.subtype Nat.Prime).finite_toSet.subset
    intro p hp
    exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property, not_not.mp hp, q.den_pos.ne'⟩)
  filter_upwards [h] with p hp
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact ⟨Padic.lift _ (Padic.norm_rat_le_one hp), rfl⟩

/-- An elliptic curve over the rationals has only finitely many primes of bad reduction. -/
theorem finite_badReduction (E : RationalEllipticCurve) : {p : Nat.Primes | HasBadReductionAt E p}.Finite := by
  classical
  suffices h : ∀ᶠ p : Nat.Primes in cofinite, ¬HasBadReductionAt E p by
    simpa only [not_not] using eventually_cofinite.mp h
  filter_upwards [eventually_padic_integral E.val.a₁, eventually_padic_integral E.val.a₂,
    eventually_padic_integral E.val.a₃, eventually_padic_integral E.val.a₄,
    eventually_padic_integral E.val.a₆, eventually_padic_integral E.val.Δ,
    eventually_padic_integral E.val.Δ⁻¹] with p h₁ h₂ h₃ h₄ h₆ hΔ hinv
  let _ : Fact p.val.Prime := ⟨p.property⟩
  -- Away from these denominators the original equation is integral, and
  -- its discriminant and inverse discriminant are both integral.
  let W := E.val.baseChange ℚ_[p.val]
  let _ : WeierstrassCurve.IsIntegral ℤ_[p.val] W := isIntegral_of_exists_lift _ h₁ h₂ h₃ h₄ h₆
  obtain ⟨u, hu⟩ := hΔ
  obtain ⟨v, hv⟩ := hinv
  have hu' : IsUnit u := IsUnit.of_mul_eq_one v (by
    apply IsFractionRing.injective ℤ_[p.val] ℚ_[p.val]
    rw [map_mul, map_one, hu, hv, ← Rat.cast_mul]
    simp [E.property.isUnit.ne_zero])
  exact fun hbad ↦ hbad (goodReduction_minimal_of_unit W ⟨u, hu', by simpa [W, baseChange, map_Δ] using hu⟩)

/-- The exact prime support of the conductor of `E`, defined by its minimal local models. -/
noncomputable def badReductionPrimes (E : RationalEllipticCurve) : Finset Nat.Primes :=
  (finite_badReduction E).toFinset

/-- Membership tests the reduction of the supplied curve. -/
@[simp] theorem mem_badReductionPrimes {E : RationalEllipticCurve} {p : Nat.Primes} :
    p ∈ badReductionPrimes E ↔ HasBadReductionAt E p := Set.Finite.mem_toFinset _

/-- A prime in this union is bad for at least one member of the family. -/
noncomputable def familyBadReductionPrimes {ι : Type*} [Fintype ι]
    (E : ι → RationalEllipticCurve) : Finset Nat.Primes :=
  Finset.univ.biUnion (fun i ↦ badReductionPrimes (E i))

/-- The family splitting condition includes every bad prime of each individual curve. -/
@[simp] theorem mem_familyBadReductionPrimes {ι : Type*} [Fintype ι] {E : ι → RationalEllipticCurve}
    {p : Nat.Primes} : p ∈ familyBadReductionPrimes E ↔ ∃ i, HasBadReductionAt (E i) p := by
  simp [familyBadReductionPrimes]

end Diaconu.Rational
