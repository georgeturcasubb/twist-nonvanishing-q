module

public import Diaconu.Rational.ToricCuspForm
public import Diaconu.Rational.ToricTransfer
public import Diaconu.Rational.FiniteFamily
import Diaconu.Rational.ComplexMultiplication
import Diaconu.Rational.TwoDivisionField

/-!
# Toric periods for packets transferring to elliptic curves (§6.2.1)

The elliptic transfer identifies the two central values in the proof of
Anandavardhanan–Prasad (AP), Theorem 1.4, with the values for `E` and its
twist by the quadratic field. Proposition 5.3.1 supplies the character
required between AP's sign lemma and Waldspurger's theorem.

The smooth moderate-growth archimedean globalizations and the comparison
with the classical cuspidal automorphic realizations are supplied externally.
The elliptic transfer is tested by unramified Hecke eigenvalues.
Jacquet–Langlands, modularity and the representation-theoretic results
of AP §10 are external. Their specialized mathematical inputs appear separately below.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open MeasureTheory

noncomputable section

/-- The two elliptic curves attached to `Π` and `Π ⊗ ω_K` in §6.2.1. -/
def ellipticPair (E : RationalEllipticCurve) (m : TwistParameter) : Bool → RationalEllipticCurve
  | false => E
  | true => integerQuadraticTwist E ⟨m.val, m.property.1⟩

/-- §6.2.1 allows rank-zero densities for the two curves. Either geometric
condition on the original curve suffices for both by invariance under twisting. -/
def PairHypothesis (E : RationalEllipticCurve) (m : TwistParameter) : Prop :=
  HasComplexMultiplication E ∨ HasAbelianTwoDivisionField E ∨
    (AnalyticRankDensityFor E 0 ∧ AnalyticRankDensityFor (ellipticPair E m true) 0)

private theorem pair_alternatives {E : RationalEllipticCurve} {m : TwistParameter}
    (h : PairHypothesis E m) : ∀ i, PositiveTwistAlternative (ellipticPair E m i) := by
  intro i
  rcases h with h | h | ⟨h₁, h₂⟩
  · cases i with
    | false => exact Or.inl h
    | true => exact Or.inl (hasComplexMultiplication_integerQuadraticTwist E _ h)
  · cases i with
    | false => exact Or.inr (Or.inl h)
    | true => exact Or.inr (Or.inl (hasAbelianTwoDivisionField_integerQuadraticTwist E _ h))
  · cases i with
    | false => exact Or.inr (Or.inr h₁)
    | true => exact Or.inr (Or.inr h₂)

/-- The adelic and local objects for the fixed elliptic transfer. The
`isCuspidal` field uses actual constant-term integrals and trivial central
character. Local packet members occur in the restrictions of the specified
local representations of the quaternion units. -/
structure PacketData (m : TwistParameter) (b : ℚˣ) where
  nonsquare : ¬ IsSquare (m.val : ℚ)
  lifted : FunctionRepresentation (D Adeles m b)ˣ
  irreducible : lifted.Irreducible
  continuousOrbits : lifted.ContinuousOrbits
  localLift : ∀ v, FunctionRepresentation (D (Completion v) m b)ˣ
  localLiftContinuous : ∀ v, (localLift v).ContinuousOrbits
  localLiftSmooth : ∀ p : Nat.Primes, (localLift (.finite p)).SmoothAdmissible
  localIrreducible : ∀ v, (localLift v).Irreducible
  localFactors : ∀ v, OccursAt lifted v (localLift v)
  localMember : ∀ v, FunctionRepresentation (LocalGroup m b v)
  localMemberContinuous : ∀ v, (localMember v).ContinuousOrbits
  localMemberSmooth : ∀ p : Nat.Primes, (localMember (.finite p)).SmoothAdmissible
  inLocalPacket : ∀ v, PacketMemberOver m b (Completion v) (localLift v) (localMember v)
  additiveMeasure : Measure AdditiveQuotient
  additiveInvariant : additiveMeasure.IsAddLeftInvariant
  additiveProbability : IsProbabilityMeasure additiveMeasure
  isCuspidal : ∀ f ∈ lifted.space, IsCuspidalAutomorphic m b additiveMeasure f
  localMeasure : ∀ v, Measure (LocalGroup m b v)
  localHaar : ∀ v, (localMeasure v).IsHaarMeasure
  fullMeasure : Measure (FullQuotient m)
  fullInvariant : fullMeasure.IsMulLeftInvariant
  fullProbability : IsProbabilityMeasure fullMeasure
  normOneMeasure : Measure (NormOneQuotient m)
  normOneInvariant : normOneMeasure.IsMulLeftInvariant
  normOneProbability : IsProbabilityMeasure normOneMeasure
  character : TwistParameter → Adelesˣ →* ℂˣ
  character_spec : ∀ d, IsGlobalCharacter d (character d)
  localChar : TwistParameter → (v : RationalPlace) → (Completion v)ˣ →* ℂˣ
  localChar_spec : ∀ d v, IsLocalCharacter v d (localChar d v)

/-- The published AP Lemma 10.1 and the local matching in their proof of
Theorem 1.4. The elliptic transfer identifies the two global signs. Agreement
at the finite set of places preserves the local distinction required by Waldspurger. -/
def APSignAndLocalMatching (E : RationalEllipticCurve) {m : TwistParameter} {b : ℚˣ}
    (P : PacketData m b) : Prop :=
  HasEllipticTransfer E P.localLift →
  (∀ v, LocallyDistinguished (P.localMember v)) →
    AdmissibleDiscretePlace P.localMember P.localMeasure →
    ∃ (d₀ : TwistParameter) (S : Finset RationalPlace),
      (∀ i, HasPositiveRootNumber (quadraticTwist (ellipticPair E m i) d₀)) ∧
      ∀ d, AgreeAtPlaces S d d₀ → ∀ v, FullLocalDistinction (P.localLift v) (P.localChar d v)

/-- Waldspurger in AP's proof, after the elliptic-transfer identification of
the two central factors. The period is the integral on the full quadratic
idele class quotient. -/
def WaldspurgerForTransfer (E : RationalEllipticCurve) {m : TwistParameter} {b : ℚˣ}
    (P : PacketData m b) : Prop :=
  HasEllipticTransfer E P.localLift →
  ∀ d, (∀ v, FullLocalDistinction (P.localLift v) (P.localChar d v)) →
    AllCentralValuesNonzero (ellipticPair E m) d →
    HasTwistedFullPeriod m b P.fullMeasure P.lifted.space (P.character d)

/-- AP Proposition 3.4 in the quaternionic application on the last page
of their §10. A full toric period twisted by a norm character yields a
norm-one period on a constituent of the restricted packet. -/
def APPacketRestriction {m : TwistParameter} {b : ℚˣ} (P : PacketData m b) : Prop :=
  ∀ d, HasTwistedFullPeriod m b P.fullMeasure P.lifted.space (P.character d) →
    ∃ V, PacketMember m b P.lifted V ∧ HasNormOnePeriod m b P.normOneMeasure V.space

/-- **§6.2.1, toric periods.** For the elliptic transfer in AP Theorem 1.4,
the packet contains a cuspidal constituent with nonzero norm-one period.
The restriction of each vector to the automorphic realization is witnessed
by a cusp form on the quaternion units. -/
theorem exists_cuspidal_packet_member_with_period (E : RationalEllipticCurve)
    {m : TwistParameter} {b : ℚˣ} (P : PacketData m b)
    (htransfer : HasEllipticTransfer E P.localLift)
    (hlocal : ∀ v, LocallyDistinguished (P.localMember v))
    (hplace : AdmissibleDiscretePlace P.localMember P.localMeasure)
    (hsign : APSignAndLocalMatching E P) (hWald : WaldspurgerForTransfer E P)
    (hpacket : APPacketRestriction P) (hcurve : PairHypothesis E m)
    (hPer : ∀ i, RootNumberPeriodicFor (ellipticPair E m i))
    (hs : ∀ i, PositiveRootNumberDensityFor (ellipticPair E m i))
    (hFE : ∀ i, TwistFunctionalEquationsFor (ellipticPair E m i))
    {corank} (selmer : SelmerInputs corank) :
    ∃ V, PacketMember m b P.lifted V ∧ HasNormOnePeriod m b P.normOneMeasure V.space ∧
      ∀ f ∈ V.space, ∃ g ∈ P.lifted.space, IsCuspidalAutomorphic m b P.additiveMeasure g ∧
        f = fun x ↦ g (Unitary.toUnits x) := by
  obtain ⟨d₀, S, h₀, hmatching⟩ := hsign htransfer hlocal hplace
  obtain ⟨d, _, hmatch, _, hcentral⟩ :=
    (finiteFamilyNonvanishingAtPlaces (ellipticPair E m) S d₀ hPer hs hFE selmer h₀
      (pair_alternatives hcurve)).2.nonempty
  obtain ⟨V, hV, hperiod⟩ := hpacket d (hWald htransfer d (hmatching d hmatch) hcentral)
  refine ⟨V, hV, hperiod, ?_⟩
  intro f hf
  let _ := V.topology
  let _ := P.lifted.topology
  obtain ⟨Φ, _, hrestrict, _⟩ := hV.2
  let g := Φ ⟨f, hf⟩
  exact ⟨g.val, g.property, P.isCuspidal g.val g.property, funext (hrestrict ⟨f, hf⟩)⟩

end

end Diaconu.Rational.Toric
