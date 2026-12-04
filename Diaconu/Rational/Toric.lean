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
twist by the quadratic field. The unitary center `s = 1/2` on the automorphic
side corresponds to `s = 1` for the elliptic-curve L-functions. Proposition 5.3.1 supplies the character
required between AP's sign lemma and Waldspurger's theorem.

The smooth moderate-growth archimedean globalizations and the comparison
with the classical cuspidal automorphic realizations are supplied externally.
The elliptic transfer is tested by unramified Hecke eigenvalues.
Jacquet–Langlands, modularity and the representation-theoretic results
of AP §10 are external. The representation models and their correspondence
to the classical realizations have not undergone specialist review. The
arithmetic contribution proved here is `apConjecture13ForEllipticPair`.
The period theorem uses it between the supplied AP and Waldspurger implications.
-/

@[expose] public section

namespace Diaconu.Rational.Toric

open MeasureTheory

noncomputable section

/-- The two elliptic curves attached to `Π` and `Π ⊗ ω_K` in §6.2.1. -/
def ellipticPair (E : RationalEllipticCurve) (m : TwistParameter) : Bool → RationalEllipticCurve
  | false => E
  | true => integerQuadraticTwist E ⟨m.val, m.property.1⟩

/-- The arithmetic alternatives in §6.2.1. In either geometric case the two
curves have the same geometric property. Each has its own Selmer distribution
and the converse for that property. The analytic alternative needs rank-zero
density, sign balance and the twist functional equations for the two curves. -/
def PairHypothesisWith (corank : RationalEllipticCurve → ℕ)
    (E : RationalEllipticCurve) (m : TwistParameter) : Prop :=
  (HasComplexMultiplication E ∧
    ∀ i, SelmerInputsAt corank (ellipticPair E m i) HasComplexMultiplication) ∨
  (HasAbelianTwoDivisionField E ∧
    ∀ i, SelmerInputsAt corank (ellipticPair E m i) HasAbelianTwoDivisionField) ∨
  (∀ i, AnalyticRankDensityFor (ellipticPair E m i) 0 ∧
    PositiveRootNumberDensityFor (ellipticPair E m i) ∧ TwistFunctionalEquationsFor (ellipticPair E m i))

/-- Transport the chosen hypothesis on the elliptic pair to the two inputs
of Proposition 5.3.1. -/
private theorem pair_alternatives {corank} {E : RationalEllipticCurve} {m : TwistParameter}
    (h : PairHypothesisWith corank E m) : ∀ i, PositiveTwistAlternativeWith corank (ellipticPair E m i) := by
  intro i
  rcases h with ⟨hCM, hSelmer⟩ | ⟨hAb, hSelmer⟩ | hAnalytic
  · -- The quadratic twist acquires the same endomorphisms over the algebraic closure.
    refine Or.inl (Or.inl ⟨?_, hSelmer i⟩)
    cases i
    · exact hCM
    · exact hasComplexMultiplication_integerQuadraticTwist E _ hCM
  · -- Twisting preserves the splitting field of the two-division polynomial.
    refine Or.inl (Or.inr ⟨?_, hSelmer i⟩)
    cases i
    · exact hAb
    · exact hasAbelianTwoDivisionField_integerQuadraticTwist E _ hAb
  · exact Or.inr (hAnalytic i)

/-- **§6.2.1, the elliptic case of AP Conjecture 1.3.** Given a simultaneous
positive-sign twist and any finite set of rational places, infinitely many
square-free parameters match its local square classes and give two nonzero
central values. The proof uses Proposition 5.3.1 and only arithmetic hypotheses. -/
theorem apConjecture13ForEllipticPair (E : RationalEllipticCurve) (m : TwistParameter)
    {corank} (hcurve : PairHypothesisWith corank E m)
    (hPer : ∀ i, RootNumberPeriodicFor (ellipticPair E m i))
    (d₀ : TwistParameter) (S : Finset RationalPlace)
    (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (ellipticPair E m i) d₀)) :
    Set.Infinite {d : TwistParameter | AgreeAtPlaces S d d₀ ∧ AllCentralValuesNonzero (ellipticPair E m) d} := by
  -- Proposition 5.3.1 also keeps both signs positive and discards the trivial character.
  refine (finiteFamilyNonvanishingAtPlaces (ellipticPair E m) S d₀ hPer h₀
    (pair_alternatives hcurve)).2.mono ?_
  intro d hd
  exact ⟨hd.2.1, hd.2.2.2⟩

/-- The adelic and local objects for the fixed elliptic transfer. The
`isCuspidal` field uses actual constant-term integrals and trivial central
character. Local packet members occur in the restrictions of the specified
local representations of the quaternion units. -/
structure PacketData (m : TwistParameter) (b : ℚˣ) where
  /-- The global quadratic algebra defined by the signed square-free radicand is a field. -/
  nonsquare : ¬ IsSquare (m.val : ℚ)
  /-- The ambient cuspidal representation of the adelic quaternion units. -/
  lifted : FunctionRepresentation (D Adeles m b)ˣ
  /-- The chosen global lift is topologically irreducible. -/
  irreducible : lifted.Irreducible
  /-- Moving any vector by the adelic group gives a continuous orbit map. -/
  continuousOrbits : lifted.ContinuousOrbits
  /-- Chosen local factors of the ambient representation. -/
  localLift : ∀ v, FunctionRepresentation (D (Completion v) m b)ˣ
  /-- Each local quaternion-unit group acts with continuous orbit maps. -/
  localLiftContinuous : ∀ v, (localLift v).ContinuousOrbits
  /-- The local quaternion-unit factors are smooth and admissible at every finite prime. -/
  localLiftSmooth : ∀ p : Nat.Primes, (localLift (.finite p)).SmoothAdmissible
  /-- The specified local factors are irreducible in their representation topologies. -/
  localIrreducible : ∀ v, (localLift v).Irreducible
  /-- Each local lift intertwines with the action of its place inside the adelic group. -/
  localFactors : ∀ v, OccursAt lifted v (localLift v)
  /-- Local constituents after restriction to the norm-one group. -/
  localMember : ∀ v, FunctionRepresentation (LocalGroup m b v)
  /-- The restricted norm-one action has continuous orbit maps. -/
  localMemberContinuous : ∀ v, (localMember v).ContinuousOrbits
  /-- Finite-place norm-one constituents are smooth and admissible. -/
  localMemberSmooth : ∀ p : Nat.Primes, (localMember (.finite p)).SmoothAdmissible
  /-- Restriction of the quaternion-unit lift contains the chosen local constituent. -/
  inLocalPacket : ∀ v, PacketMemberOver m b (Completion v) (localLift v) (localMember v)
  /-- Invariant probability on ℚ ∖ 𝔸 for the constant terms. -/
  additiveMeasure : Measure AdditiveQuotient
  /-- Translation preserves the additive quotient measure. -/
  additiveInvariant : additiveMeasure.IsAddLeftInvariant
  /-- Normalize the measure of the additive quotient to one. -/
  additiveProbability : IsProbabilityMeasure additiveMeasure
  /-- Every vector in the global lift has trivial central character and vanishing constant terms. -/
  isCuspidal : ∀ f ∈ lifted.space, IsCuspidalAutomorphic m b additiveMeasure f
  /-- Haar measures used to test local square-integrability. -/
  localMeasure : ∀ v, Measure (LocalGroup m b v)
  /-- Use Haar measure on each local norm-one group. -/
  localHaar : ∀ v, (localMeasure v).IsHaarMeasure
  /-- Invariant probability measure on the full toric quotient modulo the center. -/
  fullMeasure : Measure (FullQuotient m)
  /-- The full toric quotient acts on itself by measure-preserving translation. -/
  fullInvariant : fullMeasure.IsMulLeftInvariant
  /-- The full toric quotient has mass one. -/
  fullProbability : IsProbabilityMeasure fullMeasure
  /-- Invariant probability measure on the adelic norm-one torus modulo rational points. -/
  normOneMeasure : Measure (NormOneQuotient m)
  /-- Translation on the norm-one toric quotient preserves its measure. -/
  normOneInvariant : normOneMeasure.IsMulLeftInvariant
  /-- The norm-one toric quotient has mass one. -/
  normOneProbability : IsProbabilityMeasure normOneMeasure
  /-- Global quadratic characters indexed by their rational square classes. -/
  character : TwistParameter → Adelesˣ →* ℂˣ
  /-- The idelic norm group together with rational scalars is the global character kernel. -/
  character_spec : ∀ d, IsGlobalCharacter d (character d)
  /-- The quadratic characters of the completions for the same square classes. -/
  localChar : TwistParameter → (v : RationalPlace) → (Completion v)ˣ →* ℂˣ
  /-- At each place the local norm group is the character kernel. -/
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

/-- **§6.2.1, conditional composition of the toric period argument.**
Given the displayed automorphic inputs from the proof of AP Theorem 1.4,
the packet contains a cuspidal constituent with nonzero norm-one period.
The restriction of each vector to the automorphic realization is witnessed
by a cusp form on the quaternion units. -/
theorem exists_cuspidal_packet_member_with_period (E : RationalEllipticCurve)
    {m : TwistParameter} {b : ℚˣ} (P : PacketData m b)
    (htransfer : HasEllipticTransfer E P.localLift)
    (hlocal : ∀ v, LocallyDistinguished (P.localMember v))
    (hplace : AdmissibleDiscretePlace P.localMember P.localMeasure)
    (hsign : APSignAndLocalMatching E P) (hWald : WaldspurgerForTransfer E P)
    (hpacket : APPacketRestriction P) {corank} (hcurve : PairHypothesisWith corank E m)
    (hPer : ∀ i, RootNumberPeriodicFor (ellipticPair E m i)) :
    ∃ V, PacketMember m b P.lifted V ∧ HasNormOnePeriod m b P.normOneMeasure V.space ∧
      ∀ f ∈ V.space, ∃ g ∈ P.lifted.space, IsCuspidalAutomorphic m b P.additiveMeasure g ∧
        f = fun x ↦ g (Unitary.toUnits x) := by
  -- AP Lemma 10.1 supplies simultaneous positive signs. The local matching
  -- in the proof of Theorem 1.4 fixes the conditions a new twist must preserve.
  obtain ⟨d₀, S, h₀, hmatching⟩ := hsign htransfer hlocal hplace
  -- Choose one of the infinitely many twists given by the elliptic nonvanishing theorem.
  obtain ⟨d, hmatch, hcentral⟩ := (apConjecture13ForEllipticPair E m hcurve hPer d₀ S h₀).nonempty
  -- Waldspurger supplies the full toric period. AP Proposition 3.4 passes
  -- to the norm-one torus on a constituent of the same quaternionic packet.
  obtain ⟨V, hV, hperiod⟩ := hpacket d (hWald htransfer d (hmatching d hmatch) hcentral)
  refine ⟨V, hV, hperiod, ?_⟩
  intro f hf
  let _ := V.topology
  let _ := P.lifted.topology
  -- The constituent is realized by restriction of vectors in the supplied cuspidal space.
  obtain ⟨Φ, _, hrestrict, _⟩ := hV.2
  let g := Φ ⟨f, hf⟩
  exact ⟨g.val, g.property, P.isCuspidal g.val g.property, funext (hrestrict ⟨f, hf⟩)⟩

end

end Diaconu.Rational.Toric
