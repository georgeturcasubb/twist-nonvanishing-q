# Goldfeld’s conjecture implies simultaneous non-vanishing

**Paper author: Adrian Diaconu** · [Read the submission manuscript (PDF)](paper/paper.pdf)

This Lean 4 companion follows the paper section by section.
Take two elliptic curves over ℚ and twist both by the same nonzero square-free integer d. If
some d₀ gives both twists root number +1, the paper gives conditions under which both central
values are nonzero for almost every twist with those signs.

```math
\lim_{X\to\infty}
\frac{\#\{d\in 𝒟^{++}(X):L(E_1^{(d)},1)L(E_2^{(d)},1)\ne0\}}
     {\#𝒟^{++}(X)}=1.
```

Here 𝒟(X) contains the signed square-free integers with 0 < |d| ≤ X, including ±1.
Its subset 𝒟⁺⁺(X) consists of the common positive-sign twists. The curves can coincide, and
the seed d₀ may share primes with either conductor. Its central values may vanish.

| Result | Hypotheses in the manuscript | Conclusion |
| --- | --- | --- |
| Theorem 1.2.2 | A common positive-sign seed, and rank-zero twist density 1/2 for each curve | Relative density one and infinitely many twists |
| Theorem 1.2.3 | A common positive-sign seed, and each curve has complex multiplication or abelian two-division field | The same conclusion |

Lean proves both implications with the cited arithmetic results as explicit hypotheses.
The statements with only the hypotheses printed on page 3 remain open in the review library.
The review records the fingerprints of the submission manuscript and compares each hypothesis
and conclusion. [What is assumed](#what-is-assumed) · [Source and statement checks](Review/README.md#pinned-sources)

## Finding your way

- *What exactly is proved?* See [The two theorems](#the-two-theorems).
- *What is assumed, and where does each assumption come from?* See
  [What is assumed](#what-is-assumed).
- *What do the five applications prove?* See [Extensions and applications](#extensions-and-applications).
- *Which additional results do they use?* See [Inputs of the extensions and applications](#inputs-of-the-extensions-and-applications).
- *I do not read Lean. What do the statements say?* See
  [Reading the statements](#reading-the-statements).
- *I have the paper open. Where is this lemma in Lean?* See
  [From the paper to Lean](#from-the-paper-to-lean).
- *Is the formal proof the proof of the paper?* See
  [The proofs and the paper](#the-proofs-and-the-paper).
- *How much of this do I have to believe?* See [What is trusted](#what-is-trusted).
- *How do I run it?* See [Building and checking](#building-and-checking).
- *Where is the file I am looking for?* See [Layout](#layout).

## The two theorems

For an elliptic curve E over ℚ and a non-zero square-free integer d, write $`E^{(d)}`$ for the
quadratic twist of E by d, $`L(E^{(d)},s)`$ for its Hasse–Weil L-function, normalized so that the
centre of symmetry is s = 1, and $`w(E^{(d)})=\pm1`$ for its root number. For X ≥ 1 and two
curves E₁, E₂ put

```math
𝒟(X)=\{d\in ℤ:\ 0<|d|\le X,\ d\ \text{square-free}\},
\qquad
𝒟^{++}(X)=\{d\in 𝒟(X):\ w(E_1^{(d)})=w(E_2^{(d)})=+1\}.
```

Both signs of d are allowed, and d = 1, the trivial twist, is included.

### Theorem 1.2.2

**In the paper.** Suppose the rank-zero twists of each curve have density one half among all signed square-free parameters. If there is a square-free d₀ giving both twists root number +1, the proportion of twists with nonzero central product inside 𝒟⁺⁺(X) tends to one. In particular there are infinitely many such d. The curves may be equal or isogenous.

**In Lean.**

In Lemma 4.1.1, the functional equation puts the rank-zero twists inside the positive-sign
twists. By hypothesis the first set has density 1/2. By Cowland Kellock–Dokchitser the second
set also has density 1/2. Their difference accounts for only o(X) central zeros. The sieve in
§3 gives a linear lower bound for the size of 𝒟⁺⁺(X). Removing both exceptional sets proves
Theorem 1.2.2. Rank-one density enters later, for prescribed negative signs in §5.4.
[Proof](Diaconu/Rational/RankZero.lean) · [Statement audit](Review/Pair.md)

```lean
theorem simultaneousNonvanishingOfRankZeroDensity
    (E₁ E₂ : RationalEllipticCurve)
    -- Rank-zero density one half for each curve (Theorem 1.2.2).
    (h₁ : AnalyticRankDensityFor E₁ 0) (h₂ : AnalyticRankDensityFor E₂ 0)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    -- Positive-sign density one half, §2.2.1 (CKD, Theorem 2.13(ii)).
    (hSign₁ : PositiveRootNumberDensityFor E₁)
    (hSign₂ : PositiveRootNumberDensityFor E₂)
    -- The signed functional equation for each twist, §2.1.2 (modularity).
    (hFE₁ : TwistFunctionalEquationsFor E₁)
    (hFE₂ : TwistFunctionalEquationsFor E₂)
    -- Hypothesis of the theorem: a common twist with both root numbers +1.
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀) :
    -- Conclusion: in 𝒟⁺⁺(X) the proportion with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}
```

### Theorem 1.2.3

**In the paper.** Suppose each curve has complex multiplication or abelian two-division field, and a single square-free d₀ gives both root numbers +1. Then the same density-one and infinitude conclusions hold. Each curve can use its own geometric alternative.

**In Lean.**

Smith’s theorem gives o(X)
twists of Selmer corank at least two. On the other positive-sign twists, parity forces
corank zero and the applicable rank-zero converse gives a nonzero central value. This
proves Proposition 4.2.1, which supplies the same exceptional-set estimate for §5.1.
[Proof](Diaconu/Rational/Unconditional.lean) · [Statement audit](Review/Unconditional.md)

```lean
theorem simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
    (E₁ E₂ : RationalEllipticCurve)
    -- Hypotheses of the theorem: a common twist with both root numbers +1, and
    -- each curve has complex multiplication or abelian two-division field.
    (hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀)
    (h₁ : HasComplexMultiplication E₁ ∨ HasAbelianTwoDivisionField E₁)
    (h₂ : HasComplexMultiplication E₂ ∨ HasAbelianTwoDivisionField E₂)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
    -- The 2^∞-Selmer corank enters as a function on elliptic curves over ℚ.
    (corank : RationalEllipticCurve → ℕ)
    -- Assumed (S1), parity: root number +1 implies even corank.
    (hParity : ∀ A : RationalEllipticCurve,
      HasPositiveRootNumber A.val → Even (corank A))
    -- Assumed (S2), Smith: among the twists of each curve, coranks 0 and 1
    -- each have density 1/2.
    (hDist₁ : CorankDistributionFor corank E₁)
    (hDist₂ : CorankDistributionFor corank E₂)
    -- Assumed (S3), Burungale–Tian: corank 0 implies L(A, 1) ≠ 0, for a curve
    -- with complex multiplication and for one with abelian two-division field.
    (hCMConverse : ∀ A : RationalEllipticCurve,
      HasComplexMultiplication A → corank A = 0 →
        ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0)
    (hAbelianConverse : ∀ A : RationalEllipticCurve,
      HasAbelianTwoDivisionField A → corank A = 0 →
        ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    -- Conclusion, as in Theorem 1.2.2: in 𝒟⁺⁺(X) the proportion of twists
    -- with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}
```

The displayed statements are compiled applications of the public theorems.
[Pair display](Review/PairRelative.lean) · [Geometric display](Review/UnconditionalRelative.lean)

Remark 1.2.4 follows from the announced full density statement [OA] by taking its rank-zero part for each curve. Lean also projects out its rank-one part for uses in §5.4. [Remark 1.2.4](Diaconu/Rational/RankZero.lean)

## Extensions and applications

In §§5–6 the paper allows each curve its own route to nonvanishing. A geometric curve uses parity, its own Selmer distribution and its applicable rank-zero converse. A curve treated by rank-zero density uses that density, sign balance and the functional equation. [One-curve hypotheses](Diaconu/Rational/FamilyInputs.lean) For each result below, the linked file gives the proof. The expandable statements reproduce the Lean source. For the family and tiling results the shared variables appear in the displays alongside the declarations that use them.

### Finite families and local conditions (§§5.2–5.4)

For a fixed finite family with a common positive-sign seed, almost every twist with those signs has all central values nonzero (Corollary 5.2.1). Proposition 5.3.1 still gives density one, and infinitely many twists, after prescribing the seed’s square class at finitely many places. A prime dividing the seed is allowed. [Finite families](Diaconu/Rational/FiniteFamily.lean) · [Local squares](Diaconu/Rational/LocalTwists.lean)

For almost every twist in a realized pattern of positive and negative signs, Proposition 5.4.1 gives analytic ranks zero and one on the respective coordinates. The negative coordinates use rank-one density and sign balance. Remark 5.4.2 gives the corresponding Selmer-corank pattern for arbitrary curves using full parity and Smith’s distribution. [Prescribed ranks](Diaconu/Rational/FiniteFamily.lean) · [Selmer coranks](Diaconu/Rational/SelmerPatterns.lean)

<details>
<summary>Lean statements</summary>

```lean
variable {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
  (positive : ι → Bool) (S : Finset RationalPlace) (d₀ : TwistParameter)
```

```lean
theorem finiteFamilyNonvanishing (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d₀))
    (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    Tendsto (fun X ↦
      let D := (twistsUpTo X).filter fun d ↦ ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)
      ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | d.val ≠ 1 ∧ AllCentralValuesNonzero E d}
```

```lean
theorem finiteFamilyNonvanishingAtPlaces (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (E i) d₀))
    (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E (fun _ ↦ true) S d₀ X
      ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Set.Infinite {d : TwistParameter | d.val ≠ 1 ∧ AgreeAtPlaces S d d₀ ∧
      (∀ i, HasPositiveRootNumber (quadraticTwist (E i) d)) ∧ AllCentralValuesNonzero E d}
```

```lean
theorem prescribedRankDensity (hPer : ∀ i, RootNumberPeriodicFor (E i))
    {corank} (h₀ : ∀ i, MatchesRootNumber (E i) (positive i) d₀)
    (hcurve : ∀ i, if positive i then PositiveTwistAlternativeWith corank (E i)
      else AnalyticRankDensityFor (E i) 1 ∧ PositiveRootNumberDensityFor (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E positive S d₀ X
      ((D.filter (fun d ↦ ∀ i, HasAnalyticRank (quadraticTwist (E i) d) (if positive i then 0 else 1))).card : ℝ)
        / D.card) atTop (𝓝 1)
```

```lean
theorem prescribedSelmerCorankDensity {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (positive : ι → Bool) (S : Finset RationalPlace) (d₀ : TwistParameter)
    (hPer : ∀ i, RootNumberPeriodicFor (E i)) (h₀ : ∀ i, MatchesRootNumber (E i) (positive i) d₀)
    (corank : RationalEllipticCurve → ℕ)
    (parity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val ↔ Even (corank A))
    (hDist : ∀ i, CorankDistributionFor corank (E i)) :
    Tendsto (fun X ↦ let D := prescribedTwistsUpTo E positive S d₀ X
      ((D.filter (fun d ↦ ∀ i, corank (integerQuadraticTwist (E i) ⟨d.val, d.property.1⟩) =
        if positive i then 0 else 1)).card : ℝ) / D.card) atTop (𝓝 1)
```

</details>

### Absolute density and the product surface (§6.1)

The common positive signs have a density δ among all signed square-free twists, including when there is no common seed. Under the one-curve alternatives, simultaneous nonvanishing has the same density. It is one half on the diagonal and zero when the signs are incompatible. The proof uses signed periodicity, the square-free sieve and the functional equation. For each twist with nonzero product, Kolyvagin gives finiteness of both the rational points and the Tate–Shafarevich group on the two factors. [Corollary 6.1.1](Diaconu/Rational/PairDensity.lean) · [Special cases](Diaconu/Rational/DiagonalDensity.lean) · [Product arithmetic](Diaconu/Rational/ProductArithmetic.lean)

<details>
<summary>Lean statements</summary>

```lean
theorem exists_density_bothRootNumbersPositive (E₁ E₂ : RationalEllipticCurve)
    (h₁ : RootNumberPeriodicFor E₁) (h₂ : RootNumberPeriodicFor E₂) :
    ∃ δ : ℝ, Tendsto (fun X : ℝ ↦
      ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ) / (twistsUpTo X).card) atTop (𝓝 δ)
```

```lean
theorem exists_density_simultaneousNonvanishing (E₁ E₂ : RationalEllipticCurve)
    {corank} (hg₁ : PositiveTwistAlternativeWith corank E₁) (hg₂ : PositiveTwistAlternativeWith corank E₂)
    (hper₁ : RootNumberPeriodicFor E₁) (hper₂ : RootNumberPeriodicFor E₂)
    (hf₁ : TwistFunctionalEquationsFor E₁) (hf₂ : TwistFunctionalEquationsFor E₂) :
    ∃ δ : ℝ,
      Tendsto (fun X : ℝ ↦ ((positiveSignTwistsUpTo E₁ E₂ X).card : ℝ) / (twistsUpTo X).card)
        atTop (𝓝 δ) ∧
      Tendsto (fun X : ℝ ↦ (((twistsUpTo X).filter (CentralProductNonzero E₁ E₂)).card : ℝ) /
        (twistsUpTo X).card) atTop (𝓝 δ)
```

```lean
theorem finite_product_arithmetic_of_centralProductNonzero
    (kolyvagin : ∀ (A : RationalEllipticCurve) (L : ℂ → ℂ),
      IsHasseWeilLFunction A.val L → L 1 ≠ 0 → Finite A.val.toAffine.Point ∧ Finite (TateShafarevichClasses A.val))
    {E₁ E₂ : RationalEllipticCurve} {d : TwistParameter} (hd : CentralProductNonzero E₁ E₂ d) :
    let V := quadraticTwist E₁ d
    let W := quadraticTwist E₂ d
    Finite (V.toAffine.Point × W.toAffine.Point) ∧ Finite (Quotient (productCoboundarySetoid V W))
```

</details>

### Toric periods (§6.2)

For the elliptic pair E and its twist by m, Proposition 5.3.1 supplies infinitely many simultaneous nonvanishing twists with any prescribed local characters of a common positive-sign seed. This is the elliptic instance of Anandavardhanan–Prasad’s Conjecture 1.3. It has a named Lean proof that can be used without choosing an automorphic representation. [Elliptic nonvanishing and its use in AP](Diaconu/Rational/Toric.lean)

In AP’s application this supplies a cuspidal packet member with a nonzero norm-one torus period. The Lean implication assumes a representation and its elliptic transfer, AP’s sign and local-matching result, the Waldspurger implication, and AP’s packet restriction. The review explains how the classical smooth representation supplies the function spaces and why restriction gives the closed embedding used here. That comparison is external to Lean. [Review of the toric models](Review/README.md#toric-periods-and-the-classical-objects) · [Local hypotheses](Diaconu/Rational/ToricLocal.lean) · [AP, §10](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=26)

<details>
<summary>Lean statements</summary>

```lean
theorem apConjecture13ForEllipticPair (E : RationalEllipticCurve) (m : TwistParameter)
    {corank} (hcurve : PairHypothesisWith corank E m)
    (hPer : ∀ i, RootNumberPeriodicFor (ellipticPair E m i))
    (d₀ : TwistParameter) (S : Finset RationalPlace)
    (h₀ : ∀ i, HasPositiveRootNumber (quadraticTwist (ellipticPair E m i) d₀)) :
    Set.Infinite {d : TwistParameter | AgreeAtPlaces S d d₀ ∧ AllCentralValuesNonzero (ellipticPair E m) d}
```

```lean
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
        f = fun x ↦ g (Unitary.toUnits x)
```

</details>

### Heegner points (§6.3)

Take curves of root number −1 and imaginary quadratic fields in which every bad prime of every curve splits. The family of fields is infinite. Almost all of them give nonzero twist central values for every curve, both by absolute radicand and by absolute discriminant. Lean takes as input the base-change sign identity on the splitting family. [Corollary 6.3.1(i)](Diaconu/Rational/HeegnerDensity.lean)

If the curves have analytic rank one, the paper applies Gross–Zagier to the trace of a conductor-one Heegner point under a modular parametrization. The Lean theorem applies to any supplied point over the Hilbert class field, its descended trace and a height satisfying the specified Gross–Zagier identity. It checks the Galois trace and proves infinite order for almost all fields. Identifying that point as the image of the classical Heegner point is an external construction. [Corollary 6.3.1(ii)](Diaconu/Rational/HeegnerPoints.lean)

<details>
<summary>Lean statements</summary>

```lean
theorem heegnerTwistNonvanishing {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val) (signs : ∀ i, HeegnerSignFor (E i))
    {corank} (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i)) :
    let bad := familyBadReductionPrimes E
    Set.Infinite {d : TwistParameter | IsHeegnerParameter bad d} ∧
    ∀ ordering : QuadraticFieldOrdering,
      Tendsto (fun X ↦ let D := heegnerFieldsUpTo bad ordering X
        ((D.filter (AllCentralValuesNonzero E)).card : ℝ) / D.card) atTop (𝓝 1)
```

```lean
theorem heegnerTracesInfiniteOrder {ι : Type*} [Fintype ι] (E : ι → RationalEllipticCurve)
    (hneg : ∀ i, ¬ HasPositiveRootNumber (E i).val) (signs : ∀ i, HeegnerSignFor (E i))
    {corank} (hcurve : ∀ i, PositiveTwistAlternativeWith corank (E i))
    (hrank : ∀ i, HasAnalyticRank (E i).val 1)
    (H : ∀ d : {t : TwistParameter // IsHeegnerParameter (familyBadReductionPrimes E) t},
      HilbertClassFieldData (radicandField d.val))
    (data : ∀ (d : {t : TwistParameter // IsHeegnerParameter (familyBadReductionPrimes E) t})
      (i : ι), GrossZagierTrace (E i) d.val (H d))
    (ordering : QuadraticFieldOrdering) :
    let bad := familyBadReductionPrimes E
    Tendsto (fun X ↦ let D := heegnerFieldsUpTo bad ordering X
      ((D.filter (AllTracesOfInfiniteOrder data)).card : ℝ) / D.card) atTop (𝓝 1)
```

</details>

### Multiquadratic base change (§6.4)

Let F be nontrivial, totally real and multiquadratic, with 2 and every bad prime of E split completely. Every rational twist has positive root number over F. A negative rational sign forces order at least [F : ℚ]. Almost all twists with positive rational sign have nonzero central value over F, giving density one half among all signed square-free twists. The proof uses root-number locality, Artin factorization and the rational one-curve estimates. [Corollary 6.4.1](Diaconu/Rational/Multiquadratic.lean)

<details>
<summary>Lean statements</summary>

```lean
theorem rationalTwistsOverMultiquadratic (E : RationalEllipticCurve)
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (B : MultiquadraticBasis F) (hdegree : 1 < Module.finrank ℚ F)
    (hlocal : RootNumberLocalityFor E)
    (hsplit : ∀ p : Nat.Primes, (p.val = 2 ∨ HasBadReductionAt E p) → SplitsInMultiquadraticField F p)
    {corank} (hcurve : PositiveTwistAlternativeWith corank E) (hs : PositiveRootNumberDensityFor E)
    (hFE : TwistFunctionalEquationsFor E)
    (artin : MultiquadraticArtinFactorization E B) :
    (∀ d, HasPositiveRootNumberOver ((quadraticTwist E d).baseChange F)) ∧
    (∀ d, ¬ HasPositiveRootNumber (quadraticTwist E d) → ∀ L : ℂ → ℂ,
      IsNumberFieldLFunction ((quadraticTwist E d).baseChange F) L →
        (Module.finrank ℚ F : ℕ∞) ≤ analyticOrderAt L 1) ∧
    Tendsto (fun X ↦ let D := (twistsUpTo X).filter (fun d ↦ HasPositiveRootNumber (quadraticTwist E d))
      ((D.filter (BaseChangeCentralNonzero E F)).card : ℝ) / D.card) atTop (𝓝 1) ∧
    Tendsto (fun X ↦ (((twistsUpTo X).filter (BaseChangeCentralNonzero E F)).card : ℝ) /
      (twistsUpTo X).card) atTop (𝓝 (1 / 2 : ℝ))
```

</details>

### Tilings of the equilateral triangle (§6.5)

For the curve y² = x(x−1)(x+3), count **positive** square-free d in the ordinary size ordering. Almost every d congruent to 7 modulo 24 gives nonzero values on both twists by d and −d. This single class has density 1/16. Across the five classes 1, 2, 3, 7 and 14 modulo 24 the proportion with two nonzero values again tends to one, and at least one value vanishes for every d outside them. The 14 admissible lifts out of 48 modulo 72 give absolute density 7/24. [The class 7](Diaconu/Rational/TilingSeven.lean) · [The residue calculation](Diaconu/Rational/TilingResidueDensity.lean)

A tiling number admits a dissection of an equilateral triangle into d times a square number of congruent triangles. In part (i) the rank-zero converse gives nonzero central values. In part (ii) Kolyvagin’s theorem gives a lower density of at least 7/24 for non-tiling numbers. Part (iii) also uses rank-one twist density for this curve and gives the exact tiling density 17/24. These deductions use the quoted sign table, the tiling criterion and the rank theorems listed below. [Corollary 6.5.2](Diaconu/Rational/TilingNumbers.lean) · [The geometry](Diaconu/Rational/TilingCurve.lean)

<details>
<summary>Lean statements</summary>

```lean
theorem tilingCentralValueDensity_seven
    (hsign : ∀ d : TwistParameter, 0 < d.val → d.val.natAbs % 24 = 7 →
      HasPositiveRootNumber (quadraticTwist tilingCurve d) ∧
      HasPositiveRootNumber (quadraticTwist tilingCurve (oppositeParameter d)))
    (corank : RationalEllipticCurve → ℕ)
    (hParity : ∀ A : RationalEllipticCurve, HasPositiveRootNumber A.val → Even (corank A))
    (hDist : CorankDistributionFor corank tilingCurve)
    (hAbelianConverse : ∀ A : RationalEllipticCurve, HasAbelianTwoDivisionField A →
      corank A = 0 → ∃ L : ℂ → ℂ, IsHasseWeilLFunction A.val L ∧ L 1 ≠ 0) :
    Tendsto (proportion (fun X ↦ (positiveParametersUpTo X).filter
      (fun d ↦ d.val.natAbs % 24 = 7)) TilingCentralValuesNonzero) atTop (𝓝 1)
```

```lean
local notation "curveAt" => quadraticTwist tilingCurve
```

```lean
variable (table : ∀ d : TwistParameter, 0 < d.val → (tilingResidue d ↔
  HasPositiveRootNumber (curveAt d) ∧ HasPositiveRootNumber (curveAt (oppositeParameter d))))
```

```lean
variable (geometry : ∀ d : TwistParameter, 3 < d.val → (IsTilingNumber d ↔
    HasPointOfInfiniteOrder (curveAt d) ∨ HasPointOfInfiniteOrder (curveAt (oppositeParameter d))))
  (kolyvagin : ∀ A : RationalEllipticCurve, HasAnalyticRank A.val 0 → ¬HasPointOfInfiniteOrder A.val)
```

```lean
variable (grossZagierKolyvagin : ∀ A : RationalEllipticCurve, HasAnalyticRank A.val 1 →
  HasPointOfInfiniteOrder A.val)
```

```lean
theorem tilingNumbers (hs : PositiveRootNumberDensityFor tilingCurve) (hFE : TwistFunctionalEquationsFor tilingCurve)
    {corank} (selmer : SelmerInputsAt corank tilingCurve HasAbelianTwoDivisionField) :
    Tendsto (proportion (fun X ↦ (positiveParametersUpTo X).filter tilingResidue)
      TilingCentralValuesNonzero) atTop (𝓝 1) ∧
    (∀ d : TwistParameter, 0 < d.val → ¬ tilingResidue d → ¬ TilingCentralValuesNonzero d) ∧
    Tendsto (proportion positiveParametersUpTo TilingCentralValuesNonzero) atTop (𝓝 (7/24 : ℝ)) ∧
    7/24 ≤ liminf (proportion positiveParametersUpTo (fun d ↦ ¬IsTilingNumber d)) atTop ∧
    (AnalyticRankDensityFor tilingCurve 1 →
      Tendsto (proportion positiveParametersUpTo IsTilingNumber) atTop (𝓝 (17/24 : ℝ)))
```

</details>

## What is assumed

The main theorems have one common positive-sign seed. The rows below distinguish Adrian’s density premise from the results his proof cites. Source status refers to the editions cited in the pinned manuscript. [Sources](#sources)

| Input | Theorem 1.2.2 | Theorem 1.2.3 | Source and status |
| --- | --- | --- | --- |
| Rank-zero density one half for each curve | Hypothesis | | Goldfeld’s rank-zero conjecture, also stated in [OA], Theorem 1.2, announced preprint |
| Signed periodicity of root numbers | Yes | Yes | [CKD], Theorem 2.13(i), published |
| Positive-sign density one half over both signs of d | Yes | | [CKD], Theorem 2.13(ii), published |
| Signed functional equation for every twist | Yes | Positive-sign witnesses already contain their completions | [BCDT], published |
| Positive sign implies even Selmer corank (S1) | | Yes | [Mon], published |
| Selmer coranks zero and one each have density one half (S2) | | Yes | [Smi], Theorem 1.1, preprint |
| Corank-zero converse for complex multiplication (S3) | | CM argument | [BT1], published |
| Corank-zero converse for abelian two-division field (S3) | | Abelian argument | [BT2], Theorem A, preprint |

Signed periodicity compares parameters of the same sign modulo a common positive period. The seed may share factors with either conductor. When the explicit periods from CKD are supplied, the sieve recovers the printed modulus and lower bound in §3. Smith counts **all nonzero integers** up to absolute value H and divides by 2H. Lean restricts the exceptional count to square-free parameters. The displayed Theorem 1.2.3 accepts both converse theorems. For a family using only CM, the finite-family theorem takes just the CM converse. The arithmetic Selmer corank is represented by a function on elliptic curves. The hypotheses constrain that same function in each application. [Period and sieve](Diaconu/Rational/PositiveDensity.lean) · [Corank estimate](Diaconu/Rational/CorankEstimate.lean)

**Parity and the rank-zero converses.** Monsky’s parity theorem gives an even Selmer corank at positive root number. Smith’s theorem gives density one half for corank zero and for corank one among all nonzero integer parameters. Burungale–Tian give nonvanishing at corank zero when the curve has complex multiplication or its two-division field is abelian. The geometric argument applies the relevant converse to the twists of the chosen curve. [Selmer hypotheses for one curve](Diaconu/Rational/FamilyInputs.lean)

### Inputs of the extensions and applications

| Where | Input and use | Source and status |
| --- | --- | --- |
| §§5.2–5.4 and §§6.1–6.4 | At each positive sign choose analytic rank-zero density with sign balance and modularity, or use parity, the distribution for that curve and the applicable geometric converse on its twists. | [OA] announced or an explicit density hypothesis, [CKD], [BCDT], [Mon], [BT1] published, [Smi], [BT2] preprints |
| §5.4 and §6.5.2(iii) | Rank-one density and sign balance control exceptions with negative sign. | [OA] announced or an explicit density hypothesis, [CKD] published |
| Remark 5.4.2 | Monsky’s parity theorem for modular curves, together with modularity over ℚ, identifies both signs with the parity of the Selmer corank. Smith bounds the twists of larger corank. | [Mon], [BCDT] published, [Smi] preprint |
| §§6.1.1(ii), 6.4.1 and 6.5.2(i) | The signed functional equation also enters outside the analytic alternative. It forces a zero at a negative sign in §§6.1.1(ii) and 6.5.2(i). In §6.4.1 it supplies the rational factor equations, and sign balance gives their density. | [BCDT], [CKD], published |
| §6.1.2 | Kolyvagin gives finite rational points and finite Tate–Shafarevich group for a curve whose central value is nonzero. | [Kol], published |
| §6.2 | A supplied elliptic transfer matches the spherical Hecke eigenvalue to the curve’s coefficient at almost all primes. The local and global representations and invariant measures are data. | Jacquet–Langlands and modularity [BCDT], classical published results |
| §6.2 | The sign lemma supplies a seed and local matching. Waldspurger gives a nonzero full toric period. Packet restriction gives a nonzero norm-one period on a constituent. | [AP], Lemma 10.1 and §10, [Wal1], [AP], Proposition 3.4, published |
| §6.3.1(i) | The root numbers of the base curve and its twist multiply to −1 on the imaginary quadratic splitting family. The manuscript derives this identity from base-change factorization, the complex-place sign and equality of signs above split bad primes. | Local sign calculation in the manuscript using [CKD], Lemma 2.8, published |
| §6.3.1(ii) | A Hilbert class field, a point, its trace and a quadratic height enter as data. Gross–Zagier relates its height to the derivative and the twist central value. | [GZ], [YZZ], [CST], Theorem 1.1, published |
| §6.4 | Local square classes at infinity, 2 and the bad primes determine the rational sign. Artin factorization identifies the number-field L-function with the product of the rational factors. | [CKD], proof of Theorem 2.13(i), and [DEW], published |
| §§6.5.1–6.5.2 | The tiling curve has full rational two-torsion. Smith’s distribution for this one curve controls both parameter signs. The §6.5.1 statement takes parity and the abelian converse for all curves and applies them only to these twists. The §6.5.2 statements require those inputs just on the twists. | [Mon] published, [Smi], [BT2] preprints |
| §§6.5.1–6.5.2 | The root-number table specifies exactly when both signs are positive. The single class 7 uses only the corresponding restricted sign input. | [FLPT], Lemma A.4, preprint |
| §6.5.2(ii),(iii) | Above 3, the geometric criterion and torsion computation identify a tiling with an infinite-order point on one of the two curves. | [Lac], Theorem 1.1, published, and [FLPT], Lemma A.3, preprint |
| §6.5.2(ii),(iii) | Analytic rank zero rules out an infinite-order point and suffices for part (ii) together with the sign table, the tiling criterion and the single-curve Selmer inputs. Part (iii) also uses the existence of an infinite-order point at analytic rank one. | [Kol], [GZ], [Kol2], published |

Dirichlet’s theorem on primes in progressions and Hensel’s lemma are proved in Mathlib and used directly here. [Field family](Diaconu/Rational/HeegnerFamily.lean) · [Local squares](Diaconu/Rational/LocalTwists.lean)

<details>
<summary>The analytic inputs in Lean</summary>

```lean
def AnalyticRankDensityFor (E : RationalEllipticCurve) (r : ℕ) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) r).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))
```

```lean
def PositiveRootNumberDensityFor (E : RationalEllipticCurve) : Prop :=
  Tendsto (fun X : ℝ ↦
    let D := twistsUpTo X
    ((D.filter fun d ↦ HasPositiveRootNumber (quadraticTwist E d)).card : ℝ) / D.card)
    atTop (𝓝 (1 / 2 : ℝ))
```

```lean
def TwistFunctionalEquationsFor (E : RationalEllipticCurve) : Prop :=
  ∀ d : TwistParameter, ∃ (N : ℕ) (L Λ : ℂ → ℂ) (ε : ℂ),
    0 < N ∧ IsHasseWeilLFunction (quadraticTwist E d) L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    (ε = 1 ∨ ε = -1) ∧ ∀ s : ℂ, Λ (2 - s) = ε * Λ s
```

```lean
def RootNumberPeriodicFor (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))
```

</details>

<details>
<summary>The announced rank densities and Smith’s Selmer distribution in Lean</summary>

```lean
def GoldfeldDensityFor (E : RationalEllipticCurve) : Prop := by
  classical
  exact ∀ j : Fin 2,
    Tendsto (fun X : ℝ ↦
      let D := twistsUpTo X
      ((D.filter fun d ↦ HasAnalyticRank (quadraticTwist E d) j.val).card : ℝ) / D.card)
      atTop (𝓝 (1 / 2 : ℝ))
```

```lean
def CorankDistributionFor (corank : RationalEllipticCurve → ℕ) (E : RationalEllipticCurve) :
    Prop :=
  ∀ r : Fin 2, Tendsto (fun H : ℝ ↦
    let D := (Finset.Icc (-⌊H⌋) ⌊H⌋).subtype fun z : ℤ ↦ z ≠ 0
    ((D.filter fun d ↦ corank (integerQuadraticTwist E d) = r.val).card : ℝ) / (2 * H))
    atTop (𝓝 (1 / 2 : ℝ))
```

</details>

## Reading the statements

If you have never read Lean, the following is enough for the two theorems and for the tables
below. The main names live in the namespace `Diaconu.Rational`.

- `E : RationalEllipticCurve` is an elliptic curve over ℚ: a Weierstrass equation with rational
  coefficients and non-zero discriminant. `E.val` is the bare equation.
- `d : TwistParameter` is a non-zero square-free integer of either sign. The values 1 and −1 are
  allowed. `d.val` is the integer itself.
- `twistsUpTo X` is 𝒟(X), the finite set of twist parameters with |d| ≤ X.
- `quadraticTwist E d` is the twist of E by d. If y² = x³ + Ax + B is the short form of E, it is
  the curve y² = x³ + d²Ax + d³B. This is the paper's dy² = x³ + Ax + B after replacing (x, y)
  by (dx, d²y). `integerQuadraticTwist E d` is the same curve for any non-zero integer d,
  square-free or not, as Smith's theorem requires.
- `IsHasseWeilLFunction W L` says that the function L : ℂ → ℂ is entire and is the sum of the
  Hasse–Weil Dirichlet series of W wherever Re s > 2. Mathlib provides the coefficients of the
  series, with the correct Euler factors at the bad primes, but not its continuation. There is at
  most one such L, so this is how the library says "L is the L-function of W".
- `HasAnalyticRank W j` says that the L-function of W exists in this sense and vanishes to order
  exactly j at s = 1.
- `HasPositiveRootNumber W` says that W has root number +1: there are a positive integer N and an
  entire function Λ with Λ(s) = N^(s/2) (2π)^(−s) Γ(s) L(s) for Re s > 2, and Λ(2 − s) = Λ(s) for
  all s. Mathlib has no conductor yet, so N is not required to be the conductor. Nothing is lost:
  if W has a functional equation of this shape with some sign ±1, then the predicate holds
  exactly when the sign is +1.
- `BothRootNumbersPositive E₁ E₂ d` says that the twists of E₁ and of E₂ by d both have root
  number +1, and `positiveSignTwistsUpTo E₁ E₂ X` is 𝒟⁺⁺(X).
- `CentralProductNonzero E₁ E₂ d` says that the L-functions of the two twists by d exist and that
  the product of their values at s = 1 is non-zero.
- `HasComplexMultiplication E` says that over the algebraic closure of ℚ the curve has an
  endomorphism, that is, a regular map which respects the group law, other than the
  multiplications by integers.
- `HasAbelianTwoDivisionField E` says that the splitting field over ℚ of the cubic whose roots are
  the x-coordinates of the points of order two is an abelian extension of ℚ.
- `Tendsto f atTop (𝓝 a)` says that f(X) tends to a as X tends to infinity. `S.card` is the
  number of elements of a finite set, `S.filter p` is the subset where p holds, and
  `Set.Infinite S` says that S is infinite.
- The ratio is zero at cutoffs X for which 𝒟⁺⁺(X) is empty, by Lean’s convention for division
  by zero. The sieve proves its denominator is positive for all sufficiently large X.

For the extensions, `RationalPlace` is the real place or a finite prime. Two parameters `AgreeAtPlaces` when their quotient is a square in every listed completion. `MatchesRootNumber` selects the requested sign and `prescribedTwistsUpTo` counts simultaneous matches up to the cutoff. `AllCentralValuesNonzero` requires a nonzero value for every member of the family. `PositiveTwistAlternativeWith` records the chosen one-curve argument and its inputs.

For Heegner points, `IsHeegnerParameter` selects negative square-free radicands that split at the specified primes, and `heegnerFieldsUpTo` applies the requested height ordering. A `MultiquadraticBasis` is a basis formed by products of independent rational square roots. `HasPositiveRootNumberOver` asserts the positive signed equation for the completed L-function over the field. `IsTilingNumber` uses congruent Euclidean triangles and `HasPointOfInfiniteOrder` uses the rational point group of the given curve.

<details>
<summary>The Lean definitions behind this vocabulary</summary>

In these definitions `ℚbar` stands for `AlgebraicClosure ℚ`.

```lean
abbrev RationalEllipticCurve := {W : WeierstrassCurve ℚ // W.IsElliptic}
```

```lean
abbrev TwistParameter := {d : ℤ // d ≠ 0 ∧ Squarefree d}
```

```lean
noncomputable def quadraticTwist (E : RationalEllipticCurve) (d : TwistParameter) :
    WeierstrassCurve ℚ :=
  let W := E.val.toShortNF • E.val
  let t : ℚ := (d.val : ℚ)
  ⟨0, 0, 0, t ^ 2 * W.a₄, t ^ 3 * W.a₆⟩
```

```lean
def IsHasseWeilLFunction (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)
```

```lean
def HasAnalyticRank (W : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, 2 < s.re → LSeriesHasSum (fun n ↦ (W.LFunction n : ℂ)) s (L s)) ∧
    analyticOrderAt L (1 : ℂ) = j
```

```lean
def HasPositiveRootNumber (W : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧ IsHasseWeilLFunction W L ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
    ∀ s : ℂ, Λ (2 - s) = Λ s
```

```lean
def CentralProductNonzero (E₁ E₂ : RationalEllipticCurve) (d : TwistParameter) : Prop :=
  ∃ L₁ L₂ : ℂ → ℂ, IsHasseWeilLFunction (quadraticTwist E₁ d) L₁ ∧
    IsHasseWeilLFunction (quadraticTwist E₂ d) L₂ ∧ L₁ 1 * L₂ 1 ≠ 0
```

```lean
def IsRegularOnGeometricCurve (W : WeierstrassCurve.Projective ℚbar)
    (φ : W.Point → W.Point) : Prop :=
  ∀ P : Fin 3 → ℚbar, W.Nonsingular P →
    ∃ (degree : ℕ) (H : Fin 3 → MvPolynomial (Fin 3) ℚbar),
      (∀ i, (H i).IsHomogeneous degree) ∧ (∃ i, MvPolynomial.eval P (H i) ≠ 0) ∧
      ∀ (Q : Fin 3 → ℚbar) (hQ : W.Nonsingular Q), (∃ i, MvPolynomial.eval Q (H i) ≠ 0) →
        (φ (.mk (point := ⟦Q⟧) hQ)).point = ⟦fun i ↦ MvPolynomial.eval Q (H i)⟧
```

```lean
def HasComplexMultiplication (E : RationalEllipticCurve) : Prop :=
  let W := (E.val.baseChange ℚbar).toProjective
  ∃ φ : W.Point →+ W.Point, IsRegularOnGeometricCurve W φ ∧
    ∀ n : ℤ, ∃ P : W.Point, φ P ≠ n • P
```

```lean
def HasAbelianTwoDivisionField (E : RationalEllipticCurve) : Prop :=
  IsAbelianGalois ℚ E.val.twoTorsionPolynomial.toPoly.SplittingField
```

</details>

## From the paper to Lean

Each name in the tables links to the file that contains it. All files are in
[`Diaconu/Rational/`](Diaconu/Rational).

### Sections 1 and 2 · twists, L-functions and root numbers

| In the paper | In Lean |
|---|---|
| §1.1.1: root number −1 forces L(A, 1) = 0 | [`centralValue_eq_zero_of_negative_sign`](Diaconu/Rational/FunctionalEquation.lean) |
| Theorem 1.2.2 | [the first theorem displayed above](#theorem-122), in [`RankZero.lean`](Diaconu/Rational/RankZero.lean) |
| Theorem 1.2.3 | [the second theorem displayed above](#theorem-123), in [`Unconditional.lean`](Diaconu/Rational/Unconditional.lean) |
| §1.2.6: opposite root numbers force a zero product | [`centralProduct_eq_zero_of_opposite_signs`](Diaconu/Rational/SignTest.lean) |
| §1.2.6: a common positive twist can be found by a finite computation | [`commonPositiveTwistTest_eq_true_iff`](Diaconu/Rational/SignTest.lean) |
| §1.5: each class of ℚ× modulo squares contains exactly one square-free integer | [`existsUnique_twistParameter`](Diaconu/Rational/SquareClass.lean) |
| §2.1.1: the twist depends only on the class of d modulo squares | [`rationalQuadraticTwist_sq_mul`](Diaconu/Rational/SquareClass.lean) |
| §2.1.1: the twist becomes isomorphic to E over a field containing √d | [`quadraticTwist_baseChange`](Diaconu/Rational/Analytic.lean) |
| §2.1.1: the twist has complex multiplication if and only if E does | [`hasComplexMultiplication_integerQuadraticTwist_iff`](Diaconu/Rational/ComplexMultiplication.lean) |
| §2.1.1: the twist and E have the same two-division field | [`twoDivisionField_integerQuadraticTwist_eq`](Diaconu/Rational/TwoDivisionField.lean) |
| §2.1.1: the two-division field of the twist is abelian if and only if that of E is | [`hasAbelianTwoDivisionField_integerQuadraticTwist_iff`](Diaconu/Rational/TwoDivisionField.lean) |
| §2.1.2: the continuation of the L-series is unique | [`IsHasseWeilLFunction.unique`](Diaconu/Rational/Analytic.lean) |
| §2.1.2: the sign of the functional equation is well defined | [`hasPositiveRootNumber_iff_of_functionalEquation`](Diaconu/Rational/FunctionalEquation.lean) |
| §2.1.2: a twist of analytic rank zero has root number +1 | [`hasPositiveRootNumber_of_analyticRank_zero`](Diaconu/Rational/RankZero.lean) |

The two main theorems use the arithmetic inputs listed above. The vanishing statements use the
signed functional equation, supplied by modularity for an elliptic curve over ℚ. The finite
test of §1.2.6 takes a period for each curve and the root numbers on a finite set. The twist
identities, analytic uniqueness and sign comparison are proved in the linked modules.

### Section 3 · twists with two prescribed signs

| In the paper | In Lean |
|---|---|
| Lemma 3.1.1 | [`exists_twistParameter_mul_of_conductor_periods`](Diaconu/Rational/Progression.lean), [`twistParameter_mul_injective`](Diaconu/Rational/Progression.lean) |
| Lemma 3.2.1 | [`squarefree_progression_lower_bound`](Diaconu/Rational/Sieve.lean) |
| Corollary 3.3.1 | [`eventually_le_positiveSignTwistsUpTo_of_conductor_periods`](Diaconu/Rational/PositiveDensity.lean) |

Lemma 3.1.1 and Corollary 3.3.1 take the two periods 4N₁² and 4N₂² as hypotheses, and then give
the modulus and the constant printed in the paper. The main theorems use the same two results
with an unspecified period, as [`exists_progression_card_le`](Diaconu/Rational/Progression.lean) and
[`exists_modulus_eventually_le_positiveSignTwistsUpTo`](Diaconu/Rational/PositiveDensity.lean). The sieve of
Lemma 3.2.1 takes no hypothesis. Its estimate for the sum of 1/n² is
[`sum_Icc_inv_sq_le`](Diaconu/Rational/SieveSum.lean).

### Sections 4 and 5 · From one-curve exceptions to simultaneous results

| In the paper | What the Lean proof does |
| --- | --- |
| Lemma 4.1.1 | Subtracts two half-density counts to bound the twists with positive sign and zero central value. [Rank-zero estimate](Diaconu/Rational/RankZero.lean) |
| Equation (4.1) and Proposition 4.2.1 | Restricts Smith’s estimate to the signed square-free family, then uses parity and the applicable converse. [Corank count](Diaconu/Rational/CorankEstimate.lean) · [Geometric argument](Diaconu/Rational/Unconditional.lean) |
| §5.1 and Remark 5.1.1 | Bounds the union of the two exceptional sets and divides by the linear lower bound from §3. Taking two copies of the same curve recovers rank-zero density. [Counting](Diaconu/Rational/Counting.lean) · [Diagonal converse](Diaconu/Rational/DiagonalDensity.lean) |
| §§5.2–5.4 | Takes finite unions of exceptions and enlarges the progression at prescribed places. The same seed realizes every prescribed sign. [Family counting](Diaconu/Rational/FamilyCounting.lean) · [Progressions](Diaconu/Rational/FamilyProgression.lean) · [Statements and application map](#extensions-and-applications) |

Section 6 applies these estimates in five different counting families. The [application guide](#extensions-and-applications) gives each denominator, theorem and source file.

### An example

The curve y² = x³ − x satisfies both geometric hypotheses of Theorem 1.2.3, so neither is empty.
It has complex multiplication: (x, y) ↦ (−x, −iy) is an automorphism that moves the point (1, 0)
to (−1, 0), which no multiplication by an integer does. Its two-division field is ℚ, because the
points of order two have x-coordinates 0, 1 and −1. In Lean these are
[`hasComplexMultiplication_congruentNumberCurve`](Diaconu/Rational/CMExample.lean) and
[`hasAbelianTwoDivisionField_congruentNumberCurve`](Diaconu/Rational/CongruentNumberCurve.lean).

## The proofs and the paper

1. **The main implication (§5.1).** A twist in 𝒟⁺⁺(X) has zero central product only if it is exceptional for at least one of the two curves. Lemma 4.1.1 gives o(X) exceptions for each curve under the rank-zero density hypothesis of Theorem 1.2.2. Proposition 4.2.1 gives the same bound under the geometric hypotheses of Theorem 1.2.3. The union still has size o(X), while Corollary 3.3.1 gives at least cX twists in 𝒟⁺⁺(X) for some c > 0 and all sufficiently large X. The exceptional proportion therefore tends to zero, and the number of twists with nonzero product grows without bound. [Counting argument](Diaconu/Rational/Counting.lean) · [Theorem 1.2.2](Diaconu/Rational/RankZero.lean) · [Theorem 1.2.3](Diaconu/Rational/Unconditional.lean)
2. **L-functions and root numbers.** The coefficients are Mathlib’s arithmetic Hasse–Weil coefficients, including the bad Euler factors. The analytic continuation is unique. Comparing its two completed functions at x and 2−x shows that any positive conductor scale giving a signed equation yields the same sign. The Dirichlet series tends to 1 as x grows, ruling out an identically zero function. [Uniqueness](Diaconu/Rational/Analytic.lean) · [Sign comparison](Diaconu/Rational/FunctionalEquation.lean)
3. **Geometry and the sieve.** The change of variables to the twist is regular even at infinity. Conjugation transports complex multiplication. The splitting field of the two-torsion polynomial is preserved. In Lemma 3.2.1, Lean bounds the union over all square divisors n² with n ≥ 2, which also bounds the union over primes. The finite test of §1.2.6 uses supplied sign values on finitely many representatives. [Coordinate changes](Diaconu/Rational/GeometricCoordinateChange.lean) · [Sieve](Diaconu/Rational/Sieve.lean) · [Finite test](Diaconu/Rational/SignTest.lean)
4. **Product surface.** Rational points are pairs of rational points on the factors. A Tate–Shafarevich class is a continuous global cocycle that is locally a coboundary at each place, modulo global coboundaries. The product uses the componentwise equivalence relation. Its L-function is represented by the two factors. A general theory of abelian surfaces is outside this construction. [Product arithmetic](Diaconu/Rational/ProductArithmetic.lean)
5. **Toric periods.** The elliptic nonvanishing theorem feeds three cited automorphic implications. AP’s Theorem 1.4 and Lemma 10.1 say “inert”. Their proof at the distinguished place invokes Lemma 10.5, formulated for a quadratic field extension. In the finite, split-quaternion case Lean applies the odd-residue-characteristic and supercuspidality conditions also when that quadratic field is ramified, following George’s ruling. In the classical elliptic application over ℚ the real place can serve as the distinguished place. The split real transfer is discrete series of weight two, and the division case has compact norm-one group. Lean proves that square-integrability at the real place suffices. Identifying the classical real representation remains an external step. [Weight two at infinity, Humphries, Example 5.2](https://doi.org/10.1017/S1474748024000227) · [Real unit quaternions](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_2) · [Local condition](Diaconu/Rational/ToricLocal.lean) · [AP, statement](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=6) · [AP, local lemma and proof](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=28)
6. **Heegner points.** Positive root numbers follow from the quoted sign product and the negative sign of the original curve. Nonvanishing of the derivative times the twist value makes the prescribed height nonzero. A torsion point has height zero. The modular parametrization and evaluation on a conductor-one Heegner point belong to the arithmetic interpretation of the supplied points. [Sign and density](Diaconu/Rational/HeegnerDensity.lean) · [Trace and height](Diaconu/Rational/HeegnerPoints.lean)
7. **Multiquadratic fields.** Each rational character factor has the same rational root number. Multiplying the completed functional equations gives positive sign over F since the degree is even. For a negative rational sign, each factor vanishes to order at least one. [Factor calculation](Diaconu/Rational/MultiquadraticFactors.lean)
8. **Tilings.** Smith’s distribution for E controls both d and −d. For part (iii) Lean discards the exceptional d for either sign of the parameter and uses only the “both +1” part of the sign table. The paper applies the prescribed-rank theorem separately in each residue class. Section 6.5.1 cites FLPT’s relative limit density 0.144394… for odd analytic Tate–Shafarevich orders within the class of positive square-free d congruent to 7 modulo 24. FLPT first take the size limit with the number of prime factors fixed, then let that number grow. The result proved here is density one for simultaneous central non-vanishing in the same class, ordered by size. [Single residue class](Diaconu/Rational/TilingSeven.lean) · [Tiling theorem](Diaconu/Rational/TilingNumbers.lean)

## Errata and deviations

The comparison with Diaconu’s submission manuscript records **0 confirmed mathematical errata and 7 grouped differences** in hypotheses, models and proof methods. The main proofs take the cited arithmetic results as inputs. The Heegner-point application takes a trace and height formula as data, and the toric-period application uses an explicit condition at its distinguished place. [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

## What is trusted

1. **The kernel and Mathlib.** Lean checks the proofs against the pinned dependencies. The clean build checks 60 public modules and seven review modules. The review build guards the transitive axiom lists of 53 results. The public proofs use only `propext`, `Classical.choice` and `Quot.sound`, or a subset. [Axiom guards](Review/Axioms.lean) · [Verification record](Review/README.md)
2. **The definitions.** The kernel checks a proposition about the definitions actually written. The [reading guide](#reading-the-statements) explains the elliptic curves, signed parameters, continuations and counted sets. The automorphic models in §6.2 are supplied as a way to state the cited implications. The classical interpretation uses the smooth cuspidal realization and the decomposition of its restriction to the norm-one group. [Comparison and sources](Review/README.md#toric-periods-and-the-classical-objects)
3. **The main arithmetic hypotheses.** Theorems 1.2.2 and 1.2.3 are proved relative to the results in [What is assumed](#what-is-assumed). The two statements with only the manuscript hypotheses are recorded as `theorem_wanted`. Lean checks their types. The public library imports neither open goal. [Analytic goal](Review/Pair.lean) · [Geometric goal](Review/Unconditional.lean)
4. **The additional results in §6.** The [application inputs](#inputs-of-the-extensions-and-applications) identify the sign laws, factorization, height and period formulas, rank implications and geometric criterion that enter as hypotheses. A kernel axiom check cannot establish that a quoted hypothesis agrees with its source. That comparison is recorded in the [source review](Review/README.md).

## Building and checking

Install Lean with elan and use Python 3.9 or later for the README checker. [Lean installation](https://lean-lang.org/install/)

```sh
lake exe cache get                # download the compiled Mathlib
lake build                        # compile the library
lake build Review                 # axiom check and statement checks
python3 scripts/check_readme.py   # compare this page with the sources
```

The toolchain is `leanprover/lean4:v4.36.0` (see [`lean-toolchain`](lean-toolchain)), and Mathlib
is pinned to the release `v4.36.0` in [`lake-manifest.json`](lake-manifest.json). The two `lake build` commands should finish
without errors or warnings, and the last command should end with `README.md: all Lean excerpts
match the sources`.

The Palomar submission package covers the two **relative** theorems. On Linux with
`bubblewrap` installed, check their challenge statements against the public proofs with

```sh
lake build Challenge Solution
lake env lake comparator
```

The challenge contains two intentional `sorry` proofs, one per theorem. The solution imports
the proved declarations from the public library, which builds independently of the challenge.
The comparator checks the statements and their definitions against the solution and replays
the exported proofs with the independent kernel checker. The separate `theorem_wanted`
declarations in `Review` describe the open goals with only the printed assumptions.
[Palomar metadata](formalization.yaml) · [Comparator configuration](comparator.json) · [Challenge](Challenge.lean) · [Solution](Solution.lean)

To ask Lean directly for the hypotheses and the axioms of the two theorems:

```sh
lake env lean --stdin <<'LEAN'
import Diaconu
open Diaconu.Rational

#check simultaneousNonvanishingOfRankZeroDensity
#check simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
#print axioms simultaneousNonvanishingOfRankZeroDensity
#print axioms simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
LEAN
```

Both `#print axioms` commands report `[propext, Classical.choice, Quot.sound]`.

## License

The project’s code and original documentation are licensed under Apache License 2.0. [License](LICENSE)

**Manuscript.** On 7 December 2026, maintainer George-Cătălin Țurcaș confirmed that Adrian
Diaconu authorized both editions of his paper *Goldfeld’s conjecture implies simultaneous
non-vanishing* to be released under the same Apache License 2.0. Under its terms, Palomar may
copy, permanently archive, display and publicly redistribute the PDFs as part of the submitted
repository and its history. The two licensed editions of `paper/paper.pdf` are identified below.

| Edition | SHA-256 |
| --- | --- |
| [Submission manuscript](paper/paper.pdf) | `7ffd673d789d57984931e6956b3f2a46df9b0b7926a605812bedf0273dc8cd96` |
| [Earlier manuscript](https://github.com/georgeturcasubb/twist-nonvanishing-q/blob/38a3c0b24b9c2e45b5d3d7a3d4f91e6622795432/paper/paper.pdf) | `450b7f06e4fab4c3b87fffce7ca4495a6f7fc447cc519acd1fb7149e635a214f` |

## Layout

[Curves, parameters and L-functions](Diaconu/Rational/Goldfeld.lean) are used throughout. The public entry point is [Diaconu.lean](Diaconu.lean). The source files are grouped here in the order a reader encounters them in the paper.

| Part of the argument | Files |
| --- | --- |
| Basic objects and hypotheses | [Goldfeld](Diaconu/Rational/Goldfeld.lean) · [PairDefinitions](Diaconu/Rational/PairDefinitions.lean) · [RankZeroDefinitions](Diaconu/Rational/RankZeroDefinitions.lean) · [UnconditionalDefinitions](Diaconu/Rational/UnconditionalDefinitions.lean) · [IntegerTwist](Diaconu/Rational/IntegerTwist.lean) · [CorankDistribution](Diaconu/Rational/CorankDistribution.lean) · [FamilyInputs](Diaconu/Rational/FamilyInputs.lean) |
| Analytic lemmas | [Analytic](Diaconu/Rational/Analytic.lean) · [FunctionalEquation](Diaconu/Rational/FunctionalEquation.lean) · [LSeriesNonzero](Diaconu/Rational/LSeriesNonzero.lean) · [Rank](Diaconu/Rational/Rank.lean) |
| Twists and geometric invariants | [CoordinateChange](Diaconu/Rational/CoordinateChange.lean) · [GeometricCoordinateChange](Diaconu/Rational/GeometricCoordinateChange.lean) · [ComplexMultiplication](Diaconu/Rational/ComplexMultiplication.lean) · [TwoDivisionField](Diaconu/Rational/TwoDivisionField.lean) · [SquareClass](Diaconu/Rational/SquareClass.lean) · [SquareClassProduct](Diaconu/Rational/SquareClassProduct.lean) · [SignTest](Diaconu/Rational/SignTest.lean) |
| The curve y² = x³ − x | [CongruentNumberCurve](Diaconu/Rational/CongruentNumberCurve.lean) · [CMExample](Diaconu/Rational/CMExample.lean) |
| §3 · Progressions and the square-free sieve | [Progression](Diaconu/Rational/Progression.lean) · [Sieve](Diaconu/Rational/Sieve.lean) · [SieveSum](Diaconu/Rational/SieveSum.lean) · [PositiveDensity](Diaconu/Rational/PositiveDensity.lean) · [FamilyProgression](Diaconu/Rational/FamilyProgression.lean) |
| §§4–5 · Counting and the two main theorems | [Counting](Diaconu/Rational/Counting.lean) · [TwistCount](Diaconu/Rational/TwistCount.lean) · [FamilyCounting](Diaconu/Rational/FamilyCounting.lean) · [DensityComparison](Diaconu/Rational/DensityComparison.lean) · [RankZero](Diaconu/Rational/RankZero.lean) · [Unconditional](Diaconu/Rational/Unconditional.lean) · [CorankEstimate](Diaconu/Rational/CorankEstimate.lean) · [Pair (using both Goldfeld densities)](Diaconu/Rational/Pair.lean) |
| §5 · Finite families and local signs | [FiniteFamily](Diaconu/Rational/FiniteFamily.lean) · [LocalTwists](Diaconu/Rational/LocalTwists.lean) · [SelmerPatterns](Diaconu/Rational/SelmerPatterns.lean) · [DiagonalDensity](Diaconu/Rational/DiagonalDensity.lean) |
| §6.1 · Densities and product arithmetic | [PeriodicCount](Diaconu/Rational/PeriodicCount.lean) · [SquarefreeDensity](Diaconu/Rational/SquarefreeDensity.lean) · [SignedDensity](Diaconu/Rational/SignedDensity.lean) · [PairDensity](Diaconu/Rational/PairDensity.lean) · [ProductArithmetic](Diaconu/Rational/ProductArithmetic.lean) |
| §6.2 · Toric periods | [ToricPeriod](Diaconu/Rational/ToricPeriod.lean) · [ToricLocal](Diaconu/Rational/ToricLocal.lean) · [ToricCuspForm](Diaconu/Rational/ToricCuspForm.lean) · [ToricTransfer](Diaconu/Rational/ToricTransfer.lean) · [Toric](Diaconu/Rational/Toric.lean) |
| §6.3 · Bad reduction, Heegner fields and traces | [BadReduction](Diaconu/Rational/BadReduction.lean) · [HeegnerFamily](Diaconu/Rational/HeegnerFamily.lean) · [HeegnerDensity](Diaconu/Rational/HeegnerDensity.lean) · [HeegnerPoints](Diaconu/Rational/HeegnerPoints.lean) |
| §6.4 · Multiquadratic fields | [MultiquadraticDefinitions](Diaconu/Rational/MultiquadraticDefinitions.lean) · [MultiquadraticFactors](Diaconu/Rational/MultiquadraticFactors.lean) · [Multiquadratic](Diaconu/Rational/Multiquadratic.lean) |
| §6.5 · Triangle tilings | [TilingCurve](Diaconu/Rational/TilingCurve.lean) · [TilingExceptions](Diaconu/Rational/TilingExceptions.lean) · [TilingResidueDensity](Diaconu/Rational/TilingResidueDensity.lean) · [TilingSeven](Diaconu/Rational/TilingSeven.lean) · [TilingNumbers](Diaconu/Rational/TilingNumbers.lean) |
| Statements and checks | [Analytic goal](Review/Pair.lean) · [Geometric goal](Review/Unconditional.lean) · [Analytic theorem display](Review/PairRelative.lean) · [Geometric theorem display](Review/UnconditionalRelative.lean) · [Expanded pair check](Review/PairCheck.lean) · [Finite-family checks](Review/FamilyCheck.lean) · [Axiom checks](Review/Axioms.lean) |

The [review folder](Review) contains the statement comparisons and independent checks. The [README checker](scripts/check_readme.py) compares quoted Lean with its sources. [AGENTS.md](AGENTS.md) records the project workflow and [lake-manifest.json](lake-manifest.json) pins the dependencies.

## Sources

The editions below follow the bibliography in the pinned manuscript.

- **[CKD]** L. Cowland Kellock and V. Dokchitser, *Root numbers and parity phenomena*, Bull. Lond.
  Math. Soc. 55 (2023), 2557–2597, [arXiv:2303.07883](https://arxiv.org/abs/2303.07883).
- **[OA]** OpenAI, *Goldfeld's analytic density conjecture and the 2-converse for elliptic
  curves*, preprint of 7 October 2026, in the repository
  [openai/math](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex).
- **[Mon]** P. Monsky, *Generalizing the Birch–Stephens theorem. I. Modular curves*, Math. Z. 221
  (1996), 415–420.
- **[Smi]** A. Smith (preprint), *The Birch and Swinnerton-Dyer conjecture implies Goldfeld's conjecture*,
  [arXiv:2503.17619](https://arxiv.org/abs/2503.17619v1) (2025).
- **[BT1]** A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier,
  Kolyvagin and Rubin*, Ann. of Math. (2) 203 (2026), 1–13.
  [Journal article](https://doi.org/10.4007/annals.2026.203.1.1) · [arXiv:2506.03465](https://arxiv.org/abs/2506.03465v2)
- **[BT2]** Preprint. A. Burungale and Y. Tian, *A rank-zero 2-converse to the Gross–Zagier and Kolyvagin
  theorem for elliptic curves with abelian two-division field*,
  [arXiv:2611.11566](https://arxiv.org/abs/2611.11566v1) (2026).

- **[AP]** U. K. Anandavardhanan and D. Prasad, *A local–global question in automorphic forms*, Compositio Math. 149 (2013), 959–995. [Paper](https://doi.org/10.1112/S0010437X12000772)
- **[BCDT]** C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over ℚ: wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), 843–939.
- **[CST]** L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number Theory 8 (2014), 2523–2572. [Paper](https://doi.org/10.2140/ant.2014.8.2523)
- **[DEW]** V. Dokchitser, R. Evans and H. Wiersema, *On a BSD-type formula for L-values of Artin twists of elliptic curves*, J. Reine Angew. Math. 773 (2021), 199–230. [Paper](https://doi.org/10.1515/crelle-2020-0036)
- **[FLPT]** K. Feng, Q. Liu, J. Pan and Y. Tian, *Quadratic twists of tiling number elliptic curves*, preprint (2024). [arXiv:2405.11132](https://arxiv.org/abs/2405.11132)
- **[GZ]** B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320.
- **[Kol]** V. A. Kolyvagin, *Finiteness of E(ℚ) and SH(E,ℚ) for a subclass of Weil curves*, Izv. Akad. Nauk SSSR Ser. Mat. 52 (1988), 522–540. English translation, Math. USSR-Izv. 32 (1989), 523–541.
- **[Kol2]** V. A. Kolyvagin, *On the Mordell–Weil and Shafarevich–Tate groups for Weil elliptic curves*, Math. USSR-Izv. 33 (1989), 473–499. [Paper](https://doi.org/10.1070/IM1989v033n03ABEH000853)
- **[Lac]** M. Laczkovich, *Rational points of some elliptic curves related to the tilings of the equilateral triangle*, Discrete Comput. Geom. 64 (2020), 985–994. [Paper](https://doi.org/10.1007/s00454-019-00143-5)
- **[Wal1]** J.-L. Waldspurger, *Sur les valeurs de certaines fonctions L automorphes en leur centre de symétrie*, Compositio Math. 54 (1985), 173–242.
- **[YZZ]** X. Yuan, S.-W. Zhang and W. Zhang, *The Gross–Zagier formula on Shimura curves*, Ann. of Math. Stud. 184, Princeton University Press, 2013.

The companion paper over function fields has a separate formalization.

## How this was made

The Lean development was written with OpenAI's GPT, working as a Codex agent with the
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
collection of Scott Armstrong, under the supervision of [George Turcas](https://georgeturcasubb.github.io).
The statements of the two theorems were written first and compared with the manuscript before
their proofs were started.
An independent review with Anthropic’s Claude checked the statements and finished proofs,
recompiled every module from source outside the build cache, and verified the axioms. The record of these checks is in [`Review/README.md`](Review/README.md).

If something on this page is unclear, or a statement does not say what you expected it to say,
we would like to know.
