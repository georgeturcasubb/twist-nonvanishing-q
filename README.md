# Goldfeld’s conjecture implies simultaneous non-vanishing

Lean 4 companion to Adrian Diaconu’s *Goldfeld’s conjecture implies simultaneous non-vanishing*.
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

The Lean proofs are relative to the cited results listed below. Numbering follows the supplied
`rational-twists-final.tex` and PDF. Their fingerprints and the comparison of the two main
statements are recorded in [Review](Review/README.md).

## The two theorems

### Theorem 1.2.2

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
    (hFE₁ : TwistFunctionalEquationsFor E₁) (hFE₂ : TwistFunctionalEquationsFor E₂)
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

The two curves can satisfy different geometric alternatives. Smith’s theorem gives o(X)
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

## What is assumed

| Input | Where it enters |
| --- | --- |
| Rank-zero density (Theorem 1.2.2) | A manuscript hypothesis for each curve in the analytic pair theorem. The announced [OA] theorem supplies this density and the rank-one density used elsewhere. |
| Modularity (§2.1.2) | The analytic proof needs an entire completion with one of the two arithmetic signs for each twist. The geometric pair proof obtains the continuations it needs from its positive-sign witnesses. |
| Root numbers (§2.2.1) | Both pair proofs use signed periodicity [CKD, Thm. 2.13(i)]. The rank-zero argument separately uses positive-sign density 1/2 over **both** signs of d [CKD, Thm. 2.13(ii)]. |
| Parity (S1) | A positive root number implies even Selmer corank [Mon]. |
| Distribution (S2) | Smith counts **all nonzero integers** up to absolute value H. The counts for coranks zero and one, divided by 2H, each tend to 1/2. Lean proves the restriction of the exceptional estimate to square-free d. |
| Rank-zero converses (S3) | For CM curves [BT1] and for curves with abelian two-division field [BT2], Selmer corank zero implies a nonzero central value. |

The Selmer corank is a parameter in Lean. Interpreting it as the arithmetic corank of the
2-power Selmer group gives the cited theorems. For finite families the same global S1–S3
inputs appear together in `SelmerInputs`. The functional equation uses a positive conductor
scale, and the library proves that changing that scale cannot change its sign.
[Selmer inputs](Diaconu/Rational/FamilyInputs.lean) · [Sign comparison](Diaconu/Rational/FunctionalEquation.lean)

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

## From the paper to Lean

| Manuscript | Checked argument |
| --- | --- |
| §§2–3 | The twist and its geometric invariants, sign transport, the square-free sieve and its linear lower bound. [Progression](Diaconu/Rational/Progression.lean) · [Sieve](Diaconu/Rational/Sieve.lean) · [Lower bound](Diaconu/Rational/PositiveDensity.lean) |
| §§4–5.1 | One-curve exceptional sets, their union, and the two pair theorems above. The diagonal pair gives the converse of Remark 5.1.1. [Counting](Diaconu/Rational/Counting.lean) · [Diagonal argument](Diaconu/Rational/DiagonalDensity.lean) |
| Corollary 5.2.1 | Any fixed finite family may mix the CM, abelian two-division and rank-zero-density alternatives. One common seed suffices. Take the empty set of places in the local theorem. [Finite families](Diaconu/Rational/FiniteFamily.lean) |
| Proposition 5.3.1 | Restrict to twists whose quotient by the seed is a square at all the prescribed places. The proof uses real positivity, Hensel at odd primes and the modulus 8 at 2. [Local squares](Diaconu/Rational/LocalTwists.lean) · [Common progression](Diaconu/Rational/FamilyProgression.lean) |
| Proposition 5.4.1 | Almost all members of a realized sign pattern have ranks zero on the plus signs and one on the minus signs, also with local restrictions. A rank-one density hypothesis is needed for each minus sign. Remark 5.4.2 gives the Selmer-corank pattern from S1–S2. [Prescribed ranks](Diaconu/Rational/FiniteFamily.lean) · [Selmer coranks](Diaconu/Rational/SelmerPatterns.lean) |

### Applications

* **Absolute density (§6.1).** The proportion of all signed twists with two nonzero central
  values tends to the density of the common positive signs. The latter limit exists by a
  square-free sieve in residue classes, including when there is no common seed. For twists
  with nonzero product, Kolyvagin’s theorem on the two elliptic curves gives finiteness of both
  the rational point group and the Tate–Shafarevich group of their product. [Pair density](Diaconu/Rational/PairDensity.lean) · [Product arithmetic](Diaconu/Rational/ProductArithmetic.lean)
* **Toric periods (§6.2).** The local-condition theorem supplies a single twist of the elliptic
  transfer and its quadratic twist with both central values nonzero. The specialized Waldspurger
  and packet-restriction results then yield a nonzero norm-one torus period. The adelic
  function spaces and the cited representation-theoretic results are supplied. The transfer
  hypothesis matches the spherical Hecke eigenvalue to the elliptic curve's coefficient
  at all but finitely many primes.
  Following the proof of Anandavardhanan–Prasad, the odd-residue and supercuspidal conditions
  apply at a finite distinguished place where the quadratic algebra is a field and the
  quaternion algebra splits, including ramified quadratic field places.
  [Toric application](Diaconu/Rational/Toric.lean) · [Local hypotheses](Diaconu/Rational/ToricLocal.lean) · [AP, §10](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=26)
* **Heegner points (§6.3).** Negative square-free radicands index the imaginary quadratic fields
  satisfying the conductor splitting conditions. Both the radicand and discriminant orderings
  are checked. The trace argument uses points supplied by the modular construction, local
  sign data and a Gross–Zagier height formula. [Density and signs](Diaconu/Rational/HeegnerDensity.lean) · [Traces](Diaconu/Rational/HeegnerPoints.lean)
* **Multiquadratic fields (§6.4).** For a nontrivial totally real multiquadratic number field
  with the required splitting, every rational twist has positive sign over the field. A
  negative rational sign forces order at least the degree, and the full nonvanishing density
  is 1/2. The proof uses a radical basis, local root-number dependence and Artin factorization
  for the Hasse–Weil function of the base change. [Field data](Diaconu/Rational/MultiquadraticDefinitions.lean) · [Proof](Diaconu/Rational/Multiquadratic.lean)
* **Triangle tilings (§6.5).** The denominator is the set of **positive** square-free integers.
  Fourteen of 48 admissible classes modulo 72 give the five classes of simultaneous positive
  signs modulo 24. This gives density 7/24 for two nonzero values, lower density at least
  7/24 for non-tiling numbers, and tiling density 17/24 under the rank-one density hypothesis.
  The arithmetic deductions use the quoted sign table, tiling criterion and rank theorems.
  [The class 7 modulo 24](Diaconu/Rational/TilingSeven.lean) · [Residue count](Diaconu/Rational/TilingResidueDensity.lean) · [Geometric definition](Diaconu/Rational/TilingCurve.lean) · [Proof](Diaconu/Rational/TilingNumbers.lean)

### An example

The curve y² = x³ − x satisfies both geometric hypotheses of Theorem 1.2.3, so neither is empty.
It has complex multiplication: (x, y) ↦ (−x, −iy) is an automorphism that moves the point (1, 0)
to (−1, 0), which no multiplication by an integer does. Its two-division field is ℚ, because the
points of order two have x-coordinates 0, 1 and −1. In Lean these are
[`hasComplexMultiplication_congruentNumberCurve`](Diaconu/Rational/CMExample.lean) and
[`hasAbelianTwoDivisionField_congruentNumberCurve`](Diaconu/Rational/CongruentNumberCurve.lean).

## Reading the statements

If you have never read Lean, the following is enough for the two theorems and for the tables
below. All names live in the namespace `Diaconu.Rational`.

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
- In Lean a quotient with denominator zero is zero. The ratio in the conclusion is therefore 0
  for the finitely many small X at which 𝒟⁺⁺(X) may be empty. This does not affect the limit.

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


## Building and checking

The repository pins Lean and Mathlib to v4.36.0. On a fresh checkout, install the pinned
toolchain and run the following at the repository root.

```sh
lake exe cache get
lake build
lake build Review
python3 scripts/check_readme.py
```

The review build checks the printed axiom lists. The public proofs use only standard Lean
axioms. The two manuscript targets in Review use `theorem_wanted`; the public library imports
the proved relative declarations. The earlier theorem using the full Goldfeld hypothesis is
still available to existing callers. [Axiom guards](Review/Axioms.lean) · [Earlier pair proof](Diaconu/Rational/Pair.lean)

## Sources

- **[CKD]** L. Cowland Kellock and V. Dokchitser, *Root numbers and parity phenomena*, Bull. Lond.
  Math. Soc. 55 (2023), 2557–2597, [arXiv:2303.07883](https://arxiv.org/abs/2303.07883).
- **[OA]** OpenAI, *Goldfeld's analytic density conjecture and the 2-converse for elliptic
  curves*, preprint of 7 October 2026, in the repository
  [openai/math](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex).
- **[Mon]** P. Monsky, *Generalizing the Birch–Stephens theorem. I. Modular curves*, Math. Z. 221
  (1996), 415–420.
- **[Smi]** A. Smith, *The Birch and Swinnerton-Dyer conjecture implies Goldfeld's conjecture*,
  [arXiv:2503.17619](https://arxiv.org/abs/2503.17619v1) (2025).
- **[BT1]** A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier,
  Kolyvagin and Rubin*, Ann. of Math. (2) 203 (2026), 1–13,
  [arXiv:2506.03465](https://arxiv.org/abs/2506.03465v2).
- **[BT2]** A. Burungale and Y. Tian, *A rank-zero 2-converse to the Gross–Zagier and Kolyvagin
  theorem for elliptic curves with abelian two-division field*,
  [arXiv:2611.11566](https://arxiv.org/abs/2611.11566v1) (2026).

The paper over function fields has a repository of its own,
[twist-nonvanishing-ff](https://github.com/georgeturcasubb/twist-nonvanishing-ff).

## How this was made

The Lean development was written with OpenAI's GPT, working as a Codex agent with the
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
collection of Scott Armstrong, under the supervision of [George Turcas](https://georgeturcasubb.github.io).
The original statements, proofs and README were independently reviewed by the authors using
Anthropic’s Claude. The review record distinguishes those historical checks from the comparison
with Adrian’s revised manuscript. [Review history](Review/README.md)
