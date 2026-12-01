# Simultaneous non-vanishing of quadratic twists over ℚ, formalized in Lean 4

This repository is the Lean 4 companion of the manuscript

> A. Diaconu and ChatGPT, *Simultaneous non-vanishing of central values of quadratic twists over
> the rationals* (2026).

Take two elliptic curves E₁ and E₂ over ℚ and twist both by the same square-free integer d. When
one of the two twists has root number −1, its central L-value vanishes. So the product of the two
central values can only be non-zero at a twist where both root numbers are +1. The paper shows
that as soon as one such twist exists, the product is non-zero at almost all of them:

```math
\lim_{X\to\infty}\;
\frac{\#\bigl\{d\in 𝒟^{++}(X)\;:\;L(E_1^{(d)},1)\,L(E_2^{(d)},1)\neq 0\bigr\}}
     {\#\,𝒟^{++}(X)}\;=\;1 .
```

Here 𝒟⁺⁺(X) is the set of square-free integers d, positive or negative, with |d| ≤ X, at which
both twists have root number +1. In particular the product is non-zero for infinitely many d.

- **Theorem 1.1.5** proves this for any two curves, assuming the analytic density theorem that
  OpenAI announced in October 2026.
- **Theorem 1.1.6** proves it without that assumption when each curve has complex multiplication
  or abelian two-division field.

Both theorems are proved here in Lean, **relative to the results that the paper quotes from the
literature**. Root numbers and Selmer groups of elliptic curves, and the theorems about them,
are a long way from being available in Mathlib. So each quoted result enters as an explicit
hypothesis in the statement of the Lean theorem, where it can be read, and no axiom is added.
Everything the paper proves itself is formalized: the progression of twists, the square-free
sieve, the lemma on double zeros, the counting arguments of Sections 4 and 5, and the fact that
twisting preserves complex multiplication and the two-division field.

| | Theorem 1.1.5 | Theorem 1.1.6 |
|---|---|---|
| Hypotheses in the paper | one common twist with both root numbers +1 | the same, and each curve has complex multiplication or abelian two-division field |
| Quoted results, assumed in Lean | the announced density theorem (§1.1.4) and the periodicity of root numbers (§2.2.1) | the periodicity of root numbers (§2.2.1) and the Selmer results (S1), (S2), (S3) of §2.3.1 |
| Conclusion | density one inside 𝒟⁺⁺(X), and infinitely many d | the same |
| Status in Lean | proved, given the quoted results | proved, given the quoted results |
| File | [`Pair.lean`](Diaconu/Rational/Pair.lean) | [`Unconditional.lean`](Diaconu/Rational/Unconditional.lean) |

Section and theorem numbers are those of the manuscript file `rational-twists.tex`. The
manuscript is not part of this repository, so the statements are written out in full below.

## Finding your way

Most readers come with one of these questions.

- *What exactly is proved?* See [The two theorems](#the-two-theorems).
- *What is assumed, and where does each assumption come from?* See
  [What is assumed](#what-is-assumed).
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

### Theorem 1.1.5

**In the paper.** Let E₁, E₂ be elliptic curves over ℚ, and assume the announced density theorem
of §1.1.4 for E₁ and for E₂. Suppose there is a non-zero square-free integer d₀ with
$`w(E_1^{(d_0)})=w(E_2^{(d_0)})=+1`$. Then

```math
\lim_{X\to\infty}\;
\frac{\#\bigl\{d\in 𝒟^{++}(X)\;:\;L(E_1^{(d)},1)\,L(E_2^{(d)},1)\neq 0\bigr\}}
     {\#\,𝒟^{++}(X)}\;=\;1 .
```

In particular the product is non-zero for infinitely many square-free d. The curves E₁ and E₂ may
be equal or isogenous.

**In Lean.** The comments mark which hypotheses are quoted results.

```lean
theorem simultaneousNonvanishingOfGoldfeldOfPeriodicity
    (E₁ E₂ : RationalEllipticCurve)
    -- Assumed: the announced density theorem of §1.1.4, for each curve.
    (h₁ : GoldfeldDensityFor E₁) (h₂ : GoldfeldDensityFor E₂)
    -- Assumed: periodicity of root numbers, §2.2.1, for each curve.
    (hPer₁ : RootNumberPeriodicFor E₁) (hPer₂ : RootNumberPeriodicFor E₂)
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

### Theorem 1.1.6

**In the paper.** Let E₁, E₂ be elliptic curves over ℚ for which a common twist with both root
numbers +1 exists, as in Theorem 1.1.5. Suppose that each of E₁, E₂ has complex multiplication or
has abelian two-division field ℚ(Eᵢ[2]). The two curves may satisfy different alternatives. Then
the conclusion of Theorem 1.1.5 holds, and the announced density theorem is not needed.

The paper calls this theorem unconditional because it does not rely on the announced density
theorem. It still quotes results from the literature. Lean does not know them, so in the formal
statement they are hypotheses.

**In Lean.**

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
    -- Conclusion, as in Theorem 1.1.5: in 𝒟⁺⁺(X) the proportion of twists
    -- with nonzero product tends to 1,
    Tendsto (fun X : ℝ ↦
      let D := positiveSignTwistsUpTo E₁ E₂ X
      ((D.filter (CentralProductNonzero E₁ E₂)).card : ℝ) / D.card)
      atTop (𝓝 (1 : ℝ)) ∧
    -- and the product is nonzero for infinitely many square-free d.
    Set.Infinite {d : TwistParameter | CentralProductNonzero E₁ E₂ d}
```

The two statements above are compiled exactly as displayed, in
[`Review/PairRelative.lean`](Review/PairRelative.lean) and
[`Review/UnconditionalRelative.lean`](Review/UnconditionalRelative.lean), where each is proved by
the public theorem. If a public theorem changes, `lake build Review` fails. If this page stops
showing what those two files contain, `scripts/check_readme.py` fails.

## What is assumed

The paper quotes six results from the literature. The Lean theorems assume them, and none of
them is proved in this repository.

| Quoted result | Hypothesis in Lean | Thm 1.1.5 | Thm 1.1.6 | Source |
|---|---|:-:|:-:|---|
| Periodicity of root numbers (§2.2.1) | `RootNumberPeriodicFor` | yes | yes | [CKD], Theorem 2.13(i). Published. |
| Announced analytic density theorem (§1.1.4) | `GoldfeldDensityFor` | yes | | [OA], Theorem 1.2. Announced, not refereed. |
| Parity (S1) | `hParity` | | yes | [Mon]. Published. |
| Distribution of Selmer coranks (S2) | `CorankDistributionFor` | | yes | [Smi], Theorem 1.1. Preprint. |
| Rank-zero converse for complex multiplication (S3) | `hCMConverse` | | yes | [BT1]. Published. |
| Rank-zero converse for abelian two-division field (S3) | `hAbelianConverse` | | yes | [BT2], Theorem A. Preprint. |

The references are listed under [Sources](#sources). Here is what each result says, and how it is
written in Lean. Throughout, s₂(A) is the ℤ₂-corank of the 2-power Selmer group of an elliptic
curve A over ℚ.

**Periodicity of root numbers (§2.2.1).** Let E be an elliptic curve over ℚ of conductor N. If d
and d′ are square-free integers of the same sign that are congruent modulo 4N², then the twists
of E by d and by d′ have the same root number. No coprimality between d and N is required.
In Lean, `RootNumberPeriodicFor E` asks only that some period P ≥ 1 exists. It is assumed for E₁
and for E₂, in both theorems. It is used once, in Lemma 3.1.1, to pass from the single twist d₀
to a whole progression of twists with both root numbers +1.

**The announced analytic density theorem (§1.1.4).** For every elliptic curve E over ℚ and for
j = 0 and j = 1,

```math
\lim_{X\to\infty}\frac{\#\{d\in 𝒟(X):\ r_{\mathrm{an}}(E^{(d)})=j\}}{\#\,𝒟(X)}=\frac12 ,
```

where $`r_{\mathrm{an}}`$ is the order of vanishing of the L-function at s = 1. This is
Theorem 1.2 of the OpenAI manuscript of 7 October 2026. It is not refereed, and the paper prints
it in red, as a statement it has not verified. In Lean, `GoldfeldDensityFor E` is this statement
for one curve E. It is assumed for E₁ and for E₂ in Theorem 1.1.5 and is not used in
Theorem 1.1.6. The proof needs only its consequence that twists of analytic rank at least two
have density zero, as the paper remarks at the end of §4.2.

**Parity (S1).** For every elliptic curve A over ℚ, the root number of A is $`(-1)^{s_2(A)}`$.
This is a theorem of Monsky. In Lean, `hParity` is the one direction that the proof uses: if A
has root number +1, then the corank of A is even.

**Distribution of Selmer coranks (S2).** For every elliptic curve E over ℚ and for r = 0 and
r = 1,

```math
\lim_{H\to\infty}\frac{\#\{d\in ℤ:\ 0<|d|\le H,\ s_2(E^{(d)})=r\}}{2H}=\frac12 .
```

Here d runs over all non-zero integers, not only the square-free ones. This is Theorem 1.1 of
Smith. In Lean, `CorankDistributionFor corank E` is this statement for one curve E. It is assumed
for E₁ and for E₂.

**Rank-zero converse (S3).** Let A be an elliptic curve over ℚ with s₂(A) = 0. If A has complex
multiplication, then L(A, 1) ≠ 0. If the two-division field ℚ(A[2]) is abelian over ℚ, then
L(A, 1) ≠ 0. These are two theorems of Burungale and Tian. In Lean they are the two hypotheses
`hCMConverse` and `hAbelianConverse`. They are assumed for every curve A, because the proof
applies them to the twists.

Three remarks on how these hypotheses are written.

**The Selmer corank is a parameter.** Mathlib has no Selmer groups of elliptic curves. The Lean
theorem therefore takes a function `corank` from elliptic curves over ℚ to the natural numbers,
and (S1), (S2) and (S3) are hypotheses about that one function. The theorem holds for every
function that satisfies them. Reading `corank A` as s₂(A) turns the hypotheses into the cited
theorems and the conclusion into Theorem 1.1.6.

**The period is only required to exist.** This is all the main theorems need. With the periods
4N₁² and 4N₂² of [CKD], the library also recovers the modulus M = 4|d₀|N₁²N₂² and the constant
1/(8M|d₀|) of the paper, in Lemma 3.1.1 and Corollary 3.3.1.

**Modularity is not a hypothesis.** The paper uses the modularity theorem to know that every
L-function in sight is entire and has a functional equation. In Lean each predicate asks for
exactly the analytic object it speaks about, as explained in
[Reading the statements](#reading-the-statements). For instance, "the twist has root number +1"
includes the existence of the completed L-function. Modularity is part of what makes the
hypotheses true for every curve. It is not needed to state or to prove the two theorems.

The statements with exactly the hypotheses printed in the paper are recorded as open targets, in
[`Review/Pair.lean`](Review/Pair.lean) and [`Review/Unconditional.lean`](Review/Unconditional.lean).
Lean checks that they are well formed and nothing more. Proving them means formalizing the quoted
results.

<details>
<summary>The Lean definitions of the three named hypotheses</summary>

```lean
def RootNumberPeriodicFor (E : RationalEllipticCurve) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∀ d d' : TwistParameter,
    d.val.sign = d'.val.sign → d.val ≡ d'.val [ZMOD (P : ℤ)] →
      (HasPositiveRootNumber (quadraticTwist E d) ↔ HasPositiveRootNumber (quadraticTwist E d'))
```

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

## From the paper to Lean

Each name in the tables links to the file that contains it. All files are in
[`Diaconu/Rational/`](Diaconu/Rational).

### Sections 1 and 2: twists, L-functions and root numbers

| In the paper | In Lean |
|---|---|
| §1.1.1: root number −1 forces L(A, 1) = 0 | [`centralValue_eq_zero_of_negative_sign`](Diaconu/Rational/FunctionalEquation.lean) |
| Theorem 1.1.5 | [the first theorem displayed above](#theorem-115), in [`Pair.lean`](Diaconu/Rational/Pair.lean) |
| Theorem 1.1.6 | [the second theorem displayed above](#theorem-116), in [`Unconditional.lean`](Diaconu/Rational/Unconditional.lean) |
| §1.1.7: opposite root numbers force a zero product | [`centralProduct_eq_zero_of_opposite_signs`](Diaconu/Rational/SignTest.lean) |
| §1.1.7: a common positive twist can be found by a finite computation | [`commonPositiveTwistTest_eq_true_iff`](Diaconu/Rational/SignTest.lean) |
| §1.3: each class of ℚ× modulo squares contains exactly one square-free integer | [`existsUnique_twistParameter`](Diaconu/Rational/SquareClass.lean) |
| §2.1.1: the twist depends only on the class of d modulo squares | [`rationalQuadraticTwist_sq_mul`](Diaconu/Rational/SquareClass.lean) |
| §2.1.1: the twist becomes isomorphic to E over a field containing √d | [`quadraticTwist_baseChange`](Diaconu/Rational/Analytic.lean) |
| §2.1.1: the twist has complex multiplication if and only if E does | [`hasComplexMultiplication_integerQuadraticTwist_iff`](Diaconu/Rational/ComplexMultiplication.lean) |
| §2.1.1: the twist and E have the same two-division field | [`twoDivisionField_integerQuadraticTwist_eq`](Diaconu/Rational/TwoDivisionField.lean) |
| §2.1.1: the two-division field of the twist is abelian if and only if that of E is | [`hasAbelianTwoDivisionField_integerQuadraticTwist_iff`](Diaconu/Rational/TwoDivisionField.lean) |
| §2.1.2: the continuation of the L-series is unique | [`IsHasseWeilLFunction.unique`](Diaconu/Rational/Analytic.lean) |
| §2.1.2: the sign of the functional equation is well defined | [`hasPositiveRootNumber_iff_of_functionalEquation`](Diaconu/Rational/FunctionalEquation.lean) |
| Lemma 2.1.3 | [`exists_hasAnalyticRank_ge_two_of_central_zero`](Diaconu/Rational/Rank.lean) |

None of these takes a quoted result as a hypothesis, except the two theorems. The two statements
about root number −1 take the functional equation itself as a hypothesis, because without the
modularity theorem Lean cannot produce it. The finite test of §1.1.7 takes a period for each
curve and the values of the two root numbers on a finite set.

### Section 3: twists with two prescribed signs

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

### Section 4: the proof of Theorem 1.1.5

| In the paper | In Lean |
|---|---|
| Lemma 4.1.1 | [`tendsto_card_analyticRank_ge_two_div`](Diaconu/Rational/Rank.lean) |
| §4.2, the counting argument | [`simultaneousNonvanishing_of_centralZeros`](Diaconu/Rational/Counting.lean) |
| Remark 4.2.1 | [`simultaneousNonvanishingOfHighRankEstimateOfPeriodicity`](Diaconu/Rational/Rank.lean) |

Lemma 4.1.1 assumes the density theorem for the curve E. The counting argument assumes nothing
from the literature. Its inputs are that, for each curve, the central zeros with root number +1
number o(X), and that 𝒟⁺⁺(X) has at least cX elements. Both main theorems end with it.
Remark 4.2.1 is Theorem 1.1.5 with the density theorem replaced by the estimate of Lemma 4.1.1
for the two curves.

### Section 5: the proof of Theorem 1.1.6

| In the paper | In Lean |
|---|---|
| Equation (5.1) | [`tendsto_card_squarefree_corank_ge_two_div`](Diaconu/Rational/CorankEstimate.lean) |
| Proposition 5.1.1 | [`tendsto_positiveCentralZeros_of_selmerInputs`](Diaconu/Rational/Unconditional.lean) |
| §5.2 | the proof of Theorem 1.1.6 itself, in [`Unconditional.lean`](Diaconu/Rational/Unconditional.lean) |

Equation (5.1) assumes (S2) for the curve E. Proposition 5.1.1 assumes (S1), (S2) for E, and
(S3).

### An example

The curve y² = x³ − x satisfies both geometric hypotheses of Theorem 1.1.6, so neither is empty.
It has complex multiplication: (x, y) ↦ (−x, −iy) is an automorphism that moves the point (1, 0)
to (−1, 0), which no multiplication by an integer does. Its two-division field is ℚ, because the
points of order two have x-coordinates 0, 1 and −1. In Lean these are
[`hasComplexMultiplication_congruentNumberCurve`](Diaconu/Rational/CMExample.lean) and
[`hasAbelianTwoDivisionField_congruentNumberCurve`](Diaconu/Rational/CongruentNumberCurve.lean).

## The proofs and the paper

The formal proofs follow the written ones. A zero of the product in 𝒟⁺⁺(X) is a central zero
with root number +1 for one of the two curves. Such zeros number o(X) for each curve, by the
density theorem in Theorem 1.1.5 and by the Selmer results in Theorem 1.1.6. The progression
d₀m, with m square-free and congruent to 1 modulo M, gives at least cX elements of 𝒟⁺⁺(X).
Dividing the two estimates gives density one.

Lean and the paper part ways in a few places, all on purpose.

1. **Quoted results are hypotheses.** This is the subject of
   [What is assumed](#what-is-assumed). In the paper, Theorem 1.1.5 is conditional on §1.1.4
   only, and periodicity is quoted in the proof of Lemma 3.1.1. In Lean both are hypotheses.
2. **L-functions are described by their properties.** Mathlib has the Dirichlet coefficients of
   the Hasse–Weil L-function but no modularity theorem, hence no analytic continuation. The
   library never assumes that continuations exist. Each statement asks for the one it needs, and
   uniqueness of the continuation makes this harmless.
3. **The root number is a predicate.** `HasPositiveRootNumber` uses a scale N in place of the
   conductor. Comparing two completed functions at a real point x > 2 and at 2 − x shows that
   the sign does not depend on the scale. This needs the L-function not to vanish identically,
   which holds because its Dirichlet series tends to 1 as x tends to infinity
   ([`LSeriesNonzero.lean`](Diaconu/Rational/LSeriesNonzero.lean)).
4. **Lemma 2.1.3 is used in a weaker form.** The proof of Theorem 1.1.5 needs only that a central
   zero with root number +1 has analytic rank neither 0 nor 1. This is
   [`not_hasAnalyticRank_of_central_zero`](Diaconu/Rational/Analytic.lean). The printed statement, analytic rank
   at least two, is proved as well.
5. **The sieve sums over all integers.** In Lemma 3.2.1 the paper removes the multiples of p² for
   the primes p ≤ √Y. Lean removes the multiples of n² for all integers 2 ≤ n ≤ √Y. This removes
   more, and the bound is the same.
6. **Twisting and complex multiplication.** The paper has one sentence: E and its twist are
   isomorphic over the algebraic closure, so they have the same endomorphism ring. Mathlib has no
   isogenies yet, so the library proves what that sentence uses. A change of Weierstrass
   coordinates is an isomorphism of groups. It is a regular map in both directions, also at
   infinity. Conjugating an endomorphism by it gives an endomorphism. This is the content of
   [`CoordinateChange.lean`](Diaconu/Rational/CoordinateChange.lean),
   [`GeometricCoordinateChange.lean`](Diaconu/Rational/GeometricCoordinateChange.lean) and
   [`ComplexMultiplication.lean`](Diaconu/Rational/ComplexMultiplication.lean).
7. **A little more than the paper.** The remark in §1.1.7 that the hypothesis on d₀ can be tested
   by a finite computation is made precise. Given a period for each curve, the library constructs
   a finite set of square-free integers on which it suffices to evaluate the two root numbers.
   The local root numbers themselves are not computed.

Not formalized: the results quoted from the literature, and the statement that the Lean
predicates hold for the classical L-function of every curve, which is the modularity theorem.

## What is trusted

To accept the two theorems as they are displayed above, you need to believe three things.

1. **Lean and Mathlib.** The proofs are checked by Lean's kernel. They depend on the three
   standard axioms `propext`, `Classical.choice` and `Quot.sound` and on nothing else. There is no
   `sorry`, no axiom of our own and no `native_decide`. The file
   [`Review/Axioms.lean`](Review/Axioms.lean) asks Lean for the axioms behind 22 results,
   the two theorems included, and the build fails if the answer changes.
2. **The definitions.** The statements are only as good as the definitions they use. Those of
   Mathlib are the Weierstrass curves, the coefficients `WeierstrassCurve.LFunction` of the
   Hasse–Weil series, the L-series, the order of vanishing, the two-torsion polynomial and abelian
   extensions. Those of this project are the ones listed in
   [Reading the statements](#reading-the-statements). They are short, and they are the part of
   the repository that most deserves a human reader.
3. **The six hypotheses.** Each one should say what its source says.
   [What is assumed](#what-is-assumed) gives the sources, and the notes in
   [`Review/`](Review) compare each hypothesis with the text it comes from.

You do not need to read the proofs to trust them. That is what the kernel is for. The two
declarations marked `theorem_wanted` in [`Review/`](Review) are statements without proofs. Lean
treats them as open goals, and nothing depends on them.

What Lean has not checked is the mathematics of the quoted results, and that the function
`corank` of Theorem 1.1.6 is the Selmer corank.

## Building and checking

You need [Lean 4](https://lean-lang.org/install/) and, for the last step, Python 3.

```sh
lake exe cache get                # download the compiled Mathlib
lake build                        # compile the library
lake build Review                 # axiom check and statement checks
python3 scripts/check_readme.py   # compare this page with the sources
```

The toolchain is `leanprover/lean4:v4.36.0` (see [`lean-toolchain`](lean-toolchain)), and Mathlib
is pinned to the release `v4.36.0` in [`lake-manifest.json`](lake-manifest.json). Once Mathlib is
in place the project compiles in about a minute. The two `lake build` commands should finish
without errors or warnings, and the last command should end with `README.md: all Lean excerpts
match the sources`.

To ask Lean directly for the hypotheses and the axioms of the two theorems:

```sh
lake env lean --stdin <<'LEAN'
import Diaconu
open Diaconu.Rational

#check simultaneousNonvanishingOfGoldfeldOfPeriodicity
#check simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
#print axioms simultaneousNonvanishingOfGoldfeldOfPeriodicity
#print axioms simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
LEAN
```

## Layout

| Path | What is there |
|---|---|
| [`Diaconu.lean`](Diaconu.lean) | the entry point of the library |
| [`Goldfeld.lean`](Diaconu/Rational/Goldfeld.lean), [`PairDefinitions.lean`](Diaconu/Rational/PairDefinitions.lean) | curves, twists, 𝒟(X), the L-function, analytic rank, root number +1, 𝒟⁺⁺(X), and the hypotheses of §1.1.4 and §2.2.1 |
| [`Pair.lean`](Diaconu/Rational/Pair.lean) | Theorem 1.1.5 |
| [`UnconditionalDefinitions.lean`](Diaconu/Rational/UnconditionalDefinitions.lean), [`IntegerTwist.lean`](Diaconu/Rational/IntegerTwist.lean), [`CorankDistribution.lean`](Diaconu/Rational/CorankDistribution.lean) | complex multiplication, abelian two-division field, twists by all integers, and the hypothesis (S2) |
| [`Unconditional.lean`](Diaconu/Rational/Unconditional.lean), [`CorankEstimate.lean`](Diaconu/Rational/CorankEstimate.lean) | Proposition 5.1.1, Theorem 1.1.6 and equation (5.1) |
| [`Analytic.lean`](Diaconu/Rational/Analytic.lean), [`Rank.lean`](Diaconu/Rational/Rank.lean), [`FunctionalEquation.lean`](Diaconu/Rational/FunctionalEquation.lean), [`LSeriesNonzero.lean`](Diaconu/Rational/LSeriesNonzero.lean) | §2.1 and Lemma 4.1.1: uniqueness of the continuation, double zeros, the sign of the functional equation |
| [`Progression.lean`](Diaconu/Rational/Progression.lean), [`Sieve.lean`](Diaconu/Rational/Sieve.lean), [`SieveSum.lean`](Diaconu/Rational/SieveSum.lean), [`PositiveDensity.lean`](Diaconu/Rational/PositiveDensity.lean) | Section 3: the progression of twists, the sieve, positive density |
| [`Counting.lean`](Diaconu/Rational/Counting.lean), [`TwistCount.lean`](Diaconu/Rational/TwistCount.lean) | the counting argument of §4.2 and §5.2 |
| [`CoordinateChange.lean`](Diaconu/Rational/CoordinateChange.lean), [`GeometricCoordinateChange.lean`](Diaconu/Rational/GeometricCoordinateChange.lean), [`ComplexMultiplication.lean`](Diaconu/Rational/ComplexMultiplication.lean), [`TwoDivisionField.lean`](Diaconu/Rational/TwoDivisionField.lean) | §2.1.1: twisting preserves complex multiplication and the two-division field |
| [`SquareClass.lean`](Diaconu/Rational/SquareClass.lean), [`SignTest.lean`](Diaconu/Rational/SignTest.lean) | §1.3 and §1.1.7: square classes and the finite test for a common positive twist |
| [`CongruentNumberCurve.lean`](Diaconu/Rational/CongruentNumberCurve.lean), [`CMExample.lean`](Diaconu/Rational/CMExample.lean) | the example y² = x³ − x |
| [`Review/`](Review) | the statements as printed in the paper, which are open, the statements displayed on this page, the axiom check, and the notes comparing Lean with the paper and with the sources |
| [`scripts/check_readme.py`](scripts/check_readme.py) | checks that the Lean quoted on this page is the Lean in the sources |
| [`AGENTS.md`](AGENTS.md) | working instructions for the coding agents |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | the pinned versions of Lean and Mathlib |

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
The statements of the two theorems were written first and compared with the manuscript before
their proofs were started.
The authors, using Anthropic's Claude, reviewed the statements and the finished proofs
independently, recompiled every module from source outside the build cache, checked the axioms,
and wrote this page. The record of these checks is in [`Review/README.md`](Review/README.md).

If something on this page is unclear, or a statement does not say what you expected it to say,
we would like to know.
