# Theorem 1.1.5 and its cited inputs

The public library proves the pair theorem
relative to §1.1.4 and §2.2.1. Both are explicit per-curve hypotheses.
The source table below pins the editions used for the density statement.
[Checked pair theorem](../Diaconu/Rational/Pair.lean) · [Density hypothesis](../Diaconu/Rational/Goldfeld.lean)

## Pinned sources

| Source | Locator | SHA-256 |
| --- | --- | --- |
| `paper/rational-twists.tex` | Lines 76–96, notation and red paragraph `announced`. Lines 99–107 distinguish the two pair theorems. | `b93cf189c4b940017a798c7f82c9a41cdcc3f356cc034812c9c5f59ba2e9a717` |
| `paper/rational-twists.pdf` | Page 2, §1.1.4 | `5beb3792a1d1e60879946dfc2d8033ab54c7c7ff6e88ec178169575bb98fe109` |
| [OpenAI, Theorem 1.2, October 7 edition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex) | Introduction, display under `thm:main-density`. Hash covers the whole introduction file. | `adf4b79dafca784ddc4f114e94a69def81aae36d1dfba0aa98cf9d4f21f1ca7e` |

## Correspondence with the manuscript

| Lean object | Source meaning |
| --- | --- |
| `E : RationalEllipticCurve` | Every nonsingular rational Weierstrass equation, with no restriction on reduction, torsion, isogenies or CM. |
| `j : Fin 2` | Two separate limits, one for rank zero and one for rank one. |
| `X : ℝ`, `twistsUpTo X` | A real cutoff tending to positive infinity. The finite interval from −⌊X⌋ to ⌊X⌋ counts each signed nonzero square-free integer once, including ±1. The denominator is the full family. |
| `quadraticTwist E d` | A rational change of variables puts the equation in short form with coefficients A and B. The twist has coefficients d²A and d³B. The substitution (x,y) ↦ (dx,d²y) takes the manuscript's dy² = x³ + Ax + B to this model. |
| `HasAnalyticRank W j` | An entire function agrees with the Hasse–Weil Dirichlet series by actual summation on Re(s) > 2 and has zero of order j at s = 1 (order zero includes a nonzero central value). The complex identity theorem makes that continuation unique. This relational definition requires no choice of an unspecified rank function. |

The rational pair theorem uses the single-curve proposition only at its two
curves. For each curve it counts twists satisfying neither the rank-zero nor
the rank-one predicate. The other conclusions in OpenAI's Theorem 1.2 and the
companion mean-rank theorem are outside this input.

## Theorem 1.1.5 over ℚ

The theorem labelled `thm:pair` on page 2 (TeX lines 99–103) assumes §1.1.4
for each of two rational elliptic curves and the existence of a single signed
square-free twist with both root numbers positive. Write $\mathcal D^{++}(X)$
for those common positive-sign twists with $0<|d|\le X$. Adrian's conclusion is

$$
\lim_{X\to\infty}
\frac{\#\{d\in\mathcal D^{++}(X) : L(E_1^{(d)},1)L(E_2^{(d)},1)\ne0\}}
     {\#\mathcal D^{++}(X)}=1.
$$

The product is consequently nonzero for infinitely many square-free $d$.
The two curves may coincide or be isogenous.

| Manuscript clause | Corresponding Lean expression |
| --- | --- |
| Elliptic curves over ℚ (line 100) | `E₁ E₂ : RationalEllipticCurve` |
| §1.1.4 for the first curve (lines 92–99) | `h₁ : GoldfeldDensityFor E₁` |
| §1.1.4 for the second curve (lines 92–99) | `h₂ : GoldfeldDensityFor E₂` |
| A common positive-sign twist (line 100) | `hCommon : ∃ d₀ : TwistParameter, BothRootNumbersPositive E₁ E₂ d₀` |
| Relative density one (line 101) | `Tendsto` of the nonvanishing count divided by the size of `positiveSignTwistsUpTo E₁ E₂ X` |
| Infinitely many twists (line 102) | `Set.Infinite {d : TwistParameter \| CentralProductNonzero E₁ E₂ d}` |

The Lean definitions use the manuscript's arithmetic functional equation
(lines 144–151).
`HasPositiveRootNumber` asks for a positive conductor scale and an entire
completion satisfying $\Lambda(2-s)=\Lambda(s)$. The true conductor supplies
this scale when the sign is positive. For the converse, the sign-comparison
lemma compares two completions at a real $x>2$ with $L(x)\ne0$ and at $2-x$.
Both scale factors are positive on the real axis, so opposite signs would force
$L(x)=0$.
`CentralProductNonzero` uses the product of the two continued values at 1.
[Definitions](../Diaconu/Rational/PairDefinitions.lean) · [Sign comparison](../Diaconu/Rational/FunctionalEquation.lean)

### Periodicity in the proof

Lemma 3.1.1 uses §2.2.1 to transfer the two positive root numbers at $d_0$
to square-free twists of the same sign in a residue class (TeX lines 193–201).
The cited theorem gives the common modulus $4N_E^2$ for the two signs of
the twist parameter, including parameters sharing primes with the conductor.
[Cowland Kellock–Dokchitser, Theorem 2.13(i), p. 7](https://arxiv.org/pdf/2303.07883#page=7)

| Input to the proof of §§3–4 | Binder in `simultaneousNonvanishingOfGoldfeldOfPeriodicity` |
| --- | --- |
| §2.2.1 for the first curve | `hPer₁ : RootNumberPeriodicFor E₁` |
| §2.2.1 for the second curve | `hPer₂ : RootNumberPeriodicFor E₂` |

`RootNumberPeriodicFor E` asks for some positive period. For the progression
$d=d_0m$, take positive square-free $m$ congruent to $1$ modulo $|d_0|P_1P_2$,
where $P_i$ is a period for $E_i$. The factor $|d_0|$ ensures that $m$ is
coprime to $d_0$, so $d_0m$ is square-free.
The functional equation needed for the central-zero argument comes from
`HasPositiveRootNumber`. The rank predicate supplies continuation and central order.

The agreed formalization treats §2.2.1 as a cited input. The declaration
`simultaneousNonvanishingOfGoldfeld` is an open `theorem_wanted` with
the hypotheses as printed. Building the review tree type-checks this
declaration. A Lean proof of
`∀ E : RationalEllipticCurve, RootNumberPeriodicFor E` would discharge the
two periodicity hypotheses of the public theorem. [Manuscript statement](Pair.lean)

The observation in §1.1.7 also gives a finite way to check the common-twist hypothesis. For the least common multiple of the two supplied periods, the program searches each attainable residue class for its first positive square-free representative and includes its negative. For instance, the first square-free integer congruent to 4 modulo 5 is 14. Termination follows from Mathlib's theorem on primes in an arithmetic progression after dividing the modulus and residue by their gcd. Correctness requires the two sign evaluations only on this finite set. [Finite test and opposite-sign vanishing](../Diaconu/Rational/SignTest.lean)

## Proof map

| Manuscript | Corresponding Lean declarations |
| --- | --- |
| Lemma 2.1.3, lines 154–159 | `not_hasAnalyticRank_of_central_zero` excludes analytic ranks zero and one for a positive-sign central zero. [Analytic argument](../Diaconu/Rational/Analytic.lean) |
| Lemma 3.1.1, lines 193–202 | Given the periods $4N_i^2$, `exists_twistParameter_mul_of_conductor_periods` gives the common positive-sign twist $d_0m$ for each permitted multiplier at the printed modulus $4\lvert d_0\rvert N_1^2N_2^2$. Multiplication by $d_0$ is injective. `exists_progression_card_le` gives the counting version used when the periods are supplied existentially. [Progression](../Diaconu/Rational/Progression.lean) |
| Lemma 3.2.1, lines 206–218 | `squarefree_progression_lower_bound` gives $Y/(4M)-\sqrt Y-1$ for $Y\ge1$. It uses `sum_Icc_inv_sq_le` to bound the sum over all integers from $2$ to $\lfloor\sqrt Y\rfloor$. [Sieve](../Diaconu/Rational/Sieve.lean) · [Reciprocal-square sum](../Diaconu/Rational/SieveSum.lean) |
| Corollary 3.3.1, lines 222–229 | `eventually_le_positiveSignTwistsUpTo_of_conductor_periods` gives the eventual lower bound $X/(8M\lvert d_0\rvert)$ with the printed $M$. The pair theorem uses `exists_modulus_eventually_le_positiveSignTwistsUpTo` since any positive linear lower bound suffices. [Positive density](../Diaconu/Rational/PositiveDensity.lean) |
| Lemma 4.1.1, lines 236–242 | `tendsto_exceptional_density` shows that the proportion of twists in neither of the two rank classes tends to zero **among all signed square-free twists**. [Analytic argument](../Diaconu/Rational/Analytic.lean) |
| §4.2, lines 246–252 | `tendsto_positiveCentralZeros_of_goldfeld` bounds the positive-sign central zeros for each curve. The shared `simultaneousNonvanishing_of_centralZeros` uses their sum to bound the product-zero count. The linear lower bound for the common positive-sign family gives relative density one and infinitude. [Counting](../Diaconu/Rational/Counting.lean) · [Pair theorem](../Diaconu/Rational/Pair.lean) |
| Remark after §4.2, lines 254–256 | `simultaneousNonvanishingOfHighRankEstimateOfPeriodicity` takes the two sublinear high-rank counts directly, together with periodicity and the common twist. [Rank.lean](../Diaconu/Rational/Rank.lean) |

The library also proves the two formulations as printed in `Rank.lean`.
Lemma 2.1.3 produces a finite rank at least two. Lemma 4.1.1 divides
the number of twists of rank at least two by $X$. The functional-equation sign comparison
and finiteness of the order of the continued L-series support the interpretation
of the definitions. These three modules are outside the pair theorem's import
chain. [Rank lemmas](../Diaconu/Rational/Rank.lean) · [Sign comparison](../Diaconu/Rational/FunctionalEquation.lean) · [Nontriviality of the L-series](../Diaconu/Rational/LSeriesNonzero.lean)

## Reproducing the checks

`lake build` checks the public proof. `lake build Review.PairCheck` checks a
direct application of that theorem with the signs and product of continued
central values written out. `lake build Review` also elaborates the open
manuscript declarations. [Expanded statement check](PairCheck.lean)

To inspect all axioms used transitively by the public theorem, run the
following in the project environment.

```lean
import Diaconu

#print axioms Diaconu.Rational.simultaneousNonvanishingOfGoldfeldOfPeriodicity
-- propext, Classical.choice, Quot.sound
```
