# Simultaneous nonvanishing of quadratic twists over ℚ

Lean 4 companion to *Simultaneous non-vanishing of central values of quadratic twists over the rationals*, a manuscript by Adrian Diaconu and ChatGPT.

Take two elliptic curves over ℚ and twist them both by the same signed square-free integer $d$. A negative root number forces the corresponding central value to vanish. What happens when **both** root numbers are positive? Under the announced analytic density theorem, one such twist suffices to show that almost every twist with those signs has **both central values nonzero**. For curves with complex multiplication or abelian two-division field, the paper obtains the same result from Selmer theory.

More precisely, let $\mathcal D^{++}(X)$ consist of the nonzero square-free integers $|d|\le X$ for which both twists have root number $+1$. The conclusion of both main theorems is

$$
\lim_{X\to\infty}
\frac{\#\{d\in\mathcal D^{++}(X)\mid L(E_1^{(d)},1)\,L(E_2^{(d)},1)\ne0\}}
     {\#\mathcal D^{++}(X)}=1.
$$

In particular, infinitely many $d$ work. The two curves may coincide or be isogenous. The parameters $1$ and $-1$ are eligible, and each enters the denominator exactly when it gives both curves positive root number.

## What Lean proves

| Result | Scope of the checked proof | Lean declaration |
| --- | --- | --- |
| Theorem 1.1.5 | Any two rational elliptic curves. Supply the announced rank-zero and rank-one densities for each curve, root-number periodicity for each, and one common positive-sign twist. | [Statement and proof in Pair.lean](Diaconu/Rational/Pair.lean#L27) |
| Theorem 1.1.6 | Each curve independently has complex multiplication (CM) or abelian two-division field. Supply one common positive-sign twist, periodicity and the Selmer results below. This route is independent of the announced analytic densities. | [Statement and proof in Unconditional.lean](Diaconu/Rational/Unconditional.lean#L75) |

Both declarations have complete Lean proofs **relative to the stated inputs**. The paper calls Theorem 1.1.6 unconditional because it invokes results from the literature. Their proofs and the construction of the arithmetic Selmer corank remain external to this library. The statements with exactly the hypotheses printed in the manuscript are open targets in the review tree. [Theorem 1.1.5 target](Review/Pair.lean) · [Theorem 1.1.6 target](Review/Unconditional.lean)

## Which arithmetic results enter?

| Used by | Input | What the proof needs |
| --- | --- | --- |
| Both theorems | Root-number periodicity (§2.2.1) | On square-free parameters of each sign, positivity of the root number depends only on the residue modulo a positive period. The source gives $4N_E^2$. The period also covers twists sharing primes with the conductor. [Cowland Kellock–Dokchitser, Thm. 2.13(i)](https://arxiv.org/pdf/2303.07883v1#page=7) |
| Theorem 1.1.5 | Announced analytic density theorem (§1.1.4) | For each base curve, analytic ranks 0 and 1 each have limiting proportion $1/2$ among **signed square-free twists**. The manuscript explicitly assumes Theorem 1.2 of OpenAI's October 7, 2026 preprint. [Source pin and density predicate](Review/README.md#pinned-sources) |
| Theorem 1.1.6 | Selmer parity (S1) | Positive root number implies even $2^\infty$-Selmer corank for the twisted curve. Only this direction of Monsky's parity theorem is used. [Smith, eq. (1.2)](https://arxiv.org/pdf/2503.17619v1#page=2) |
| Theorem 1.1.6 | Selmer corank distribution (S2) | For each base curve, count **all** integers $0<\lvert d\rvert\le H$ of corank 0 or 1. Each of the two counts divided by $2H$ tends to $1/2$. [Smith, Thm. 1.1 (2025 preprint)](https://arxiv.org/abs/2503.17619v1) |
| Theorem 1.1.6 | The two rank-zero converses (S3) | For a twist with CM or with abelian two-division field, corank zero implies a nonzero central value. Each converse has its own geometric hypothesis. [Burungale–Tian, CM case](https://arxiv.org/abs/2506.03465v2) · [Abelian case (Nov. 2026 preprint)](https://arxiv.org/abs/2611.11566v1) |

The Selmer proof uses the **same** function `corank : RationalEllipticCurve → ℕ` in S1, S2 and S3. Its arithmetic interpretation is $\operatorname{corank}_{\mathbb Z_2}\operatorname{Sel}_{2^\infty}(A/\mathbb Q)$. To recover the printed Theorem 1.1.6 one must construct this function arithmetically and prove the cited facts about it, as well as root-number periodicity. [Exact Lean signature](Review/UnconditionalRelative.lean)

The analytic definitions start from Mathlib's Hasse–Weil Dirichlet series. A continuation must be entire and agree with the series on $\operatorname{Re}(s)>2$. Lean proves uniqueness and compares the sign of a supplied functional equation with the predicate `HasPositiveRootNumber`. Modularity (§2.1.2) supplies the classical continuation and functional equation when interpreting the arithmetic inputs. [Definitions](Diaconu/Rational/PairDefinitions.lean) · [Sign comparison](Diaconu/Rational/FunctionalEquation.lean)

## Reading the paper alongside the proof

Start with §5.2. If the product vanishes at a common positive-sign twist, at least one curve contributes a central zero. The sum of the two single-curve counts is $o(X)$, while the common positive-sign family has at least $cX$ elements for some $c>0$. Dividing the two bounds shows that the proportion of exceptions tends to zero. The two main proofs differ in how they establish the single-curve estimate. [Shared counting proof](Diaconu/Rational/Counting.lean)

| In the manuscript | What to look for in Lean |
| --- | --- |
| §§1.1.2 and 1.3, twist parameters and ranks | Each nonzero rational square class has a unique signed square-free representative. Multiplication by a rational square gives an isomorphic twist over ℚ. `HasAnalyticRank` records the order of the continuation at $s=1$. [Square classes](Diaconu/Rational/SquareClass.lean) · [Twists and rank](Diaconu/Rational/Goldfeld.lean) |
| §1.1.7, testing the common-twist hypothesis | Opposite root numbers force a zero product. Given periods for both curves, Lean constructs finitely many signed square-free representatives. Evaluating both signs on these representatives decides whether a common positive twist exists. The local sign evaluations are supplied separately. [SignTest.lean](Diaconu/Rational/SignTest.lean) |
| §2.1.1, geometry under twisting | Over $\overline{\mathbb Q}$ the coordinate change transports CM endomorphisms by conjugation. The two-division fields are equal inside one algebraic closure, since translating and rescaling the roots over ℚ preserves their splitting field. [CM transport](Diaconu/Rational/ComplexMultiplication.lean) · [Two-division fields](Diaconu/Rational/TwoDivisionField.lean) |
| Lemma 2.1.3 | A positive-sign central zero has finite analytic rank at least two. Symmetry about 1 forces the first nonzero Taylor coefficient to have even index. The continuation tends to 1 far to the right, so it has finite order at the centre. [Rank.lean](Diaconu/Rational/Rank.lean) · [LSeriesNonzero.lean](Diaconu/Rational/LSeriesNonzero.lean) |
| Lemma 3.1.1 | From the common twist $d_0$, take positive square-free $m\equiv1\pmod M$, with $M=4\lvert d_0\rvert N_1^2N_2^2$. The twists $d_0m$ are square-free, have both signs positive, and are distinct. [Progression.lean](Diaconu/Rational/Progression.lean) |
| Lemma 3.2.1 and Corollary 3.3.1 | The sieve counts at least $Y/(4M)-\sqrt Y-1$ multipliers up to $Y$. Taking $Y=X/\lvert d_0\rvert$ gives the eventual lower bound $X/(8M\lvert d_0\rvert)$ for the denominator. [Sieve.lean](Diaconu/Rational/Sieve.lean) · [PositiveDensity.lean](Diaconu/Rational/PositiveDensity.lean) |
| Lemma 4.1.1 and §4.2 | The two disjoint rank classes of density $1/2$ leave only $o(X)$ twists of rank at least two. The final remark is also checked with just this high-rank estimate for each curve. [Rank.lean](Diaconu/Rational/Rank.lean) · [Pair.lean](Diaconu/Rational/Pair.lean) |
| Proposition 5.1.1 and §5.2 | Subtract the integer counts of coranks 0 and 1, then restrict the remainder to square-free twists. Parity and the applicable converse place every positive-sign central zero in that remainder. [Corank estimate](Diaconu/Rational/CorankEstimate.lean) · [Unconditional.lean](Diaconu/Rational/Unconditional.lean) |

**A curve to keep in mind.** On $y^2=x^3-x$, the automorphism $(x,y)\mapsto(-x,-iy)$ takes $(1,0)$ to $(-1,0)$. Every integer multiple of $(1,0)$ is either itself or the point at infinity. This exhibits CM. The same curve has rational two-division field because the three nonzero two-torsion points have $x$-coordinates $0,1,-1$. Lean checks both examples. [CM example](Diaconu/Rational/CMExample.lean) · [Two-torsion example](Diaconu/Rational/CongruentNumberCurve.lean)

## Building and checking

From the repository root, with elan installed, run

```sh
lake exe cache get
lake build
lake build Review
```

Lean and Mathlib are pinned to **v4.36.0**. The default build checks the public library. The separate `Review` target checks applications of both theorems and elaborates the two `theorem_wanted` signatures. Those signatures record open goals. [Library entry point](Diaconu.lean) · [Expanded 1.1.5 check](Review/PairCheck.lean) · [1.1.6 signature check](Review/UnconditionalRelative.lean)

To see the hypotheses and inspect the axioms used transitively, run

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

Each axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The arithmetic inputs appear in the theorem types printed by `#check`.

## Sources and companion project

The numbering follows Adrian's supplied `paper/rational-twists.tex`. The manuscript files are kept locally in the Git-ignored `paper/` directory. The review notes record the TeX and PDF hashes, manuscript line ranges, and the correspondence between the mathematical statements and Lean. The function-field paper has its own private repository. [Source pins and §§1–4](Review/README.md) · [§5 and its references](Review/Unconditional.md) · [Function-field project](https://github.com/georgeturcasubb/twist-nonvanishing-ff)
