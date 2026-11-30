# Theorem 1.1.6 over ℚ

Lean proves the relative statement. The manuscript statement remains an open
`theorem_wanted` in the review tree. The pinned source is
`paper/rational-twists.tex`, SHA-256
`b93cf189c4b940017a798c7f82c9a41cdcc3f356cc034812c9c5f59ba2e9a717`,
label `thm:unconditional`, lines 105–107. Its conclusion refers to lines
99–103. [Manuscript statement](Unconditional.lean) · [Relative proof](../Diaconu/Rational/Unconditional.lean) · [Exact-type check](UnconditionalRelative.lean)

## Statement

The two rational elliptic curves share one signed square-free twist with both
root numbers positive. **Each** curve must have geometric CM or an abelian
two-division field over ℚ. For example, the first curve can use CM and the
second can use the abelian-field condition. The relative density inside $\mathcal D^{++}(X)$ tends to one,
and the product of central values is nonzero for infinitely many signed
square-free twist parameters.

* **CM.** Over $\overline{\mathbb Q}$ the projective curve admits an algebraic
  group endomorphism distinct from every multiplication-by-an-integer map.
  The definition expresses regularity in projective coordinates. Around each point,
  including the origin at infinity, homogeneous polynomials of one degree
  represent the map wherever at least one of the three polynomials is nonzero.
  [Sutherland, Lecture 4, Definitions 4.13–4.14 and 4.23](https://math.mit.edu/classes/18.783/2025/LectureNotes4.pdf#page=4)
* **Two-division field.** The definition applies `IsAbelianGalois ℚ` to the splitting
  field of Mathlib's `twoTorsionPolynomial`. Its roots are the x-coordinates
  of the three nonzero geometric two-torsion points. On a general Weierstrass
  equation their y-coordinates are $-(a_1x+a_3)/2$, so those roots generate
  the full field $\mathbb Q(E[2])$. This also covers a cyclic cubic field.
  [Mathlib's two-torsion characterization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean#L732-L745)

## Cited inputs to the relative proof

Write $s_2(A)=\operatorname{corank}_{\mathbb Z_2}\operatorname{Sel}_{2^\infty}(A/\mathbb Q)$.
The relative theorem takes one function `corank : RationalEllipticCurve → ℕ`
as a parameter. Specializing it to $s_2$ gives the intended arithmetic reading
of all three Selmer inputs. The theorem takes periodicity and Smith's
distribution at each base curve. It takes one-way parity and the two rank-zero
converses on rational elliptic curves, so they apply to the twists themselves.
Adrian's printed theorem has only the common twist and the two curve conditions
as hypotheses. [Relative declaration](../Diaconu/Rational/Unconditional.lean)

| Input | Exact use |
| --- | --- |
| Root-number periodicity (§2.2.1) | Supply `RootNumberPeriodicFor` for each curve, as for Theorem 1.1.5. Together with the common twist the checked sieve gives $\#\mathcal D^{++}(X)\ge cX$ eventually for some $c>0$. The period works separately on each sign and allows parameters divisible by bad primes. [Cowland Kellock–Dokchitser, Theorem 2.13(i)](https://arxiv.org/pdf/2303.07883v1#page=7) · [Lean lower bound](../Diaconu/Rational/PositiveDensity.lean) |
| Selmer parity (§2.3.1, S1) | $w(A)=(-1)^{s_2(A)}$ for rational elliptic curves. The binder `hParity` takes the direction used at line 273, `HasPositiveRootNumber A.val → Even (corank A)`. [Smith, equation (1.2), citing Monsky](https://arxiv.org/pdf/2503.17619v1#page=2) · [Dokchitser–Dokchitser, Theorem 4.19](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=28) |
| Corank distribution (§2.3.1, S2) | For each base curve and each $r=0,1$, count **all** integers $d$ with $0<\lvert d\rvert\le H$ and $s_2(E^{(d)})=r$. Divide by $2H$. Each limit is $1/2$. This is an unconditional Selmer result. [Smith, Theorem 1.1](https://arxiv.org/pdf/2503.17619v1#page=2) |
| Rank-zero converse, CM branch (§2.3.1, S3) | For a CM curve $A/\mathbb Q$, $s_2(A)=0$ implies analytic rank zero, hence $L(A,1)\ne0$. Use the rational consequence of Theorem 1.1 at $p=2$. It allows CM by an order and every reduction type at 2. [Burungale–Tian, Theorem 1.1](https://arxiv.org/pdf/2506.03465v2#page=1) |
| Rank-zero converse, abelian branch (§2.3.1, S3) | For $A/\mathbb Q$ with abelian $\mathbb Q(A[2])/\mathbb Q$, $s_2(A)=0$ implies $L(A,1)\ne0$. Apply Theorem A to the twist itself. [Burungale–Tian, Theorem A](https://arxiv.org/pdf/2611.11566v1#page=2) |

Modularity (§2.1.2) identifies the arithmetic root number in these sources with
the sign of the completed Hasse–Weil function. If parity and periodicity are
supplied directly for `HasPositiveRootNumber`, this identification belongs in
the interpretation of those inputs. The pair theorem needs no additional
modularity binder. The project already proves the sign comparison for any
supplied arithmetic functional equation. [Sign comparison](../Diaconu/Rational/FunctionalEquation.lean)

## Proof map

| Manuscript | Checked step |
| --- | --- |
| §2.1.1, geometric CM | A change of Weierstrass coordinates gives an additive equivalence on points. In homogeneous coordinates it and its inverse are regular everywhere. Conjugation preserves regularity and commutes with integer multiplication. Applying this to the short-model change and twist dilation over the algebraic closure proves `hasComplexMultiplication_integerQuadraticTwist_iff`. [Affine point map](../Diaconu/Rational/CoordinateChange.lean) · [Composition of regular maps](../Diaconu/Rational/GeometricCoordinateChange.lean) · [CM transport](../Diaconu/Rational/ComplexMultiplication.lean) |
| §2.1.1, two-division field | Passing to short form translates the roots over ℚ, and twisting scales them by a nonzero integer. The two cubics split over exactly the same extensions. `twoDivisionField_integerQuadraticTwist_eq` identifies the fields they generate inside a common algebraic closure, and `hasAbelianTwoDivisionField_integerQuadraticTwist_iff` gives both directions for abelianity. Proposition 5.1.1 uses only transport from the original curve to its twist. [Two-division fields](../Diaconu/Rational/TwoDivisionField.lean) |
| §5.1, lines 268–271 | Smith's disjoint corank-zero and corank-one classes together have size $2X+o(X)$. All nonzero integer parameters number at most $2X$. Forgetting square-freeness injects the twists of corank at least two into the remaining $o(X)$ integers. [Integer twists](../Diaconu/Rational/IntegerTwist.lean) · [Corank estimate](../Diaconu/Rational/CorankEstimate.lean) |
| Proposition 5.1.1, lines 273–275 | On a positive-sign twist of corank at most one, parity forces corank zero. The applicable converse gives a nonzero continued value at 1. Uniqueness of continuation rules out a central zero for that twist. [Single-curve estimate](../Diaconu/Rational/Unconditional.lean) |
| §5.2 | Each common positive-sign twist with vanishing product belongs to the central-zero set of at least one curve. The sum of those counts is $o(X)$, while the common family has at least $cX$ members. This gives density one and infinitude by the same counting lemma as in §4.2. [Shared counting argument](../Diaconu/Rational/Counting.lean) · [Pair theorem](../Diaconu/Rational/Unconditional.lean) |

For $y^2=x^3-x$, a projective automorphism over the algebraic closure sends
$(1,0)$ to $(-1,0)$. Every integer multiple of $(1,0)$ is itself or the
point at infinity. This single point distinguishes the endomorphism from all
integer multiplications. Its two-torsion cubic also splits over ℚ as
$4x(x-1)(x+1)$. [CM example](../Diaconu/Rational/CMExample.lean) · [Abelian example](../Diaconu/Rational/CongruentNumberCurve.lean)

The checked theorem quantifies over one natural-valued function on rational elliptic
curves. Specializing to the arithmetic Selmer corank and discharging the cited
inputs are the steps still required for the printed theorem. The relative proof
is independent of the analytic density assertion in §1.1.4.

## Reproducing the checks

The original reviewed proofs are at commit `a23da6c`. To inspect the subsequent comments-only pass over the eight proof files, run `git diff a23da6c deb011a -- Diaconu/Rational`. The two-division-field equality was added separately.

`lake build` checks the proof and both predicates on the example curve.
`lake build Review.UnconditionalRelative` applies the exported theorem to the
approved signature. The following commands report the transitive axiom dependencies.

```lean
import Diaconu
open Diaconu.Rational

#print axioms simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
#print axioms hasComplexMultiplication_congruentNumberCurve
#print axioms hasAbelianTwoDivisionField_congruentNumberCurve
-- Each reports propext, Classical.choice, and Quot.sound.
```
