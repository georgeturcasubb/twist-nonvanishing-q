# Review of the rational-twists formalization

The public Lean proofs of Theorems 1.2.2 and 1.2.3 use explicit versions of results quoted
in Adrian Diaconu's *Goldfeld's conjecture implies simultaneous non-vanishing*. Two
separate declarations in this folder record the goals with only the printed hypotheses.
They use `theorem_wanted`. The expanded hypotheses, exact conclusions and proof steps of the
public theorems are compared with the submission manuscript in the two accompanying audits.
[Theorem 1.2.2](Pair.md) · [Theorem 1.2.3](Unconditional.md)

## Pinned sources

Adrian Diaconu’s [paper (PDF)](../paper/paper.pdf) is a byte-for-byte copy of the supplied
`rational-twists-submission.pdf`. The corresponding TeX is kept locally. These fingerprints identify
the editions used in the review.

| File | SHA-256 |
| --- | --- |
| `rational-twists-submission.tex` | `8704f98eece9e52cf1f71937497ce199b6e6da2ddd1fb4fe7f423f6a6efe0541` |
| `rational-twists-submission.pdf` | `7ffd673d789d57984931e6956b3f2a46df9b0b7926a605812bedf0273dc8cd96` |

The supplied PDF displays Theorems 1.2.2 and 1.2.3 on page 3. Their TeX labels are
`thm:goldfeld` and `thm:uncond`. Lines 96–105 and 170–176 give the counting and density
conventions, lines 185–200 the twist and functional equation, lines 205–212 the periodicity
and sign balance, and lines 217–230 the three Selmer inputs.

The submission revision retains the statements and proofs of the numbered theorems, lemmas,
propositions and corollaries from the 4 December review. In §1.3.1 the application summary now
specifies the degree greater than one already required in Corollary 6.4.1 and in Lean.
Section 6.5.1 makes the denominator of the cited FLPT density explicit. Section 6.5.3
distinguishes the rank-zero converse in Corollary 6.5.2(i) from the additional rank-one
density hypothesis in part (iii). [Multiquadratic theorem](../Diaconu/Rational/Multiquadratic.lean) · [Tiling theorem](../Diaconu/Rational/TilingNumbers.lean)

The initial local TeX had SHA-256
`b93cf189c4b940017a798c7f82c9a41cdcc3f356cc034812c9c5f59ba2e9a717` and the earlier
PDF had `5beb3792a1d1e60879946dfc2d8033ab54c7c7ff6e88ec178169575bb98fe109`. In that
edition the pair results were Theorems 1.1.5 and 1.1.6. The earlier review also pinned the
October 7 introduction of the OpenAI preprint, SHA-256
`adf4b79dafca784ddc4f114e94a69def81aae36d1dfba0aa98cf9d4f21f1ca7e`. Its statement
contains the two individual rank densities recalled in the submission manuscript's Remark 1.2.4.
[OpenAI, Theorem 1.2, October 7 edition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex)

## Submission manuscript review, 7 December 2026

Independent comparisons found all 14 numbered results and all 13 proof environments
byte-for-byte identical in the two TeX editions. The two main statements were also checked
on page 3 of the supplied PDF. The binder-by-binder audits record the assumptions used by
each Lean proof. [Analytic theorem](Pair.md) · [Geometric theorem](Unconditional.md)

A fresh checkout started with empty project build artifacts and cached dependencies at the
nine revisions in the Lake manifest. All 60 library modules and seven review modules built.
The 53 axiom guards passed. Lean’s kernel replayed every library module, including its
private declarations, against its imports. The README checker matched all 37 Lean displays.

The local Palomar check compared the two relative theorem signatures and their definitions.
Lean and NanoDa accepted the solution, and a separate con-ron replay accepted all 62,357
declarations in the proof export. This check ran on macOS with Comparator’s Linux-specific
process sandbox disabled. Palomar runs its own verification after submission.
[Challenge](../Challenge.lean) · [Solution](../Solution.lean) · [Comparator configuration](../comparator.json) · [Formalization metadata](../formalization.yaml)

## The checks in this folder

| Files | What they check |
| --- | --- |
| [Pair](Pair.lean) and [Unconditional](Unconditional.lean) | The two open goals record exactly the hypotheses printed in the manuscript. |
| [PairRelative](PairRelative.lean) and [UnconditionalRelative](UnconditionalRelative.lean) | Each applies the public proof at the type displayed in the main README. |
| [PairCheck](PairCheck.lean) | Expands the signed period, the common positive-sign family and the continued central product, and applies Theorem 1.2.2 with the new rank-zero, modularity and sign-balance inputs. |
| [FamilyCheck](FamilyCheck.lean) | Checks a purely analytic instance of Corollary 5.2.1 and obtains the one-curve exceptional estimates using only the CM or only the abelian converse for the twists of that curve. |
| [Axioms](Axioms.lean) | Lean reports the kernel axioms used by the named results. The expected lists are enforced by message guards. |

## Extensions and applications in the submission manuscript

**§5.1, lines 320–329.** The proof of the two theorems uses the union of the positive-sign
central-zero sets. For the reverse implication in Remark 5.1.1, the diagonal pair recovers
the rank-zero half-density. The finite-family generalization below allows repeated and
isogenous curves. [Pair proof](../Diaconu/Rational/RankZero.lean) · [Converse](../Diaconu/Rational/DiagonalDensity.lean)

**§§5.2–5.4, lines 332–390.** A fixed finite family shares one square-free seed. On each
positive-sign coordinate independently one may use CM, abelian two-division field, or
rank-zero density one half. A geometric branch takes parity for the twists of that curve, its own Smith distribution, and only its applicable converse. The analytic branch takes the density, sign balance and functional equation. On a negative-sign coordinate Proposition 5.4.1 instead
requires rank-one density one half. The limit is relative to the parameters realizing
the complete prescribed sign pattern. Prescribed places compare the quotient with
a square in the actual real or p-adic field, including at the prime two and primes
dividing the seed. Hensel's lemma and positive real square roots justify the enlarged
progression. The empty set of places gives the unrestricted family.
In Remark 5.4.2 (line 390), full parity in (S1) and the separate (S2) distributions
give Selmer corank zero at every positive sign and one at every negative sign for
almost every parameter in the realized class. This conclusion applies to arbitrary curves.
[Family theorems](../Diaconu/Rational/FiniteFamily.lean) · [Local squares](../Diaconu/Rational/LocalTwists.lean) · [Progressions](../Diaconu/Rational/FamilyProgression.lean) · [Selmer coranks](../Diaconu/Rational/SelmerPatterns.lean)

**§6.1, lines 397–416.** For every pair the simultaneous-positive twists have a density
among all signed square-free parameters. Both signs of the integer are counted even when
the compatible family is empty. The proof sums the densities excluded at successive prime
squares, with the contribution at each prime bounded by its inverse square. With any of
the three alternatives on each curve the non-vanishing fraction has the same limit.
The diagonal density is one half and a pair with incompatible signs gives zero.
For the product surface in §6.1.2, its central value is represented by the product of
the two continued curve values. Whenever this is nonzero, Kolyvagin on the two
factors gives finiteness of both the rational point group and the Tate–Shafarevich
classes of the product. The latter are pairs of continuous Galois one-cocycles on
geometric elliptic-curve points, locally coboundaries at the real place and every
finite prime, modulo global coboundaries. Local coboundaries use points over the
algebraic closure of the completion. [Density theorem](../Diaconu/Rational/PairDensity.lean) · [Square-free sieve](../Diaconu/Rational/SquarefreeDensity.lean) · [Special cases](../Diaconu/Rational/DiagonalDensity.lean) · [Product arithmetic](../Diaconu/Rational/ProductArithmetic.lean)

**§6.2, lines 419–427.** `Toric.apConjecture13ForEllipticPair` supplies infinitely many
simultaneously nonvanishing twists of E and its twist by m, with the local characters of a common
positive-sign seed. It takes only the arithmetic inputs. The packet theorem uses this result
between AP’s sign and local-matching implication, the Waldspurger implication, and AP’s packet
restriction. The last three are hypotheses about specified local and adelic function spaces.
Lean defines both torus quotients and period integrals. The classical realization and the
argument giving the closed packet embedding are documented in the
[review of the toric models](#toric-periods-and-the-classical-objects). [Named elliptic theorem and packet implication](../Diaconu/Rational/Toric.lean) · [Period integrals](../Diaconu/Rational/ToricPeriod.lean)

AP’s Theorem 1.4 (p. 963) and Lemma 10.1 (p. 983) use “inert” for the finite distinguished
place with split quaternion algebra. The proof of Lemma 10.1 invokes Lemma 10.5 (p. 985),
which assumes odd residue characteristic and supercuspidality whenever the quadratic algebra
is a field. Following George’s 3 December ruling, the formal local condition includes ramified
quadratic fields. It is stronger at a specified finite place if “inert” means unramified
and nonsplit. In the elliptic-transfer application over ℚ the real place is available. The split
real representation is discrete series of weight two, and the norm-one group is compact in
the division case. Lean checks the deduction from real square-integrability to the required
existence of a distinguished place. The real representation and its classical identification
are external. [Formal local condition](../Diaconu/Rational/ToricLocal.lean) · [AP, Theorem 1.4](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=6) · [AP, Lemma 10.5 and proof of Lemma 10.1](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=28) · [Humphries, Example 5.2](https://doi.org/10.1017/S1474748024000227) · [Voight, §2.4](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_2)

**§6.3, lines 431–446.** The denominator indexes imaginary quadratic fields by negative
square-free radicands. At each prime of bad reduction for some curve in the family the
radicand must be a local square. Bad reduction is defined on the p-adic minimal model,
and finiteness of the set of such primes is proved from the original coefficients and
discriminant. These are precisely the primes dividing the conductor. The argument
uses their support without requiring the conductor exponents. Dirichlet and the square-free
sieve give infinitely many admissible radicands and a positive linear count. For each curve,
the explicit cited sign identity gives root-number product −1 on its own splitting family.
The common family is contained in each of these, so a curve originally of negative sign
has a positive twist sign there. The density proof works in absolute radicand and absolute
discriminant order. [Bad reduction](../Diaconu/Rational/BadReduction.lean) · [Field family](../Diaconu/Rational/HeegnerFamily.lean) · [Sign and density](../Diaconu/Rational/HeegnerDensity.lean)

For part (ii), the caller supplies the Hilbert class field, a point over it, its trace and a
quadratic height satisfying the Gross–Zagier identity. Lean checks the trace as a sum of Galois
conjugates and proves that a nonzero height forces infinite order. This theorem applies to any
such data. Identifying the given point with the image of a conductor-one Heegner point under
a modular parametrization is external. [Trace and height identity](../Diaconu/Rational/HeegnerPoints.lean)

**§6.4, lines 454–475.** The field is a nontrivial totally real number field given by a
basis of products of independent square roots. The complete splitting condition uses
an embedding in the rational p-adic field at 2 and at every actual bad prime of the curve.
The caller supplies the root-number locality property at those places and Artin
factorization for the number-field Hasse–Weil series. Lean shows that the factors all have
the same sign. The even degree gives positive base-change sign for every twist, and
a negative rational sign gives vanishing order at least the degree. Non-vanishing has
relative density one at the positive rational signs and density one half in the full
signed family. Sign balance and modularity enter the factor and density arguments. The analytic route has no Selmer premise. [Number-field models and hypotheses](../Diaconu/Rational/MultiquadraticDefinitions.lean) · [Factor calculation](../Diaconu/Rational/MultiquadraticFactors.lean) · [Density theorem](../Diaconu/Rational/Multiquadratic.lean)

**§6.5, lines 479–507.** The base curve is the actual equation `y² = x(x−1)(x+3)`.
The counting family here consists of **positive** square-free integers. The square-free
sieve and the Chinese remainder theorem give equal density to the 48 admissible classes
modulo 72, of which 14 map to the five indicated classes modulo 24. This proves their
fraction 7/24. The single class 7 modulo 24 has three admissible lifts and fraction
1/16. In §6.5.1 the signs on that class, parity, the one-curve corank distribution
and the abelian two-division converse give density one for simultaneous non-vanishing
within that class in the usual size ordering. FLPT’s cited density of 0.144394… concerns
odd analytic Tate–Shafarevich orders within the same class. Their size limit fixes the
number of prime factors, which then tends to infinity.
Using the cited root-number table, the two central values are simultaneously
nonzero for almost every parameter in those classes, and at least one vanishes for every
other positive parameter. The geometric predicate uses a dissection of a nondegenerate
equilateral triangle into congruent Euclidean triangles with disjoint interiors. The
cited criterion relating dissections to infinite-order rational points applies above 3,
and those initial parameters make no difference to the limits. The lower density of
non-tiling numbers is at least 7/24 using Kolyvagin. Section 6.5.3 also sketches a direct
argument for this bound from Selmer parity, distribution and the inequality between
Mordell–Weil rank and Selmer corank. Lean follows the proof using Kolyvagin.
Rank-one half-density for this curve
and the rank-one Gross–Zagier–Kolyvagin implication give exact tiling density 17/24.
[Curve and triangles](../Diaconu/Rational/TilingCurve.lean) · [Residue density](../Diaconu/Rational/TilingResidueDensity.lean) · [The progression in §6.5.1](../Diaconu/Rational/TilingSeven.lean) · [Corollary 6.5.2](../Diaconu/Rational/TilingNumbers.lean)

## Independent review of the final-manuscript update, 4 December 2026

Claude reviewed the initial PR revision `98f796b` independently on Linux. All 59 public
and six review modules compiled from clean project sources with warnings treated as errors.
All 42 original axiom guards passed. We reproduced the mutation test on that exact commit. Replacing the proofs of
`sum_Icc_inv_sq_le` and `padic_isSquare_of_modEq_one` with unfinished proofs made 23 guards
report `sorryAx`, including both main theorems and a headline result from each application.
A comparison with `ae9cf39` found three generalized helpers in two earlier proof modules,
covering period realization, counting on a progression and the density lower bound. All six
existing public theorem signatures in those modules were preserved. The manuscript fingerprints matched the supplied TeX and PDF.

We reran the supplied PARI scripts on 4 December. They reproduce the computations below.
They check finite samples of the hypotheses quoted in the manuscript.

| Computation | Result |
| --- | --- |
| Tiling signs for all 915 positive square-free d ≤ 1500 | The simultaneous-positive classes were exactly 1, 2, 3, 7 and 14 modulo 24. The curve has conductor 24. |
| Root-number locality for four curves | All 856 signed square-free parameters of absolute value at most 700 on each curve agreed within each local square class. |
| Heegner sign on six curves | All 2,189 admissible curve–radicand pairs gave sign product −1. |
| Opposite-sign examples in §1.2.6 | The two displayed curves had opposite signs on all 486 parameters tested. The involution check passed on 366 parameters for each of four curves. |
| Seed in §5.3.3 | The twist of y² = x³ − x by 41 gave root number +1 and numerical analytic rank 2. |

The statement review identified redundant Selmer hypotheses, unconnected conductor parameters,
a local-sign package equivalent to the sign identity, and descriptions of Heegner points and
toric periods that overstated the formal constructions. The revised declarations and their
literature inputs are described in the section-by-section audit above. A second comparison
checked each of the analytic, CM and abelian alternatives separately, and checked the use of
the actual primes of bad reduction in both number-field applications.

## Verification of the reviewed revision

We built the final sources with Lean 4.36.0 using an empty project build directory and the
pinned Mathlib dependency cache. All 60 public and seven review modules compiled with
warnings treated as errors. We then replayed every public module in the Lean kernel in a
separate process. The ordinary `lake build` and `lake build Review` also passed.

All 53 guarded axiom checks passed. A transitive census after `import Diaconu` inspected
984 project declarations in the full import environment (693 visible from a Lean
`module` import), including generated declarations. Each used only `propext`,
`Classical.choice` and `Quot.sound`, or a subset. A comment-stripped scan of the 67
sources found no `sorry`, `admit`, `axiom`, `native_decide`, `set_option` or `unsafe`.
The two manuscript-only statements in the review library remain open targets.

The README checker matched both main statements against the compiled review examples,
all 14 displayed extension and application statements against their declaration headers,
and every other Lean excerpt against its source. It also checked the relative file links.
The 4 December checks used the then-current TeX (SHA-256
`e9db2259afd7331e7c7686461515f1ce1ddbaa96fa9953d170052e7e47fc0114`) and PDF
(`450b7f06e4fab4c3b87fffce7ca4495a6f7fc447cc519acd1fb7149e635a214f`).

### Second independent check, 4 December 2026

Claude rechecked commit `d7b7647` against `98f796b`. All 67 modules compiled from clean
sources with warnings treated as errors. All 53 axiom guards and the README checker passed.
In a scratch copy, replacing the proof of the elliptic nonvanishing theorem in §6.2 with
`sorry` caused both its own axiom guard and the final period theorem’s guard to fail.

### Toric periods and the classical objects

Three Codex agents independently compared the Lean definitions with the classical objects in
Adrian Diaconu’s §6.2.1. The choices below give the intended interpretation of the supplied
data. Lean proves the elliptic nonvanishing input and composes the stated implications.

1. **Function spaces and periods.** The classical choice is the smooth cuspidal realization,
   with its smooth moderate-growth topology at infinity and smooth admissible factors at finite
   places. Point evaluation and translation have the continuity required by
   `FunctionRepresentation`. The Lean cuspidality predicate tests rational and central
   invariance and vanishing constant terms. Smoothness and growth belong to the supplied
   realization. The integrals use the norm-one torus modulo its rational points and the full
   idele torus modulo rational points and central ideles. [Grobner–Žunar, Theorems 3.7, 3.15 and 4.31](https://doi.org/10.1007/s00605-024-01965-z) · [AP, Proposition 3.3, p. 967](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=10)
2. **The packet embedding.** A smooth vector with a nonzero norm-one period has a nonzero
   contribution on some irreducible summand of the restriction to SL₁(D). Local restriction
   has finitely many constituents. At almost all finite places the spherical vector lies in
   one constituent, so the smooth restricted tensor product gives finite constituent support
   for the chosen vector. On its selected closed summand, pointwise restriction has closed
   invariant kernel by continuity of evaluation. The period makes restriction nonzero, so
   irreducibility makes it injective. Give the image the topology of the summand. Inverse
   restriction is then the closed equivariant embedding required by `PacketMemberOver`.
   This argument chooses the output model and requires no multiplicity-one assertion.
   [Labesse–Schwermer, Proposition 4.1.3](https://arxiv.org/pdf/1812.03033#page=8) · [Labesse–Schwermer, §5.4](https://arxiv.org/pdf/1812.03033#page=13) · [Grobner–Žunar, Theorem 3.15](https://homepage.univie.ac.at/harald.grobner/papers/SmoothAutomorphicForms.pdf#page=19)
3. **The quaternionic application.** AP state Proposition 3.4 for GL₂ and apply it to
   quaternion units on p. 986. Integration over the two torus quotients gives a nonzero
   norm-one period on a suitable translate of a vector with nonzero twisted full period.
   The preceding summand argument supplies the embedding. At a division place the
   Jacquet–Langlands sign criterion gives the sign change. At a finite split-quaternion
   place the extra sufficient hypotheses cover ramified as well as unramified quadratic
   fields. The real place supplies the discrete-series place for the elliptic application
   over ℚ. These comparisons require no correction to the manuscript.
   [AP, Proposition 3.4](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=11) · [AP, Propositions 10.2–10.4 and Lemma 10.5](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=27) · [AP, end of the proof of Theorem 1.4](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=29) · [Waldspurger, Théorème 2](https://www.numdam.org/item/CM_1985__54_2_173_0/)

## Checks on the earlier manuscript

**30 November 2026. Statement of Theorem 1.1.5.** The first Lean statement was a faithful
translation of the displayed theorem, but its proof could not be completed: Lemma 3.1.1 uses the
periodicity of root numbers, which Mathlib does not have. The hypothesis `RootNumberPeriodicFor`
was added for each curve, in the same style as the density hypothesis. The finished proof was
then recompiled from source and its axioms were inspected.

**30 November and 1 December 2026. Theorem 1.1.6.** The statement was reviewed in the same way.
One-way parity, the distribution over all non-zero integers and the two separate converses were
agreed as hypotheses on a single function `corank`. The proof was recompiled from source. The
transport of complex multiplication along the twist, the example y² = x³ − x and the use of
(S1), (S2), (S3) were read step by step. A comments-only pass over eight proof files, commit
`deb011a`, was confirmed to change no code.

**1 December 2026. Review of the earlier manuscript.** Starting from commit `9593389`:

- All 33 Lean modules were recompiled from source with Lean 4.36.0, outside Lake and its cache,
  with warnings treated as errors. The compiled Mathlib and its dependencies were taken from the
  local build, each at the commit recorded in `lake-manifest.json`, with a clean tree. There was
  no error and no warning.
- `#print axioms` was run on all 106 public declarations of the library. Each depends on
  `propext`, `Classical.choice`, `Quot.sound` or a subset of them.
- A `sorry` was planted in the lemma `sum_Icc_inv_sq_le` of a scratch copy. The compilation then
  fails, and `sorryAx` appears in exactly the declarations that use the lemma, the two main
  theorems included. So both checks see through imported modules.
- The sources contain no `sorry`, no `axiom`, no `native_decide` and no `set_option`. The only
  notations they introduce are local abbreviations, such as `K` for `AlgebraicClosure ℚ`.
- The six cited inputs were compared again with their sources: the pinned OpenAI introduction,
  whose hash was recomputed, and the arXiv versions listed above. For the two papers of Burungale
  and Tian the comparison was made with the abstracts. The twist model, the families counted and
  the directions used agree with the Lean hypotheses.
- The definitions of Mathlib on which the statements rest were read at the pinned commit, in
  particular `WeierstrassCurve.LFunction`, which uses a minimal model and the Euler factors for
  good, split multiplicative, nonsplit multiplicative and additive reduction.

The same revision changed the following.

- Docstrings were expanded in the files that state the theorems and their hypotheses, and every
  helper lemma received a docstring. These edits touch comments only: for each of the 18 edited
  library files the code with comments removed is identical to that of commit `9593389`.
- [`Axioms.lean`](Axioms.lean) and [`PairRelative.lean`](PairRelative.lean) were added, the
  statement in [`UnconditionalRelative.lean`](UnconditionalRelative.lean) was annotated, and
  `scripts/check_readme.py` was added.
- The main README was rewritten, and the notes of this folder were reorganized. Their formulas
  were rewritten so that they render on GitHub.
- Two files that only re-exported library modules, `Goldfeld.lean` and `IntegerTwist.lean`, were
  removed from this folder.

After these changes all modules were recompiled in the same way, again without errors or
warnings, and the axiom check passed.

## Reproducing the current checks

```sh
lake build
lake build Review
python3 scripts/check_readme.py
```

The first command builds the public library. The second checks the review declarations
and axiom guards. The script checks the displayed Lean statements and definitions against
the repository files.
