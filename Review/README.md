# Review of the rational-twists formalization

The public Lean proofs of Theorems 1.2.2 and 1.2.3 use explicit versions of results quoted
in Adrian Diaconu's *Goldfeld's conjecture implies simultaneous non-vanishing*. Two
separate declarations in this folder record the goals with only the printed hypotheses.
They use `theorem_wanted`. The expanded hypotheses, exact conclusions and proof steps of the
public theorems are compared with the final TeX in the two accompanying audits.
[Theorem 1.2.2](Pair.md) · [Theorem 1.2.3](Unconditional.md)

## Pinned sources

The final manuscripts are in the local `paper/` directory, excluded from Git. These pins
identify the editions used for the current review.

| File | SHA-256 |
| --- | --- |
| `rational-twists-final.tex` | `e9db2259afd7331e7c7686461515f1ce1ddbaa96fa9953d170052e7e47fc0114` |
| `rational-twists-final.pdf` | `450b7f06e4fab4c3b87fffce7ca4495a6f7fc447cc519acd1fb7149e635a214f` |

The supplied PDF displays Theorems 1.2.2 and 1.2.3 on page 3. Their TeX labels are
`thm:goldfeld` and `thm:uncond`. Lines 95–104 and 169–175 give the counting and density
conventions, lines 184–199 the twist and functional equation, lines 204–211 the periodicity
and sign balance, and lines 216–229 the three Selmer inputs.

The earlier local TeX had SHA-256
`b93cf189c4b940017a798c7f82c9a41cdcc3f356cc034812c9c5f59ba2e9a717` and the earlier
PDF had `5beb3792a1d1e60879946dfc2d8033ab54c7c7ff6e88ec178169575bb98fe109`. In that
edition the pair results were Theorems 1.1.5 and 1.1.6. The earlier review also pinned the
October 7 introduction of the OpenAI preprint, SHA-256
`adf4b79dafca784ddc4f114e94a69def81aae36d1dfba0aa98cf9d4f21f1ca7e`. Its statement
contains the two individual rank densities recalled in the final manuscript's Remark 1.2.4.
[OpenAI, Theorem 1.2, October 7 edition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex)

## The checks in this folder

| Files | What they check |
| --- | --- |
| [Pair](Pair.lean) and [Unconditional](Unconditional.lean) | The two open goals record exactly the hypotheses printed in the manuscript. |
| [PairRelative](PairRelative.lean) and [UnconditionalRelative](UnconditionalRelative.lean) | Each applies the public proof at the type displayed in the main README. |
| [PairCheck](PairCheck.lean) | Expands the signed period, the common positive-sign family and the continued central product, and applies Theorem 1.2.2 with the new rank-zero, modularity and sign-balance inputs. |
| [Axioms](Axioms.lean) | Lean reports the kernel axioms used by the named results. The expected lists are enforced by message guards. |

## Extensions and applications in the final manuscript

**§5.1, lines 319–328.** The proof of the two theorems uses the union of the positive-sign
central-zero sets. For the reverse implication in Remark 5.1.1, the diagonal pair recovers
the rank-zero half-density. The finite-family generalization below allows repeated and
isogenous curves. [Pair proof](../Diaconu/Rational/RankZero.lean) · [Converse](../Diaconu/Rational/DiagonalDensity.lean)

**§§5.2–5.4, lines 331–389.** A fixed finite family shares one square-free seed. On each
positive-sign coordinate independently one may use CM, abelian two-division field, or
rank-zero density one half. On a negative-sign coordinate Proposition 5.4.1 instead
requires rank-one density one half. The limit is relative to the parameters realizing
the complete prescribed sign pattern. Prescribed places compare the quotient with
a square in the actual real or p-adic field, including at the prime two and primes
dividing the seed. Hensel's lemma and positive real square roots justify the enlarged
progression. The empty set of places gives the unrestricted family.
In Remark 5.4.2 (line 389), full parity in (S1) and the separate (S2) distributions
give Selmer corank zero at every positive sign and one at every negative sign for
almost every parameter in the realized class. This conclusion applies to arbitrary curves.
[Family theorems](../Diaconu/Rational/FiniteFamily.lean) · [Local squares](../Diaconu/Rational/LocalTwists.lean) · [Progressions](../Diaconu/Rational/FamilyProgression.lean) · [Selmer coranks](../Diaconu/Rational/SelmerPatterns.lean)

**§6.1, lines 396–415.** For every pair the simultaneous-positive twists have a density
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

**§6.2, lines 418–426.** The proof takes the curve and its twist by the quadratic
subfield as the two factors. It assumes local distinction everywhere and a
square-integrable component at one place. At a finite place where the quadratic
algebra is a field and the quaternion algebra is split, the hypothesis also requires
odd residue characteristic and supercuspidality. George confirmed that “inert” in
line 425 is to be read as a field extension here, including a ramified quadratic
extension. This follows the local condition in Anandavardhanan–Prasad, Lemma 10.5
(p. 985), used in the proof of their Lemma 10.1. The specialized AP sign lemma gives
a seed and a finite set of places. Proposition 5.3.1 actually supplies a common
non-vanishing twist with the required local characters. The specialized Waldspurger
input yields a nonzero full toric integral. A separate AP restriction input yields
a constituent with nonzero integral over the adelic norm-one torus modulo its
rational points. The proof uses each of these implications. The local and global
function-space realizations, their compatibility, the elliptic
Jacquet–Langlands transfer and the cited representation-theoretic results are
external. The transfer hypothesis matches the spherical Hecke eigenvalue with the
elliptic curve's coefficient at all but finitely many primes. The period predicates use the embedded quadratic algebra,
quaternion algebra, adelic quotients and integrals.
[Lean composition](../Diaconu/Rational/Toric.lean) · [Local hypotheses](../Diaconu/Rational/ToricLocal.lean) · [Integrals](../Diaconu/Rational/ToricPeriod.lean) · [Anandavardhanan–Prasad, published §10, pp. 983–986](https://www.math.iitb.ac.in/~dprasad/comp2013.pdf#page=26)

**§6.3, lines 430–445.** The denominator indexes imaginary quadratic fields by their
unique negative square-free radicands. At each prime dividing a conductor the radicand
must be a local square. Dirichlet and the square-free sieve give infinitely many such
radicands and a positive linear count. The sign computation takes as inputs the
base-change sign product and equality of the local signs at split primes. The proof
counts simultaneous non-vanishing in both orderings, by absolute radicand and by absolute
discriminant. For curves of analytic rank one, the height formula and the nonzero derivative
imply that the specified trace points have infinite order. The Lean trace is a sum of
Galois conjugates in an actual elliptic-curve group. The caller supplies the Hilbert class
field, the image of the conductor-one Heegner point under the chosen modular parametrization,
its descended trace, and the Gross–Zagier height formula. The construction of the
parametrization and its evaluation are external inputs.
[Field family](../Diaconu/Rational/HeegnerFamily.lean) · [Density and local signs](../Diaconu/Rational/HeegnerDensity.lean) · [Traces](../Diaconu/Rational/HeegnerPoints.lean)

**§6.4, lines 453–474.** The field is a nontrivial totally real number field given by a
basis of products of independent square roots. The complete splitting condition uses
an embedding in the rational p-adic field at each prime dividing twice the conductor.
The caller supplies the root-number locality property for the conductor and Artin
factorization for the number-field Hasse–Weil series. Lean shows that the factors all have
the same sign. The even degree gives positive base-change sign for every twist, and
a negative rational sign gives vanishing order at least the degree. Non-vanishing has
relative density one at the positive rational signs and density one half in the full
signed family. The sign balance, modularity and Selmer inputs are the one-curve
inputs described above. [Number-field models and hypotheses](../Diaconu/Rational/MultiquadraticDefinitions.lean) · [Factor calculation](../Diaconu/Rational/MultiquadraticFactors.lean) · [Density theorem](../Diaconu/Rational/Multiquadratic.lean)

**§6.5, lines 478–502.** The base curve is the actual equation `y² = x(x−1)(x+3)`.
The counting family here consists of **positive** square-free integers. The square-free
sieve and the Chinese remainder theorem give equal density to the 48 admissible classes
modulo 72, of which 14 map to the five indicated classes modulo 24. This proves their
fraction 7/24. The single class 7 modulo 24 has three admissible lifts and fraction
1/16. In §6.5.1 the signs on that class, parity, the one-curve corank distribution
and the abelian two-division converse give density one for simultaneous non-vanishing
within that class in the usual size ordering. The comparison to the cited FLPT result
uses a different iterated limit that fixes the number of prime factors first.
Using the cited root-number table, the two central values are simultaneously
nonzero for almost every parameter in those classes, and at least one vanishes for every
other positive parameter. The geometric predicate uses a dissection of a nondegenerate
equilateral triangle into congruent Euclidean triangles with disjoint interiors. The
cited criterion relating dissections to infinite-order rational points applies above 3,
and those initial parameters make no difference to the limits. The lower density of
non-tiling numbers is at least 7/24 using Kolyvagin. Rank-one half-density for this curve
and the rank-one Gross–Zagier–Kolyvagin implication give exact tiling density 17/24.
[Curve and triangles](../Diaconu/Rational/TilingCurve.lean) · [Residue density](../Diaconu/Rational/TilingResidueDensity.lean) · [The progression in §6.5.1](../Diaconu/Rational/TilingSeven.lean) · [Corollary 6.5.2](../Diaconu/Rational/TilingNumbers.lean)

## Verification of the final manuscript update

The public library and all six review modules were rebuilt from source with an empty
project build directory and the pinned dependency cache. The build produced no warnings.
Lean's kernel replayed the compiled declarations in all 59 public modules. The stock
all-modules replay crashed during import on this machine, so each module was verified in
its own process with the `replayFromImports` routine from Lean 4.36.0's `LeanChecker` module.
The [42 axiom guards](Axioms.lean) passed. An additional check using Lean's
`collectAxioms` examined all 960 declarations visible from `import Diaconu`, including
generated declarations. Their transitive dependencies use only `propext`,
`Classical.choice` and `Quot.sound`, or a subset of those axioms.
The two `theorem_wanted` declarations occur only in the review library.
The README check matched both theorem displays, all 14 Lean excerpts and all 36 links.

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
