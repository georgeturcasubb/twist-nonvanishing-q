# Theorem 1.2.2 over ℚ

Adrian Diaconu's *Goldfeld's conjecture implies simultaneous non-vanishing* labels Theorem 1.2.2
`thm:goldfeld` in lines 106–110 of `paper/rational-twists-final.tex`. The SHA-256 of the TeX is
`e9db2259afd7331e7c7686461515f1ce1ddbaa96fa9953d170052e7e47fc0114`. The first-page
abstract and the printed statements on page 3 of the supplied PDF agree with the TeX.
[Source pins](README.md#pinned-sources)

For each of two given curves, the theorem assumes that the fraction of all signed
square-free twists having analytic rank zero tends to one half. One common twist
with both signs positive suffices to conclude

```math
\lim_{X\to\infty}
\frac{\#\{d\in 𝒟^{++}(X) : L(E_1^{(d)},1)\,L(E_2^{(d)},1)\ne0\}}
     {\#\,𝒟^{++}(X)}=1 .
```

The product is nonzero for infinitely many square-free parameters. The curves may coincide
or be isogenous. The proof in Lean takes the modular functional equation and two results
on root numbers as explicit inputs. The declaration with just the printed hypotheses is an
open `theorem_wanted` in the review tree.
[Public proof](../Diaconu/Rational/RankZero.lean) · [Displayed statement](PairRelative.lean) · [Manuscript statement](Pair.lean)

## Binders of the public proof

The following rows follow the order of `simultaneousNonvanishingOfRankZeroDensity`.
“Source” denotes a hypothesis of Theorem 1.2.2 and “cited” denotes a result used in its proof.

| Binder | Role | Meaning and source lines |
| --- | --- | --- |
| `E₁` | Curve | Any nonsingular rational Weierstrass equation, lines 96–98 and 107. |
| `E₂` | Curve | Independently chosen on the same carrier, lines 98 and 107. |
| `h₁` | Source | Analytic rank zero has density one half in the full signed family for the first curve, line 107. |
| `h₂` | Source | The same one-curve density for the second curve, line 107. |
| `hPer₁` | Cited | On square-free parameters of each sign, a positive period preserves the first curve's root number, lines 204–207. |
| `hPer₂` | Cited | The second curve has its own period under the same conditions, lines 204–207. |
| `hSign₁` | Cited | The positive-root-number twists of the first curve have density one half among **both signs of the parameter**, lines 207–211. |
| `hSign₂` | Cited | The same positive-root-number density for the second curve, lines 207–211. |
| `hFE₁` | Cited | Every twist of the first curve has an entire continuation and a completed function with the arithmetic functional equation, lines 192–199. |
| `hFE₂` | Cited | The same modularity input for each twist of the second curve, lines 192–199. |
| `hCommon` | Source | One signed nonzero square-free integer gives both signs positive, lines 103, 107 and 130–133. Its central values may vanish. |

The declaration has two curve binders, three source hypotheses and six cited inputs.
For each twist the modularity input supplies a positive integral scale, the two entire
functions and a sign equal to plus or minus one. The completion agrees with the gamma-factor
formula on the half-plane of convergence and satisfies the reflection law on the whole
plane. Periodicity is the consequence of Cowland Kellock–Dokchitser, Theorem 2.13(i), for
some positive period. Their part (ii) supplies the separate half-density assertion. Neither
rank-one density nor a lower bound on the number of common twists is a binder.
[Density and functional-equation definitions](../Diaconu/Rational/RankZeroDefinitions.lean) · [Periodicity](../Diaconu/Rational/PairDefinitions.lean)

## Definitions and proof

- The height is a real cutoff. The underlying integer is nonzero and square-free, of either
  sign, with absolute value at most the cutoff. Both units occur, and 1 is the trivial twist
  (lines 95–104 and 169–175). The quadratic twist is the short Weierstrass model with the
  quadratic and cubic scaling of its two coefficients (lines 184–189).
  [Parameters, models and analytic rank](../Diaconu/Rational/Goldfeld.lean)
- Analytic rank is the order at 1 of an entire continuation of the arithmetic Hasse–Weil
  Dirichlet series. Uniqueness and the characterization of order zero identify the rank-zero
  twists with the twists having nonzero central value. In a negative functional equation
  the value at 1 vanishes. Thus rank zero implies a positive root number (lines 192–199).
  [Functional equation](../Diaconu/Rational/FunctionalEquation.lean) · [Rank-zero characterization](../Diaconu/Rational/RankZero.lean)
- In Lemma 4.1.1 the rank-zero twists form a subset of the positive-sign twists. Their
  counts divided by the full count both tend to one half. Subtraction bounds the
  positive-sign central zeros by a quantity that is little-o of the height (lines 284–296).
  [Single-curve estimate](../Diaconu/Rational/RankZero.lean)
- The common seed gives an injection from a progression of positive square-free multipliers
  into the simultaneous-positive twists. The sieve supplies an eventual positive linear
  lower bound, including when a bad prime divides the seed (lines 234–275).
  [Progression](../Diaconu/Rational/Progression.lean) · [Sieve](../Diaconu/Rational/Sieve.lean) · [Lower bound](../Diaconu/Rational/PositiveDensity.lean)
- The union of two exceptional sets still has little-o size. Dividing by the checked lower
  bound gives the relative limit, and the good count grows without bound (lines 319–323).
  On a diagonal pair, multiplying the relative proportion by the positive-sign proportion
  gives the rank-zero density. This proves the equivalence in Remark 5.1.1 (lines 325–326).
  [Pair argument](../Diaconu/Rational/Counting.lean) · [Diagonal converse](../Diaconu/Rational/DiagonalDensity.lean)

## Earlier version

The preceding manuscript required both rank-zero and rank-one densities. Its proof went via
the rarity of rank at least two. The library retains that implication and its audit at the
earlier revision. The final manuscript mentions the announced density theorem in Remark
1.2.4 as one possible source of its rank-zero premise. [Earlier statement audit](https://github.com/georgeturcasubb/twist-nonvanishing-q/blob/ae9cf39/Review/Pair.md) · [Earlier implication](../Diaconu/Rational/Pair.lean)

## Checks

`lake build Review` checks the displayed relative statement and an independent application with
the counting families and functional equations written out. It also checks the types of the
open statements. The guard for the public proof inspects its axiom dependencies.
[Expanded application](PairCheck.lean) · [Axiom guards](Axioms.lean)
