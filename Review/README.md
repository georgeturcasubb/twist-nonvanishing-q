# Review of the announced density statement

**Status on 30 November 2026.** The proposed [Lean declaration](Goldfeld.lean)
has been typechecked and independently compared with both sources. Approval of
the translation is pending. The public library does not import it. OpenAI's
release catalogue lists manuscripts for result 006. We located no released
Lean proof of this analytic density assertion. [OpenAI release catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md)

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
curves. Its proof reduces the exceptional set to twists of analytic rank at
least two (§4). The other conclusions in OpenAI's Theorem 1.2 and the
companion mean-rank theorem are outside this input.
