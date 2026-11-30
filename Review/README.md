# Review material

The library in [`Diaconu/Rational/`](../Diaconu/Rational) proves Theorems 1.1.5 and 1.1.6 of the
rational-twists manuscript relative to the results that the manuscript quotes. This folder holds
what a reader needs in order to check that claim: the two theorems exactly as the manuscript
prints them, which remain open, the two statements displayed in the main README, an axiom check,
and notes that compare each Lean hypothesis and definition with the manuscript and with its
source.

Everything here is compiled by `lake build Review`. Nothing in the library depends on this
folder.

## What is in this folder

| File | What it is |
| --- | --- |
| [`Pair.lean`](Pair.lean) | Theorem 1.1.5 with exactly the hypotheses printed in the manuscript. It is an open statement, declared with `theorem_wanted`: Lean checks that it is well formed and records it as a goal. Proving it requires the periodicity of root numbers. |
| [`PairRelative.lean`](PairRelative.lean) | Theorem 1.1.5 as it is displayed in the main README, proved by the public theorem. |
| [`PairCheck.lean`](PairCheck.lean) | The same theorem with the project's predicates written out: the continued L-functions, the plus sign in the functional equation, the signed periodicity, and the nonzero product. |
| [`Unconditional.lean`](Unconditional.lean) | Theorem 1.1.6 with exactly the hypotheses printed in the manuscript. Open, as above. Proving it requires periodicity and the Selmer results (S1), (S2), (S3). |
| [`UnconditionalRelative.lean`](UnconditionalRelative.lean) | Theorem 1.1.6 as it is displayed in the main README, proved by the public theorem. |
| [`Axioms.lean`](Axioms.lean) | Asks Lean for the axioms behind 22 results, the two theorems included. The build fails unless each list is `propext`, `Classical.choice`, `Quot.sound`. |
| [`Pair.md`](Pair.md) | Notes on Theorem 1.1.5: the statement clause by clause, the two cited inputs, and the map from the written proof to Lean, with manuscript line numbers. |
| [`Unconditional.md`](Unconditional.md) | Notes on Theorem 1.1.6: the two geometric definitions, the cited inputs with their sources, and the proof map. |

## Pinned sources

Line numbers in the notes refer to these files. The manuscript is kept locally in the Git-ignored
`paper/` directory.

| Source | Locator | SHA-256 |
| --- | --- | --- |
| `paper/rational-twists.tex` | Lines 76–96, notation and red paragraph `announced`. Lines 99–107, the two pair theorems. | `b93cf189c4b940017a798c7f82c9a41cdcc3f356cc034812c9c5f59ba2e9a717` |
| `paper/rational-twists.pdf` | Page 2, §1.1.4 | `5beb3792a1d1e60879946dfc2d8033ab54c7c7ff6e88ec178169575bb98fe109` |
| [OpenAI, Theorem 1.2, October 7 edition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/build/sections/00-introduction.tex) | Introduction, display under `thm:main-density`. The hash covers the whole introduction file. | `adf4b79dafca784ddc4f114e94a69def81aae36d1dfba0aa98cf9d4f21f1ca7e` |

The other sources are public and are cited by version:
[Cowland Kellock–Dokchitser, Theorem 2.13(i)](https://arxiv.org/pdf/2303.07883v1#page=7),
[Smith, Theorem 1.1 and equation (1.2)](https://arxiv.org/pdf/2503.17619v1#page=2),
[Burungale–Tian, complex multiplication](https://arxiv.org/abs/2506.03465v2) and
[Burungale–Tian, abelian two-division field, Theorem A](https://arxiv.org/abs/2611.11566v1).

## Record of checks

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

**1 December 2026. Final revision.** Starting from commit `9593389`:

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

## Reproducing the checks

```sh
lake exe cache get
lake build
lake build Review
python3 scripts/check_readme.py
```

`lake build` checks the public proofs. `lake build Review` compiles this folder: the axiom
check, the two displayed statements, the expanded statement of Theorem 1.1.5, and the two open
statements. The last command checks that the Lean quoted in the main README is the Lean in the
sources.
