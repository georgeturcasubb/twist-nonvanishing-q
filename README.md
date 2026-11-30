# Twist nonvanishing over ℚ

Lean formalization of *Simultaneous non-vanishing of central values of quadratic
twists over the rationals*, a manuscript credited to Adrian Diaconu and ChatGPT.
The [function-field project](https://github.com/georgeturcasubb/twist-nonvanishing-ff)
has its own repository.

## Status

Lean proves the relative form of Theorem 1.1.5 over ℚ. Given one signed
square-free twist with both root numbers positive, the two central values are
simultaneously nonzero for a proportion tending to one among such twists.
Simultaneous nonvanishing occurs for infinitely many twist parameters.
[Theorem and proof](Diaconu/Rational/Pair.lean)

The theorem takes two cited inputs for each curve. §1.1.4 supplies the
rank-zero and rank-one densities. §2.2.1 supplies periodicity of the root
number on signed square-free parameters of each sign. The square-free sieve,
the linear lower bound for the common positive-sign family, and the final
counting argument are proved in Lean. [Source, hypotheses, and proof map](Review/README.md)

The manuscript states Theorem 1.1.5 with §2.2.1 available as background.
That exact statement is an open `theorem_wanted` in the review tree.
[Manuscript target](Review/Pair.lean)

```lean
import Diaconu

#check Diaconu.Rational.simultaneousNonvanishingOfGoldfeldOfPeriodicity
#check Diaconu.Rational.simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs
```

Lean also proves the relative form of Theorem 1.1.6. Each curve may independently
have geometric CM or an abelian two-division field. The proof uses the same
positive-sign lower bound as 1.1.5, with one-way Selmer parity, Smith's corank
distribution, and the two rank-zero converses as explicit inputs. The arithmetic
Selmer corank and these cited theorems remain external. The manuscript statement
is an open target. [Relative proof](Diaconu/Rational/Unconditional.lean) · [Proof map and cited inputs](Review/Unconditional.md) · [Manuscript target](Review/Unconditional.lean)

Both geometric conditions are verified separately for $y^2=x^3-x$.
[CM automorphism](Diaconu/Rational/CMExample.lean) · [Rational two-division field](Diaconu/Rational/CongruentNumberCurve.lean)

## Build

The project pins Lean and mathlib to v4.36.0. With elan installed, run:

```sh
lake exe cache get
lake build
lake build Review
```

`lake build` checks the public proofs. `lake build Review` also type-checks
the open manuscript targets and verifies applications of both relative theorems.
[Expanded 1.1.5 check](Review/PairCheck.lean) · [Exact 1.1.6 signature check](Review/UnconditionalRelative.lean)

Original manuscript files belong in the Git-ignored `paper/` directory.

To install [Scott Armstrong's workflow skills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
in a fresh checkout, use Python 3.10+ and run:

```sh
git clone https://github.com/scottnarmstrong/LeanAutoformalizationSkills.git tools/LeanAutoformalizationSkills
git -C tools/LeanAutoformalizationSkills checkout 1837b95b3d5a9fd8d311367603902ad7fe261adf
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project . --dry-run
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project .
```
