# Twist nonvanishing over ℚ

Lean formalization of *Simultaneous non-vanishing of central values of quadratic
twists over the rationals*, a manuscript credited to Adrian Diaconu and ChatGPT.
The [function-field project](https://github.com/georgeturcasubb/twist-nonvanishing-ff)
has its own repository.

## Status

The [first statement for review](Review/Goldfeld.lean) translates the external
input in §1.1.4. For each elliptic curve over ℚ, among all signed square-free
twists ordered by absolute value, the proportions with analytic ranks zero and
one each tend to one half. The Lean file defines this proposition and records
no proof of it. [Source and translation notes](Review/README.md)

The intended statement of Theorem 1.1.5 takes explicit hypotheses
`GoldfeldDensityFor E₁` and `GoldfeldDensityFor E₂`, together with the
manuscript's common positive-sign twist. A future proof of
`GoldfeldAnalyticDensity` could discharge both density hypotheses by
application to the two curves. Theorem 1.1.6 uses the CM or abelian
two-division-field condition on each curve and is independent of this input.
Both pair theorems await formalization.

## Build

The project pins Lean and mathlib to v4.36.0. With elan installed, run:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Review/Goldfeld.lean
```

The last command checks the proposed statement separately from the public
library. Original manuscript files belong in the Git-ignored `paper/` directory.

To install [Scott Armstrong's workflow skills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills)
in a fresh checkout, use Python 3.10+ and run:

```sh
git clone https://github.com/scottnarmstrong/LeanAutoformalizationSkills.git tools/LeanAutoformalizationSkills
git -C tools/LeanAutoformalizationSkills checkout 1837b95b3d5a9fd8d311367603902ad7fe261adf
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project . --dry-run
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project .
```
