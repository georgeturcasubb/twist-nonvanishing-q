# Adrian Diaconu's Lean formalization

The project is ready for the manuscript. To check the library from this
directory, run `lake build`. The project pins Lean and mathlib to v4.32.1.
The exact dependency revisions are in `lake-manifest.json`.

## When the paper arrives

Place Adrian's original PDF, TeX source, or source archive in `paper/`.
Manuscript files in that directory are ignored by Git. Start with one
numbered result whose proof will exercise the definitions the paper needs.

In a Codex chat opened in this project, use this prompt (adding the filename
and theorem label if known).

> $lean-workflow Read the manuscript in paper/ and record its version and
> SHA-256. Identify the main result and suggest a small first lemma. Trace its
> notation and standing assumptions to the source, check what mathlib already
> provides, and show me the complete proposed Lean declaration for review.

## Reproduce the setup on another machine

With Git, elan and Python 3.10+ installed, run these commands from a checkout
of this project. The submodule records the exact skills revision. Its installer
creates local links to all 12 skills.

```sh
git submodule update --init
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project . --dry-run
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project .
lake exe cache get
lake build
```

The workflow comes from Scott Armstrong's
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).
The checkout includes its license and third-party notices.
