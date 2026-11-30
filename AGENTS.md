# Working on the formalization

Use the project-local `$lean-workflow` skill. Its entry point is
`tools/LeanAutoformalizationSkills/skills/lean-workflow/SKILL.md`.
The Lean project lives at the repository root. Check an edited module with
`lake build <Module.Name>` and the public library with `lake build`.

The manuscript belongs in `paper/`. Use the version supplied by Adrian as
the source of truth. For the first result, record the file's SHA-256, its
theorem or section label, and the definitions and standing hypotheses it uses.
Raise any ambiguity with George or Adrian.

Use a small pilot to agree on the translation. Elaborate the full proposed
declaration, have it independently compared with the paper, and present it
for review before freezing it. Keep draft statements outside the
public import tree. Before exporting a result from `Diaconu.lean`, build its
proof, inspect `#print axioms`, and review the result against the pinned source.

## Installing the project skills

On a fresh checkout, use Python 3.10+ and the pinned revision of
[Scott Armstrong's workflow skills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).

```sh
git clone https://github.com/scottnarmstrong/LeanAutoformalizationSkills.git tools/LeanAutoformalizationSkills
git -C tools/LeanAutoformalizationSkills checkout 1837b95b3d5a9fd8d311367603902ad7fe261adf
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project . --dry-run
python3 tools/LeanAutoformalizationSkills/scripts/install_skills.py --agent codex --project .
```

## Keeping the documentation true

The main `README.md` displays the two theorem statements and several definitions.
`Review/PairRelative.lean` and `Review/UnconditionalRelative.lean` contain the displayed
statements, comments included, and `Review/Axioms.lean` records the axioms of the main results.
After changing a public statement, or a definition shown in the README, update the README and
these files together. Then run

```sh
lake build && lake build Review && python3 scripts/check_readme.py
```

Formulas in the Markdown files must render on GitHub. Use fenced `math` blocks for displays, and
for inline formulas put a backtick inside each dollar sign. Inside formulas write 𝒟, ℤ and ℚ as
Unicode characters, because GitHub shows `\mathcal` and `\mathbb` as plain italics, and do not
use `\operatorname`, which GitHub rejects. GitHub does not break long Lean names, so keep them
out of narrow table columns.
