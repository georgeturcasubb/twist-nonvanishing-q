#!/usr/bin/env python3
"""Check that the Lean shown in README.md is the Lean in the sources.

Run from anywhere:  python3 scripts/check_readme.py

Three things are checked.

1. The two theorem statements displayed in the README are, line for line, the statements of the
   `example`s in `Review/PairRelative.lean` and `Review/UnconditionalRelative.lean`. Those two
   files are compiled by `lake build Review`, and each `example` is proved by the public theorem
   of the same name. So the README shows the statements that Lean has checked.
2. Further theorem displays give the exact source statement through its proof assignment.
   Other Lean excerpts are consecutive source lines in `Diaconu/Rational/`.
3. Every relative link in the README points to an existing file, and a link whose text is a
   Lean name points to a file that declares that name.

The script needs only the Python standard library. It reads files and changes nothing.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "Diaconu" / "Rational"

# The displayed theorem statements, and the review files in which they are compiled.
DISPLAYED = {
    "simultaneousNonvanishingOfRankZeroDensity":
        "Review/PairRelative.lean",
    "simultaneousNonvanishingOfCMOrAbelianTwoDivisionFieldOfSelmerInputs":
        "Review/UnconditionalRelative.lean",
}

DECLARATION = r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def|abbrev)\s+{}(?![\w.'])"


def lean_blocks(text):
    """The contents of the ```lean blocks of a Markdown text, as lists of lines."""
    return [m.group(1).split("\n") for m in re.finditer(r"```lean\n(.*?)\n```", text, re.S)]


def example_statement(path):
    """The statement of the `example` in a review file: the lines after `example`, up to `:=`."""
    lines = path.read_text(encoding="utf-8").split("\n")
    start = lines.index("example")
    end = next(i for i in range(start, len(lines)) if lines[i].rstrip().endswith(":="))
    statement = lines[start + 1:end + 1]
    statement[-1] = statement[-1].rstrip()[:-2].rstrip()
    return statement


def occurs_in(block, lines):
    """Whether `block` is a run of consecutive lines of `lines`."""
    n = len(block)
    return any(lines[i:i + n] == block for i in range(len(lines) - n + 1))


def matches_source_statement(block, lines):
    """Match the whole theorem header, including the last line up to the proof assignment."""
    for i, line in enumerate(lines):
        if line != block[0] or len(block) < 2:
            continue
        last = i + len(block) - 1
        if last >= len(lines) or lines[i:last] != block[:-1]:
            continue
        if lines[last].removesuffix(" by") == block[-1] + " :=":
            return True
    return False


def main():
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    sources = {p: p.read_text(encoding="utf-8").split("\n") for p in sorted(LIBRARY.glob("*.lean"))}
    errors = []
    theorems = applications = excerpts = links = 0

    for block in lean_blocks(readme):
        head = re.match(r"theorem ([\w.']+)", block[0])
        if head and head.group(1) in DISPLAYED:
            name = head.group(1)
            if block[1:] != example_statement(ROOT / DISPLAYED[name]):
                errors.append(f"the displayed statement of `{name}` differs from {DISPLAYED[name]}")
            else:
                theorems += 1
        elif head:
            if any(matches_source_statement(block, lines) for lines in sources.values()):
                applications += 1
            else:
                errors.append(f"the statement of `{head.group(1)}` differs from its source")
        elif any(occurs_in(block, lines) for lines in sources.values()):
            excerpts += 1
        else:
            errors.append("this Lean block is in no file of Diaconu/Rational:\n    " + block[0])

    for name in DISPLAYED:
        if not re.search(rf"```lean\ntheorem {name}\n", readme):
            errors.append(f"the statement of `{name}` is not displayed in README.md")

    for text, target in re.findall(r"\[([^\]]+)\]\(([^)#\s]+)(?:#[^)]*)?\)", readme):
        if re.match(r"[a-z][a-z0-9+.-]*:", target):      # an external link
            continue
        links += 1
        path = ROOT / target
        if not path.exists():
            errors.append(f"broken link: {target}")
            continue
        name = re.fullmatch(r"`([\w.']+)`", text)
        if name and path.suffix == ".lean" and not name.group(1).endswith(".lean"):
            pattern = re.compile(DECLARATION.format(re.escape(name.group(1))), re.M)
            if not pattern.search(path.read_text(encoding="utf-8")):
                errors.append(f"`{name.group(1)}` is not declared in {target}")

    if errors:
        print("README.md does not match the sources:")
        for error in errors:
            print("  - " + error)
        return 1
    print(f"checked {theorems} main theorems, {applications} application and extension statements, "
          f"{excerpts} other Lean excerpts and {links} links")
    print("README.md: all Lean excerpts match the sources")
    return 0


if __name__ == "__main__":
    sys.exit(main())
