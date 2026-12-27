#!/usr/bin/env python3
# Copyright (c) 2026 The imprimatur authors.
# Released under Apache 2.0 license as described in the file LICENSE.
"""lint/changelog: a change's changelog entry is a file of its own.

Two pull requests that each add an entry at the head of CHANGELOG.md's
`Unreleased` section conflict, though they have nothing else in common. So
an entry is written as a fragment, a file `changes/NAME.md` that holds the
entry as it is to read in the changelog, and no pull request but a
release's edits CHANGELOG.md (changes/README.md). A release folds the
fragments into its section and deletes them (docs/releasing.md).

  changelog.py                     every fragment is well formed, and
                                   CHANGELOG.md has its one `## Unreleased`
                                   (the lint)
  changelog.py --preview           print the fragments as the release will
                                   have them, newest first
  changelog.py --release X.Y.Z     rename `## Unreleased` to
                                   `## [X.Y.Z] - today`, put the fragments at
                                   its head, delete them, and open a new
                                   `## Unreleased`
"""
import datetime
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CHANGES = ROOT / "changes"
CHANGELOG = ROOT / "CHANGELOG.md"
SEMVER = r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?"
UNRELEASED = "## Unreleased"
# What stays under `## Unreleased`, so that nobody adds an entry there.
NOTE = "<!-- Entries are written in changes/, one file to a pull request (changes/README.md). -->"


def fragments():
    """The fragment files, by name."""
    if not CHANGES.is_dir():
        return []
    return sorted(p for p in CHANGES.glob("*.md") if p.name != "README.md")


def added(path):
    """When the fragment was first committed, in seconds; one not yet
    committed is the newest."""
    run = subprocess.run(
        ["git", "log", "--diff-filter=A", "--follow", "--format=%ct", "--", str(path.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True)
    times = run.stdout.split()
    return int(times[-1]) if run.returncode == 0 and times else 2**62


def newest_first(paths):
    return sorted(paths, key=lambda p: (-added(p), p.name))


def check_fragment(path):
    rel = path.relative_to(ROOT)
    text = path.read_text(encoding="utf-8")
    errors = []
    if not text.strip():
        return [f"{rel}: empty"]
    lines = text.splitlines()
    if not lines[0].startswith("- "):
        errors.append(f"{rel}:1: an entry starts with `- `, as in CHANGELOG.md")
    if not text.endswith("\n") or text.endswith("\n\n"):
        errors.append(f"{rel}: ends with one newline")
    for n, line in enumerate(lines, 1):
        if line.startswith("#"):
            errors.append(f"{rel}:{n}: a heading; an entry is list items only")
        elif line and not line.startswith(("- ", "  ")):
            errors.append(f"{rel}:{n}: neither a list item nor indented under one")
        if line != line.rstrip():
            errors.append(f"{rel}:{n}: trailing space")
    return errors


def check():
    errors = []
    for path in fragments():
        errors += check_fragment(path)
    if CHANGES.is_dir():
        for path in CHANGES.iterdir():
            if path.suffix != ".md":
                errors.append(f"{path.relative_to(ROOT)}: a fragment is a .md file")
    heads = [line for line in CHANGELOG.read_text(encoding="utf-8").splitlines() if line.strip() == UNRELEASED]
    if len(heads) != 1:
        errors.append(f"CHANGELOG.md has {len(heads)} `{UNRELEASED}` headings, not one")
    return errors


def joined(paths):
    """The fragments as one run of entries, a blank line between two."""
    return "\n".join(p.read_text(encoding="utf-8") for p in paths)


def release(version, today=None):
    if not re.fullmatch(SEMVER, version):
        return [f"{version!r} is not a semantic version"]
    errors = check()
    if errors:
        return errors
    text = CHANGELOG.read_text(encoding="utf-8")
    if re.search(rf"^## \[{re.escape(version)}\]", text, re.M):
        return [f"CHANGELOG.md has a section for {version} already"]
    paths = newest_first(fragments())
    date = today or datetime.date.today().isoformat()
    lines = text.split("\n")
    at = next(n for n, line in enumerate(lines) if line.strip() == UNRELEASED)
    # The section's own lines: the note stays with the new `Unreleased`.
    body = lines[at + 1:]
    while body and (not body[0].strip() or body[0].strip() == NOTE):
        body.pop(0)
    head = [UNRELEASED, "", NOTE, "", f"## [{version}] - {date}", ""]
    if paths:
        head += joined(paths).rstrip("\n").split("\n") + [""]
    CHANGELOG.write_text("\n".join(lines[:at] + head + body), encoding="utf-8")
    for path in paths:
        path.unlink()
        print(f"folded {path.relative_to(ROOT)}")
    print(f"CHANGELOG.md: [{version}] - {date}, with {len(paths)} fragment{'s' if len(paths) != 1 else ''}")
    return []


def main(argv):
    if argv == ["--preview"]:
        errors = check()
        if not errors:
            sys.stdout.write(joined(newest_first(fragments())))
    elif argv[:1] == ["--release"] and len(argv) == 2:
        errors = release(argv[1])
    elif not argv:
        errors = check()
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for e in errors:
        print(f"lint/changelog: {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
