#!/usr/bin/env python3
# Copyright (c) 2026 The imprimatur authors.
# Released under Apache 2.0 license as described in the file LICENSE.
"""lint/version: every place the code states its version names one version.

A release is a tag `vX.Y.Z` on main, and the same number is in each place
the code states its version (DESIGN §13): the `version` of the shipped Lake
packages (the root, extract/, splice/, bundle/, model/, completion/), `Imprimatur.version`
(a bundle's `producer.version`), `Splice.version` (`imprimatur --version`),
and `\\ProvidesPackage` in tex/imprimatur.sty. The test packages' versions
are not checked.

  check-version.py                 every field agrees (the lint)
  check-version.py --tag vX.Y.Z    ... and is X.Y.Z (the release workflow)
  check-version.py --set X.Y.Z     write X.Y.Z into every field, and today's
                                   date into the sty (docs/releasing.md)
  check-version.py --notes X.Y.Z   print CHANGELOG.md's section for X.Y.Z,
                                   the release's notes
"""
import datetime
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SEMVER = r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?"

# Each place: its file, and a pattern whose group `v` is the version (and
# `date`, in the sty, the date of the release).
LAKEFILE = re.compile(r'^version = "(?P<v>[^"]*)"$', re.M)
LEAN = re.compile(r'^def version : String := "(?P<v>[^"]*)"$', re.M)
STY = re.compile(r"\\ProvidesPackage\{imprimatur\}\[(?P<date>[0-9]{4}/[0-9]{2}/[0-9]{2}) v(?P<v>[^ ]+) ")
PLACES = [
    ("lakefile.toml", LAKEFILE),
    ("extract/lakefile.toml", LAKEFILE),
    ("splice/lakefile.toml", LAKEFILE),
    ("bundle/lakefile.toml", LAKEFILE),
    ("model/lakefile.toml", LAKEFILE),
    ("completion/lakefile.toml", LAKEFILE),
    ("extract/Imprimatur/Version.lean", LEAN),
    ("splice/Splice/Version.lean", LEAN),
    ("tex/imprimatur.sty", STY),
]


def found():
    """(place, version) for each place, or an error message."""
    out = []
    for rel, pat in PLACES:
        m = pat.search((ROOT / rel).read_text(encoding="utf-8"))
        if not m:
            return None, f"{rel}: no version field matches {pat.pattern!r}"
        out.append((rel, m.group("v")))
    return out, None


def check(expected=None):
    versions, err = found()
    if err:
        return [err]
    errors = []
    first = versions[0][1]
    if not re.fullmatch(SEMVER, first):
        errors.append(f"{versions[0][0]}: {first!r} is not a semantic version")
    for rel, v in versions[1:]:
        if v != first:
            errors.append(f"{rel} says {v}, {versions[0][0]} says {first}")
    if expected is not None and first != expected:
        errors.append(f"the code says {first}, the tag says {expected}")
    return errors


def set_version(version):
    if not re.fullmatch(SEMVER, version):
        return [f"{version!r} is not a semantic version"]
    today = datetime.date.today().strftime("%Y/%m/%d")
    for rel, pat in PLACES:
        path = ROOT / rel
        text = path.read_text(encoding="utf-8")

        def sub(m):
            s = m.group(0)
            # Replace from the right, so the earlier span stays valid.
            s = s[: m.start("v") - m.start()] + version + s[m.end("v") - m.start():]
            if "date" in m.groupdict() and m.group("date"):
                s = s[: m.start("date") - m.start()] + today + s[m.end("date") - m.start():]
            return s

        new, n = pat.subn(sub, text, count=1)
        if n != 1:
            return [f"{rel}: no version field to set"]
        path.write_text(new, encoding="utf-8")
        print(f"{rel}: {version}")
    return []


def notes(version):
    """The changelog section `## [version] - date`, without its heading."""
    lines = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8").splitlines()
    head = re.compile(rf"^## \[{re.escape(version)}\]( - [0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}})?\s*$")
    body, inside = [], False
    for line in lines:
        if head.match(line):
            inside = True
            continue
        if inside and line.startswith("## "):
            break
        if inside:
            body.append(line)
    if not inside:
        return None, [f"CHANGELOG.md has no section `## [{version}] - date`"]
    return "\n".join(body).strip() + "\n", []


def main(argv):
    if argv[:1] == ["--set"] and len(argv) == 2:
        errors = set_version(argv[1])
    elif argv[:1] == ["--tag"] and len(argv) == 2:
        m = re.fullmatch(rf"v({SEMVER})", argv[1])
        errors = check(m.group(1)) if m else [f"{argv[1]!r} is not a tag vX.Y.Z"]
    elif argv[:1] == ["--notes"] and len(argv) == 2:
        text, errors = notes(argv[1])
        if text:
            sys.stdout.write(text)
    elif not argv:
        errors = check()
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for e in errors:
        print(f"lint/version: {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
