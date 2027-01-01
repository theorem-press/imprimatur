#!/usr/bin/env python3
# Copyright (c) 2026 The imprimatur authors.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Dependency rules of the shipped packages.

lint/no-deps: the shipped packages have no Lake dependencies but imprimatur's
own bundle package (bundle/, the modules they share), required by path
(DESIGN §4, constraint 6), so they can't shift a host project's pins; the
bundle package has none at all. The completion check (completion/, docs/completion.md) may
require the bundle package too, and imports nothing but itself, the two parsers there, the
JSON library and Std.HashMap.

lint/splice-imports: the splicer uses nothing from Lean but its JSON library and
  Std.HashMap (both part of the toolchain)
(DESIGN §4, constraint 2), so it stays independent of Lean's internals. It
imports only its own libraries: Splice, the bundle package's modules (ImprimaturBundle.Bundle,
Layout, ReadBack and Toolchain) and its model (SpliceModel).
"""
import re
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SHIPPED = ["extract", "splice", "completion"]


def main():
    errors = []
    for pkg in SHIPPED:
        d = ROOT / pkg
        if (d / "lakefile.lean").exists():
            errors.append(f"{pkg}: use lakefile.toml, so that this check can read it")
        text = (d / "lakefile.toml").read_text(encoding="utf-8")
        requires = [m.group(1) for m in re.finditer(r"\[\[require\]\]\s*\n((?:[^\[\n][^\n]*\n?)*)", text)]
        for req in requires:
            fields = dict(re.findall(r'^(\w+)\s*=\s*"([^"]*)"', req, re.M))
            if fields.get("name") != "imprimatur-bundle" or fields.get("path") != "../bundle":
                errors.append(f"{pkg}/lakefile.toml: shipped packages may require only imprimatur-bundle, "
                              f"by path ../bundle, not {fields}")
    bundle = (ROOT / "bundle" / "lakefile.toml").read_text(encoding="utf-8")
    if "[[require]]" in bundle:
        errors.append("bundle/lakefile.toml: the bundle package must have no [[require]]")
    completion = ROOT / "completion"
    for path in sorted(completion.glob("**/*.lean")):
        if ".lake" in path.parts or "test" in path.relative_to(completion).parts:
            continue
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"^(?:public )?import (?:all )?(\S+)", line)
            if m and not (m.group(1) == "Completion" or m.group(1).startswith("Completion.")
                          or m.group(1) in ("ImprimaturBundle.Layout", "ImprimaturBundle.ReadBack", "Lean.Data.Json",
                                            "Std.Data.HashMap")):
                errors.append(f"{path.relative_to(ROOT)}:{lineno}: the completion check may import only its own "
                              f"modules, the bundle package's parsers, Lean.Data.Json and Std.Data.HashMap, "
                              f"not {m.group(1)}")
    for path in sorted((ROOT / "splice").glob("**/*.lean")):
        if ".lake" in path.parts or "test" in path.relative_to(ROOT / "splice").parts:
            continue
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"^(?:public )?import (?:all )?(\S+)", line)
            own = ("Splice", "SpliceModel")
            if m and not (m.group(1) in own or m.group(1).startswith(tuple(o + "." for o in own))
                          or m.group(1) in ("ImprimaturBundle.Bundle", "ImprimaturBundle.Layout", "ImprimaturBundle.ReadBack",
                                            "ImprimaturBundle.Toolchain")
                          or m.group(1).startswith("Lean.Data.Json")
                          or m.group(1) == "Std.Data.HashMap"):
                errors.append(f"lint/splice-imports: {path.relative_to(ROOT)}:{lineno}: "
                              f"the splicer may import only its own libraries (Splice, SpliceModel, "
                              f"the bundle package's modules), Lean.Data.Json and Std.Data.HashMap, not {m.group(1)}")
    for e in errors:
        print(e if e.startswith("lint/") else f"lint/no-deps: {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
