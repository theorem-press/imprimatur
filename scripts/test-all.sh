#!/usr/bin/env bash
# Copyright (c) 2026 The imprimatur authors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Run every layer that CI runs (docs/TESTING.md, Tooling), so a contributor can reproduce CI
# with one command.
#
#   scripts/test-all.sh                       everything, on the pinned toolchains
#   scripts/test-all.sh --toolchain v4.31.0   the extractor on another toolchain
#   scripts/test-all.sh --only extract        one of: testkit splice extract model
#                                             completion lint e2e
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD

toolchain=""
only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --toolchain) toolchain="$2"; shift 2 ;;
    --only) only="$2"; shift 2 ;;
    *) echo "usage: $0 [--toolchain vX.Y.Z] [--only testkit|splice|extract|model|completion|lint|e2e]" >&2; exit 2 ;;
  esac
done

want() { [ -z "$only" ] || [ "$only" = "$1" ]; }
step() { printf '\n== %s\n' "$*"; }

# Build a package and run its test package, with warnings as errors.
lean_tests() {
  local pkg=$1 tc=${2:-}
  local env=()
  [ -n "$tc" ] && env=(env "ELAN_TOOLCHAIN=leanprover/lean4:$tc")
  step "$pkg${tc:+ on $tc}"
  (cd "$ROOT/$pkg" && "${env[@]}" lake build --wfail)
  (cd "$ROOT/$pkg/test" && "${env[@]}" lake build --wfail && "${env[@]}" lake test)
}

if want testkit; then
  step testkit
  (cd testkit && lake build --wfail && lake test)
fi
if want splice; then
  lean_tests splice
  # The splicer's model and its proofs (DESIGN §18.2): not a default target.
  step "splice model and proofs"
  (cd splice && lake build --wfail SpliceModel)
  # lint/axioms: the theorems rest on Lean's standard axioms only.
  step "splice theorems' axioms"
  (cd splice && lake env lean --run ../scripts/check-axioms.lean)
fi
if want extract; then
  # The fixture Lean projects must build on every toolchain in the matrix. The
  # weak variant of Trust is built first, so the extractor tests see the
  # default (strong) one. Lake caches -K options with the configuration, so
  # each build reconfigures (-R).
  tc=${toolchain:-$(sed 's/.*://' extract/lean-toolchain)}
  step "fixture test/fixtures/Trust, weak variant, on $tc"
  (cd test/fixtures/Trust && ELAN_TOOLCHAIN="leanprover/lean4:$tc" lake build -q -R -Kweak=1)
  for fx in test/fixtures/*/; do
    step "fixture $fx on $tc"
    (cd "$fx" && ELAN_TOOLCHAIN="leanprover/lean4:$tc" lake build -q -R)
  done
  lean_tests extract "$toolchain"
fi
if want model; then
  # The model of the extractor (docs/verified-extraction.md, phase F): over
  # both shipped packages; not shipped.
  step "extractor model"
  (cd model && lake build --wfail)
  # lint/axioms for the model: its adequacy theorems rest on the standard axioms only.
  step "model theorems' axioms"
  (cd model && lake env lean --run ../scripts/check-axioms.lean Model Model)
  # The driver's certificate (docs/verified-extraction.md, phase H) is in the
  # extractor: its soundness and stability rest on the standard axioms only.
  (cd model && lake env lean --run ../scripts/check-axioms.lean Imprimatur \
    Imprimatur.Prog Imprimatur.ReplayLaws Imprimatur.Runs Imprimatur.Drive)
  # The verifier as a command, and `imprimatur certify`, which runs it last
  # (docs/blocks.md, Commands): on a copy of examples/minimal, the four steps
  # pass; the verifier alone finds the bundle the build wrote; and the audit
  # refuses that bundle with its transcript taken out.
  step "certify, on examples/minimal"
  (cd splice && lake build -q imprimatur)
  # The verifier's executable is not a default target of the model's package.
  (cd model && lake build -q imprimatur-verify)
  work=e2e-out/certify-minimal
  rm -rf "$work"; mkdir -p "$work"
  (cd examples/minimal && tar --exclude=.lake --exclude=expected -cf - .) | (cd "$work" && tar -xf -)
  (cd "$work" && "$ROOT/splice/.lake/build/bin/imprimatur" certify)
  (cd "$work" && "$ROOT/model/.lake/build/bin/imprimatur-verify")
  # The verifier without the transcript (docs/completion.md): each text of the example
  # fixes its statement, by the bundle the audit below refuses too; and a paper with one
  # sign of a formula changed does not pass.
  step "complete, on examples/minimal"
  (cd "$work" && "$ROOT/splice/.lake/build/bin/imprimatur" complete)
  cp "$work/paper.tex" "$work/paper.kept"
  sed -i 's/{=}/{<}/; s/ = / < /' "$work/paper.tex"
  if cmp -s "$work/paper.tex" "$work/paper.kept"; then echo "FAIL: the paper was not changed" >&2; exit 1; fi
  if (cd "$work" && "$ROOT/model/.lake/build/bin/imprimatur-verify" --tables .imprimatur/tables.txt); then
    echo "FAIL: the verifier accepted a paper that was changed" >&2; exit 1
  fi
  mv "$work/paper.kept" "$work/paper.tex"
  # Tables that leave out the statements of the blocks do not pass, though nothing in them is false.
  grep -v "^B " "$work/.imprimatur/tables.txt" > "$work/tables-less.txt"
  if cmp -s "$work/.imprimatur/tables.txt" "$work/tables-less.txt"; then echo "FAIL: the tables have no blocks" >&2; exit 1; fi
  if (cd "$work" && "$ROOT/model/.lake/build/bin/imprimatur-verify" --tables tables-less.txt); then
    echo "FAIL: the verifier accepted tables that leave statements out" >&2; exit 1
  fi
  (cd "$work" && python3 -c 'import json
b = json.load(open(".imprimatur/bundle.json"))
assert "judgements" in b and "environment" in b, "the build wrote no transcript"
del b["judgements"], b["environment"]
json.dump(b, open("entries-only.json", "w"))')
  if (cd "$work" && "$ROOT/splice/.lake/build/bin/imprimatur" audit --bundle entries-only.json); then
    echo "FAIL: the audit accepted a bundle without its transcript" >&2; exit 1
  fi
fi
if want completion; then
  # The completion check (docs/completion.md), not shipped: its tests run it on what the
  # extractor writes of a fixture.
  step "the extractor, and the fixture test/fixtures/Completion"
  (cd extract && lake build -q --wfail imprimatur-export)
  (cd test/fixtures/Completion && ELAN_TOOLCHAIN="$(cat "$ROOT/extract/lean-toolchain")" lake build -q -R)
  lean_tests completion
  # lint/axioms: its theorems rest on Lean's standard axioms only.
  step "completion theorems' axioms"
  (cd completion && lake env lean --run ../scripts/check-axioms.lean Completion Completion)
fi
if want lint; then
  step lint
  scripts/lint.sh
fi
if want e2e; then
  step e2e
  scripts/e2e.sh
fi
printf '\nall tests passed\n'
