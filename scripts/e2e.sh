#!/usr/bin/env bash
# Copyright (c) 2026 The imprimatur authors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# End-to-end tests (docs/TESTING.md, Layers). For each project under examples/:
#   1. copy it to e2e-out/ (the same depth, so its relative paths still work);
#   2. run its steps (examples/X/steps, or `imprimatur build` then
#      `imprimatur check`), which must all succeed;
#   3. compare the spliced paper.tex with examples/X/expected/paper.tex, and
#      what `check` says of it with examples/X/expected/check.txt;
#   4. compile with pdflatex and with lualatex (latexmk); fail on errors,
#      undefined control sequences or missing glyphs;
#   5. compare pdftotext's output (in content order) with examples/X/expected/{pdflatex,lualatex}.txt.
# UPDATE_GOLDEN=1 rewrites the expected files; review the diff.
# Every imprimatur step runs with --timing and --log; the last build's and check's
# timing files are kept as e2e-out/X/timing-{build,check}.jsonl, and the end
# folds them to e2e-out/timing.jsonl, one line per paper (docs/ci-timing.md).
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
export TEXINPUTS="$ROOT/tex//:"
(cd splice && lake build -q imprimatur)
IMPRIMATUR="$ROOT/splice/.lake/build/bin/imprimatur"
status=0

compare() {  # compare GOT EXPECTED-FILE NAME [loose]
  # With "loose", whitespace is ignored altogether: pdftotext versions differ
  # in where they put spaces (`(m + n )` against `(m + n)`) and in where they
  # break lines (poppler 25.x, in the ubuntu-26.04 runner image of November
  # 2026, joins `free` and `name` across a line end as `freename`). The text
  # in content order is what the test is about, so the files are compared
  # with every space and newline removed (canon, below), and without three
  # characters that depend on the machine as much as on the document: a word
  # is hyphenated at a line end on one machine and whole on another, since
  # the fonts lualatex loads differ by TeX Live version and move the line
  # breaks (`in-come`, uktax, December 2026); an underscore in typewriter
  # text is in the extracted text or not by poppler version; the typewriter
  # apostrophe comes out as U+2019 or U+0027 by font version; and TeX Live
  # 2022's lualatex labels the pound sign of one text font as č (uktax's
  # index, 10 of 276), which is read as £. The differences
  # shown are runs of the canonical texts, each with some context, so that
  # they are what the comparison saw and not the lines that merely break or
  # space differently (a line diff of a 19-page note showed 40 lines of
  # spacing before the first real difference, and a word diff 60).
  local got=$1 want=$2 name=$3 loose=${4:-}
  if [ "${UPDATE_GOLDEN:-}" = 1 ]; then
    mkdir -p "$(dirname "$want")"
    if ! cmp -s "$got" "$want" 2>/dev/null; then cp "$got" "$want"; echo "  updated $want"; fi
  elif [ "$loose" = loose ]; then
    if ! cmp -s <(canon < "$want") <(canon < "$got"); then
      stripped_diff "$want" "$got" > "$got.diff" 2>&1 || true
      echo "  FAIL: $name differs from $want (canonical text; expected, then got):"; head -60 "$got.diff" | sed 's/^/    /'
      status=1
    fi
  elif ! diff -u "$want" "$got" > "$got.diff" 2>&1; then
    echo "  FAIL: $name differs from $want:"; head -40 "$got.diff" | sed 's/^/    /'
    status=1
  fi
}

canon() {  # the text as a loose comparison sees it (compare, above); canon_py is the same in Python
  tr -d '[:space:]_-' | sed "s/’/'/g; s/č/£/g"
}
canon_py='lambda t: "".join(t.split()).replace("_", "").replace("-", "").replace("\u2019", "\x27").replace("č", "£")'

stripped_diff() {  # stripped_diff WANT GOT: the runs that differ between the canonical texts
  python3 - "$1" "$2" "$canon_py" <<'PY'
import sys, difflib
canon = eval(sys.argv[3])
a, b = [canon(open(f, encoding="utf-8").read()) for f in sys.argv[1:3]]
sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
for n, (tag, i1, i2, j1, j2) in enumerate(op for op in sm.get_opcodes() if op[0] != "equal"):
    if n == 20: print("..."); break
    print(f"at {i1}: ...{a[max(0, i1-40):i1]}[{a[i1:i2]}]{a[i2:i2+40]}...")
    print(f"{' ' * (len(str(i1)) + 4)}...{b[max(0, j1-40):j1]}[{b[j1:j2]}]{b[j2:j2+40]}...")
PY
}

normalise() {  # pdftotext output, independent of small TeX differences
  sed -e 's/ﬁ/fi/g; s/ﬂ/fl/g; s/ﬀ/ff/g; s/ﬃ/ffi/g; s/ﬄ/ffl/g' -e 's/[[:space:]]*$//' \
    | tr -d '\f' | cat -s
}

timed() {  # timed build|check|accept|show ARGS...: whether to add --timing
  case "$1" in build|check|accept|show) [[ " $* " != *" --timing "* ]] ;; *) false ;; esac
}
keep_timing() {  # keep_timing WORK COMMAND: a build's or a check's timing file, kept
  case "$2" in build|check) [ -f "$1/.imprimatur/timing.jsonl" ] && cp "$1/.imprimatur/timing.jsonl" "$1/timing-$2.jsonl" ;; esac
  return 0
}

# One test per example, named so docs/TESTING.md can refer to it. An example
# without a name here is an error, so none is skipped by accident.
TESTS=(e2e/external e2e/informath e2e/minimal e2e/riemann e2e/semantics e2e/sidecar e2e/uktax)
# And three tests that are not examples: e2e/unsupported-toolchain, e2e/show
# and e2e/fixture-views, below.

# External mode needs an extractor built for the examples' toolchain. It goes in
# a cache inside e2e-out, so the run touches nothing outside the repository.
export IMPRIMATUR_CACHE="$ROOT/e2e-out/cache"
mkdir -p e2e-out
# e2e/no-install: with an empty cache, `check --no-install` fails naming the
# install to run, and builds nothing (DESIGN §6.3 A). In a copy, since the
# splicer writes .imprimatur/ before it reaches the extractor.
echo "== e2e/no-install"
work=e2e-out/no-install; rm -rf "$work"; mkdir -p "$work"
(cd examples/external && tar --exclude=.lake --exclude=expected --exclude=steps -cf - .) | (cd "$work" && tar -xf -)
if out=$(cd "$work" && IMPRIMATUR_CACHE="$ROOT/$work/cache" "$IMPRIMATUR" check --no-install 2>&1); then
  echo "  FAIL: check --no-install succeeded with no extractor"; status=1
elif ! grep -q 'no extractor for Lean .*; run: imprimatur toolchain install' <<< "$out"; then
  echo "  FAIL: check --no-install: unexpected message:"; sed 's/^/    /' <<< "$out"; status=1
fi
[ -e "$work/cache" ] && { echo "  FAIL: check --no-install built an extractor"; status=1; }
# e2e/unsupported-toolchain: `toolchain install` refuses a toolchain outside
# the supported range (DESIGN §13), naming the range and the way round, and
# touches the cache not at all; with IMPRIMATUR_ANY_TOOLCHAIN=1 it goes on
# (and fails later, here, for want of that toolchain's sources being built:
# only the refusal is tested).
echo "== e2e/unsupported-toolchain"
if out=$(IMPRIMATUR_CACHE="$ROOT/e2e-out/unsupported-cache" "$IMPRIMATUR" toolchain install v4.99.0 2>&1); then
  echo "  FAIL: toolchain install v4.99.0 succeeded"; status=1
elif ! grep -q 'outside the toolchains imprimatur supports, v4.28.0-rc1 to v4.37.1' <<< "$out" \
    || ! grep -q 'IMPRIMATUR_ANY_TOOLCHAIN=1' <<< "$out"; then
  echo "  FAIL: toolchain install v4.99.0: unexpected message:"; sed 's/^/    /' <<< "$out"; status=1
fi
[ -e "$ROOT/e2e-out/unsupported-cache" ] && { echo "  FAIL: the refused install touched the cache"; status=1; }
if out=$("$IMPRIMATUR" --version 2>&1) && grep -q 'supports Lean v4.28.0-rc1 to v4.37.1' <<< "$out"; then :; else
  echo "  FAIL: --version does not name the supported toolchains:"; sed 's/^/    /' <<< "$out"; status=1
fi
echo "== installing the extractor for external mode"
"$IMPRIMATUR" toolchain install "$(sed 's/.*://' examples/external/host/lean-toolchain)" | sed 's/^/  /' 
shopt -s nullglob
for dir in examples/*/; do
  ex=$(basename "$dir")
  if [[ ! " ${TESTS[*]} " =~ " e2e/$ex " ]]; then
    echo "e2e: examples/$ex has no test name in TESTS (scripts/e2e.sh)" >&2; status=1; continue
  fi
  # An example whose host imports Mathlib (its steps say `# needs: mathlib`)
  # runs only with E2E_MATHLIB=1: Mathlib's cache is several gigabytes, and
  # the extractor needs about 7 GB of memory to load it.
  if [ -f "$dir/steps" ] && grep -q '^# needs: mathlib' "$dir/steps" && [ "${E2E_MATHLIB:-}" != 1 ]; then
    echo "== e2e/$ex: skipped (needs Mathlib; E2E_MATHLIB=1 runs it)"; continue
  fi
  echo "== e2e/$ex"
  work="e2e-out/$ex"
  rm -rf "$work"; mkdir -p "$work"
  (cd "$dir" && tar --exclude=.lake --exclude=expected --exclude=steps -cf - .) | (cd "$work" && tar -xf -)
  # The steps: examples/X/steps if there is one (a line starting with ! is a
  # shell command), else `build` then `check`. Every step must succeed.
  steps=$(if [ -f "$dir/steps" ]; then grep -v '^#' "$dir/steps"; else printf 'build\ncheck\n'; fi)
  # In external mode the host must not change (DESIGN §4, constraint 5):
  # fingerprint its files, apart from its build directory, before and after.
  host=""
  if grep -q 'mode = "external"' "$work/imprimatur.toml"; then
    host="$work/$(sed -n 's/^lean_project = "\(.*\)"/\1/p' "$work/imprimatur.toml")"
    fingerprint() { (cd "$host" && find . -path ./.lake -prune -o -type f -print | sort | xargs sha256sum); }
    before=$(fingerprint)
  fi
  failed=0
  while IFS= read -r step; do
    [ -z "$step" ] && continue
    if [[ $step == !* ]]; then cmd=(bash -c "${step#!}"); else read -ra words <<< "$step"; cmd=("$IMPRIMATUR" "${words[@]}"); timed "${words[@]}" && cmd+=(--timing --log); fi
    if ! (cd "$work" && "${cmd[@]}" > step.log 2>&1); then
      echo "  FAIL: $step"; sed 's/^/    /' "$work/step.log"; status=1; failed=1; break
    fi
    [[ $step != !* ]] && keep_timing "$work" "${words[0]}"
    # A shell step stands for the host's owners (building it, say), so the
    # host is fingerprinted again after it: only imprimatur's steps are judged.
    if [ -n "$host" ] && [[ $step == !* ]]; then before=$(fingerprint); fi
  done <<< "$steps"
  [ $failed = 1 ] && continue
  if [ -n "$host" ] && [ "$(fingerprint)" != "$before" ]; then
    echo "  FAIL: external mode changed the host project"; status=1
  fi
  compare "$work/paper.tex" "$dir/expected/paper.tex" "spliced paper.tex"
  # What `check` says of the built paper: its warnings (translation
  # validation's among them) and errors, against examples/X/expected/check.txt,
  # so that a verdict that changes is seen.
  (cd "$work" && "$IMPRIMATUR" check > check.txt 2>&1) || true
  compare "$work/check.txt" "$dir/expected/check.txt" "check output"
  # The audit (docs/verified-extraction.md, phases B and J): the bundle the
  # build wrote, with its transcript and its environment, put to Lean again in
  # the development, must agree with it, for every example.
  if (cd "$work" && "$IMPRIMATUR" audit > audit.txt 2>&1); then
    tail -1 "$work/audit.txt" | sed 's/^/  /'
  else
    echo "  FAIL: audit"; sed 's/^/    /' "$work/audit.txt" | tail -20; status=1
  fi
  # The replay (docs/verified-extraction.md, phase F): that bundle, rendered
  # again over a host that answers only from its transcript, must come out
  # the same, for every example.
  if (cd "$work" && "$IMPRIMATUR" replay > replay.txt 2>&1); then
    tail -1 "$work/replay.txt" | sed 's/^/  /'
  else
    echo "  FAIL: replay"; sed 's/^/    /' "$work/replay.txt" | tail -20; status=1
  fi
  # The verifier (docs/verified-extraction.md, phases I and J), by `certify`,
  # which runs check, the audit and it on what the steps left: where the
  # verifier is built (`lake build imprimatur-verify` in model/; the model's
  # tests build it, this script does not).
  if [ -x "$ROOT/model/.lake/build/bin/imprimatur-verify" ]; then
    if (cd "$work" && "$IMPRIMATUR" certify --no-build > certify.txt 2>&1); then
      tail -1 "$work/certify.txt" | sed 's/^/  /'
    else
      echo "  FAIL: certify"; sed 's/^/    /' "$work/certify.txt" | tail -20; status=1
    fi
  fi
  # The validation log of the steps (`--log`): every line a formula with a
  # verdict; the semantics example validates formulas, so some say so.
  if [ -f "$work/.imprimatur/validation.jsonl" ] && grep -qv '"verdict":"' "$work/.imprimatur/validation.jsonl"; then
    echo "  FAIL: a line of .imprimatur/validation.jsonl has no verdict"; status=1
  fi
  if [ "$ex" = semantics ] && ! grep -q '"verdict":"validated"' "$work/.imprimatur/validation.jsonl" 2>/dev/null; then
    echo "  FAIL: the validation log of semantics has no validated formula"; status=1
  fi
  for engine in pdflatex lualatex; do
    flag=$([ $engine = pdflatex ] && echo -pdf || echo -lualatex)
    if ! (cd "$work" && latexmk $flag -interaction=nonstopmode -halt-on-error -outdir=out-$engine paper.tex > latexmk-$engine.log 2>&1); then
      echo "  FAIL: $engine"; grep -A3 '^!' "$work/out-$engine/paper.log" | head -20 | sed 's/^/    /'; status=1; continue
    fi
    if grep -E 'Undefined control sequence|Missing character' "$work/out-$engine/paper.log" > /dev/null; then
      echo "  FAIL: $engine log has undefined macros or missing glyphs"
      grep -E 'Undefined control sequence|Missing character' "$work/out-$engine/paper.log" | head | sed 's/^/    /'
      status=1
    fi
    # -raw keeps the text in the order TeX wrote it. Without it, pdftotext
    # guesses a reading order from the layout, and versions guess differently
    # (poppler 24 reorders a grammar's description column; poppler 22 doesn't).
    # The crop leaves out the page numbers (at 696pt on A4, below the text
    # block, which ends by 675pt): engines write them at different points in
    # the content stream, so in raw order they move about.
    pdftotext -raw -x 0 -y 0 -W 600 -H 685 "$work/out-$engine/paper.pdf" - | normalise > "$work/$engine.txt"
    compare "$work/$engine.txt" "$dir/expected/$engine.txt" "$engine text" loose
  done
done
# e2e/source-links: the semantics example built for the public (DESIGN §11,
# #122): every block, example and \leancheck gets src=, a permalink into this
# repository at the given commit; `check` at another commit reports nothing
# stale; the paper still typesets, now with links; and built for submission
# again it is byte for byte the expected paper.
echo "== e2e/source-links"
if [ -d e2e-out/semantics ]; then
  work=e2e-out/semantics
  if ! (cd "$work" && "$IMPRIMATUR" build --profile public --commit 0123abc > links.log 2>&1); then
    echo "  FAIL: build --profile public"; sed 's/^/    /' "$work/links.log"; status=1
  else
    n=$(grep -c 'src=https://github.com/theorem-press/imprimatur/blob/0123abc/examples/semantics/host/Stlc/[A-Za-z]*.lean\\#L[0-9]' "$work/paper.tex" || true)
    [ "$n" -ge 25 ] || { echo "  FAIL: expected src= on every block and check, found $n"; status=1; }
    grep -q 'srcbase=https://github.com/theorem-press/imprimatur/blob/0123abc/examples/semantics/host/\\LeanSrcPath\\#L\\LeanSrcLine' "$work/paper.tex" \
      || { echo "  FAIL: expected srcbase= on the index of notation"; status=1; }
    m=$(grep -c '\\LeanSourceRef{Stlc/[A-Za-z]*.lean}{[0-9]*}' "$work/paper.tex" || true)
    [ "$m" -ge 20 ] || { echo "  FAIL: expected \\LeanSourceRef on the index's rows, found $m"; status=1; }
    if ! (cd "$work" && "$IMPRIMATUR" check --profile public --commit 4567def > links-check.log 2>&1); then
      echo "  FAIL: check at another commit"; sed 's/^/    /' "$work/links-check.log"; status=1
    fi
    if ! (cd "$work" && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=out-links paper.tex > latexmk-links.log 2>&1); then
      echo "  FAIL: pdflatex with source links"; grep -A3 '^!' "$work/out-links/paper.log" | head -20 | sed 's/^/    /'; status=1
    fi
    if ! (cd "$work" && "$IMPRIMATUR" build > links-back.log 2>&1); then
      echo "  FAIL: build back to the relative profile"; sed 's/^/    /' "$work/links-back.log"; status=1
    fi
    compare "$work/paper.tex" examples/semantics/expected/paper.tex "paper.tex after the round trip"
  fi
fi

# e2e/show: `imprimatur show` on the semantics example as built above. It
# prints the views the document uses for a key, with their problems, and
# fails on a key that does not exist; it writes nothing to the paper.
echo "== e2e/show"
if [ -d e2e-out/semantics ]; then
  before=$(sha256sum e2e-out/semantics/paper.tex)
  (cd e2e-out/semantics && "$IMPRIMATUR" show Preservation > show.txt 2>&1) || { echo "  FAIL: show Preservation"; status=1; }
  compare e2e-out/semantics/show.txt examples/semantics/expected/show.txt "show output"
  if (cd e2e-out/semantics && "$IMPRIMATUR" show Stlc.nonesuch > /dev/null 2>&1); then
    echo "  FAIL: show of a missing key succeeded"; status=1
  fi
  [ "$(sha256sum e2e-out/semantics/paper.tex)" = "$before" ] || { echo "  FAIL: show changed the paper"; status=1; }
fi
# e2e/checker: the verified checker (DESIGN §7.8) on the semantics example as
# built above. With [trust].checker set, `build` has con-leche accept the
# host and records it in the bundle; `check` passes with the verdict kept
# from the last run; `--no-checker` leaves the bundle without a verdict, and
# the splicer on its own then reports it unchecked. Skipped on a toolchain
# without con-leche.
echo "== e2e/checker"
if [ -d e2e-out/semantics ]; then
  work=e2e-out/checker
  rm -rf "$work"; cp -r e2e-out/semantics "$work"
  printf '\n[trust]\nchecker = "con-leche"\n' >> "$work/imprimatur.toml"
  if (cd "$work/host" && lake env con-leche --help > /dev/null 2>&1); then
    (cd "$work" && "$IMPRIMATUR" build --timing > build.log 2>&1) || { echo "  FAIL: build with the checker"; sed 's/^/    /' "$work/build.log"; status=1; }
    grep -q '^checker: con-leche: accepted' "$work/build.log" || { echo "  FAIL: build did not report con-leche's acceptance"; status=1; }
    grep -q '"verdict": "accepted"' "$work/.imprimatur/bundle.json" || { echo "  FAIL: the bundle has no accepted verdict"; status=1; }
    (cd "$work" && "$IMPRIMATUR" check --timing > check.log 2>&1) || { echo "  FAIL: check with the checker"; sed 's/^/    /' "$work/check.log"; status=1; }
    grep -q 'the verdict kept from the last run' "$work/check.log" || { echo "  FAIL: check did not reuse the kept verdict"; status=1; }
    (cd "$work" && "$IMPRIMATUR" build --no-checker > nocheck.log 2>&1) || { echo "  FAIL: build --no-checker"; status=1; }
    if grep -q '"checker"' "$work/.imprimatur/bundle.json"; then echo "  FAIL: --no-checker left a verdict in the bundle"; status=1; fi
    (cd "$work" && "$IMPRIMATUR" check --no-checker > nocheck.log 2>&1) || { echo "  FAIL: check --no-checker"; sed 's/^/    /' "$work/nocheck.log"; status=1; }
    if (cd "$work" && "$IMPRIMATUR" check --bundle .imprimatur/bundle.json > unchecked.log 2>&1); then
      echo "  FAIL: check passed without a verdict"; status=1
    elif ! grep -q 'error\[unchecked\]' "$work/unchecked.log"; then
      echo "  FAIL: check without a verdict did not report unchecked"; sed 's/^/    /' "$work/unchecked.log"; status=1
    fi
  else
    echo "  SKIP: the toolchain has no con-leche"
  fi
fi
# e2e/con-leche: papers/con-leche (23 entries, the verified checker on its
# own development) built for its time, the largest paper in this repository
# (docs/ci-timing.md). Its check reports three `untrusted` errors by design
# (#109: subjects, not results), so only `build` must succeed and `check`
# must find nothing stale. Skipped unless con-leche is checked out beside
# this repository and its modules are built (papers/con-leche/README.md).
echo "== e2e/con-leche"
cl_host="$ROOT/../con-leche"
if [ -f "$cl_host/.lake/build/lib/lean/ConLeche/MainTheorem.olean" ] && (cd "$cl_host" && lake env con-leche --help > /dev/null 2>&1); then
  work=e2e-out/con-leche
  rm -rf "$work"; mkdir -p "$work"
  (cd papers/con-leche && tar --exclude=out --exclude='*.pdf' --exclude='*.aux' --exclude='*.log' --exclude='*.fls' --exclude='*.fdb_latexmk' --exclude='*.out' --exclude='*.synctex.gz' -cf - .) | (cd "$work" && tar -xf -)
  (cd "$work" && "$IMPRIMATUR" build --timing > build.log 2>&1) || { echo "  FAIL: build"; sed 's/^/    /' "$work/build.log"; status=1; }
  keep_timing "$work" build
  (cd "$work" && "$IMPRIMATUR" check --timing > check.log 2>&1) || true
  keep_timing "$work" check
  grep -q '^check: 0 stale,' "$work/check.log" || { echo "  FAIL: check after build found stale blocks"; tail -5 "$work/check.log" | sed 's/^/    /'; status=1; }
else
  echo "  SKIP: con-leche is not checked out and built beside this repository"
fi
# e2e/fixture-views: every math, prose, rules and grammar view of the
# Notation and Semantics fixtures' golden bundles typesets with both engines.
echo "== e2e/fixture-views"
views="e2e-out/fixture-views"; rm -rf "$views"; mkdir -p "$views"
python3 - "$views/paper.tex" extract/test/golden/Notation.bundle.json extract/test/golden/Semantics.bundle.json <<'PY'
import json, sys
out = [r"\documentclass{article}", r"\usepackage{amsthm}", r"\usepackage{mathpartir}",
       r"\usepackage{imprimatur}", r"\newcommand\lub[1]{\bigsqcup\{#1\}}",
       r"\newcommand\val{v}", r"\newcommand\rulelabel[2]{}", r"\begin{document}"]
for path in sys.argv[2:]:
    for key, e in sorted(json.load(open(path))["entries"].items()):
        for view in sorted(e["views"]):
            if view.startswith(("math", "prose", "rules", "grammar")):
                out.append(r"\paragraph{%s, %s.}" % (key.replace("_", r"\_"), view.replace("_", r"\_").replace("|", "/")))
                out.append(e["views"][view])
out.append(r"\end{document}")
open(sys.argv[1], "w").write("\n".join(out) + "\n")
PY
for engine in pdflatex lualatex; do
  flag=$([ $engine = pdflatex ] && echo -pdf || echo -lualatex)
  if ! (cd "$views" && latexmk $flag -interaction=nonstopmode -halt-on-error -outdir=out-$engine paper.tex > latexmk-$engine.log 2>&1); then
    echo "  FAIL: $engine"; grep -A3 '^!' "$views/out-$engine/paper.log" | head -20 | sed 's/^/    /'; status=1
  elif grep -E 'Undefined control sequence|Missing character' "$views/out-$engine/paper.log" > /dev/null; then
    echo "  FAIL: $engine log has undefined macros or missing glyphs"; status=1
  fi
done

# The run time, one line per paper (docs/ci-timing.md): folded from the
# timing files kept above, and shown.
# (e2e/checker is the semantics example again, with the checker on: not a
# second paper, so not a line.)
dirs=(); for d in e2e-out/*/; do [ "$d" != e2e-out/checker/ ] && [ -f "$d/timing-build.jsonl" ] && dirs+=("$d"); done
if [ ${#dirs[@]} -gt 0 ]; then
  echo "== timing"
  python3 scripts/timing-fold.py fold "${dirs[@]}" --out e2e-out/timing.jsonl
  python3 - e2e-out/timing.jsonl <<'PY' | sed 's/^/  /'
import json, sys
for l in open(sys.argv[1]):
    j = json.loads(l); m = j["ms"]
    print(f"{j['paper']:<12} build {m['total']/1000:6.2f} s  (load {m.get('load',0)/1000:.2f}, entries {m.get('entries',0)/1000:.2f}, export {m.get('export',0)/1000:.2f})"
          f"  {j.get('entries',0)} entries, {j.get('formulas',0)} formulas")
PY
fi

# e2e/stale-extractor: an extractor built from other sources than this
# imprimatur's is rebuilt by the next build or check (#86). With the sources
# at IMPRIMATUR_SOURCE changed (a copy of extract/ and of bundle/ beside it,
# with a comment added), `check --no-install` warns and runs the cached one,
# and `check` says so and rebuilds, which changes the stamp. Last, since it
# leaves the cache built from the copy, which any later run would rebuild
# again, saying so.
echo "== e2e/stale-extractor"
if [ -d e2e-out/external ]; then
  copy="$ROOT/e2e-out/sources-copy/extract"; rm -rf "$ROOT/e2e-out/sources-copy"; mkdir -p "$copy" "$copy/../bundle"
  (cd extract && tar --exclude=.lake --exclude=test -cf - .) | (cd "$copy" && tar -xf -)
  (cd bundle && tar --exclude=.lake -cf - .) | (cd "$copy/../bundle" && tar -xf -)
  printf '\n-- e2e/stale-extractor: other sources than the checkout\n' >> "$copy/Imprimatur/Version.lean"
  stamp="$IMPRIMATUR_CACHE/toolchains/$(sed 's/.*://' examples/external/host/lean-toolchain)/sources.sha256"
  [ -f "$stamp" ] || { echo "  FAIL: the install left no stamp at $stamp"; status=1; }
  before=$(cat "$stamp" 2>/dev/null)
  if out=$(cd e2e-out/external && IMPRIMATUR_SOURCE="$copy" "$IMPRIMATUR" check --no-install 2>&1); then
    grep -q 'warning: the extractor for Lean .* was built from other sources' <<< "$out" \
      || { echo "  FAIL: check --no-install did not warn of the stale extractor:"; sed 's/^/    /' <<< "$out"; status=1; }
  else
    echo "  FAIL: check --no-install with a stale extractor"; sed 's/^/    /' <<< "$out"; status=1
  fi
  [ "$(cat "$stamp")" = "$before" ] || { echo "  FAIL: check --no-install rebuilt the extractor"; status=1; }
  if out=$(cd e2e-out/external && IMPRIMATUR_SOURCE="$copy" "$IMPRIMATUR" check 2>&1); then
    grep -q 'built from other sources than this imprimatur; rebuilding' <<< "$out" \
      || { echo "  FAIL: check did not rebuild the stale extractor:"; sed 's/^/    /' <<< "$out"; status=1; }
  else
    echo "  FAIL: check with a stale extractor"; sed 's/^/    /' <<< "$out"; status=1
  fi
  [ "$(cat "$stamp")" != "$before" ] || { echo "  FAIL: the rebuild did not change the stamp"; status=1; }
  if out=$(cd e2e-out/external && IMPRIMATUR_SOURCE="$copy" "$IMPRIMATUR" check 2>&1); then
    grep -q 'other sources' <<< "$out" && { echo "  FAIL: check rebuilt a fresh extractor:"; sed 's/^/    /' <<< "$out"; status=1; }
  else
    echo "  FAIL: check after the rebuild"; sed 's/^/    /' <<< "$out"; status=1
  fi
fi

[ $status = 0 ] && echo "e2e: all examples passed"
exit $status
