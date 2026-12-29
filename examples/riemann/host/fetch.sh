#!/usr/bin/env bash
# Fetch the proof this host rests on: the Lean community's version, at the
# revision below, with its build cache and Mathlib's, into .lake/rh. About
# 14 GB. The cache saves hours of building and proves nothing: to check the
# proof, run `lake build` in .lake/rh without it.
set -euo pipefail
cd "$(dirname "$0")"
REPO=https://github.com/leanprover-community/riemann-hypothesis
REV=e4c51f63647fd340b15d335fee469aa5e59cf9f3   # 20 December 2026, the last on Lean v4.37.0
if [ "$(git -C .lake/rh rev-parse HEAD 2>/dev/null || true)" != "$REV" ]; then
  [ -e .lake/rh/.git ] || git init -q .lake/rh
  git -C .lake/rh fetch -q --depth 1 "$REPO" "$REV"
  git -C .lake/rh checkout -q "$REV"
fi
(cd .lake/rh && lake exe cache get)
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
# The proof is some eighteen thousand modules with Mathlib and Lean, and Lean
# maps up to three files for each.
if [ -r /proc/sys/vm/max_map_count ] && [ "$(cat /proc/sys/vm/max_map_count)" -lt 262144 ]; then
  echo "fetch.sh: imprimatur will not be able to load the proof: run" >&2
  echo "  sudo sysctl vm.max_map_count=1048576" >&2
fi
