/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model

/-!
# `imprimatur-verify`: the verifier, as a command

The shell of `Imprimatur.Model.verify` (docs/verified-extraction.md,
phases I and J): it reads the configuration, the paper's files and the
bundle, exported with its record and its environment, calls `verify`, and
exits 0 exactly when it answers `true`. The theorem is
`Imprimatur.Model.verify_sound`; what is read by eye is
`Imprimatur.Model.verifyFiles` (`Model/Command.lean`), which reads the
arguments and calls `verify`, and this file, which reads the flags and
prints the answer.

It loads no Lean development and needs no Lean project: run it anywhere,
with `--root` the paper's directory. That the bundle's environment is a
development's is `imprimatur audit`'s to say.
-/

open Imprimatur Imprimatur.Model

/-- `--flag value`. -/
def flag (args : List String) (name : String) : Option String :=
  match args.dropWhile (· != name) with
  | _ :: v :: _ => some v
  | _ => none

/-- Every value of a repeated `--flag value`. -/
def flags : List String → String → List String
  | a :: v :: rest, name => if a == name then v :: flags rest name else flags (v :: rest) name
  | _, _ => []

/-- The usage message. -/
def usage : String :=
  "usage: imprimatur-verify --bundle bundle.json [--root DIR] [--config FILE] [--macro NAME]... [--explain]"

/-- Entry point: the flags, then `Imprimatur.Model.verifyFiles`. -/
def main (args : List String) : IO UInt32 := do
  let some bundle := flag args "--bundle" | IO.eprintln usage; return 2
  let paths : Paths :=
    { root := (flag args "--root").getD ".", config := (flag args "--config").getD "imprimatur.toml",
      bundle }
  try
    let ok ← verifyFiles paths (flags args "--macro").toArray (args.contains "--explain")
    IO.println s!"verify: {ok}"
    return if ok then 0 else 1
  catch e =>
    IO.eprintln s!"imprimatur-verify: {e}"
    return 2
