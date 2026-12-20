/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model

/-!
# `imprimatur-verify`: the verifier, as a command

The shell of `Imprimatur.Model.verify` (docs/verified-extraction.md,
phase I): it reads the configuration, the paper's files, the bundle and the
record, loads the development for what the verifier reads of it (`Inputs`),
calls `verify`, and exits 0 exactly when it answers `true`. The theorem is
`Imprimatur.Model.verify_sound`; what is read by eye is
`Imprimatur.Model.verifyFiles` (`Model/Command.lean`), which gathers the
arguments and calls `verify`, and this file, which reads the flags and
prints the answer.

Run in the Lean project, as the extractor is (`lake env imprimatur-verify
…`), with `--root` the paper's directory.
-/

open Lean Meta Imprimatur Imprimatur.Model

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
  "usage: imprimatur-verify --bundle bundle.json [--record record.json] [--root DIR] [--config FILE] [--lib DIR]... [--explain]"

/-- Entry point: the flags, then `Imprimatur.Model.verifyFiles`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some bundle := flag args "--bundle" | IO.eprintln usage; return 2
  let paths : Paths :=
    { root := (flag args "--root").getD ".", config := (flag args "--config").getD "imprimatur.toml",
      bundle, record := (flag args "--record").getD bundle,
      libs := (flags args "--lib").map System.FilePath.mk }
  try
    let ok ← verifyFiles paths (flags args "--macro").toArray (args.contains "--explain")
    IO.println s!"verify: {ok}"
    return if ok then 0 else 1
  catch e =>
    IO.eprintln s!"imprimatur-verify: {e}"
    return 2
