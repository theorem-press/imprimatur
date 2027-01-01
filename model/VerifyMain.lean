/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model

/-!
# `imprimatur-verify`: the verifier, as a command

The shell of `Imprimatur.Model.verify` (docs/verified-extraction.md,
phases I and J): it reads the configuration, the paper's files and the
bundle, exported with its transcript and its environment, calls `verify`, and
exits 0 exactly when it answers `true`. The theorem is
`Imprimatur.Model.verify_sound`; what is read by eye is
`Imprimatur.Model.verifyFiles` (`Model/Command.lean`), which reads the
arguments and calls `verify`, and this file, which reads the flags and
prints the answer.

With `--tables` the bundle's transcript is not used: the answer is
`Imprimatur.Model.fixesAt`'s, and the theorem `fixesAt_sound`.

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
  "usage: imprimatur-verify [--root DIR] [--config FILE] [--bundle bundle.json] [--macro NAME]... [--explain]\n\
   \x20      imprimatur-verify --tables FILE [the same]   (without the transcript: docs/completion.md)\n\
   \x20      (DIR is . by default, FILE imprimatur.toml under it, and the bundle DIR/.imprimatur/bundle.json)"

/-- Entry point: the flags, then `Imprimatur.Model.verifyFiles`. -/
def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then IO.println usage; return 0
  let root : System.FilePath := (flag args "--root").getD "."
  -- The bundle is where `imprimatur build` writes it, unless one is named.
  let bundle : System.FilePath := match flag args "--bundle" with
    | some b => b
    | none => root / ".imprimatur" / "bundle.json"
  let paths : Paths :=
    { root, config := (flag args "--config").getD "imprimatur.toml", bundle,
      tables := (flag args "--tables").map fun (t : String) => (t : System.FilePath) }
  try
    if let some tables := paths.tables then
      let ok ← fixesFiles paths tables (flags args "--macro").toArray (args.contains "--explain")
      IO.println s!"fixes: {ok}"
      return if ok then 0 else 1
    let ok ← verifyFiles paths (flags args "--macro").toArray (args.contains "--explain")
    IO.println s!"verify: {ok}"
    return if ok then 0 else 1
  catch e =>
    IO.eprintln s!"imprimatur-verify: {e}"
    return 2
