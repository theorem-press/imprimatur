/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Record
import Imprimatur.Denote

/-!
# The judgements Lean answered, recorded for the replay

The renderer and the views ask their host (`Imprimatur.Render.Host`) for
Lean's judgements where the readings off the term are undecided, for the
elaboration of a reading, for Lean's printer and matcher, and for the
development's metadata. With `imprimatur-export --judgements`, Lean's host
records every answer here (`Imprimatur.Judgement`, in the bundle beside the
terms), each with the local context it was asked in and its arguments
interned as the formula records are (`Imprimatur.Record`), so that a hole
or a variable is named the same in every run. A pure host answers the same
questions from the transcript, and the bundle it writes must be the same: the
replay of docs/verified-extraction.md, phase F, the concrete form of its
decision 5.
-/

namespace Imprimatur.Judgements

open Lean Meta

/-- Whether judgements are recorded. -/
initialize onRef : IO.Ref Bool ← IO.mkRef false

/-- The judgements recorded so far. -/
initialize logRef : IO.Ref (Array Judgement) ← IO.mkRef #[]

/-- The questions recorded so far, each once: a judgement is a function of
its kind, its scope and its arguments, so the same question asked again
(a constant's module, asked for every rule that mentions it; a formula's
type) adds nothing. -/
initialize seenRef : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- Turn recording on or off, and start the transcript afresh. -/
def set (b : Bool) : IO Unit := do
  onRef.set b
  logRef.set #[]
  seenRef.set {}

/-- Whether judgements are recorded. -/
def on : IO Bool := onRef.get

/-- The judgements recorded since the last take. -/
def take : IO (Array Judgement) := logRef.modifyGet fun gs => (gs, #[])

/-- An answer's encoding, in the interning state of the judgement, so that
a hole the answer shares with the arguments has the arguments' name for it. -/
abbrev Enc (α : Type) := α → Record.InternM MetaM Json

/-- A term, as its index. -/
def encTerm : Enc Expr := fun e => do return toJson (← Record.term e)

/-- A truth value. -/
def encBool : Enc Bool := fun b => pure (.bool b)

/-- A string. -/
def encStr : Enc String := fun s => pure (.str s)

/-- `none` as `null`. -/
def encOpt {α : Type} (enc : Enc α) : Enc (Option α) := fun
  | some a => enc a
  | none => pure .null

/-- An array. -/
def encArr {α : Type} (enc : Enc α) : Enc (Array α) := fun xs => do return .arr (← xs.mapM enc)

/-- A reading's denotation: its term, its instance holes and its gaps; or
the error. -/
def encDenotation : Enc (Except String Denote.Denotation) := fun
  | .error msg => pure (Json.mkObj [("error", .str msg)])
  | .ok d => do
    return Json.mkObj [("term", ← encTerm d.term), ("insts", ← encArr (encTerm ∘ mkMVar) d.insts),
      ("gaps", toJson d.gaps)]

/-- An atom as a key: what it writes and what it is, less its term, which
is an argument. -/
def atomKey (a : Atom) : String :=
  s!"{a.tex}|{a.sort}|{a.isVar}|{a.name}|{a.expr.isSome}"

/-- Record a judgement: the local context as its scope, the term arguments
and the answer interned in one state. A judgement whose terms cannot be
interned (a variable outside the local context) is not recorded; the
replay then finds it missing and says so. -/
def record {α : Type} (kind : String) (args : Array Expr) (texts : Array String) (answer : α)
    (enc : Enc α) : MetaM Unit := do
  unless ← on do return
  let act : Record.InternM MetaM (Option Judgement) := do
    let scope ← Record.scope
    let args ← args.mapM Record.term
    -- The question, as the replay will ask it; asked before, the answer is
    -- in the transcript already.
    let key := s!"{kind}|{texts}|{args}|{scope.map fun b => (b.name, b.type, b.bi, b.value)}"
    if (← seenRef.get).contains key then return none
    seenRef.modify (·.insert key)
    let answer ← enc answer
    let l ← get
    return some { kind, scope, args, texts, holes := l.holes, levelHoles := l.levelHoles, answer }
  try
    if let some g ← act.run' { instantiate := false, allowDead := true } then logRef.modify (·.push g)
  catch _ => pure ()

/-- Compute an answer, and record it. -/
def recording {α : Type} (kind : String) (args : Array Expr) (texts : Array String) (act : MetaM α)
    (enc : Enc α) : MetaM α := do
  let a ← act
  record kind args texts a enc
  return a

end Imprimatur.Judgements
