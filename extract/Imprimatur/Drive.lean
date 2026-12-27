/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Runs
import Imprimatur.Oracle

/-!
# The driver: a program run with Lean as the oracle, and its certificate

`drive E s p` runs the program `p` (`Imprimatur.Prog`) as the pure host
would from the transcript `E` and the state `s`, node by node, with one
difference: a question the transcript does not hold raw is put to Lean
(`Oracle.judge`, under the scope the pure host spells), and its judgement
is added to the raw transcript before the pure host reads it. What it returns
(`Drove`) is the run's end, the transcript grown, and the certificate that the
run is the pure host's over the transcript grown (`Runs`), which the type
checker has checked of this code: so the run the export makes *is* the
replay's over its own transcript, by `Runs.run` (docs/verified-extraction.md,
phase H, H1 and H2).

Outside the certificate, the driver does in Lean what the pure host does
not: the debug output and the logs (`Oracle.effect`), and a formula's
budget (`Host.guard`: Lean's heartbeats counted afresh and the depth a
denotation needs), under which Lean's judgements are made; a judgement
that exhausts it is recorded as what Lean threw.
-/

namespace Imprimatur.Drive

open Lean Meta Render Prog Replay

/-- What a program's drive ends with: the raw transcript grown, the end and the
state, and the certificate that the run is the pure host's over the transcript
grown. -/
structure Drove (E : Env) {α : Type} {n : Nat} (s : Replay.State) (p : Tree α n) where
  /-- The raw transcript, grown. -/
  raw : RawTable
  /-- It holds what the transcript held. -/
  ext : RawExt E.raw raw
  /-- The end. -/
  out : Except String (Out α n)
  /-- The state at the end. -/
  final : Replay.State
  /-- The run, over the transcript grown. -/
  runs : Runs (E.withRaw raw) s p out final

/-- A drive that ends where it starts, over the transcript as it is. -/
def Drove.here {E : Env} {α : Type} {n : Nat} {s : Replay.State} {p : Tree α n} {out : Except String (Out α n)}
    (h : Runs (E.withRaw E.raw) s p out s) : Drove E s p :=
  ⟨E.raw, .refl _, out, s, h⟩

/-- A question's judgement, in the raw transcript: found, or put to Lean and
added. -/
def obtain (E : Env) (s : Replay.State) (q : Op) (a : Asked q.ans) :
    MetaM (Σ' (t : RawTable) (j : RawJudgement), RawExt E.raw t ∧ t.find? (rawKey s a.kind a.args a.texts) = some j) := do
  let key := rawKey s a.kind a.args a.texts
  match hf : E.raw.find? key with
  | some j => return ⟨E.raw, j, .refl _, hf⟩
  | none =>
    let j ← Oracle.judge q a s.world.locals
    let t := E.raw.insert key j
    match hf' : t.find? key with
    | some j' => return ⟨t, j', .insert _ _ _, hf'⟩
    | none => throwError "imprimatur: a question was not found where it was recorded"

/-- Drive a program from a transcript and a state. -/
partial def drive (E : Env) (s : Replay.State) {α : Type} : {n : Nat} → (p : Tree α n) → MetaM (Drove E s p)
  | _, .done a => return .here (.done a)
  | _, .exit r => return .here (.exit r)
  | _, .fail e => return .here (.fail e)
  | _, .op q c => do
    match hq : Op.asked q with
    | none =>
      Oracle.effect q
      match hr : Replay.run E.withoutRaw s (Op.run q) with
      | (.ok b, s₁) =>
        let d ← drive E s₁ (c b)
        return ⟨d.raw, d.ext, d.out, d.final, .opOk hq hr d.runs⟩
      | (.error e, s₁) => return ⟨E.raw, .refl _, .error e, s₁, .opErr hq hr⟩
    | some a =>
      let ⟨t, j, ext, hf⟩ ← obtain E s q a
      match hr : Replay.run (E.withRaw t) s (readRaw j a.dec) with
      | (.ok b, s₁) =>
        let d ← drive (E.withRaw t) s₁ (c b)
        have h : Replay.run (E.withRaw d.raw) s (readRaw j a.dec) = (.ok b, s₁) :=
          (run_readRaw_withRaw E d.raw s j a.dec).trans ((run_readRaw_withRaw E t s j a.dec).symm.trans hr)
        return ⟨d.raw, ext.trans d.ext, d.out, d.final, .askOk hq (d.ext _ _ hf) h d.runs⟩
      | (.error e, s₁) => return ⟨t, ext, .error e, s₁, .askErr hq hf hr⟩
  | _, .isolated b => do
    let d ← drive E (initial E) b
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) (isolatedState s d.final) k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .isolatedOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error e => return ⟨d.raw, d.ext, .error e, isolatedState s d.final, .isolatedErr (hd ▸ d.runs)⟩
  | _, .framed b => do
    let d ← drive E s b
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) (framedState s d.final) k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .framedOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error e => return ⟨d.raw, d.ext, .error e, framedState s d.final, .framedErr (hd ▸ d.runs)⟩
  | _, .withLocal x bi t b => do
    let d ← drive E (pushed s x bi t) (b (mkFVar (freshVar s)))
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) (restored s d.final) k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .withLocalOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error e => return ⟨d.raw, d.ext, .error e, restored s d.final, .withLocalErr (hd ▸ d.runs)⟩
  | _, .withRenamed rs b => do
    let d ← drive E (renamed rs s) b
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) (restored s d.final) k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .withRenamedOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error e => return ⟨d.raw, d.ext, .error e, restored s d.final, .withRenamedErr (hd ▸ d.runs)⟩
  | _, .attempt b h => do
    let d ← drive E s b
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) d.final k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .attemptOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error _ =>
      let d₂ ← drive (E.withRaw d.raw) d.final h
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .attemptErr ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
  | _, .guard b h => do
    let d ← withCurrHeartbeats (Denote.withDepth (drive E s b))
    match hd : d.out with
    | .ok k =>
      let d₂ ← drive (E.withRaw d.raw) d.final k
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .guardOk ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩
    | .error e =>
      let d₂ ← drive (E.withRaw d.raw) (failedState d.final e) (h e)
      return ⟨d₂.raw, d.ext.trans d₂.ext, d₂.out, d₂.final, .guardErr ((hd ▸ d.runs).mono d₂.ext) d₂.runs⟩

/-- H1 and H2, for the run the driver made: the pure host, run over the
transcript the drive grew, answers what the drive answered and ends where it
ended. -/
theorem Drove.replays {E : Env} {α : Type} {s : Replay.State} {p : Prog α} (d : Drove E s p) :
    Replay.run (E.withRaw d.raw) s (Prog.run p) = (d.out, d.final) :=
  d.runs.run_prog

end Imprimatur.Drive
