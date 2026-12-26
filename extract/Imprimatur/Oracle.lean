/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Replay

/-!
# Lean as the oracle of the questions

The views' computations as syntax (`Imprimatur.Prog`) ask questions
(`Prog.Op`); the pure host answers them from the transcript
(`Replay.askOp`). This module is Lean's side of the same questions
(docs/verified-extraction.md, phase H): `ask`, what Lean answers to a
question, the act `instHostMetaM`'s method runs, one line each; `raw`, the
answer written as the transcript keeps it (`Replay.Answer`); `holes`, the
holes an answer mentions with their types, which the pure host needs to
intern later questions; and `withScope`, Lean's local context built from
the pure host's locals, under which a question is asked, so that the scope
the transcript spells is the scope Lean judged in. The driver
(`Imprimatur.Drive`) runs a program with these as its oracle. What is
trusted of the extractor afterwards is here: that `ask` is Lean's
judgement of the question, under `withScope`.
-/

namespace Imprimatur.Oracle

open Lean Meta Render Replay Prog

/-- Lean's answer to a question: the act `instHostMetaM`'s method runs.
An operation that is no question of the transcript (the cells, the logs, the
clocks) is an error: the driver answers those itself. -/
def ask : (q : Op) → MetaM q.ans
  | .instantiate e => instantiateMVars e
  | .isProp t => Meta.isProp t
  | .inferType e => Meta.inferType e
  | .defEqR a b => withReducible (isDefEq a b)
  | .isProof e => Meta.isProof e
  | .typeKey t => sortKey t
  | .print strip e explicit width => do
    let fmt ← if explicit then withOptions (pp.explicit.set · true) (leanPrinter strip e) else leanPrinter strip e
    return fmt.pretty width
  | .matcher e => leanMatcher e
  | .isMatcherApp e => Meta.isMatcherApp e
  | .moduleOf? n => do let env ← getEnv; return env.getModuleIdxFor? n >>= Compat.moduleName? env
  | .signatureMismatch p bs e => p.signatureMismatch bs e
  | .applyEquation ab args => do let (_, _, lam) ← openAbstractMVarsResult ab; return lam.beta args
  | .denote rules atoms r τ => Denote.run rules atoms r τ
  | .wellTyped e insts τ => Denote.wellTyped e insts τ
  | .agrees e d => Denote.agrees e d
  | .openHoles e => openHoles e
  | .mvarType? h => try some <$> instantiateMVars (← h.getType) catch _ => pure none
  | .docString? n => do findDocString? (← getEnv) n
  | .eqnTypes? n => do
    let some es ← getEqnsFor? n | return none
    return some (← es.mapM fun e => do return (← getConstInfo e).type)
  | .auxiliary n => do let env ← getEnv; return Trust.isRecursive env n || Trust.isAux env n
  | .delta? e => Meta.delta? e
  | .endsInProp t => forallTelescopeReducing t fun _ body => return body.isProp
  | .signature p => p.signature
  | .typeCode strip ty levelParams => do
    let openDecls := strip.toList.map (OpenDecl.simple · [])
    let fmt ← withTheReader Core.Context (fun ctx => { ctx with openDecls }) (ppExpr ty)
    let line := " ".intercalate (((fmt.pretty 100000).splitOn "\n").map (·.trimAscii.toString))
    let ctx : Views.LeanCtx := { env := ← getEnv, openDecls, bound := Views.boundNames ty levelParams }
    return (Views.renderLines ctx line "" "", line)
  | .notationConsts => do return (← Compat.notationSources.get).map (·.1)
  | _ => throwError "the operation is no question of the transcript"

/-- `none` as `null`. -/
def rawOpt {α : Type} (f : α → Answer) : Option α → Answer
  | some a => f a
  | none => .null

/-- An array. -/
def rawArr {α : Type} (f : α → Answer) (xs : Array α) : Answer := .arr (xs.map f)

/-- A question's answer, raw: the transcript's form of it, which the pure host
decodes with the question's decoder (`Replay.Op.asked`). -/
def raw : (q : Op) → q.ans → Answer
  | .instantiate _, e => .expr e
  | .isProp _, b => .bool b
  | .inferType _, e => .expr e
  | .defEqR _ _, b => .bool b
  | .isProof _, b => .bool b
  | .typeKey _, s => .str s
  | .print _ _ _ _, s => .str s
  | .matcher _, m => rawOpt (fun (app, eqns) =>
    .obj #[("params", rawArr .expr app.params), ("discrs", rawArr .expr app.discrs),
           ("alts", rawArr .expr app.alts), ("remaining", rawArr .expr app.remaining),
           ("eqns", rawArr .expr eqns)]) m
  | .isMatcherApp _, b => .bool b
  | .moduleOf? _, n => rawOpt (fun n => .str n.toString) n
  | .signatureMismatch _ _ _, o => rawOpt .str o
  | .applyEquation _ _, e => .expr e
  | .denote _ _ _ _, d =>
    match d with
    | .error msg => .obj #[("error", .str msg)]
    | .ok d => .obj #[("term", .expr d.term), ("insts", rawArr (.expr ∘ mkMVar) d.insts), ("gaps", .num d.gaps)]
  | .wellTyped _ _ _, b => .bool b
  | .agrees _ _, b => .bool b
  | .openHoles _, hs => rawArr (.expr ∘ mkMVar) hs
  | .mvarType? _, o => rawOpt .expr o
  | .docString? _, o => rawOpt .str o
  | .eqnTypes? _, o => rawOpt (rawArr .expr) o
  | .auxiliary _, b => .bool b
  | .delta? _, o => rawOpt .expr o
  | .endsInProp _, b => .bool b
  | .signature _, o => rawOpt (fun (e, ns) => .obj #[("term", .expr e), ("names", rawArr (.str ∘ Name.toString) ns)]) o
  | .typeCode _ _ _, (a, b) => .arr #[.str a, .str b]
  | .notationConsts, ns => rawArr (.str ∘ Name.toString) ns
  | _, _ => .null

/-- The terms an answer holds. -/
partial def exprs : Answer → Array Expr
  | .expr e => #[e]
  | .arr xs => xs.flatMap exprs
  | .obj fields => fields.flatMap fun (_, a) => exprs a
  | _ => #[]

/-- The holes an answer mentions, each with its type, and the holes those
types mention, and so on: what the pure host must know to intern a later
question that mentions them (`Record.termCore`). -/
def holes (a : Answer) : MetaM (Array (MVarId × Expr)) := do
  let mut out : Array (MVarId × Expr) := #[]
  let mut seen : Std.HashSet MVarId := {}
  let mut todo : Array Expr := exprs a
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    for v in (e.collectMVars {}).result do
      unless seen.contains v do
        seen := seen.insert v
        let t ← v.getType
        out := out.push (v, t)
        todo := todo.push t
  return out

/-- Lean's local context from the pure host's locals: a question is asked
under the scope the transcript spells, and under nothing else; the class
instances among the locals are in force (`withNewLocalInstances`). -/
def withScope {α : Type} (locals : Array Local) (k : MetaM α) : MetaM α := do
  let lctx := locals.foldl (fun lctx l => lctx.mkLocalDecl l.fvarId l.name l.type l.bi) LocalContext.empty
  withLCtx lctx {} (withNewLocalInstances (locals.map (mkFVar ·.fvarId)) 0 k)

/-- A question's answer, as the bundle encodes it (`Imprimatur.Judgements`):
the encoding `instHostMetaM` records, for the audit. -/
def enc : (q : Op) → Judgements.Enc q.ans
  | .instantiate _ => Judgements.encTerm
  | .isProp _ => Judgements.encBool
  | .inferType _ => Judgements.encTerm
  | .defEqR _ _ => Judgements.encBool
  | .isProof _ => Judgements.encBool
  | .typeKey _ => Judgements.encStr
  | .print _ _ _ _ => Judgements.encStr
  | .matcher _ => encMatcher
  | .isMatcherApp _ => Judgements.encBool
  | .moduleOf? _ => Judgements.encOpt (Judgements.encStr ∘ Name.toString)
  | .signatureMismatch _ _ _ => Judgements.encOpt Judgements.encStr
  | .applyEquation _ _ => Judgements.encTerm
  | .denote _ _ _ _ => Judgements.encDenotation
  | .wellTyped _ _ _ => Judgements.encBool
  | .agrees _ _ => Judgements.encBool
  | .openHoles _ => Judgements.encArr (Judgements.encTerm ∘ mkMVar)
  | .mvarType? _ => Judgements.encOpt Judgements.encTerm
  | .docString? _ => Judgements.encOpt Judgements.encStr
  | .eqnTypes? _ => Judgements.encOpt (Judgements.encArr Judgements.encTerm)
  | .auxiliary _ => Judgements.encBool
  | .delta? _ => Judgements.encOpt Judgements.encTerm
  | .endsInProp _ => Judgements.encBool
  | .signature _ => Judgements.encOpt fun (e, ns) => do
    return Json.mkObj [("term", ← Judgements.encTerm e), ("names", toJson (ns.map (·.toString)))]
  | .typeCode _ _ _ => fun (a, b) => pure (toJson #[a, b])
  | .notationConsts => Judgements.encArr (Judgements.encStr ∘ Name.toString)
  | _ => fun _ => pure .null

/-- Lean's judgement of a question, under the scope the pure host spells:
the answer, raw, with the holes it mentions; recorded for the bundle as
`instHostMetaM` records it; or, when Lean throws (the budget exhausted,
say), the message, as `leanGuard` reports it, which the pure host throws
again (`Replay.readRaw`). -/
def judge (q : Op) (a : Replay.Asked q.ans) (locals : Array Local) : MetaM RawJudgement :=
  withScope locals do
    tryCatchRuntimeEx
      (do
        let x ← ask q
        Judgements.record a.kind a.args a.texts x (enc q)
        let r := raw q x
        return { answer := .ok r, holes := ← holes r })
      (fun ex => do return { answer := .error (← ex.toMessageData.toString) })

/-- What an operation that asks nothing of the transcript does in Lean beside
its answer, which is the pure host's: the debug output, the counts of the
readings, the clock's marks, the timing and validation logs, all measured
here, so that no reading of the clock reaches the program. -/
def effect : Op → MetaM Unit
  | .eprintln s => IO.eprintln s
  | .note kind decided against what => ReadCheck.note kind decided against what
  | .mark name => leanMark name
  | .timing kind since spans fields => leanTiming kind since spans fields
  | .log spans fields => leanLog spans fields
  | _ => pure ()

end Imprimatur.Oracle
