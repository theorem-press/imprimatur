/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Replay
import Imprimatur.Entry
import Imprimatur.Export
import Imprimatur.Views.Display

/-!
# Replaying a bundle

`imprimatur-export --replay bundle.json` renders every entry of a bundle
again over the host that answers from the record (`Imprimatur.Replay`),
with the development's constants and the notation rules as the export had
them, and requires each view's text, its verdicts and its formula records
to come out as the bundle has them (docs/verified-extraction.md, phase F).
The views that are Lean's text or the document's index (`lean`, `meta`,
the index views) and a project's custom views are not replayed: they are
outside the theorem (decision 4).
-/

namespace Imprimatur.Replay

open Lean Meta Render

/-- The replay's context from Lean's: the data as it is, the cells the
replay's own. The scope and the atoms are a rendering's, empty at the
start; the synonym equations come from the record. -/
def ctxOf (c : Ctx MetaM) (used : Cell ReplayM (Array String)) : Ctx ReplayM :=
  { rules := c.rules, metavars := c.metavars, variant := c.variant, strip := c.strip, used,
    rawVars := c.rawVars, callVars := c.callVars, subscriptVars := c.subscriptVars, casesMatch := c.casesMatch,
    listLiterals := c.listLiterals, grammarLists := c.grammarLists, links := c.links,
    variableTypes := c.variableTypes, packLinks := c.packLinks, document := c.document, key := c.key,
    view := c.view, root := c.root, imports := c.imports, checkSignatures := c.checkSignatures, env := c.env,
    coe := c.coe, categories := c.categories, categoriesStyle := c.categoriesStyle,
    synonymTemplates := c.synonymTemplates, conventions := c.conventions, rulesStyles := c.rulesStyles,
    ruleLabels := c.ruleLabels, categoryArgs := c.categoryArgs, record := c.record, grammar := c.grammar }

/-- What replaying a view found: its text or its error, the problems the
validator reported, and the formulas recorded. -/
structure Rendered where
  /-- The text, or the error. -/
  result : Except String String
  /-- The problems. -/
  problems : Array String
  /-- The formula records. -/
  formulas : Array Formula

/-- Run a view over the replay's context, as `Entry.runRendered` runs it
over Lean's: the formulas read back when the settings say so, with the
grammar and the synonym equations in the context. -/
def runView (s : Settings) (base : Ctx MetaM) (variant : Option String) (view : String)
    (act : Ctx ReplayM → ReplayM String) : ReplayM Rendered := do
  let used ← cell #[]
  let problems ← cell #[]
  let mut ctx := ctxOf { base with variant, view } used
  if s.validate then
    let g := Validate.notationGrammar ctx.rules variant ctx.callVars ctx.subscriptVars ctx.casesMatch
      ctx.listLiterals
    let eqs ← synonyms ctx.rules variant
    if (← (IO.getEnv "IMPRIMATUR_REPLAY_DEBUG" : BaseIO _)) == some "1" then
      discard <| (IO.eprintln s!"replay: {view}: {eqs.size} synonym equations of {ctx.rules.size} rules" : IO Unit).toBaseIO
    ctx := { ctx with problems := some problems, grammar := some g, synonyms := eqs,
                      synonymTemplates := Synonyms.synonymTemplates ctx.rules variant g }
  discard <| takeFormulas
  let result ← try .ok <$> act ctx catch e => pure (.error e)
  return { result, problems := ← problems.get, formulas := ← takeFormulas }

/-- A view of an entry, rendered over the replay, for the views the theorem
covers; `none` for the others. `c` is the declaration the key names, `g` the
group of rules, `ds` the display's declarations. -/
def renderView (s : Settings) (base : Ctx MetaM) (c : Option ConstantInfo) (g : Option RuleGroup)
    (ds : Option (Array Name)) (extra : Array (String × String)) (v : String) : ReplayM (Option Rendered) := do
  let spec := parseViewSpec v
  let spec := { spec with opts := spec.opts ++ extra }
  let run (act : Ctx ReplayM → ReplayM String) : ReplayM (Option Rendered) :=
    some <$> runView s base spec.variant v act
  match c with
  | some c =>
    if spec.base == "math" || spec.base == "prose" then
      run fun ctx => do
        let c ← if spec.opts.any (·.1 == "unfold") then (Views.unfoldConst c).run ctx else pure c
        if spec.base == "math" then (Views.mathViewWith c s.width spec.opts).run ctx
        else (Views.proseView c s.width spec.opts).run ctx
    else if spec.base == "rules" then
      let ctors := match c with
        | .inductInfo i => i.ctors.toArray
        | .ctorInfo _ => #[c.name]
        | _ => #[]
      if ctors.isEmpty then return none
      run (Views.rulesView (Views.selectCtors ctors (spec.opt "include") (spec.opt "exclude"))).run
    else if spec.base == "clauses" then
      run (Views.clausesView #[c.name] spec.types).run
    else if spec.base == "grammar" && spec.opts.any (·.1 == "display") then
      run (Views.displayGrammarView #[c.name] (spec.opt "include") (spec.opt "exclude")).run
    else if spec.base == "grammar" then
      run (Views.grammarView c (spec.opt "include") (spec.opt "exclude")).run
    else return none
  | none =>
    match ds, g, spec.base with
    | some ds, _, "clauses" => run (Views.clausesView ds spec.types).run
    | some ds, _, "grammar" => run (Views.displayGrammarView ds (spec.opt "include") (spec.opt "exclude")).run
    | _, some g, "rules" =>
      run (Views.rulesView (Views.selectCtors g.ctors (spec.opt "include") (spec.opt "exclude"))).run
    | _, _, _ => return none

/-- The report of a replay. -/
structure Report where
  /-- Entries replayed. -/
  entries : Nat := 0
  /-- Views rendered again. -/
  views : Nat := 0
  /-- Views the theorem does not cover, left alone. -/
  skipped : Nat := 0
  /-- Views that came out otherwise than the bundle has them, each described. -/
  problems : Array String := #[]
  /-- Questions asked and not on record. -/
  missing : Array String := #[]
  /-- What failed under a formula's budget. -/
  failures : Array String := #[]

/-- The report as the command prints it. -/
def Report.render (r : Report) : String :=
  String.join (r.problems.toList.map (· ++ "\n")) ++
  String.join (r.missing.toList.map fun q => s!"no judgement on record: {q}\n") ++
  String.join (r.failures.toList.map fun f => s!"failed under a formula's budget: {f}\n") ++
  s!"replay: {r.entries} entries, {r.views} views rendered again, {r.skipped} not covered, \
     {r.problems.size} differ, {r.missing.size} judgements missing\n"

/-- Replay a bundle: each entry's covered views rendered again over the
record, against the bundle's text, verdicts and formula records. The
contexts are Lean's per notation variant, for their data. -/
def replayBundle (env : Environment) (b : Bundle (Image TeX) Verdict) (settings : Settings) : IO Report := do
  let coreCtx : Core.Context := { fileName := "<imprimatur-replay>", fileMap := default }
  let ctxFor (variant : Option String) : IO (Ctx MetaM) := do
    let act : MetaM (Ctx MetaM) := do renderCtx settings variant (← IO.mkRef #[])
    let (c, _) ← (act.run' {} {}).toIO coreCtx { env }
    return c
  -- The contexts, once per variant.
  let variants := (b.entries.flatMap fun (_, e) => e.statement.views.map fun (v, _) => (parseViewSpec v).variant)
    |>.foldl (fun a v => if a.contains v then a else a.push v) #[]
  let mut ctxs : Array (Option String × Ctx MetaM) := #[]
  for v in variants do ctxs := ctxs.push (v, ← ctxFor v)
  let replay : ReplayM Report := do
    let mut r : Report := {}
    for (key, e) in b.entries do
      if key.endsWith challengeSuffix then continue
      r := { r with entries := r.entries + 1 }
      let entry := (projectEntries env).find? (·.1 == key)
      let extra := (entry.map (·.2.2)).getD #[]
      let disp := ((projectDisplays env).find? (·.1 == key)).map (·.2)
      let c? : Option ConstantInfo := match entry, disp with
        | some (_, d, _), _ => env.find? d
        | none, some _ => none
        | none, none => env.find? (toName key)
      let group := (projectGroups env).find? (·.title == key)
      for (v, text) in e.statement.views do
        let some (_, base) := ctxs.find? (·.1 == (parseViewSpec v).variant) | continue
        match ← renderView settings { base with key } c? group disp extra v with
        | none => r := { r with skipped := r.skipped + 1 }
        | some got =>
          r := { r with views := r.views + 1 }
          let at_ := s!"{key} ({v})"
          match got.result with
          | .error msg => r := { r with problems := r.problems.push s!"{at_}: the replay failed: {msg}" }
          | .ok text' =>
            unless text' == text do
              r := { r with problems := r.problems.push s!"{at_}: the text differs\n  bundle: {text}\n  replay: {text'}" }
            if settings.validate then
              let recorded := ((e.statement.validation.find? (·.1 == v)).map (·.2)).getD #[]
              unless got.problems == recorded do
                r := { r with problems := r.problems.push s!"{at_}: the verdicts differ\n  bundle: {recorded}\n  replay: {got.problems}" }
              let formulas := ((e.statement.formulas.find? (·.1 == v)).map (·.2)).getD #[]
              unless got.formulas == formulas do
                let fields (f : Formula) : List (String × String) :=
                  [("tex", f.tex), ("explicit", toString f.explicit), ("verdict", f.verdict),
                   ("scope", toString (f.scope.map fun b => (b.name, b.type))), ("holes", toString f.holes),
                   ("level_holes", toString f.levelHoles), ("part", toString f.part),
                   ("normalised", toString f.normalised), ("denotation", toString f.denotation),
                   ("skeleton", toString f.skeleton), ("agrees", toString f.agrees)]
                let where_ := match (formulas.zip got.formulas).findIdx? (fun (a, b) => a != b) with
                  | some i =>
                    let fa := fields formulas[i]!
                    let fb := fields got.formulas[i]!
                    let diffs : List String := (fa.zip fb).filterMap fun (p : (String × String) × (String × String)) =>
                      if p.1.2 != p.2.2 then some s!"\n  {p.1.1}: bundle {p.1.2}; replay {p.2.2}" else none
                    s!"formula {i} (${formulas[i]!.tex}$){String.join diffs}"
                  | none => s!"{formulas.size} recorded, {got.formulas.size} replayed"
                r := { r with problems := r.problems.push s!"{at_}: the formula records differ at {where_}" }
    return { r with missing := (← get).missing, failures := (← get).failures }
  match ← (Replay.run b.terms b.judgements replay).toBaseIO with
  | .ok (r, _) => return r
  | .error e => return { problems := #[s!"the replay failed: {e}"] }

end Imprimatur.Replay
