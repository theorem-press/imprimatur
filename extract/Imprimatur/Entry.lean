/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import ImprimaturBundle.Bundle
import Imprimatur.TeX
import Imprimatur.Compat
import Imprimatur.Requests
import Imprimatur.Views.Lean
import Imprimatur.Trust
import Imprimatur.Axioms
import Imprimatur.Packs
import Imprimatur.Views.Math
import Imprimatur.Views.Rules
import Imprimatur.Views.Grammar
import Imprimatur.CustomViews
import Imprimatur.Views.Index
import Imprimatur.Driven
import Imprimatur.Views.Display
import Imprimatur.Looked

/-!
# Bundle entries

For each requested key, an entry (DESIGN §8): the declaration's kind, source
location, docstring, axioms, `sorry` status, the macros its views use, and
its views. A view that fails to render is recorded under `errors`.

The `meta` view (DESIGN §7.3) holds the source location, axioms, `sorry`
status and docstring:

```latex
\LeanMeta{\leanmetasource{}}{propext, Quot.sound}{\LeanSorryFree}{The docstring.}
```

The splicer fills `\leanmetasource{}` according to the active profile
(DESIGN §11), because profiles are chosen when splicing, not when extracting.
-/

namespace Imprimatur

open Lean Meta

/-- The kind of a constant, as recorded in the bundle. -/
def kindOf (env : Environment) (c : ConstantInfo) : Kind :=
  match c with
  | .thmInfo _ => .theorem
  | .axiomInfo _ => .axiom
  | .opaqueInfo _ => .opaque
  | .defnInfo _ => if isInstanceCore env c.name then .instance else .definition
  | .inductInfo _ => if isStructure env c.name then .structure else .inductive
  | .ctorInfo _ => .constructor
  | .recInfo _ => .recursor
  | .quotInfo _ => .quotient

/-- A file under a Lake dependency, `…/.lake/packages/NAME/PATH`: the package
and the path inside it. -/
def packagedPath (abs : String) : Option (String × String) :=
  match abs.splitOn "/.lake/packages/" with
  | [] | [_] => none
  | parts =>
    match parts.getLast!.splitOn "/" with
    | name :: p@(_ :: _) => some (name, "/".intercalate p)
    | _ => none

/-- The source file of a constant and its line: relative to `root`, or, for
a dependency's, to its package with the package named (DESIGN §11). A file
outside both is named by its module (`A/B.lean`), so the bundle never holds
an absolute path (DESIGN §8). -/
def sourceOf (root : System.FilePath) (n : Name) : MetaM (Option Source) := do
  let some ranges ← findDeclarationRanges? n | return none
  let env ← getEnv
  let line := ranges.selectionRange.pos.line
  let some idx := env.getModuleIdxFor? n
    | -- A constant a notation file defines (`Compat.elaborateNotation`): its
      -- file as the configuration names it, relative to the document.
      let some (_, path) := (← Compat.notationSources.get).find? (·.1 == n) | return none
      return some { path, line }
  let some mod := Compat.moduleName? env idx | return none
  let byModule := "/".intercalate (mod.components.map (·.toString)) ++ ".lean"
  let sp ← getSrcSearchPath
  match ← sp.findModuleWithExt "lean" mod with
  | some p =>
    let abs ← IO.FS.realPath p
    if let some (package, path) := packagedPath abs.toString then
      return some { path, line, package }
    let rootAbs ← IO.FS.realPath root
    let pre := rootAbs.toString ++ "/"
    if abs.toString.startsWith pre then
      return some { path := (abs.toString.drop pre.length).toString, line }
    return some { path := byModule, line }
  | none => return some { path := byModule, line }

/-- The axioms a constant depends on, sorted. -/
def axiomsOf (n : Name) : MetaM (Array Name) := do
  let ax ← Axioms.collect n
  return ax.qsort (·.toString < ·.toString)

/-- The macros a piece of TeX uses, sorted and without repeats. -/
def macrosOf (tex : String) : Array String := Id.run do
  let cs := tex.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' && i + 1 < cs.size && cs[i + 1]!.isAlpha then
      let mut j := i + 1
      while j < cs.size && cs[j]!.isAlpha do j := j + 1
      let m := "\\" ++ String.ofList (cs.extract (i + 1) j).toList
      unless out.contains m do out := out.push m
      i := j
    else
      i := i + 1
  return out.qsort (· < ·)

/-- The `meta` view. -/
def metaView (axioms : Array Name) (usesSorry : Bool) (doc : Option String) : String :=
  let ax := ", ".intercalate (axioms.map (TeX.escape ·.toString)).toList
  let status := if usesSorry then "\\LeanUsesSorry" else "\\LeanSorryFree"
  let docTeX := TeX.markdown (doc.getD "")
  s!"\\LeanMeta\{\\leanmetasource\{}}\{{ax}}\{{status}}\{{docTeX}}"

/-- Run one stage of an entry with a fresh heartbeat budget. A failure,
including running out of heartbeats (a runtime exception, which `try` alone
doesn't catch), becomes an error message rather than ending the export. -/
def guarded {α : Type} (x : MetaM α) : MetaM (Except String α) := do
  let ctx ← read
  let st ← get
  let r : Except String (α × Meta.State) ← (Core.tryCatchRuntimeEx
    (do return .ok (← withCurrHeartbeats (x.run ctx st)))
    (fun e => do return .error (← e.toMessageData.toString)) : CoreM _)
  match r with
  | .ok (a, st') => set st'; return .ok a
  | .error msg => return .error msg

/-- Views this extractor renders. -/
def knownViews : List String := ["lean", "meta"]

/-- The selected packs' rules for an environment, computed once per export:
the packs' names, and the rules. -/
initialize packCache : IO.Ref (Option (Array String × Array NotationRule)) ← IO.mkRef none

/-- What deriving the packs' sorts found to say, for the export to report. -/
initialize packWarnings : IO.Ref (Array String) ← IO.mkRef #[]

/-- The number of explicit arguments a constant of this type takes: the
arguments a pattern matches. -/
def explicitArity (ty : Expr) : MetaM Nat :=
  forallTelescope ty fun xs _ =>
    xs.foldlM (fun n x => do return if (← x.fvarId!.getBinderInfo) == .default then n + 1 else n) 0

/-- Whether a rule writes its constant whatever its arguments are. -/
def NotationRule.generic (r : NotationRule) : Bool :=
  match r.pat with
  | .app _ args => args.all (fun | .var _ => true | _ => false) && r.hides.isEmpty && r.guards.isEmpty
  | _ => false

/-- Whether the productions `prods` already read a rule's template, its
variables as atoms of their sorts, at the rule's sort: a template spelled
with other rules' tokens (`\{a\} \cup s`, a singleton and a union;
`(-1)^{n}`, a power) prints formulas that read both ways. -/
def composes (prods : Array Validate.Prod) (r : NotationRule) : Bool := Id.run do
  let vars := r.pat.vars.map (·.toString)
  let some parts := (splitTemplate r.template vars).toOption | return false
  let atom (v : String) : String := "\\ImprimaturHole" ++ String.ofList (v.toList.filter Char.isAlpha)
  let ts := parts.foldl (fun acc p => match p with
    | .inl t => acc ++ Validate.tokenize t
    | .inr v => acc.push (atom v)) #[]
  let sortOf (v : String) : String := ((r.holeSorts.find? (·.1.toString == v)).map (·.2)).getD "*"
  let atoms := vars.map fun v => Validate.atomProd (atom v) (sortOf v)
  let (rs, _) := Validate.readBack (Validate.formulaGrammar prods atoms ts) ts r.sort
  return !rs.isEmpty

/-- The selected packs' rules for this environment. A pack names its
constants rather than elaborating them, so the sorts it reads a rule at
come from Lean's type of the constant here (`Pat.sorts`,
docs/notation-types.md) wherever the pack leaves them unknown; a sort the
pack states stays, as its author's word (`!`, a datum, which Lean's types
do not express), and each that Lean's type contradicts is a warning. A rule
for a constant this environment lacks never matches, and would only
enlarge the read-back grammar: it is dropped.

The `informath` packs are a lexicon, made for another tool, and their rules are
screened against `prior` (the project's rules) and the rules kept before
them: one is dropped when its constant already has a rule for any
arguments, when its arity is not the constant's here, when the read-back
cannot parse its template, or when its template has the tokens of a rule
kept or of a built-in form (the function arrow), with holes at the same
places: whatever the sorts, since casts bridge sorts the lexicon's authors
kept apart (`PNat.Prime` and `Nat.Prime`, `Int.gcd` and `Nat.gcd`), and
every formula either printed would be ambiguous; or when the rules kept
already read its template (`composes`). Its rules come most used
first, so of two that print alike the more used is kept. The count of rules
left out is a warning. -/
def packRules (packs : Array String) (prior : Array NotationRule := #[]) :
    MetaM (Array NotationRule × Array String) := do
  let env ← getEnv
  let mut rules : Array NotationRule := #[]
  let mut warnings : Array String := #[]
  -- For the screen: constants with a rule for any arguments, and the kept
  -- rules' productions by their tokens.
  let mut generic : NameSet := {}
  let mut byShape : Std.HashMap (List String) (Array Validate.Prod) := {}
  let mut screened := 0
  let mut prods : Array Validate.Prod := Validate.builtins
  for p in Validate.builtins do
    byShape := byShape.insert p.shape ((byShape.getD p.shape #[]).push p)
  for r in prior do
    if r.variant.isNone then
      if r.generic then generic := generic.insert r.head
      if let some p := Validate.ofRule r then
        byShape := byShape.insert p.shape ((byShape.getD p.shape #[]).push p)
        prods := prods.push p
  for r in Packs.select packs do
    let .app h args := r.pat | rules := rules.push r; continue
    unless env.contains h do continue
    let lexicon := r.origin.startsWith "pack informath"
    if lexicon then
      if generic.contains h then screened := screened + 1; continue
      let some ci := env.find? h | continue
      unless (← explicitArity ci.type) == args.size do screened := screened + 1; continue
    let (holes, sort) ← r.pat.sorts
    let mut r' := r
    let disagree (what stated found : String) : String :=
      s!"{r.origin}: {h}: the pack reads {what} at sort {stated}, but Lean's type gives {found}"
    if r.sort == "*" then r' := { r' with sort }
    else unless Validate.compat r.sort sort do warnings := warnings.push (disagree "the result" r.sort sort)
    let mut hs := r.holeSorts
    for (v, found) in holes do
      match hs.findIdx? (·.1 == v) with
      | some i =>
        let stated := hs[i]!.2
        if stated == "*" then hs := hs.set! i (v, found)
        else unless Validate.compat stated found do
          warnings := warnings.push (disagree s!"the hole {v}" stated found)
      | none => hs := hs.push (v, found)
    r' := { r' with holeSorts := hs }
    let prod := Validate.ofRule r'
    if lexicon then
      let some p := prod | screened := screened + 1; continue
      if (byShape.getD p.shape #[]).any (fun q => q.name != p.name) then screened := screened + 1; continue
      if composes prods r' then screened := screened + 1; continue
    if r'.generic then generic := generic.insert h
    if let some p := prod then
      byShape := byShape.insert p.shape ((byShape.getD p.shape #[]).push p)
      prods := prods.push p
    rules := rules.push r'
  if screened > 0 then
    warnings := warnings.push s!"packs informath: {screened} rules left out, as the project or another \
      pack writes their constants, their arity is not Lean's here, or they would print alike a rule kept"
  return (rules, warnings)

/-- The rendering context for the notation in scope: the project's rules and
the selected packs. `used` collects the rules that fire. -/
def renderCtx (s : Settings) (variant : Option String) (used : IO.Ref (Array String))
    (key : String := "") (root : System.FilePath := ".") : MetaM (Render.Ctx MetaM) := do
  let env ← getEnv
  let style (k v : String) := (projectStyles env).find? (·.1 == k) == some (k, v)
  let categoriesStyle := ((projectStyles env).find? (·.1 == "categories")).map (·.2) |>.getD "loose"
  let rawVars := style "names" "raw"
  let callVars := style "applied_variables" "call"
  let subscriptVars := style "applied_variables" "subscript"
  let casesMatch := style "pattern_matching" "cases"
  let listLiterals := style "lists" "literal"
  let grammarLists := ((projectStyles env).find? (·.1 == "grammar_lists")).map (·.2) |>.getD "dots"
  let seriesComma := style "series_comma" "on"
  let links := !style "links" "off"
  let variableTypes := links && !style "variable_types" "off"
  -- A pack rule's symbols link when an index of the document lists the packs.
  let packLinks := s.document.blocks.any fun b =>
    let v := parseViewSpec b.view
    v.base == "vocabulary" && v.opts.any (· == ("packs", "true"))
  let cached ← match ← packCache.get with
    | some (ps, rs) => if ps == s.notationPacks then pure (some rs) else pure none
    | none => pure none
  let packs ← match cached with
    | some rs => pure rs
    | none => do
      let (rs, ws) ← packRules s.notationPacks (projectRules env)
      packCache.set (some (s.notationPacks, rs))
      -- Once per export, with the packs: the rules that print alike.
      packWarnings.modify (· ++ ws ++ Validate.alikeRules (projectRules env ++ rs))
      pure rs
  let checkSignatures := (← IO.getEnv "IMPRIMATUR_CHECK_SIGNATURES").isSome
  -- The environment's view and the coercion functions, taken once (phase D).
  let genv ← Render.gatherEnv
  let coeTable := Skeleton.coercionTable env (projectRules env ++ packs)
  let coe := Skeleton.coercions coeTable
  -- With the transcript, each name the views look up is noted, for the bundle's
  -- environment (`Imprimatur.Looked`, docs/verified-extraction.md, phase J).
  let noting ← Judgements.on
  let genv := if noting then Looked.env genv else genv
  let coe := if noting then Looked.coe coe else coe
  return { rules := Validate.canonSorts (projectRules env ++ packs), checkSignatures, packLinks, variableTypes, env := genv, coe,
           metavars := projectMetavars env, variant, strip := s.stripNamespaces, used := Render.Cell.ofRef used,
           rawVars, callVars, subscriptVars, casesMatch, listLiterals, grammarLists, seriesComma, links,
           document := s.document, key, root, imports := s.imports,
           categories := projectCategories env, categoriesStyle, conventions := projectConventions env,
           rulesStyles := projectRulesStyles env, ruleLabels := projectRuleLabels env,
           categoryArgs := projectCategoryArgs env }

/-- The notation's grammars and synonym template readings computed so far,
by `validatingCtx`'s key. -/
initialize grammarCache : IO.Ref (Array (String × Validate.Grammar × Array (NotationRule × Validate.Reading))) ←
  IO.mkRef #[]

/-- The context for a view whose formulas are read back: with the grammar of
the notation in scope (`Validate.notationGrammar`) and the synonym rules'
equations and templates (`Imprimatur.Synonyms`), which Lean elaborates once
per notation and the renderer takes as data. -/
def validatingCtx (ctx : Render.Ctx MetaM) : MetaM (Render.Ctx MetaM) := do
  -- The grammar and the synonyms' template readings are pure functions of
  -- the rules, the variant and the styles, the same for every view of an
  -- export: computed once (each template is read back in the whole grammar).
  let key := s!"{Synonyms.cacheKey ctx.rules ctx.variant}|{ctx.callVars}|{ctx.subscriptVars}|\
    {ctx.casesMatch}|{ctx.listLiterals}"
  let (g, templates) ← match (← grammarCache.get).find? (·.1 == key) with
    | some (_, g, ts) => pure (g, ts)
    | none =>
      let g := Validate.notationGrammar ctx.rules ctx.variant ctx.callVars ctx.subscriptVars ctx.casesMatch
        ctx.listLiterals
      let ts := Synonyms.synonymTemplates ctx.rules ctx.variant g
      grammarCache.modify (·.push (key, g, ts))
      pure (g, ts)
  -- The equations are Lean's elaboration: recorded for the replay as data
  -- of the notation (`Imprimatur.Judgements`).
  let synonyms ← Judgements.recording "synonyms" #[] #[ctx.variant.getD ""]
    (Synonyms.synonymEquations ctx.rules ctx.variant g)
    (Judgements.encArr fun (r, ab) => do
      return Json.mkObj [("rule", .str (Synonyms.ruleKey r)), ("term", ← Judgements.encTerm ab.expr),
        ("mvars", toJson ab.numMVars), ("params", toJson (ab.paramNames.map (·.toString)))])
  return { ctx with grammar := some g, synonyms, synonymTemplates := templates }

/-- Run a view that renders mathematics. The formulas it renders are read
back unless the configuration says not to (DESIGN §18.4); the problems
found come back with the view's text. -/
def runRendered (s : Settings) (variant : Option String) (used : IO.Ref (Array String))
    (key : String) (act : Render.Ctx MetaM → MetaM String) (root : System.FilePath := ".")
    (view : String := "") (prog : Option (Render.Ctx Prog → Prog String) := none) :
    MetaM (Except String String × Array String) := do
  let t0 ← IO.monoMsNow
  let ctx ← renderCtx s variant used key root
  let problems ← IO.mkRef #[]
  let ctx ← if s.validate then
      validatingCtx { ctx with problems := some (Render.Cell.ofRef problems) }
    else pure ctx
  let ctx := { ctx with view }
  -- The context and the grammar are the view's setup; the rest is rendering.
  let tSetup ← IO.monoMsNow
  discard <| Record.takeFormulas
  -- A view the theorem covers is run by the driver (`Imprimatur.Driven`,
  -- docs/verified-extraction.md, phase H), unless `IMPRIMATUR_DRIVE=0`.
  let (r, ps) ← match prog, ← Driven.on with
    | some p, true =>
      match ← guarded (Driven.runView ctx used p) with
      | .ok rp => pure rp
      | .error msg => pure (.error msg, #[])
    | _, _ => do
      let r ← guarded (act ctx)
      pure (r, ← problems.get)
  let ps := Render.dedupOnce ps
  -- What was recorded of the view's formulas, for the audit (`Imprimatur.Record`).
  if s.validate then Record.recordView view (← Record.takeFormulas)
  Timing.event "view" ((← IO.monoMsNow) - t0)
    [("key", Lean.toJson key), ("view", Lean.toJson view), ("setup_ms", Lean.toJson (tSetup - t0)),
     ("problems", Lean.toJson ps.size)]
  return (r, ps)

/-- A logger of an entry's stages (`Imprimatur.Timing`): each call records
the time since the last, under the stage's name. IMPRIMATUR_TRACE=1 also
reports it as it ends. -/
def stageLogger (key : String) : MetaM (String → MetaM Unit) := do
  let trace ← (IO.getEnv "IMPRIMATUR_TRACE" : IO _)
  let last ← IO.mkRef (← IO.monoMsNow)
  return fun what => do
    let now ← IO.monoMsNow
    Timing.event "stage" (now - (← last.get)) [("key", Lean.toJson key), ("stage", Lean.toJson what)]
    last.set now
    if trace == some "1" then IO.eprintln s!"imprimatur-export: {key}: {what} ({now})"

/-- A dependency cone as the bundle writes it: its size, the untrusted
constants in it, and why each is untrusted. -/
def coneOf (cone : Trust.Cone) : Cone :=
  let untrusted := cone.issues.map (·.1.toString) |>.foldl (fun a n => if a.contains n then a else a.push n) #[]
  { size := cone.members.size, untrusted,
    reasons := untrusted.map fun n => (n, (cone.issues.filter (·.1.toString == n)).map (·.2.name)) }

/-- The verdict on a declaration, of the axioms its proof uses and of its
cone, where the walk ended; without a cone, an empty one. The export
writes it, and the audit computes it again (docs/verified-extraction.md,
phase J, check 4). -/
def declVerdict (axioms : Array Name) (coneR : Except String Trust.Cone) : Verdict :=
  let cone : Trust.Cone := match coneR with
    | .ok k => k
    | .error _ => { members := #[], issues := #[] }
  { axioms := axioms.map (·.toString), usesSorry := axioms.contains ``sorryAx, cone := some (coneOf cone) }

/-- The verdict on a group's or a display's members: their cones united,
and whether any depends on `sorry`; with the cone, and what the walk said
where it failed. It has no axioms of its own, since its members are
constructors or definitions, whose axioms are the compiler's and differ
between toolchains. -/
def groupVerdict (trusted : Array Name) (cis : Array ConstantInfo) :
    MetaM (Verdict × Trust.Cone × Option String) := do
  let mut cone : Trust.Cone := { members := #[], issues := #[] }
  let mut failed : Option String := none
  let mut axioms : Array Name := #[]
  for ci in cis do
    match ← guarded (Trust.cone trusted ci) with
    | .ok k => cone := cone.union k
    | .error msg => if failed.isNone then failed := some msg
    if let .ok ax ← guarded (axiomsOf ci.name) then
      axioms := axioms ++ ax.filter (!axioms.contains ·)
  return ({ axioms := #[], usesSorry := axioms.contains ``sorryAx,
            cone := if cis.isEmpty then none else some (coneOf cone) }, cone, failed)

/-- The entry for a title: a `latex_group` of rules or a `latex_display`,
which names several declarations. It states what they state: its hash and
cone are theirs, united. -/
def groupEntry (s : Settings) (r : Request) (g : Option RuleGroup) (used : IO.Ref (Array String))
    (extra : Array (String × String) := #[]) (root : System.FilePath := ".")
    (disp : Option (Array Name) := none) : MetaM (Entry (Image TeX) Verdict) := do
  let mut views : Array (String × String) := #[]
  let mut errors : Array (String × String) := #[]
  let mut validation : Array (String × Array String) := #[]
  let stage ← stageLogger r.key
  for v in r.views do
    let spec := parseViewSpec v
    let spec := { spec with opts := spec.opts ++ extra }
    let custom := (projectViews (← getEnv)).any (·.1 == spec.base)
    let run := fun act => runRendered s spec.variant used r.key act root (view := v)
      (prog := if custom then none else Driven.viewAct (m := Prog) s.width none g disp extra v)
    if Views.indexViews.contains spec.base then
      -- A view that indexes the document (`Views/Index.lean`). Its rows are
      -- what the formulas link to, so the formulas in them do not link.
      let (res, ps) ← run (withReader (fun c => { c with links := false })
        (Views.runIndexView spec.base (sourceOf root) axiomsOf spec.opts)).run
      validation := validation.push (v, ps)
      match res with
      | .ok t => views := views.push (v, t)
      | .error msg => errors := errors.push (v, msg)
    else if let some (_, fn) := (projectViews (← getEnv)).find? (·.1 == spec.base) then
      let (res, ps) ← run (runCustomView fn r.key none spec.opts).run
      validation := validation.push (v, ps)
      match res with
      | .ok t => views := views.push (v, t)
      | .error msg => errors := errors.push (v, msg)
    else if let (some ds, "clauses") := (disp, spec.base) then
      -- A display of definitions (`latex_display`).
      let (res, ps) ← run (Views.clausesView ds spec.types (spec.opt "include") (spec.opt "exclude")).run
      validation := validation.push (v, ps)
      match res with
      | .ok t => views := views.push (v, t)
      | .error msg => errors := errors.push (v, msg)
    else if let (some ds, "grammar") := (disp, spec.base) then
      -- A display of grammars (`latex_display`, `grammar|display`).
      let (res, ps) ← run (Views.displayGrammarView ds (spec.opt "include") (spec.opt "exclude")).run
      validation := validation.push (v, ps)
      match res with
      | .ok t => views := views.push (v, t)
      | .error msg => errors := errors.push (v, msg)
    else if let (some g, "rules") := (g, spec.base) then
      let ctors := Views.selectCtors g.ctors (spec.opt "include") (spec.opt "exclude")
      let (res, ps) ← run (Views.rulesView ctors).run
      validation := validation.push (v, ps)
      match res with
      | .ok t => views := views.push (v, t)
      | .error msg => errors := errors.push (v, msg)
    else errors := errors.push (v, s!"{r.key} names no declaration, so only a group's rules view, a display's clauses or grammar view, or a custom view applies, not {v}")
  let allTeX := String.join (views.toList.map (·.2))
  stage "views"
  let formulas ← Record.takeViews
  -- The group's statement is its members': their types, with their cones
  -- united, hashed together. Its verdict is their cone and whether any
  -- depends on `sorry`; it has no axioms of its own, since its members are
  -- constructors or definitions, whose axioms are the compiler's and differ
  -- between toolchains.
  let env ← getEnv
  let members : Array Name := ((g.map (·.ctors)).getD (disp.getD #[]))
  let cis := members.filterMap env.find?
  let (verdict, cone, failed) ← groupVerdict s.trustedPrefixes cis
  let coneOk := failed.isNone
  if let some msg := failed then
    if errors.all (·.1 != "cone") then errors := errors.push ("cone", msg)
  stage "cone"
  return {
    decl := { kind := .group, name := r.key },
    statement := {
      stmtHash := if coneOk && !cis.isEmpty then some (Trust.sha (Trust.groupStmtText cis cone)) else none,
      views, errors, validation := if s.validate then validation else #[], macros := macrosOf allTeX,
      formulas },
    verdict }

/-- The entry for a constant. -/
def entryFor (root : System.FilePath) (s : Settings) (r : Request) (c : ConstantInfo)
    (used : IO.Ref (Array String)) (extra : Array (String × String) := #[]) :
    MetaM (Entry (Image TeX) Verdict) := do
  let env ← getEnv
  let stage ← stageLogger c.name.toString
  let doc := (← findDocString? env c.name).map (·.trimAscii.toString)
  let axioms ← match ← guarded (axiomsOf c.name) with
    | .ok ax => pure ax
    | .error msg => throwError "collecting the axioms failed: {msg}"
  stage "axioms"
  let usesSorry := axioms.contains ``sorryAx
  let src ← sourceOf root c.name
  let mut views : Array (String × String) := #[]
  let mut errors : Array (String × String) := #[]
  let mut validation : Array (String × Array String) := #[]
  let wanted := (knownViews.toArray ++ r.views).foldl (fun a v => if a.contains v then a else a.push v) #[]
  for v in wanted do
    match v with
    | "lean" =>
      match ← guarded (Views.leanView c s.stripNamespaces s.width) with
      | .ok v => views := views.push ("lean", v); stage "lean view"
      | .error msg => errors := errors.push ("lean", msg)
    | "meta" => views := views.push ("meta", (metaView axioms usesSorry doc))
    | other =>
      -- `math`, `prose` and `rules`, with a notation variant (`math:named`,
      -- DESIGN §7.5) and options (`rules|include=App,Lam`, DESIGN §9.1).
      let spec := parseViewSpec other
      -- `lean|source`: the declaration as its file has it (DESIGN §7.3).
      if spec.base == "lean" && spec.opts.any (·.1 == "source") then
        match ← guarded (Views.leanSourceView c s.stripNamespaces root) with
        | .ok v => views := views.push (other, v); stage "lean view"
        | .error msg => errors := errors.push (other, msg)
        continue
      let spec := { spec with opts := spec.opts ++ extra }
      let base := spec.base
      let variant := spec.variant
      let prog := Driven.viewAct (m := Prog) s.width (some c) none none extra other
      let run (act : Render.Ctx MetaM → MetaM String) :=
        runRendered s variant used r.key act (view := other) (prog := prog)
      if let some (_, fn) := (projectViews (← getEnv)).find? (·.1 == base) then
        let (res, ps) ← runRendered s variant used r.key (runCustomView fn r.key (some c) spec.opts).run (view := other)
        validation := validation.push (other, ps)
        match res with
        | .ok v => views := views.push (other, v)
        | .error msg => errors := errors.push (other, msg)
      else if base == "rules" then
        let ctors := match c with
          | .inductInfo i => i.ctors.toArray
          | .ctorInfo _ => #[c.name]
          | _ => #[]
        if ctors.isEmpty then
          errors := errors.push (other, s!"the rules view needs an inductive predicate or a constructor")
        else
          let ctors := Views.selectCtors ctors (spec.opt "include") (spec.opt "exclude")
          let (res, ps) ← run (Views.rulesView ctors).run
          validation := validation.push (other, ps)
          match res with
          | .ok v => views := views.push (other, v)
          | .error msg => errors := errors.push (other, msg)
      else if base == "clauses" || (base == "grammar" && spec.opts.any (·.1 == "display")) then
        -- One definition, or one type, in display form.
        let act := if base == "clauses" then
            Views.clausesView #[c.name] spec.types (spec.opt "include") (spec.opt "exclude")
          else Views.displayGrammarView #[c.name] (spec.opt "include") (spec.opt "exclude")
        let (res, ps) ← run act.run
        validation := validation.push (other, ps)
        match res with
        | .ok v => views := views.push (other, v)
        | .error msg => errors := errors.push (other, msg)
      else if base == "grammar" then
        let (res, ps) ← run (Views.grammarView c (spec.opt "include") (spec.opt "exclude")).run
        validation := validation.push (other, ps)
        match res with
        | .ok v => views := views.push (other, v)
        | .error msg => errors := errors.push (other, msg)
      else if base == "math" || base == "prose" then
        -- `unfold` (DESIGN §9.1): the statement with its head definition
        -- unfolded, for a theorem whose statement is a named proposition.
        let act : Render.Ctx MetaM → MetaM String := fun ctx => do
          if base == "math" then (Views.mathViewWith c s.width spec.opts).run ctx
          else (Views.proseView c s.width spec.opts).run ctx
        let (res, ps) ← run act
        validation := validation.push (other, ps)
        match res with
        | .ok v => views := views.push (other, v)
        | .error msg => errors := errors.push (other, msg)
      else
        errors := errors.push (other, s!"the {other} view is not implemented yet")
  let allTeX := String.join (views.toList.map (·.2))
  stage "views"
  let formulas ← Record.takeViews
  -- The statement as a term, for the audit (`Imprimatur.Record`).
  let (stmt, levels) ← match ← guarded (Record.statement c.levelParams c.type) with
    | .ok (i, ls) => pure (some i, ls)
    | .error _ => pure (none, #[])
  -- The dependency cone and the hashes (DESIGN §7.7).
  let coneR ← guarded (Trust.cone s.trustedPrefixes c)
  stage "cone"
  if let .error msg := coneR then errors := errors.push ("cone", msg)
  let cone : Trust.Cone := match coneR with
    | .ok k => k
    | .error _ => { members := #[], issues := #[] }
  let leanText := ((views.find? (·.1 == "lean")).map (·.2)).getD ""
  return {
    decl := { kind := kindOf env c, name := c.name.toString, doc,
              source := src },
    statement := {
      -- Without a complete cone there is no statement hash: `\leancheck` then
      -- reports `no-hash` rather than comparing against a partial one.
      stmtHash := if coneR matches .ok _ then some (Trust.sha (Trust.stmtText c cone)) else none,
      sigHash := some (Trust.sha leanText),
      views, errors, validation := if s.validate then validation else #[], macros := macrosOf allTeX,
      stmt, levels, formulas },
    verdict := declVerdict axioms coneR }

end Imprimatur
