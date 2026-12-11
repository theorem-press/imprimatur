/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Denote

/-!
# Synonym rules as equations

A `synonym` rule writes a constant as what it equals by definition (DESIGN
§18.4): `IsValue v` as `v ∈ Val`. The renderer applies such a rule where it
fires, and the reader must read the text back as what the rule's head
means, so each synonym is also an equation: a λ over the variables the
pattern shows, whose body is the denotation of the template read back in
the rest of the notation. That denotation is elaboration, Lean's; the
equations are computed once per notation and handed to the renderer as
data in its context (`Imprimatur.Render.Ctx.synonyms`,
docs/verified-extraction.md, phase D), which applies them as rewrites.
The templates' readings (`synonymTemplates`) serve the other direction: a
reading that is ill typed as read is tried as what the synonyms say the
text means (`rewriteSynonyms`).
-/

namespace Imprimatur.Synonyms

open Lean Meta

/-- A synonym rule as an equation (DESIGN §18.4): a λ over the variables
its pattern shows, whose body is the denotation of its template read back
in the rest of the notation, with the metavariables of that denotation
abstracted, to be opened afresh at each use. The variables have the types
the pattern gives them, and the reading taken is the one well typed at the
pattern's type. `none` if the template does not read back as one thing. -/
def synonymEquation (rules : Array NotationRule) (g : Validate.Grammar) (r : NotationRule) :
    MetaM (Option AbstractMVarsResult) := do
  let debug := (← (IO.getEnv "IMPRIMATUR_VALIDATE_DEBUG" : IO _)) == some "1"
  let vars := Denote.shownVars r
  let names := vars.map (·.toString)
  let some parts := (splitTemplate r.template (r.pat.vars.map (·.toString))).toOption | return none
  let text := String.join (parts.toList.map fun | .inl t => t | .inr v => s!" {v} ")
  let ts := Validate.tokenize text
  let numerals := (ts.filter fun t => t.all Char.isDigit).toList.eraseDups.toArray
  let atomProds : Array Validate.Prod := names.map (fun n =>
    { name := n, sort := "*", prec := Doc.maxPrec, syms := (Validate.tokenize n).toList.map .tok }) ++
    numerals.map fun n => { name := n, sort := "Nat", prec := Doc.maxPrec, syms := [.tok n] }
  let (rs, flags) := Validate.readBack (g.extend atomProds) ts "*"
  if rs.isEmpty || flags.any then
    if debug then IO.eprintln s!"validate: synonym {r.pat.head}: {rs.size} readings of {text}"
    return none
  -- The variables' types, from the pattern: `Fintype a` makes `a` a type.
  let insts ← IO.mkRef #[]
  let postponed : IO.Ref (Array (Expr × Expr × Nat × Bool)) ← IO.mkRef #[]
  let gaps ← IO.mkRef 0
  let ascribed : IO.Ref (Array (Expr × Expr × Expr)) ← IO.mkRef #[]
  let dctx : Denote.Ctx := { rules, coercions := rules.filter Denote.isCoercion, atoms := #[], insts, postponed, gaps, ascribed }
  let mvars ← vars.mapM fun _ => mkFreshExprMVar none
  -- The pattern's variables take the types the pattern gives them: what
  -- `ofPat` put off is resolved before they are read.
  let lhs ← try (do
      let lhs ← Denote.ofPat r.pat (vars.zip mvars)
      Denote.resolvePostponed (force := true)
      instantiateMVars lhs : Denote.DenoteM Expr).run dctx catch ex =>
    if debug then IO.eprintln s!"validate: synonym {r.pat.head}: pattern: {← ex.toMessageData.toString}"
    return none
  discard <| inferType lhs
  let decls : Array (Name × (Array Expr → MetaM Expr)) :=
    (names.zip mvars).map fun (n, m) => (Name.mkSimple n, fun _ => do instantiateMVars (← inferType m))
  withLocalDeclsD decls fun fvs => do
    let atoms : Array Atom := (names.zip fvs).map (fun (n, fv) =>
      { tex := n, sort := "*", fvar := some fv.fvarId!, name := n, expr := some fv }) ++
      numerals.map fun n => { tex := n, sort := "Nat", expr := some (mkRawNatLit n.toNat!) }
    let mut found : Array Expr := #[]
    for rd in rs do
      match ← Denote.run rules atoms rd with
      | .error msg => if debug then IO.eprintln s!"validate: synonym {r.pat.head}: {rd.text}: {msg}"
      | .ok d =>
        -- A synonym may write a class (a type) as a proposition: any type will do.
        if ← Denote.wellTyped d.term d.insts none then found := found.push d.term
    let #[rhs] := found
      | if debug then IO.eprintln s!"validate: synonym {r.pat.head}: {found.size} well-typed readings of {text}"
        return none
    -- The pattern's variables are the metavariables; the equation is over the locals.
    for (m, fv) in mvars.zip fvs do discard <| isDefEq m fv
    let lam ← mkLambdaFVars fvs (← instantiateMVars rhs)
    return some (← abstractMVars lam)

/-- A synonym rule's template read back in the rest of the notation, with
its shown variables as leaves named `?v`: the shape of text the rule
writes, for `rewriteSynonyms`. `none` if the template does not read back
as one thing. -/
def synonymTemplate (g : Validate.Grammar) (r : NotationRule) : Option Validate.Reading := Id.run do
  let names := (Denote.shownVars r).map (·.toString)
  let some parts := (splitTemplate r.template (r.pat.vars.map (·.toString))).toOption | return none
  let text := String.join (parts.toList.map fun | .inl t => t | .inr v => s!" {v} ")
  let ts := Validate.tokenize text
  let numerals := (ts.filter fun t => t.all Char.isDigit).toList.eraseDups.toArray
  let atomProds : Array Validate.Prod := names.map (fun n =>
    { name := s!"?{n}", sort := "*", prec := Doc.maxPrec, syms := (Validate.tokenize n).toList.map .tok }) ++
    numerals.map fun n => { name := n, sort := "Nat", prec := Doc.maxPrec, syms := [.tok n] }
  let (rs, flags) := Validate.readBack (g.extend atomProds) ts "*"
  if flags.any then return none
  let #[rd] := rs | return none
  return some rd

/-- A reading matched against a synonym's template reading, whose `?v`
leaves are holes: what fills each hole, by the hole's name, or nothing
where they differ. -/
def matchTemplate (t r : Validate.Reading) (acc : List (String × Validate.Reading) := [])
    (fuel : Nat := Gather.maxFuel) : Option (List (String × Validate.Reading)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
  match t, r with
  | .node n [], r =>
    if n.startsWith "?" then some ((n, r) :: acc)
    else if r == .node n [] then some acc else none
  | .node n ks, .node n' ks' =>
    if n != n' || ks.length != ks'.length then none
    else (ks.zip ks').foldlM (init := acc) fun acc (k, k') => matchTemplate k k' acc fuel

/-- A reading with each subtree shaped as a synonym's template rewritten to
the synonym's pattern, children in the order the pattern shows them: `v ∈
Val` read as `Membership.mem[Val; v]`, where no instance makes that well
typed, is `IsValue[v]`, which the synonym declares it to mean. -/
def rewriteSynonyms (syns : Array (NotationRule × Validate.Reading)) (rd : Validate.Reading)
    (fuel : Nat := Gather.maxFuel) : Validate.Reading :=
  match fuel, rd with
  | 0, rd => rd
  | fuel + 1, .node n ks => Id.run do
    let r := Validate.Reading.node n (ks.map (rewriteSynonyms syns · fuel))
    for (rule, t) in syns do
      if let some bs := matchTemplate t r then
        let kids := (Denote.shownVars rule).toList.filterMap fun v => (bs.find? (·.1 == s!"?{v}")).map (·.2)
        return .node rule.pat.shape kids
    return r

/-- A rule's name in the record of its equation (`Imprimatur.Judgements`):
its origin, head, pattern, template and variant, which tell it from a rule
that writes another term the same way. -/
def ruleKey (r : NotationRule) : String :=
  s!"{r.origin}|{r.pat.head}|{repr r.pat}|{r.template}|{r.variant.getD ""}"

/-- The key of the caches: the variant and the rules, so that the tests,
which run several notations in one process, do not share entries. -/
def cacheKey (rules : Array NotationRule) (variant : Option String) : String :=
  s!"{variant.getD ""}|{rules.size}|{hash (rules.map fun r => (r.template, r.pat.head.toString))}"

/-- The synonym equations computed so far, by notation variant: they are
closed terms, the same for every view and entry of a run. -/
initialize synonymCache : IO.Ref (Array (String × Array (NotationRule × AbstractMVarsResult))) ← IO.mkRef #[]

/-- The synonym equations of the notation in scope, computed once per
variant (`synonymCache`). -/
def synonymEquations (rules : Array NotationRule) (variant : Option String) (g : Validate.Grammar) :
    MetaM (Array (NotationRule × AbstractMVarsResult)) := do
  -- Keyed by the variant and the rules, for the tests, which run several
  -- notations in one process.
  let key := cacheKey rules variant
  if let some (_, eqs) := (← synonymCache.get).find? (·.1 == key) then return eqs
  let inScope := rules.filter fun r => r.variant.isNone || r.variant == variant
  let mut eqs := #[]
  let mctx ← readThe Meta.Context
  for r in rules do
    if r.synonym && (r.variant.isNone || r.variant == variant) then
      -- A synonym whose equation exhausts the budget is left out, with a
      -- note under IMPRIMATUR_VALIDATE_DEBUG; the view's formulas go on.
      let mst ← getThe Meta.State
      let r? : Except Exception (Option AbstractMVarsResult × Meta.State) ←
        (Core.tryCatchRuntimeEx (do return .ok (← withCurrHeartbeats ((synonymEquation inScope g r).run mctx mst)))
          (fun ex => return .error ex) : CoreM _)
      match r? with
      | .ok (some ab, st) => set st; eqs := eqs.push (r, ab)
      | .ok (none, st) => set st
      | .error ex =>
        if (← (IO.getEnv "IMPRIMATUR_VALIDATE_DEBUG" : IO _)) == some "1" then
          IO.eprintln s!"validate: synonym {r.pat.head}: {← ex.toMessageData.toString}"
  synonymCache.modify (·.push (key, eqs))
  return eqs

/-- The synonym template readings of the notation in scope: a pure function
of the rules, the variant and the grammar. -/
def synonymTemplates (rules : Array NotationRule) (variant : Option String) (g : Validate.Grammar) :
    Array (NotationRule × Validate.Reading) :=
  rules.filterMap fun r =>
    if r.synonym && (r.variant.isNone || r.variant == variant) then (synonymTemplate g r).map (r, ·) else none


end Imprimatur.Synonyms
