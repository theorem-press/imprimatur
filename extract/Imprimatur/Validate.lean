/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImprimaturBundle.ReadBack
import Imprimatur.Doc
import Imprimatur.Commands
import Imprimatur.TeX

/-!
# Translation validation of renderings

DESIGN §18.3–§18.4. A rendering is *faithful* when a reader who knows the
paper's notation reads it back as the expression it came from. The reading
back itself, tokens, the grammar's symbols, the parser that counts readings
and the matching of a reading against the expected one, is the shared
module `Imprimatur.ReadBack` (docs/verified-validator.md), proved in the
splice package. This module is what is Lean's: the algebra of sorts, the
productions of the notation rules and the built-in forms, and the grammar
of the notation in scope.

**The grammar.** Each notation rule is a production (`ofRule`): its
template's tokens are terminals, and its holes are nonterminals of the sort
of their variables, at the precedence the emitter (`Doc.render`) gives them.
Built-in forms (`∀`, `∃`, `→`, `λ`, application) are productions too, and so
are the formula's variables, numerals and other atoms. The emitter's
parentheses are a production of every sort.

**Sorts** are Lean types, as `sortKey` writes them. `*` is unknown and
matches every sort. `?α` is a rule's type variable: its holes must agree,
and the first that is filled binds it. Function sorts are compared part by
part.

**Readings** are trees, named by the shapes of the rules' patterns, with the
children in the patterns' order. Two parses are the same reading when they
are the same tree: coercions (templates that are a bare hole,
`Option.some x => #x`) do not appear in it, a chain's operands are never
the same chain, and synonyms are not productions. `readBack` finds up to `readingCap`.

- one reading: the rendering is faithful;
- two: it is *ambiguous*, and a reader cannot tell which is meant;
- none: the grammar does not cover the formula (an unmodelled form), and it
  is *not validated*.
-/

namespace Imprimatur.Validate

/-! ## Sorts -/

/-- The productions of the built-in forms of `Render.render`. An applied
variable is written `f(a)` or `f_{a}` only under the style that asks for it
(`latex_style applied_variables`), so those forms are read only then. The
space the renderer writes in them (`\ `, `\,`) is no token (`tokenize`). -/
def builtins (call subscript : Bool := false) (cases : Bool := false) (lists : Bool := false) :
    Array Prod :=
  let forms : Array Prod := #[
  { name := "implication", sort := "Prop", prec := 25,
    syms := [.hole "Prop" 26, .tok "\\implies", .hole "Prop" 25] },
  { name := "function type", sort := "Sort", prec := 25,
    syms := [.hole "Sort" 26, .tok "\\to", .hole "Sort" 25] },
  { name := "∀", sort := "Prop", prec := 0,
    syms := [.tok "\\forall", .var, .tok ":", .hole "Sort" 1, .tok ",", .hole "Prop" 0] },
  -- A dependent function type, written the same way; the same reading.
  { name := "∀", sort := "Sort", prec := 0,
    syms := [.tok "\\forall", .var, .tok ":", .hole "Sort" 1, .tok ",", .hole "Sort" 0] },
  { name := "bounded ∀", sort := "Prop", prec := 0,
    syms := [.tok "\\forall", .var, .tok "\\in", .hole "*" 50, .tok ",", .hole "Prop" 0] },
  { name := "∃", sort := "Prop", prec := 0,
    syms := [.tok "\\exists", .var, .tok ",", .hole "Prop" 0] },
  -- The same with the binder's type, written when the type is shown
  -- (`Render.Ctx.explicit`); the same reading, with the type.
  { name := "∃", sort := "Prop", prec := 0,
    syms := [.tok "\\exists", .var, .tok ":", .hole "Sort" 1, .tok ",", .hole "Prop" 0] },
  { name := "bounded ∃", sort := "Prop", prec := 0,
    syms := [.tok "\\exists", .var, .tok "\\in", .hole "*" 50, .tok ",", .hole "Prop" 0] },
  { name := "λ", sort := "*", prec := 0,
    syms := [.tok "\\lambda", .var, .tok ".", .hole "*" 0] },
  -- The same with the binder's type, written when the type is shown
  -- (`Render.Ctx.explicit`); the same reading, with the type.
  { name := "λ", sort := "*", prec := 0,
    syms := [.tok "\\lambda", .var, .tok ":", .hole "Sort" 1, .tok ".", .hole "*" 0] },
  -- A λ over a pair may bind a pattern, `\lambda (a, b).\, e`, which reads as
  -- the pair of its variables: the same form, its binder an atom. A plain
  -- binder reads both ways to the same text, so it is one reading.
  { name := "λ", sort := "*", prec := 0,
    syms := [.tok "\\lambda", .hole "*" Doc.maxPrec, .tok ".", .hole "*" 0] },
  -- Applications are binary, the function on the left (`f\,a\,b` is
  -- `(f\,a)\,b`; `mkReading` flattens the nested `app`s), so that the
  -- result has the function's codomain for its sort when the function's
  -- sort is an arrow. A function of a named type, or of unknown sort,
  -- binds nothing, and its result is of unknown sort.
  -- The space between them is not a token, so the form is two holes side by
  -- side: precedence and sorts are what tell it from other juxtapositions.
  { name := "application", sort := "?β", prec := Doc.maxPrec - 1,
    syms := [.hole "(?α → ?β)" (Doc.maxPrec - 1), .hole "?α" Doc.maxPrec] },
  -- A cast the notation hides, shown where hiding it would make the text
  -- denote another term than the formula (docs/verified-extraction.md,
  -- phase A): Lean's own ascription, `(x : τ)`. It is read at any sort,
  -- since the sort is the type written, which a production cannot name;
  -- what it denotes is `x` fit to `τ`, through the coercion the types need.
  { name := "ascription", sort := "*", prec := Doc.maxPrec,
    syms := [.tok "(", .hole "*" 0, .tok ":", .hole "Sort" 0, .tok ")"] }]
  let callForm : Prod :=
  { name := "application f(a)", sort := "?β", prec := Doc.maxPrec,
    syms := [.hole "(?α → ?β)" Doc.maxPrec, .tok "(", .hole "?α" 0, .tok ")"] }
  let subscriptForm : Prod :=
  { name := "application f_{a}", sort := "*", prec := Doc.maxPrec,
    syms := [.hole "*" Doc.maxPrec, .tok "_", .tok "{",
      .list [.hole "*" 0] [","] 1, .tok "}"] }
  -- `latex_style pattern_matching := cases`: a case analysis.
  let caseForm : Prod :=
  { name := "case", sort := "*", prec := 0,
    syms := (tokenize "\\mathsf{case}").toList.map .tok ++
      [.list [.hole "*" 1] [","] 1] ++ (tokenize "\\mathsf{of}").toList.map .tok ++
      [.list [.list [.hole "*" 1] [","] 1, .tok "\\Rightarrow", .hole "*" 1] ["\\mid"] 1] }
  -- `latex_style lists := literal`: a list literal.
  let listForm : Prod :=
  { name := "list", sort := "List(*)", prec := Doc.maxPrec,
    syms := [.tok "[", .list [.hole "*" 0] [","] 1, .tok "]"] }
  forms ++ (if call then #[callForm] else #[]) ++ (if subscript then #[subscriptForm] else #[]) ++
    (if cases then #[caseForm] else #[]) ++ (if lists then #[listForm] else #[])

/-- The shape of a pattern, without its variables' names: a reading names
the expression a rule matches by its pattern's shape, so two rules for the
same expressions (a variant's, a pack's) give the same reading. -/
def _root_.Imprimatur.Pat.shape (p : Pat) (fuel : Nat := Gather.maxFuel) : String :=
  match fuel with
  | 0 => "_"
  | fuel + 1 =>
  match p with
  | .var _ | .wild => "_"
  | .app h args =>
    if args.all (fun | .var _ | .wild => true | _ => false) then h.toString
    else s!"({h} {" ".intercalate (args.map (·.shape fuel)).toList})"
  | .lit e => s!"{e}"
  | .constrained p cs => s!"{p.shape fuel}\{{", ".intercalate (cs.map fun (i, c) => s!"{i}:{c.shape fuel}").toList}}"
  | .lam _ b => s!"(fun _ => {b.shape fuel})"
  | .pi _ d b => s!"(∀ _ : {d.shape fuel}, {b.shape fuel})"
  | .arrow d c => s!"({d.shape fuel} → {c.shape fuel})"

/-- A rule's production from what its template gave: a coercion when the
symbols are one hole (a rule that shows one variable and nothing else), the
children's order when there is no list, and the sort of a chain whose type
the pattern leaves open known only by its head (`Prod`). -/
def ruleProd (name sort : String) (prec : Nat) (syms : Array Sym) (chain : Bool) (shownVars vars : Array String) :
    Prod :=
  let coercion := match syms with
    | #[.hole ..] => true
    | _ => false
  let hasList := syms.any fun | .list .. => true | _ => false
  let order := if hasList then none else some (shownVars.map fun v => vars.idxOf v)
  let sort := if chain && sort.contains '?' then (sort.splitOn "(")[0]! else sort
  { name, sort, prec, syms := syms.toList, coercion, chain, order }

/-- The production of a notation rule. It mirrors `Render.fillTemplate`:
the template's text is terminals; a shown variable is a hole of its sort,
at the precedence the emitter needs there (none inside braces or in an
atomic template; the rule's own on the side its associativity allows, one
more elsewhere); a flattened chain repeats its second operand after the
separator; a folded binder's variable is a list, each of its own type. A
rule that shows one variable and nothing else is a coercion; a synonym has
no production. -/
def ofRule (r : NotationRule) : Option Prod :=
  (ofRule.parts r).map fun (name, syms, chain, shownVars, vars) => ruleProd name r.sort r.prec syms chain shownVars vars
where
  /-- What the template gives: the production's name, symbols, whether it
  is a chain, the variables shown in order, and the pattern's variables. -/
  parts (r : NotationRule) : Option (String × Array Sym × Bool × Array String × Array String) := Id.run do
    if r.synonym then return none
    let vars := r.pat.vars.map (·.toString)
    let name := r.pat.shape
    let some parts := (splitTemplate r.template vars).toOption | return none
    let hidden := r.hides.map (·.1.toString)
    let sortOf (v : String) : String := ((r.holeSorts.find? (·.1.toString == v)).map (·.2)).getD "*"
    -- A type variable that one hole alone mentions, and the rule's sort does
    -- not, is bound by what fills that hole and read by nothing (`HAppend α β
    -- γ` gives each operand its own): it is left unknown, so that the hole's
    -- fillers of several sorts make one answer, not one each.
    let mentions (s : String) : List String := (STerm.tyvars (STerm.parse s)).eraseDups
    let counts : List String :=
      (vars.filter (!hidden.contains ·)).toList.flatMap (fun v => mentions (sortOf v)) ++ mentions r.sort
    let lone (a : String) : Bool := counts.count a == 1 && !(mentions r.sort).contains a
    let sortOf (v : String) : String :=
      let so := sortOf v
      if (mentions so).any lone then ((STerm.parse so).mapVars fun a => if lone a then "*" else a).render else so
    let shownCount := (vars.filter (!hidden.contains ·)).size
    let chain := r.flatten && r.pat.binder?.isNone
    let folded : Option String := if r.flatten then r.pat.binder?.map (·.1.toString) else none
    -- A variable the pattern binds is an atom in the production: a bound
    -- variable's name, or a pattern in parentheses (`λ (a, b). e`), never an
    -- expression such as `n ∈ s`.
    let binders := r.pat.binderVars.map (·.toString)
    let mut syms : Array Sym := #[]
    let mut depth := 0
    let mut holeIdx := 0
    let mut chainSep : Array String := #[]
    let mut shownVars : Array String := #[]
    let mut partIdx := 0
    for p in parts do
      partIdx := partIdx + 1
      match p with
      | .inl t =>
        let ts := tokenize t
        if chain && holeIdx == 1 && chainSep.isEmpty then chainSep := ts
        syms := syms ++ ts.map .tok
        depth := TeX.braceDepth t depth
      | .inr v =>
        if hidden.contains v then
          holeIdx := holeIdx + 1
          continue
        -- The precedence the hole needs: the renderer's own policy. A hole is
        -- first or last among all the shown holes, braced ones included, so
        -- the base of `#a^{#b}` is not last and keeps its parentheses.
        let need := Doc.holeNeeds r.prec r.assoc depth (partIdx == 1 || partIdx == parts.size)
          (shownVars.size == 0) (shownVars.size + 1 == shownCount)
        -- A chain's operands may each be of their own type (a tuple
        -- `(a, b, c)`), so a type variable among them is left open.
        let so := sortOf v
        let so := if chain && so.contains '?' then "*" else so
        let hole := Sym.hole so need
        shownVars := shownVars.push v
        if chain && holeIdx == 1 then
          syms := syms.push (.list [hole] chainSep.toList 1)
        else if folded == some v then
          -- The variables of a fold each have their own type.
          syms := syms.push (.list [.hole "*" need] (tokenize r.sep).toList 1)
        else if binders.contains v then
          syms := syms.push (.hole "*" Doc.maxPrec)
        else
          syms := syms.push hole
        holeIdx := holeIdx + 1
    return some (name, syms, chain, shownVars, vars)

/-- A production's tokens, with its holes, variables and lists as places. -/
def Prod.shape (p : Prod) : List String := p.syms.map fun
  | .tok t => "'" ++ t
  | .hole .. => "_"
  | .var => "x"
  | .list .. => "L"

/-- Whether two productions of different patterns print alike at compatible
sorts: the test of `alikeRules`, without the rules' variants. Two rules of
one pattern (a project's rule beside a pack's for the same constant) give
one reading, not two, and are not alike. -/
def Prod.alike (p p' : Prod) : Bool :=
  let holes (p : Prod) : List String := p.syms.filterMap fun | .hole s _ => some s | _ => none
  !p.coercion && !p'.coercion && p.name != p'.name && p.shape == p'.shape && compat p.sort p'.sort &&
    ((holes p).zip (holes p')).all fun (a, b) => compat a b

/-- Rules that print alike at compatible sorts (DESIGN §18.3, side condition
1; docs/notation-types.md, property 4; #99): two rules, neither a synonym
nor a coercion, that can be in scope together (of one variant, or one of
them of every variant), whose productions have the same tokens with holes
at the same places, and whose sorts, of the result and hole by hole, are
compatible: every formula either prints is then ambiguous. Two rules of
one pattern (a project's beside a pack's, for one constant) give one
reading and are not reported. A message per pair. -/
def alikeRules (rules : Array NotationRule) : Array String := Id.run do
  let prods := rules.filterMap fun r => (ofRule r).map (r, ·)
  let mut out : Array String := #[]
  for i in [0:prods.size] do
    for j in [i + 1:prods.size] do
      let (r, p) := prods[i]!
      let (r', p') := prods[j]!
      unless r.variant.isNone || r'.variant.isNone || r.variant == r'.variant do continue
      unless p.alike p' do continue
      out := out.push s!"rules {r.head} and {r'.head} print alike, as {r.template}, at compatible sorts \
        ({p.sort} and {p'.sort}): every formula they print is ambiguous. Mark one `synonym` if it is \
        the other by definition, or give it its own symbol"
  return out

/-- The grammar of the notation in scope, for a notation variant: its rules
and the built-in forms. A formula's atoms are added to it (`Grammar.extend`). -/
def notationGrammar (rules : Array NotationRule) (variant : Option String) (call subscript : Bool)
    (cases lists : Bool := false) : Grammar :=
  let rules := rules.filter fun r => r.variant.isNone || r.variant == variant
  Grammar.of (rules.filterMap ofRule ++ builtins call subscript cases lists)


/-- Lean's types, as the parser's sorts: `leanSorts`, in the shared module. -/
def algebra : SortAlgebra := leanSorts

/-- The readings (at most `readingCap`) of a token sequence as an expression of sort
`s`, and where the reader gave up. -/
def readBack (g : Grammar) (ts : Array String) (s : String) : Array Reading × Flags :=
  readBackWith algebra g ts s

/-- `readBack`, with the parser's steps: its work, against its budget. -/
def readBackSteps (g : Grammar) (ts : Array String) (s : String) : Array Reading × Flags × Nat :=
  let p := (readings algebra g ts s).run {}
  (p.1, p.2.flags g, p.2.steps)

/-- `readBack`, with a log of what was read where. -/
def readBackLog (g : Grammar) (ts : Array String) (s : String) : Array Reading × Array String :=
  readBackLogWith algebra g ts s

/-- The number of readings (0, 1, or 2 for "more than one"), and whether
the reader gave up. -/
def count (g : Grammar) (ts : Array String) (s : String) : Nat × Bool :=
  let (rs, flags) := readBack g ts s
  (rs.size, flags.any)

/-- The rules, their unnamed type variables named by position. A rule's
sort and its holes' sorts name a type the pattern leaves open by the
metavariable Lean made for it (`?_uniq.346`), whose number is a counter of
the run: a pack's rules, elaborated at each export, would name them
otherwise each time, and a bundle's environment (`Imprimatur.Environment`)
would not be the same twice. Here such a variable of rule `i` is `?_r{i}.{k}`,
its `k`-th: the same in every run, shared among the rule's sorts as before
and with no other rule. A variable the author named (`?α`) is left. -/
def canonSorts (rules : Array NotationRule) : Array NotationRule :=
  rules.mapIdx fun i r =>
    let vars := (((r.holeSorts.map (·.2)).push r.sort).toList.flatMap fun s => STerm.tyvars (STerm.parse s)).eraseDups.filter
      (·.startsWith "?_uniq.")
    if vars.isEmpty then r else
    let rename (a : String) : String := match vars.idxOf? a with
      | some k => s!"?_r{i}.{k}"
      | none => a
    let f (s : String) : String := ((STerm.parse s).mapVars rename).render
    { r with sort := f r.sort, holeSorts := r.holeSorts.map fun (n, s) => (n, f s) }

end Imprimatur.Validate
