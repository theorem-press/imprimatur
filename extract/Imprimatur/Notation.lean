/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImprimaturBundle.Bundle
import Lean
import Imprimatur.ReadCheck
import Imprimatur.Gather

/-!
# Notation rules

A notation rule (DESIGN §7.5) maps a pattern over Lean expressions to a TeX
template:

```lean
latex_notation SetRealization.Realize U φ ρ => r"#U \models #φ"  hide ρ := Fin.elim0
latex_notation Label.lub a b                => r"\lub{#a, #b}"   flatten
```

**Patterns.** A pattern's head is a constant. Its explicit arguments are
pattern variables, wildcards, constants or nested patterns. Implicit and
instance arguments are not part of the pattern: they are found from the head's
type and skipped.

**Where rules come from.** Rules come from the project, through the
`latex_notation` command, which stores them in an environment extension. Packs
shipped with imprimatur (`Imprimatur.Packs`) supply more. Packs name their
constants rather than elaborate them, so imprimatur doesn't depend on Mathlib.
-/

namespace Imprimatur

open Lean Meta

/-- A pattern over an expression. -/
inductive Pat where
  /-- A pattern variable, referred to as `#name` in the template. -/
  | var (n : Name)
  /-- Matches anything. -/
  | wild
  /-- A constant applied to patterns for its explicit arguments. -/
  | app (head : Name) (args : Array Pat)
  /-- A closed expression the subterm must be definitionally equal to. -/
  | lit (e : Expr)
  /-- A pattern whose implicit arguments are also constrained: argument `i`
  (counting every argument) must match the given pattern. This is how
  `(a : Set α) ≤ b` differs from `a ≤ b`. -/
  | constrained (p : Pat) (cs : Array (Nat × Pat))
  /-- `fun x => body`: a λ, binding the variable `x` to its bound variable. -/
  | lam (x : Name) (body : Pat)
  /-- `∀ x, body`: a dependent ∀ (one whose body mentions its variable). -/
  | pi (x : Name) (dom : Pat) (body : Pat)
  /-- `p → q`: a non-dependent ∀, an implication or a function type. -/
  | arrow (dom cod : Pat)
  deriving Inhabited

/-- An array's list is smaller than the array. -/
theorem sizeOf_toList_lt {α : Type} [SizeOf α] (as : Array α) : sizeOf as.toList < sizeOf as := by
  cases as; simp

mutual
/-- Patterns equal, structurally: what `deriving BEq` gives, written out so
that it is total (the derived instance is `partial`, the type nesting
through arrays). -/
def Pat.beq : Pat → Pat → Bool
  | .var n, .var n' => n == n'
  | .wild, .wild => true
  | .app h as, .app h' as' => h == h' && Pat.beqList as.toList as'.toList
  | .lit e, .lit e' => e == e'
  | .constrained p cs, .constrained p' cs' => Pat.beq p p' && Pat.beqPairs cs.toList cs'.toList
  | .lam x b, .lam x' b' => x == x' && Pat.beq b b'
  | .pi x d b, .pi x' d' b' => x == x' && Pat.beq d d' && Pat.beq b b'
  | .arrow d c, .arrow d' c' => Pat.beq d d' && Pat.beq c c'
  | _, _ => false
termination_by p _ => sizeOf p
decreasing_by all_goals (simp_wf; first | omega | (have := sizeOf_toList_lt as; omega) | (have := sizeOf_toList_lt cs; omega))
/-- Lists of patterns equal, elementwise. -/
def Pat.beqList : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, p' :: ps' => Pat.beq p p' && Pat.beqList ps ps'
  | _, _ => false
termination_by ps _ => sizeOf ps
/-- Lists of constrained arguments equal, elementwise. -/
def Pat.beqPairs : List (Nat × Pat) → List (Nat × Pat) → Bool
  | [], [] => true
  | (i, p) :: ps, (i', p') :: ps' => i == i' && Pat.beq p p' && Pat.beqPairs ps ps'
  | _, _ => false
termination_by ps _ => sizeOf ps
end

instance : BEq Pat := ⟨Pat.beq⟩

mutual
/-- A pattern printed as `deriving Repr` prints it (the constructor's full
name, its fields, arrays filled), written out so that it is total; the
transcript keys its judgements by this text (`Replay`), so the format is the
derived one to the character. -/
def Pat.fmt : Pat → Nat → Std.Format
  | .var n, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.var" ++ .line ++ reprArg n))) prec
  | .wild, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.wild"))) prec
  | .app h as, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.app" ++ .line ++ reprArg h ++ .line ++
        .bracketFill "#[" (.joinSep (Pat.fmtList as.toList) ("," ++ .line)) "]"))) prec
  | .lit e, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.lit" ++ .line ++ reprArg e))) prec
  | .constrained p cs, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.constrained" ++ .line ++ Pat.fmt p max_prec ++ .line ++
        .bracketFill "#[" (.joinSep (Pat.fmtPairs cs.toList) ("," ++ .line)) "]"))) prec
  | .lam x b, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.lam" ++ .line ++ reprArg x ++ .line ++ Pat.fmt b max_prec))) prec
  | .pi x d b, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.pi" ++ .line ++ reprArg x ++ .line ++ Pat.fmt d max_prec ++ .line ++
        Pat.fmt b max_prec))) prec
  | .arrow d c, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Pat.arrow" ++ .line ++ Pat.fmt d max_prec ++ .line ++ Pat.fmt c max_prec))) prec
termination_by p _ => sizeOf p
decreasing_by all_goals (simp_wf; first | omega | (have := sizeOf_toList_lt as; omega) | (have := sizeOf_toList_lt cs; omega))
/-- Patterns printed, for an array. -/
def Pat.fmtList : List Pat → List Std.Format
  | [] => []
  | p :: ps => Pat.fmt p 0 :: Pat.fmtList ps
termination_by ps => sizeOf ps
/-- Constrained arguments printed, for an array. -/
def Pat.fmtPairs : List (Nat × Pat) → List Std.Format
  | [] => []
  | (i, p) :: ps => .bracket "(" (repr i ++ "," ++ .line ++ Pat.fmt p 0) ")" :: Pat.fmtPairs ps
termination_by ps => sizeOf ps
end

instance : Repr Pat := ⟨Pat.fmt⟩

/-- How specific a pattern is: the number of constant and binder nodes. More
specific patterns are tried first (DESIGN §7.5). -/
def Pat.specificity (p : Pat) (fuel : Nat := Gather.maxFuel) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
  match p with
  | .app _ args => 1 + args.foldl (· + ·.specificity fuel) 0
  | .lit _ => 1
  | .constrained p cs => p.specificity fuel + cs.foldl (· + ·.2.specificity fuel) 0
  | .lam _ b => 1 + b.specificity fuel
  | .pi _ d b => 1 + d.specificity fuel + b.specificity fuel
  | .arrow d c => 1 + d.specificity fuel + c.specificity fuel
  | _ => 0

/-- The variables of a pattern, in order, each once: a bound variable
(`∃ n, s = f n`) is listed where its binder is, not again where it is used,
since a rule's parts are one per variable. -/
def Pat.vars (p : Pat) : Array Name :=
  go Gather.maxFuel p |>.foldl (fun acc v => if acc.contains v then acc else acc.push v) #[]
where
  go : Nat → Pat → Array Name
    | 0, _ => #[]
    | fuel + 1, p =>
      match p with
      | .var n => #[n]
      | .app _ args => args.foldl (· ++ go fuel ·) #[]
      | .constrained p cs => go fuel p ++ cs.foldl (· ++ go fuel ·.2) #[]
      | .lam x b => #[x] ++ go fuel b
      | .pi x d b => #[x] ++ go fuel d ++ go fuel b
      | .arrow d c => go fuel d ++ go fuel c
      | _ => #[]

/-- The variable a binder pattern binds, and the variable its body is, when
the pattern is `fun x => p`, `∀ x, p` or a constant applied to one of them
(`∃ x, p`). Such rules can fold a chain of binders (`flatten`). -/
def Pat.binder? (p : Pat) (fuel : Nat := Gather.maxFuel) : Option (Name × Name) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
  match p with
  | .lam x (.var p) | .pi x _ (.var p) => some (x, p)
  | .app _ args => args.findSome? (Pat.binder? · fuel)
  | .constrained p _ => p.binder? fuel
  | _ => none

/-- The variables a pattern binds (`fun x => p`, `∀ x, p`): in a template
they stand for a bound variable's name, not an expression. -/
def Pat.binderVars (p : Pat) (fuel : Nat := Gather.maxFuel) : Array Name :=
  match fuel with
  | 0 => #[]
  | fuel + 1 =>
  match p with
  | .app _ args => args.foldl (· ++ ·.binderVars fuel) #[]
  | .constrained p _ => p.binderVars fuel
  | .lam x b => #[x] ++ b.binderVars fuel
  | .pi x d b => #[x] ++ d.binderVars fuel ++ b.binderVars fuel
  | .arrow d c => d.binderVars fuel ++ c.binderVars fuel
  | _ => #[]

/-- The constants a pattern mentions. -/
def Pat.consts (p : Pat) (fuel : Nat := Gather.maxFuel) : Array Name :=
  match fuel with
  | 0 => #[]
  | fuel + 1 =>
  match p with
  | .app h args => #[h] ++ args.foldl (· ++ ·.consts fuel) #[]
  | .constrained p cs => p.consts fuel ++ cs.foldl (· ++ ·.2.consts fuel) #[]
  | .lam _ b => b.consts fuel
  | .pi _ d b => d.consts fuel ++ b.consts fuel
  | .arrow d c => d.consts fuel ++ c.consts fuel
  | _ => #[]

/-- The head a rule is indexed by: `_forall`, `_arrow` and `_lam` stand for
the binders. -/
def Pat.head : Pat → Name
  | .app h _ | .constrained (.app h _) _ => h
  | .pi .. => `_forall
  | .arrow .. => `_arrow
  | .lam .. => `_lam
  | _ => .anonymous

/-- Whether a pattern is its constant applied to variables alone (`Step e
e'`, `IsValue`), so that the constant's type is the notation's own. -/
def Pat.bare : Pat → Bool
  | .app _ args => args.all fun | .var _ => true | _ => false
  | _ => false

/-- Whether a notation has a signature of its own to show, apart from its
constant's type: its pattern is more than the constant applied to
variables (`Pat.signature`). -/
def Pat.ownSignature (p : Pat) : Bool := !p.bare

/-- A notation rule. -/
structure NotationRule where
  /-- The pattern; its head is a constant. -/
  pat : Pat
  /-- The TeX template; `#x` inserts the rendering of variable `x`. -/
  template : String
  /-- The precedence of the result (DESIGN §7.5 `prec`); 1024 is atomic. -/
  prec : Nat := 1024
  /-- The rendered width in characters, if not estimated from the template. -/
  width : Option Nat := none
  /-- Variables that must match a pattern (such as a constant), and are hidden. -/
  hides : Array (Name × Pat) := #[]
  /-- Variables that must match a pattern, and are shown (`when x := p`). -/
  guards : Array (Name × Pat) := #[]
  /-- The variant this rule belongs to; `none` is the default notation. -/
  variant : Option String := none
  /-- Render nested applications of the same head as one n-ary chain. -/
  flatten : Bool := false
  /-- How operands at the rule's own precedence group: `left`, `right` or
  `none` (both sides parenthesised). -/
  assoc : String := "left"
  /-- Allow a line break before each operator between operands. -/
  breakBefore : Bool := false
  /-- For a flattened binder rule, the text between the bound variables. -/
  sep : String := ", "
  /-- The sort of what the rule renders (its type's head, `Prop`, `Sort`, or
  `*` when unknown), for reading renderings back (DESIGN §18.3). -/
  sort : String := "*"
  /-- The sorts of its variables. -/
  holeSorts : Array (Name × String) := #[]
  /-- A synonym writes a constant as what it is by definition (`Nat.succ n`
  as `n + 1`), so reading it back as that is right: it adds no reading of
  its own (DESIGN §18.3). -/
  synonym : Bool := false
  /-- Where the rule came from, for messages: a module or a pack. -/
  origin : String := ""
  deriving Inhabited

/-- The key of the rule's links (`\LeanRef{key}{…}`): the constant, as the
document names it; with a hash of the template when the notation has a
signature of its own (`Pat.ownSignature`), under which the index of
notation records it (`Pat.signature`) for the
tooltip, the link going to the constant's row either way. -/
def NotationRule.refKey (r : NotationRule) (shown : String) : String :=
  if r.pat.ownSignature then
    shown ++ "/" ++ String.ofList (Nat.toDigits 16 ((hash r.template).toNat % 16777216))
  else shown

/-- The sort of an expression of type `t`, as the validator compares sorts
(DESIGN §18.3):

- `Prop`, and `Sort` for types;
- the head constant of a type, after unfolding every definition, with its
  type arguments: `Option(Label)`. A type that a definition names is the
  type that it unfolds to (`def Amount := Int` is `Int`), whatever its
  reducibility: Lean's kernel takes one for the other, so a reader may;
- `(A → B)` for a function type;
- `?m`, a type variable, for a type a notation pattern leaves open
  (`a ⊔ b` for any `a b : α`): the holes of that sort must agree;
- `'x` for a type parameter `x` of the statement;
- `*` when unknown (a dependent function type, a universe that may be zero). -/
partial def sortKey (t : Expr) : MetaM String := do
  let t ← whnfR (← instantiateMVars t)
  match t with
  | .sort .zero => return "Prop"
  -- A universe that may be zero (`Sort u`) is either: `Sort*`, which is a
  -- type or a proposition, but not a value of a datatype.
  | .sort u => return if u.isNeverZero then "Sort" else "Sort*"
  | .forallE _ d b _ =>
    if b.hasLooseBVars then return "*"
    let d ← sortKey d
    let b ← sortKey b
    return if d == "*" && b == "*" then "*" else s!"({d} → {b})"
  | _ =>
    -- A type that is another by definition is written as that one: a function
    -- type (`Matrix R C α`, `Set α`), or a type with another head
    -- (`def Amount := Int`). The reader's algebra does not let a named type
    -- stand for what it unfolds to (`STerm.compat`), and Lean does.
    if let .const n _ := t.getAppFn then
      if let some f ← (try some <$> withTransparency .all (whnf t) catch _ => pure none) then
        if f.isForall || f.getAppFn.constName? != some n then return ← sortKey f
    match t.getAppFn with
    | .const n _ =>
      -- With its type arguments (`Option(Label)`); other arguments, such as
      -- `n` in `Fin n`, are left out.
      let mut args : Array String := #[]
      for x in t.getAppArgs do
        let isType ← try (do return (← whnfR (← inferType x)).isSort) catch _ => pure false
        if isType then args := args.push (← sortKey x)
      return if args.isEmpty then n.toString else s!"{n}({", ".intercalate args.toList})"
    | .mvar m => return s!"?{m.name}"
    | .fvar f => return s!"'{f.name}"
    | _ => return "*"

/-- The head constant of a rule. -/
def NotationRule.head (r : NotationRule) : Name := r.pat.head

/-- How specific a rule is: its pattern's, and its guards'. -/
def NotationRule.specificity (r : NotationRule) : Nat :=
  r.pat.specificity + r.guards.foldl (· + ·.2.specificity) 0

/-- A binder name rendered as a metavariable (DESIGN §7.5 `latex_metavar`). -/
structure MetavarRule where
  /-- The binder name, as written in Lean. -/
  name : Name
  /-- Its TeX. -/
  tex : String
  /-- Also rename the name when it has a subscript or primes (`idx₁` as
  `i_{1}`), not only the name itself. -/
  decorated : Bool := false
  deriving Inhabited

/-- A named group of constructors, rendered together by the `rules` view
(DESIGN §6.2 `latex_group`). Its key in the TeX is its title. -/
structure RuleGroup where
  /-- The title, which is also the key. -/
  title : String
  /-- The constructors, in order. -/
  ctors : Array Name
  deriving Inhabited

/-- How the rules of one inductive predicate are labelled and marked
(`latex_rules`). -/
structure RulesStyle where
  /-- The inductive. -/
  induct : Name
  /-- The label template: `#` is the rule's name. -/
  label : String := "#"
  /-- A macro written before each rule as `\macro{Key}{label}%`, so prose
  can refer to rules; `Key` is the name without spaces. -/
  labelMacro : Option String := none
  /-- The text between the words of a label made from a name. -/
  sep : String := "-"
  /-- Whether a docstring starting `Label:` gives the label. -/
  docLabels : Bool := true
  deriving Inhabited

/-- A premise convention (DESIGN §7.6). -/
structure PremiseConvention where
  /-- The pattern of premises to hide. -/
  pat : Pat
  /-- With `latex_metavar_convention`: the variable whose premise is hidden,
  and how it is rendered (`\val`). -/
  metavar : Option (Name × String) := none
  deriving Inhabited

/-- What a notation module declares. -/
inductive NotationEntry where
  /-- A notation rule. -/
  | rule (r : NotationRule)
  /-- A metavariable name. -/
  | metavar (m : MetavarRule)
  /-- A group of rules. -/
  | group (g : RuleGroup)
  /-- A display: definitions (or types) shown together by the `clauses` (or
  `grammar|display`) view, as the block with key `title` (`latex_display`). -/
  | display (title : String) (decls : Array Name)
  /-- A rule's label. -/
  | ruleLabel (ctor : Name) (label : String)
  /-- How an inductive's rules are labelled. -/
  | rulesStyle (s : RulesStyle)
  /-- A premise convention. -/
  | convention (c : PremiseConvention)
  /-- The metavariable of a grammar category (`latex_category`). -/
  | category (ty : Name) (tex : String)
  /-- The arguments a category's type is shown at (`latex_category T A => "m"`),
  when it is not shown at its own parameters. -/
  | categoryArgs (ty : Name) (args : Array Name)
  /-- A custom view (`@[latex_view "name"]`) and the function that renders it. -/
  | view (name : String) (fn : Name)
  /-- A key of the document and the declaration it names (`latex_entry`),
  with options every view of it renders with. -/
  | entry (key : String) (decl : Name) (opts : Array (String × String))
  /-- A style setting (`latex_style`). -/
  | style (key value : String)
  deriving Inhabited

/-- The notation declared by every imported notation module, and the current
one. -/
initialize notationExt : SimplePersistentEnvExtension NotationEntry (Array NotationEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- The project's notation rules, in declaration order. -/
def projectRules (env : Environment) : Array NotationRule :=
  (notationExt.getState env).filterMap fun
    | .rule r => some r
    | _ => none

/-- The project's metavariable names. -/
def projectMetavars (env : Environment) : Array MetavarRule :=
  (notationExt.getState env).filterMap fun
    | .metavar m => some m
    | _ => none

/-- The project's rule groups. -/
def projectGroups (env : Environment) : Array RuleGroup :=
  (notationExt.getState env).filterMap fun
    | .group g => some g
    | _ => none

/-- The project's displays (`latex_display`): titles and their declarations. -/
def projectDisplays (env : Environment) : Array (String × Array Name) :=
  (notationExt.getState env).filterMap fun
    | .display t ds => some (t, ds)
    | _ => none

/-- Explicit rule labels. -/
def projectRuleLabels (env : Environment) : Array (Name × String) :=
  (notationExt.getState env).filterMap fun
    | .ruleLabel c l => some (c, l)
    | _ => none

/-- Rule styles, by inductive. -/
def projectRulesStyles (env : Environment) : Array RulesStyle :=
  (notationExt.getState env).filterMap fun
    | .rulesStyle st => some st
    | _ => none

/-- Premise conventions. -/
def projectConventions (env : Environment) : Array PremiseConvention :=
  (notationExt.getState env).filterMap fun
    | .convention c => some c
    | _ => none

/-- Custom views, by name. -/
def projectViews (env : Environment) : Array (String × Name) :=
  (notationExt.getState env).filterMap fun
    -- The attribute refuses a built-in view's name; an entry made otherwise is
    -- not used, so that no project's view stands in for `prose`.
    | .view n f => if builtinViews.contains n then none else some (n, f)
    | _ => none

/-- Entries: keys, their declarations and their options. -/
def projectEntries (env : Environment) : Array (String × Name × Array (String × String)) :=
  (notationExt.getState env).filterMap fun
    | .entry k d o => some (k, d, o)
    | _ => none

/-- The style settings, last declaration first. -/
def projectStyles (env : Environment) : Array (String × String) :=
  ((notationExt.getState env).filterMap fun
    | .style k v => some (k, v)
    | _ => none).reverse

/-- Grammar categories' metavariables. -/
def projectCategories (env : Environment) : Array (Name × String) :=
  (notationExt.getState env).filterMap fun
    | .category t m => some (t, m)
    | _ => none

/-- The arguments categories' types are shown at, when declared. -/
def projectCategoryArgs (env : Environment) : Array (Name × Array Name) :=
  (notationExt.getState env).filterMap fun
    | .categoryArgs t as => some (t, as)
    | _ => none

/-- The explicit arguments of an application, given the head's type: implicit
and instance arguments are left out. `none` if the head is not a constant or
is under-applied. -/
def explicitArgs (env : Gather.Env) (e : Expr) : Option (Name × Array Expr) := Id.run do
  let .const h _ := e.getAppFn | return none
  let some ci := env.find? h | return none
  let args := e.getAppArgs
  let mut ty := ci.type
  let mut out := #[]
  for a in args do
    match ty with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      ty := b
    | _ =>
      -- More arguments than the type shows (the result is a function type
      -- after unfolding): count them as explicit.
      out := out.push a
  -- Under-applied: some explicit binders remain.
  let rec remaining : Expr → Bool
    | .forallE _ _ b bi => bi.isExplicit || remaining b
    | _ => false
  if remaining ty then return none
  return some (h, out)

/-- The explicit arguments of an application, whether or not it is fully
applied; `none` if its head is not a constant. -/
def explicitArgsLoose (env : Gather.Env) (e : Expr) : Option (Name × Array Expr) := Id.run do
  let .const h _ := e.getAppFn | return none
  let some ci := env.find? h | return none
  let mut ty := ci.type
  let mut out := #[]
  for a in e.getAppArgs do
    match ty with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      ty := b
    | _ => out := out.push a
  return some (h, out)

/-- Split an application after its `k`-th explicit argument: the application
up to there, and the arguments after it. `none` if it has fewer. -/
def splitAfterExplicit (env : Gather.Env) (e : Expr) (k : Nat) : Option (Expr × Array Expr) := Id.run do
  let .const h _ := e.getAppFn | return none
  let some ci := env.find? h | return none
  let args := e.getAppArgs
  let mut ty := ci.type
  let mut seen := 0
  for i in [0:args.size] do
    let explicit := match ty with
      | .forallE _ _ _ bi => bi.isExplicit
      | _ => true
    if let .forallE _ _ b _ := ty then ty := b
    if explicit then
      seen := seen + 1
      if seen == k then
        return some (mkAppN e.getAppFn (args.extract 0 (i + 1)), args.extract (i + 1) args.size)
  return none

/-- The number of explicit arguments a pattern takes. -/
def Pat.arity : Pat → Nat
  | .app _ args | .constrained (.app _ args) _ => args.size
  | _ => 0

/-- The binders of a pattern, each with the variable that stands for its
body: `(x, p)` for `fun x => p`, `∀ x, p` or a constant applied to one of
them (`∃ x, p`), in order. -/
def Pat.binderPairs (p : Pat) (fuel : Nat := Gather.maxFuel) : Array (Name × Name) :=
  match fuel with
  | 0 => #[]
  | fuel + 1 =>
  match p with
  | .lam x b => (match b with | .var p => #[(x, p)] | _ => #[]) ++ b.binderPairs fuel
  | .pi x d b => (match b with | .var p => #[(x, p)] | _ => #[]) ++ d.binderPairs fuel ++ b.binderPairs fuel
  | .app _ args => args.foldl (· ++ ·.binderPairs fuel) #[]
  | .constrained p _ => p.binderPairs fuel
  | .arrow d c => d.binderPairs fuel ++ c.binderPairs fuel
  | _ => #[]

/-- Names for the types a pattern leaves open, in order. -/
def openTypeNames : Array Name := #[`α, `β, `γ, `δ, `ε, `ζ, `η, `θ]

/-- The signature of a pattern, in a context (docs/notation-types.md): `k`
runs with the pattern's free variables as locals, one per variable in the
pattern's order, each of the type the pattern gives it, with the type of
what the pattern matches, and with the type of each variable the pattern
binds (`x` in `∃ x, p`). What a pattern leaves open (the `α` of `a = b`, an
implicit argument) is a metavariable. For `Flags.any (Prod.snd (readBackWith
A g ts s))` the variables have the types `SortAlgebra`, `Grammar`, `Array
String` and `String`, and the result is `Bool`, where the constant's own
type is `Flags → Bool`. `none` when the pattern does not elaborate. -/
partial def Pat.withSignature {α : Type} (p : Pat)
    (k : Array (Name × Expr) → Expr → Array (Name × Expr) → MetaM α) : MetaM (Option α) := do
  try
    let bound := p.binderVars
    let vars := p.vars.filter (!bound.contains ·)
    let binders ← IO.mkRef (#[] : Array (Name × Expr))
    withVars vars 0 #[] fun xs => do
      let e ← toExpr binders xs p
      let ty ← inferType e
      let bs ← (← binders.get).mapM fun (x, t) => do pure (x, ← instantiateMVars t)
      some <$> k xs (← instantiateMVars ty) bs
  catch _ => return none
where
  /-- Each variable a local of a type to be found. -/
  withVars {β : Type} (vars : Array Name) (i : Nat) (acc : Array (Name × Expr))
      (k : Array (Name × Expr) → MetaM β) : MetaM β := do
    if h : i < vars.size then
      withLocalDeclD vars[i] (← mkFreshTypeMVar) fun x => withVars vars (i + 1) (acc.push (vars[i], x)) k
    else k acc
  /-- The pattern as a term, its variables the expressions `env` gives; the
  type of each binder it introduces is recorded in `binders`. -/
  toExpr (binders : IO.Ref (Array (Name × Expr))) (env : Array (Name × Expr)) : Pat → MetaM Expr
    | .var n => match env.find? (·.1 == n) with
      | some (_, e) => pure e
      | none => mkFreshExprMVar none
    | .wild => mkFreshExprMVar none
    | .lit e => pure e
    | .app h args => do appM h (← args.mapM (toExpr binders env))
    | .constrained q cs => do
      let e ← toExpr binders env q
      let as := e.getAppArgs
      for (i, c) in cs do
        if h : i < as.size then
          unless ← isDefEq as[i] (← toExpr binders env c) do throwError "a constraint does not unify"
      pure e
    | .lam x b => do
      -- The binder's type, named for the signature shown (`{α : Sort u} →
      -- (α → Prop) → Prop`).
      let i := (← binders.get).size
      let t ← mkFreshTypeMVar (userName := if i < openTypeNames.size then openTypeNames[i]! else (`α).appendIndexAfter i)
      binders.modify (·.push (x, t))
      withLocalDeclD x t fun fx => do
        mkLambdaFVars #[fx] (← toExpr binders (env.push (x, fx)) b)
    | .pi x d b => do
      let t ← toExpr binders env d
      binders.modify (·.push (x, t))
      withLocalDeclD x t fun fx => do
        mkForallFVars #[fx] (← toExpr binders (env.push (x, fx)) b)
    | .arrow d c => do mkArrow (← toExpr binders env d) (← toExpr binders env c)
  /-- The constant applied to its explicit arguments, the implicit ones
  metavariables named as the constant names them, and the implicit ones
  that follow the last (`Fintype.card α [Fintype α]`) too, as the
  elaborator applies them; the arguments' types unify with the binders', so
  that a variable's type is found (`mkAppM` keeps a metavariable's type as
  it is). -/
  appM (h : Name) (args : Array Expr) : MetaM Expr := do
    let mut e ← mkConstWithFreshMVarLevels h
    let mut ty ← inferType e
    let mut i := 0
    repeat
      ty ← whnf ty
      let .forallE n d b bi := ty
        | if i < args.size then throwError "too many arguments" else break
      if bi.isExplicit && i ≥ args.size then break
      let a ← if bi.isExplicit then do
          let a := args[i]!
          i := i + 1
          unless ← isDefEq (← inferType a) d do throwError "an argument's type does not unify"
          pure a
        else mkFreshExprMVar d (userName := n)
      e := mkApp e a
      ty := b.instantiate1 a
    return e

/-- What a pattern's signature says of a match that is not so
(docs/notation-types.md, property 1): the pattern's variables at the types
the match binds them to, a variable whose type does not unify with its
binder's, or the result whose type does not unify with the signature's.
`none` when the signature holds of the match, or cannot be found. The
unification binds the types the pattern leaves open, so the variables of
`a = b` must agree. -/
def Pat.signatureMismatch (p : Pat) (bs : Array (Name × Expr)) (e : Expr) : MetaM (Option String) := do
  let r ← withNewMCtxDepth do p.withSignature fun xs ty _ => do
    for (n, x) in xs do
      let some (_, b) := bs.find? (·.1 == n) | continue
      let want ← inferType x
      let have_ ← inferType b
      unless ← isDefEq want have_ do
        return some s!"{n} is {← ppExpr b} : {← ppExpr (← instantiateMVars have_)}, where the signature has {← ppExpr (← instantiateMVars want)}"
    let have_ ← inferType e
    unless ← isDefEq ty have_ do
      return some s!"the result is of type {← ppExpr (← instantiateMVars have_)}, where the signature has {← ppExpr (← instantiateMVars ty)}"
    return none
  return r.getD none

/-- The sorts of a pattern's holes and of its result (DESIGN §18.3), read
off its signature by `sortKey`: a universe a hole has stays (`Sort`, a
type; `Sort*`, a type or a proposition); the result's stays only when it
is a fixed universe (`Type`, not `Type u`, which the matcher's disregard of
universes leaves open); a type that mentions the pattern's own variables
(`k : ι → ℕ` in `PlanMatrix R C ι k`) stands for whatever they match, so
they are type variables there. `*` throughout when the pattern does not
elaborate. -/
def Pat.sorts (p : Pat) : MetaM (Array (Name × String) × String) := do
  let r ← p.withSignature fun xs ty _ => do
    -- The pattern's variables are type variables in a sort.
    let loose (k : String) : String :=
      xs.foldl (fun k (_, x) => k.replace s!"'{x.fvarId!.name}" s!"?{x.fvarId!.name}") k
    let holes ← xs.mapM fun (n, x) => do
      let k ← sortKey (← inferType x)
      return (n, if k == "Sort" || k == "Sort*" then k else loose k)
    let sort ← try
        let k ← sortKey ty
        let fixed := match ← whnfR ty with
          | .sort u => !u.hasMVar && !u.hasParam
          | _ => false
        pure (if k == "Sort" && fixed then k else if k == "Sort" || k == "Sort*" then "*" else loose k)
      catch _ => pure "*"
    return (holes, sort)
  return r.getD (p.vars.map (·, "*"), "*")

/-- The signature of a pattern as a closed type, to show: `∀ vars, T`, one
binder per variable in the pattern's order, named as the pattern names
them, after an implicit binder for each type the pattern leaves open
(`{α : Sort u_1} → α → α → Prop` for `a = b`), with the universe
parameters it takes. A variable the pattern binds has no binder of its
own: the binder of its body is a function of it, `(α → Prop) → Prop` for
`∃ x, p` (Danielsson and Norell's binders). A bare pattern's signature is
its constant's type, as Lean states it. `none` when the pattern does not
elaborate. -/
def Pat.signature (p : Pat) : MetaM (Option (Expr × Array Name)) := do
  if let .app h _ := p then
    if p.bare then
      let ci ← getConstInfo h
      return some (ci.type, ci.levelParams.toArray)
  let pairs := p.binderPairs
  p.withSignature fun xs ty bs => do
    -- A body's binder is a function of the variable its binder binds, when
    -- nothing else mentions the body.
    let dependent (x : Expr) : MetaM Bool := do
      if ty.containsFVar x.fvarId! then return true
      for (_, y) in xs do
        if y != x && (← instantiateMVars (← inferType y)).containsFVar x.fvarId! then return true
      return false
    let rec close (i : Nat) (acc : Array Expr) (subst : Array (Expr × Expr)) : MetaM Expr := do
      if h : i < xs.size then
        let (n, x) := xs[i]
        let t := (← instantiateMVars (← inferType x)).replaceFVars (subst.map (·.1)) (subst.map (·.2))
        let t ← match pairs.find? (·.2 == n) with
          | some (b, _) => match bs.find? (·.1 == b) with
            | some (_, bt) => do pure (if ← dependent x then t else .forallE b bt t .default)
            | none => pure t
          | none => pure t
        withLocalDeclD n t fun y => close (i + 1) (acc.push y) (subst.push (x, y))
      else
        mkForallFVars acc (ty.replaceFVars (subst.map (·.1)) (subst.map (·.2)))
    let sig ← close 0 #[] #[]
    -- What is left open and unnamed (a variable's type the pattern does not
    -- fix) is named `α`, `β`, … in order.
    let mvars ← getMVars sig
    let mut taken ← mvars.filterMapM fun m => do
      let n := (← m.getDecl).userName
      return if n.isAnonymous then none else some n
    let mut i := 0
    for m in mvars do
      if (← m.getDecl).userName.isAnonymous then
        while taken.contains (if i < openTypeNames.size then openTypeNames[i]! else (`α).appendIndexAfter i) do
          i := i + 1
        let n := if i < openTypeNames.size then openTypeNames[i]! else (`α).appendIndexAfter i
        m.setUserName n
        taken := taken.push n
        i := i + 1
    let res ← abstractMVars sig
    -- What the pattern leaves open, abstracted as implicit binders.
    let rec toPis : Nat → Expr → Expr
      | 0, e => e
      | n + 1, .lam x t b _ => .forallE x t (toPis n b) .implicit
      | _, e => e
    -- Its universe parameters, named `u`, `u_1`, …
    let params := res.paramNames.mapIdx fun i _ => if res.paramNames.size == 1 then `u else (`u).appendIndexAfter (i + 1)
    let sig := (toPis res.mvars.size res.expr).instantiateLevelParams res.paramNames.toList (params.toList.map Level.param)
    return (sig, params)

/-- The local context with each pattern variable `xs[i]` named as the
alternative `alt` names its `i`th binder, unless that name is inaccessible,
and renamed when another variable in scope has the name already. -/
partial def patternNames (alt : Expr) (xs : Array Expr) : MetaM (Array (FVarId × Name)) := do
  let lctx ← getLCtx
  let mut out : Array (FVarId × Name) := #[]
  let mut body := alt
  for x in xs do
    let suggested := if body.isLambda then body.bindingName! else .anonymous
    let unused := body.isLambda && !body.bindingBody!.hasLooseBVar 0
    if body.isLambda then body := body.bindingBody!
    let .fvar id := x | continue
    let some decl := lctx.find? id | continue
    -- A variable the branch does not use is written `_`, as in the source.
    if unused then
      out := out.push (id, `_)
      continue
    let base :=
      if suggested.isAnonymous || suggested.hasMacroScopes || suggested.isInaccessibleUserName
      then decl.userName.eraseMacroScopes else suggested
    let clash (n : Name) : Bool :=
      (lctx.decls.toList.any fun
        | some d => d.fvarId != id && d.userName == n && !(out.any (·.1 == d.fvarId))
        | none => false) ||
      out.any fun (f, m) => f != id && m == n
    let mut name := base
    let mut i := 1
    while clash name do
      name := base.appendAfter s!"_{i}"
      i := i + 1
    out := out.push (id, name)
  return out

/-- What the matcher asks of its host (docs/verified-extraction.md, phase D):
the environment's view, for a constant's explicit arguments; to open the
local of a binder pattern's binder and continue under it; to rename a
`case`'s pattern variables; to destructure `match y with | pat => rhs`
on a variable; and to compare a literal pattern's term with a subterm.
Lean's, in the extractor (`leanMatchHost`); the model's are pure. -/
structure MatchHost (m : Type → Type) [Monad m] (α : Type) where
  /-- The environment's view. -/
  env : Gather.Env
  /-- Open a binder's local and continue under it. -/
  binder : Name → BinderInfo → Expr → (Expr → m (Option α)) → m (Option α)
  /-- Rename locals and continue. -/
  rename : Array (FVarId × Name) → m (Option α) → m (Option α) := fun _ k => k
  /-- `match y with | pat => rhs`, with `y` a variable: continue on the
  pattern and the right-hand side, the pattern's variables in scope. -/
  destructure : Expr → Expr → (Expr → Expr → m (Option α)) → m (Option α) := fun _ _ _ => pure none
  /-- Whether a subterm is a literal pattern's term: the same term, up to α
  and metadata. -/
  lit : Expr → Expr → m Bool := fun e v => pure (e.consumeMData == v.consumeMData)

instance {m : Type → Type} [Monad m] {α : Type} : Nonempty (m (Option α)) := ⟨pure none⟩

/-- Match a pattern, and continue with the bindings of its variables. The
continuation runs inside the scope of the locals that binder patterns
introduce (the host's `binder`): a bound variable is bound to its local,
and a body to the expression under the binder, so that both render in
scope. `none` if the pattern doesn't match (or the continuation returns
`none`). -/
def Pat.matchExprKF {m : Type → Type} [Monad m] {α : Type} (fuel : Nat) (h : MatchHost m α) (p : Pat) (e : Expr)
    (acc : Array (Name × Expr)) (k : Array (Name × Expr) → m (Option α)) : m (Option α) :=
  match fuel with
  | 0 => pure none
  | fuel + 1 =>
  match p with
  | .wild => k acc
  | .var n => k (acc.push (n, e))
  | .lit v => do if ← h.lit e v then k acc else return none
  | .constrained q cs =>
    let args := e.consumeMData.getAppArgs
    -- The constraints, one after another, each a step of the fuel. A
    -- constraint's variables are bound too (`@Nat.cast (ZMod n) a`).
    let rec goCs : Nat → Nat → Array (Name × Expr) → m (Option α)
      | 0, _, _ => pure none
      | fuel + 1, i, acc =>
        if hi : i < cs.size then
          let (j, c) := cs[i]
          match args[j]? with
          | some a => Pat.matchExprKF fuel h c a acc fun acc => goCs fuel (i + 1) acc
          | none => pure none
        else Pat.matchExprKF fuel h q e acc k
    goCs fuel 0 acc
  | .app hd ps => do
    let e := e.consumeMData
    -- A constant pattern with no arguments matches the constant, whatever
    -- its implicit arguments.
    if ps.isEmpty && e.getAppFn.isConstOf hd then
      if let some (_, #[]) := explicitArgsLoose h.env e then return ← k acc
    -- The pattern names the first explicit arguments; an application with
    -- more is over-applied, and handled by the renderer.
    let some (hd', args) := explicitArgsLoose h.env e | return none
    if hd' != hd || args.size != ps.size then return none
    let rec goArgs : Nat → Nat → Array (Name × Expr) → m (Option α)
      | 0, _, _ => pure none
      | fuel + 1, i, acc =>
        if hi : i < ps.size then
          Pat.matchExprKF fuel h ps[i] args[i]! acc fun acc' => goArgs fuel (i + 1) acc'
        else k acc
    goArgs fuel 0 acc
  | .lam x body => do
    let .lam n t b bi := e.consumeMData | return none
    h.binder n bi t fun y => do
      let b := b.instantiate1 y
      -- `fun p => match p with | (a, b) => e` binds a pattern: `x` stands for
      -- the pattern `(a, b)`, and the body is `e`, with `a` and `b` in scope.
      match ← h.destructure y b (fun pat rhs => Pat.matchExprKF fuel h body rhs (acc.push (x, pat)) k) with
      | some r => return some r
      | none => Pat.matchExprKF fuel h body b (acc.push (x, y)) k
  | .pi x dom body => do
    let .forallE n t b bi := e.consumeMData | return none
    unless b.hasLooseBVar 0 do return none
    Pat.matchExprKF fuel h dom t acc fun acc =>
      h.binder n bi t fun y => Pat.matchExprKF fuel h body (b.instantiate1 y) (acc.push (x, y)) k
  | .arrow dom cod => do
    let .forallE _ t b _ := e.consumeMData | return none
    if b.hasLooseBVar 0 then return none
    Pat.matchExprKF fuel h dom t acc fun acc => Pat.matchExprKF fuel h cod b acc k

/-- `Pat.matchExprKF`, with the fuel. -/
def Pat.matchExprK {m : Type → Type} [Monad m] {α : Type} (h : MatchHost m α) (p : Pat) (e : Expr)
    (acc : Array (Name × Expr)) (k : Array (Name × Expr) → m (Option α)) : m (Option α) :=
  Pat.matchExprKF Gather.maxFuel h p e acc k

/-- Match a pattern without binders; on success, the bindings of its
variables. (With binder patterns, use `matchExprK`: their locals go out of
scope here.) -/
def Pat.matchExpr {m : Type → Type} [Monad m] (h : MatchHost m (Array (Name × Expr))) (p : Pat) (e : Expr)
    (acc : Array (Name × Expr) := #[]) : m (Option (Array (Name × Expr))) :=
  Pat.matchExprK h p e acc fun bs => pure (some bs)

/-- Try a rule on an expression, and continue with the bindings if it matches
and every hidden variable has its value (see `Pat.matchExprK`). The hidden
and guard patterns bind no binder, so they are matched under a host that
opens nothing. -/
def NotationRule.tryMatchK {m : Type → Type} [Monad m] {α : Type} (h : MatchHost m α) (r : NotationRule)
    (e : Expr) (k : Array (Name × Expr) → m (Option α)) : m (Option α) :=
  Pat.matchExprK h r.pat e #[] fun bs => do
    let plain : MatchHost m (Array (Name × Expr)) :=
      { env := h.env, binder := fun _ _ _ _ => pure none, lit := h.lit }
    for (x, p) in r.hides ++ r.guards do
      match bs.find? (·.1 == x) with
      | some (_, a) =>
        if (← Pat.matchExpr plain p a).isNone then return none
      | none => return none
    k bs

/-- Open the binders of a `∀` type, each through the host, and continue
with the body. -/
def openTelescope {m : Type → Type} [Monad m] {α : Type}
    (binder : Name → BinderInfo → Expr → (Expr → m (Option α)) → m (Option α)) (ty : Expr)
    (k : Expr → m (Option α)) (fuel : Nat := Gather.maxFuel) : m (Option α) :=
  match fuel with
  | 0 => k ty
  | fuel + 1 =>
  match ty with
  | .forallE n t b bi => binder n bi t fun x => openTelescope binder (b.instantiate1 x) k fuel
  | .mdata _ e => openTelescope binder e k fuel
  | _ => k ty

/-- `match y with | pat => rhs`: a matcher applied to the variable `y` alone,
with one alternative, `y` nowhere else. Runs `k` on the pattern and the
right-hand side, with the pattern's variables in scope, named as the
alternative names them; `none` for any other expression. So `fun p => match
p with | (a, b) => e` is a λ that binds the pattern `(a, b)`. Lean's
matcher: the `destructure` of `leanMatchHost`. -/
def leanDestructure {α : Type}
    (binder : Name → BinderInfo → Expr → (Expr → MetaM (Option α)) → MetaM (Option α))
    (rename : Array (FVarId × Name) → MetaM (Option α) → MetaM (Option α))
    (y e : Expr) (k : Expr → Expr → MetaM (Option α)) : MetaM (Option α) := do
  unless ← isMatcherApp e do return none
  let some app ← matchMatcherApp? e | return none
  let .fvar yid := y | return none
  unless app.discrs == #[y] && app.alts.size == 1 && app.remaining.isEmpty do return none
  if (app.alts[0]!).containsFVar yid || app.params.any (·.containsFVar yid) then return none
  let some eqns ← (try some <$> Match.getEquationsFor app.matcherName catch _ => pure none)
    | return none
  let some eqn := eqns.eqnNames[0]? | return none
  let nParams := app.params.size
  openTelescope binder (← getConstInfo eqn).type fun body => do
    let some (_, lhs, rhs) := body.eq? | return none
    let args := lhs.getAppArgs
    let some pat := args[nParams + 1]? | return none
    unless rhs.getAppFn == args[nParams + 2]! do return none
    let rhsBody := (app.alts[0]!).beta rhs.getAppArgs
    rename (← patternNames (app.alts[0]!) rhs.getAppArgs) (k pat rhsBody)

/-- Whether a subterm is a literal pattern's term: the same term, up to α
and metadata, with `isDefEq` asked only to compare in the check mode
(`Imprimatur.ReadCheck`). The `lit` of `leanMatchHost`. -/
def leanLit (e v : Expr) : MetaM Bool := do
  let same := (← instantiateMVars e).consumeMData == (← instantiateMVars v).consumeMData
  if ← ReadCheck.on then
    let lean ← withNewMCtxDepth (isDefEq e v)
    ReadCheck.note "literal" true (same != lean) s!"the terms say {same} and Lean says {lean} of {e} against {v}"
  else ReadCheck.note "literal" true
  return same

/-- The matcher's host in Lean: locals opened with `withLocalDecl`, renamed
in the local context, Lean's matcher for a destructuring, and a literal
compared syntactically (`leanLit`). -/
def leanMatchHost {α : Type} (env : Gather.Env)
    (binder : Name → BinderInfo → Expr → (Expr → MetaM (Option α)) → MetaM (Option α) :=
      fun n bi t k => withLocalDecl n bi t k)
    (rename : Array (FVarId × Name) → MetaM (Option α) → MetaM (Option α) := fun rs k => do
      let mut lctx ← getLCtx
      for (f, n) in rs do lctx := lctx.setUserName f n
      withLCtx lctx (← getLocalInstances) k) : MatchHost MetaM α :=
  { env, binder, rename, destructure := fun y e k => leanDestructure binder rename y e k, lit := leanLit }

/-- Try a rule without binders on an expression: the bindings, if it matches. -/
def NotationRule.tryMatch {m : Type → Type} [Monad m] (h : MatchHost m (Array (Name × Expr)))
    (r : NotationRule) (e : Expr) : m (Option (Array (Name × Expr))) :=
  r.tryMatchK h e fun bs => pure (some bs)

end Imprimatur
