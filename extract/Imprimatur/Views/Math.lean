/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Render
import ImprimaturBundle.Layout
import Imprimatur.Views.Part

/-!
# The `math` and `prose` views

DESIGN §7.3.

**`math`: a declaration as a formula.**

- *A theorem or axiom.* The statement, with its outer variables left out (as
  a paper states a result) and its hypotheses as premises:
  `P \wedge Q \implies C`.
- *A non-recursive definition.* `f\,x \mathrel{:=} body`.
- *Anything else.* `name : type`.

It is wrapped in `\LeanMath{…}`, broken into lines with `\LeanBreak` when
wider than the width limit.

**`prose`: a theorem as a sentence.**

```
Let x, y ∈ T. Assume (h₁) P and (h₂) Q. Then (1) A and (2) B.
```

- *Variables.* Grouped when they have the same type; a type of types reads
  "be a type".
- *Hypotheses.* Labelled with their names.
- *The conclusion.* Split at `∧`, and read as "if and only if" for `↔`.

It is wrapped in `\LeanProse{…}`, with its formulas in `$…$`.
-/

namespace Imprimatur.Views

open Lean Meta Render

variable {m : Type → Type} [Monad m] [Host m]

/-- The outer binders of a statement, sorted into variables, hypotheses and
the conclusion, inside a telescope. The sorting is the gatherer's
(`Gather.statement`, docs/verified-extraction.md, phase C), a function of
the term with `propOracle` for what its syntax leaves undecided; this opens
the binders it found. -/
def statementParts {α : Type} (type : Expr)
    (k : Array (Name × Expr × Expr) → Array (Name × Expr) → Expr → RenderIn m α) : RenderIn m α := do
  let parts ← Gather.statement (m := RenderIn m) (fun ctx t => do propOracle (← ctxEnv) ctx t) type
  go parts parts.binders.toList #[] #[] #[]
where
  go (parts : Gather.Parts) (bs : List Gather.Binder) (xs : Array Expr)
      (vars : Array (Name × Expr × Expr)) (hyps : Array (Name × Expr)) : RenderIn m α := do
    match bs with
    | [] => k vars hyps (parts.concl.instantiateRev xs)
    | b :: rest =>
      let t := b.type.instantiateRev xs
      withBinder b.name b.bi t fun x => do
        match b.role with
        | .inst =>
          -- An instance binder is a hypothesis when a notation rule writes it
          -- (`[Fintype V]` as "V is finite") or its class is one statement
          -- (`[NeZero N]` as `N ≠ 0`), and is left out otherwise (DESIGN §7.6).
          match ← instanceHypothesis? t with
          | some h => go parts rest (xs.push x) vars (hyps.push (b.name, h))
          | none => go parts rest (xs.push x) vars hyps
        | .hyp => go parts rest (xs.push x) vars (hyps.push (b.name, t))
        | .var => go parts rest (xs.push x) (vars.push (b.name, x, t)) hyps

/-- The statement with its head definition unfolded once, under its outer
binders (the `unfold` modifier, DESIGN §9.1): `theorem rh : RiemannHypothesis`
is shown as the proposition that `RiemannHypothesis` names, and `Bounded n`
as its body at `n`. A head that a notation rule writes (`≠`, which is a
definition too) is left as it is, as is one that is no definition. -/
def unfoldStatement (e : Expr) (fuel : Nat := maxFuel) : RenderIn m Expr :=
  match fuel with
  | 0 => pure e
  | fuel + 1 => do
  match e with
  | .forallE n t b bi =>
    withBinder n bi t fun x => do
      return .forallE n t ((← unfoldStatement (b.instantiate1 x) fuel).abstract #[x]) bi
  | .mdata _ e => unfoldStatement e fuel
  | _ =>
    if ← hasRule e then return e
    return ((← Host.delta? e).getD e).headBeta

/-- `c` with another type: the statement a view shows for it. -/
def withType (c : ConstantInfo) (t : Expr) : ConstantInfo :=
  match c with
  | .thmInfo v => .thmInfo { v with type := t }
  | .axiomInfo v => .axiomInfo { v with type := t }
  | .defnInfo v => .defnInfo { v with type := t }
  | .opaqueInfo v => .opaqueInfo { v with type := t }
  | c => c

/-- The declaration as the `unfold` modifier shows it. -/
def unfoldConst (c : ConstantInfo) : RenderIn m ConstantInfo := do
  return withType c (← unfoldStatement c.type)

/-- Apply the premise conventions (DESIGN §7.6) to hypotheses: those a
convention hides are dropped, and variables a metavariable convention names
get its rendering. Then continue with the remaining hypotheses. -/
def withConventions {α : Type} (hyps : Array (Name × Expr))
    (k : Array (Name × Expr) → RenderIn m α) : RenderIn m α := do
  let conventions := (← read).conventions
  let mut kept : Array (Name × Expr) := #[]
  let mut overrides : Array (FVarId × String) := #[]
  let mut ranges : Array (FVarId × Expr) := #[]
  for (n, h) in hyps do
    let mut hidden := false
    for cv in conventions do
      if let some bs ← (cv.pat.matchExpr (← matchHost) h : m _) then
        hidden := true
        if let some (v, tex) := cv.metavar then
          if let some (_, .fvar f) := bs.find? (·.1 == v) then
            let plain := varTeX #[] (← scopeName f)
            let sub := match plain.splitOn "_" with
              | _ :: rest@(_ :: _) => "_" ++ "_".intercalate rest
              | _ => ""
            overrides := overrides.push (f, tex ++ sub)
            Host.event (.convention (← read).key cv.pat.head tex)
            -- The predicate the premise puts the variable in: `IsValue` for
            -- `IsValue v`, when the variable is the premise's last argument.
            let pred := (Expr.lam (← scopeName f) (← scopeType f) (h.abstract #[.fvar f]) .default).eta
            unless pred.containsFVar f do ranges := ranges.push (f, pred)
    unless hidden do kept := kept.push (n, h)
  withReader (fun ctx => { ctx with overrides := ctx.overrides ++ overrides, ranges := ctx.ranges ++ ranges })
    (k kept)

/-- The conjuncts of `a ∧ (b ∧ c)`. -/
def conjuncts : Expr → Array Expr
  | .app (.app (.const ``And _) a) b => #[a] ++ conjuncts b
  | e => #[e]

/-- Render inside `$…$`, on one line. -/
def inline (e : Expr) : RenderIn m String := do
  return "$" ++ (← render e).render 100000 ++ "$"

/-- `name : type`, as the math view says it. -/
def typedMath (c : ConstantInfo) : RenderIn m (Layout.Math Part) := do
  return .typed (constTeX (← read).strip c.name) (← partOf c.type)

/-- What the math view says of a constant (see the module docs,
`Layout.Math`): a theorem's hypotheses and conclusion, a definition's
arguments and body (its proof arguments, never written, left out, as
`apply` leaves them), or `name : type`; each a part, to be printed. -/
def mathParts (c : ConstantInfo) : RenderIn m (Layout.Math Part) := Host.isolated do
  match c with
  | .thmInfo _ | .axiomInfo _ =>
    statementParts c.type fun _ hyps concl => do
      return .implication (← hyps.toList.mapM fun h => partOf h.2) (← partOf concl)
  | .defnInfo d =>
    if ← Host.auxiliary c.name then typedMath c
    else
      withLambdaTelescope d.value fun xs v => do
        let shown ← xs.toList.filterM fun x => do return !(← proofOracle (← ctxEnv) x)
        return .definition (constTeX (← read).strip c.name) (← shown.mapM partOf) (← partOf v)
  | _ => typedMath c

/-- What the math view says, each part printed. -/
def mathData (c : ConstantInfo) : RenderIn m (Layout.Math Doc) := do
  (← mathParts c).mapM printPart

/-- A constant as a formula: the document of what the math view says. -/
def mathDoc (c : ConstantInfo) : RenderIn m Doc := do
  return Layout.mathDoc (← mathData c)

/-- The `math` view of a constant, set by the shared layout (`Layout.mathLayout`). -/
def mathView (c : ConstantInfo) (width : Nat) : RenderIn m String := do
  return Layout.mathLayout (← mathData c) width

/-- The binders of an equation lemma, with the names the definition used:
Lean names the matched argument `x` and renames a pattern variable `x` to
`x_1`, so `x_1` is shown as `x` when no other binder is called `x`. -/
def restoreEqnNames (e : Expr) : Expr :=
  let names := collect e #[]
  rename names e
where
  collect : Expr → Array Name → Array Name
    | .forallE n _ b _, acc => collect b (acc.push n)
    | _, acc => acc
  base? (n : Name) : Option Name :=
    match n with
    | .str p s =>
      match s.splitOn "_" with
      | [] | [_] => none
      | parts =>
        if (parts.getLast!.toNat?).isSome then some (.str p ("_".intercalate parts.dropLast)) else none
    | _ => none
  rename (names : Array Name) : Expr → Expr
    | .forallE n t b bi =>
      let n' := match base? n with
        | some m => if names.contains m || names.contains n == false then n
                    else if (names.filter (base? · == some m)).size == 1 then m else n
        | none => n
      .forallE n' t (rename names b) bi
    | e => e

/-- The names the author gave binders in a definition: those of its type and
value without macro scopes. Lean's own names (`x✝`) have them. -/
def authorNames (c : ConstantInfo) : Array Name :=
  go (go #[] c.type) (c.value?.getD (.sort .zero))
where
  go (acc : Array Name) : Expr → Array Name
    | .forallE n t b _ | .lam n t b _ => go (go (keep acc n) t) b
    | .letE n t v b _ => go (go (go (keep acc n) t) v) b
    | .app f a => go (go acc f) a
    | .mdata _ e | .proj _ _ e => go acc e
    | _ => acc
  keep (acc : Array Name) (n : Name) : Array Name :=
    if n.hasMacroScopes || n.isAnonymous || acc.contains n then acc else acc.push n

/-- Name the binders Lean gave generic names (`a`, `a_1`, `x✝`) in an
equation lemma after their types' grammar categories, as BNF does
(`latex_category Shape => "c"`): a `Shape` is `c`, two are `c₁` and `c₂`.
A type is `T`, a function `f`, a number `n`, a list `l` and a Boolean `b`;
binders of other types keep their names, as do binders the definition `defn`
names itself (an author's `a` is not generic). -/
def nameEqnBinders (e : Expr) (defn : Option Name := none) : RenderIn m Expr := do
  let cats := (← read).categories
  let env := (← read).env
  let (own, params) : Array Name × Array Name := match defn.bind env.find? with
    | some c => Id.run do
      -- The compiled value may have lost the patterns' names (structural
      -- recursion uses the recursor), but the matchers' types keep them.
      let mut own := authorNames c
      for i in [1:100] do
        let some mt := env.find? (c.name ++ Name.mkSimple s!"match_{i}") | break
        own := (authorNames mt).foldl (fun a n => if a.contains n then a else a.push n) own
      return (own, c.type.getForallBinderNames.toArray)
    | none => (#[], #[])
  -- A category's letter as a name: an ASCII letter, or a Greek macro's letter.
  let letterName (tex : String) : Option String :=
    if tex.length == 1 && tex.toList.all Char.isAlpha then some tex
    else (Render.greek.find? (·.2 == tex)).map (·.1)
  let base (n : Name) : String :=
    ((n.eraseMacroScopes.toString.replace "✝" "").splitOn "_")[0]!
  let generic (n : Name) : Bool := base n == "a" || base n == "x"
  -- The binders, outermost first, each type under those before it, and the
  -- body under them all: the telescope as the term has it.
  let mut bs : Array (Name × Expr × BinderInfo) := #[]
  let mut body := e
  repeat
    match body with
    | .forallE n t b bi => bs := bs.push (n, t, bi); body := b
    | _ => break
  let count := bs.size
  -- Binder `i` as the body sees it, and as binder `j > i`'s type does.
  let inBody (i : Nat) : Nat := count - 1 - i
  -- A binder that is an argument of the definition on the left-hand side
  -- (`@labels R C ι k (leaf spec)`, its first four binders) takes the name
  -- the definition gives that argument, if no other binder has it.
  let lhsArgs := match body.eq? with
    | some (_, l, _) => l.getAppArgs
    | none => #[]
  let taken := bs.map (·.1)
  let param? (i : Nat) : Option Name := do
    let k ← lhsArgs.findIdx? (· == .bvar (inBody i))
    let n ← params[k]?
    if n.hasMacroScopes || taken.contains n then none else some n
  -- The letter for each binder, if it is to be renamed.
  let letters : Array (Option String) := (List.range count).toArray.map fun i =>
    let (name, ty, _) := bs[i]!
    -- Lean's `x_1` for the author's second `x` is the author's.
    if !generic name || own.contains (Name.mkSimple (base name)) then none
    else if (param? i).isSome then none
    else
      let t := (Typing.whnfR env ty).getD ty
      -- A type is `T`, and a function `f`.
      if t.isSort then some "T"
      else if t.isForall then some "f"
      else match t.getAppFn with
        | .const c _ =>
          if let some l := (cats.find? (·.1 == c)).bind fun (_, mv) => letterName mv then some l
          -- Otherwise a conventional letter for a few common types.
          else match c with
            | ``Nat => some "n"
            | ``List => some "l"
            | ``Bool => some "b"
            | _ => none
        | _ => none
  let subs := ["₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"]
  let mut names : Array (Option Name) := #[]
  for l in letters do
    match l with
    | none => names := names.push none
    | some l =>
      let total := (letters.filter (· == some l)).size
      let idx := (names.filter fun n => n.isSome && (n.get!.toString.startsWith l)).size
      names := names.push (some (if total == 1 then Name.mkSimple l
        else Name.mkSimple (l ++ subs.getD idx s!"_{idx + 1}")))
  -- A pattern variable Lean named (`val`, for the author's `_`) that the
  -- right-hand side does not use is `_`.
  let rhs := match body.eq? with
    | some (_, _, r) => some r
    | none => none
  let mut renamed : Array (Name × Expr × BinderInfo) := #[]
  for i in [0:count] do
    let (name, ty, bi) := bs[i]!
    let n := names[i]!
    let mut name' := name
    if (name.hasMacroScopes || !own.contains name.eraseMacroScopes) && n.isNone && (param? i).isNone then
      if let some r := rhs then
        let inTypes := (List.range count).any fun j => j > i && (bs[j]!).2.1.hasLooseBVar (j - 1 - i)
        if !r.hasLooseBVar (inBody i) && !inTypes then
          renamed := renamed.push (`_, ty, bi)
          continue
    if let some n := n then name' := n
    else if generic name then
      if let some p := param? i then name' := p
    renamed := renamed.push (name', ty, bi)
  return renamed.foldr (fun (n, t, bi) acc => .forallE n t acc bi) body

/-- `lhs = rhs` of an equation statement, with its variables introduced: the
two sides, or the one formula where the statement is no equation. -/
def equationParts (eqn : Expr) : RenderIn m (Part × Option Part) :=
  statementParts eqn fun _ _ concl => do
    if concl.isAppOfArity ``Eq 3 then
      -- The arguments on the left are patterns: an injection a rule writes as
      -- its argument is shown (`Render.Ctx.inPattern`).
      return (← partOf concl.appFn!.appArg! (inPattern := true), some (← partOf concl.appArg!))
    return (← partOf concl, none)

/-- `lhs = rhs` of an equation statement, as a row (`Layout.mathRow`). -/
def equationRow (eqn : Expr) (width : Nat := 100000) : RenderIn m String := do
  let (lhs, rhs) ← equationParts eqn
  return Layout.mathRow width (← printPart lhs, ← rhs.mapM printPart)

/-- What the `math` view says under its theorem modifiers (DESIGN §9.1), as
parts: `unfold` first unfolds the statement's head; `rule`, a theorem's
hypotheses over its conclusion, as an inference rule; `forall`, the
statement with its outer quantifiers, one formula; `def`, a definition as
its equations, aligned; else what `mathParts` says. -/
def mathPartsWith (c : ConstantInfo) (opts : Array (String × String)) : RenderIn m (Layout.Math Part) :=
  Host.isolated do
    let has (k : String) := opts.any (·.1 == k)
    let c ← if has "unfold" then unfoldConst c else pure c
    let isThm := c matches .thmInfo _ | .axiomInfo _
    let isDef := c matches .defnInfo _
    if has "rule" && isThm then
      statementParts c.type fun _ hyps concl => withConventions hyps fun hyps => do
        return .rule (← hyps.toList.mapM fun (_, h) => partOf h) (← partOf concl)
    else if has "forall" then
      return .formula (← partOf c.type)
    else if has "def" && isDef then do
      match ← Host.eqnTypes? c.name with
      | some es =>
        return .equations (← es.toList.mapM fun e => do equationParts (← nameEqnBinders (restoreEqnNames e) c.name))
      | none => mathParts c
    else mathParts c

/-- The `math` view under its options: what it says, as parts
(`mathPartsWith`); then each printed; then the shared layout
(`Layout.mathLayout`). `names=full` prints with no namespace stripped. -/
def mathViewWith (c : ConstantInfo) (width : Nat) (opts : Array (String × String)) :
    RenderIn m String := do
  -- A definition's equations display it.
  if opts.any (·.1 == "def") then noteShown c.name
  let full := opts.any (· == ("names", "full"))
  withReader (fun ctx => if full then { ctx with strip := #[] } else ctx) do
    return Layout.mathLayout (← (← mathPartsWith c opts).mapM printPart) width

/-- A formula on one line, as the prose view sets it in `$…$`. -/
def formulaChars (e : Expr) : RenderIn m (List Char) := do
  return ((← render e).render 100000).toList

/-- A conclusion in words (`Layout.Concl`), as parts: conjuncts are
numbered, in the sentence or, `listed` (`prose|items=list`), one under
another; `↔` reads "if and only if", and `∃ x, p` reads "there is x such
that p", the witness a part of its own. -/
def conclParts (concl : Expr) (listed : Bool := false) (fuel : Nat := maxFuel) :
    RenderIn m (Layout.Concl Part) :=
  match fuel with
  | 0 => return .formula (← partOf concl)
  | fuel + 1 => do
  -- The shape is the gatherer's (`Gather.conclStep`): `∃ h : p, q` over a
  -- proof the body does not mention is `p ∧ q`, not "there is h such that q".
  match ← Gather.conclStep (m := RenderIn m) (fun ctx t => do propOracle (← ctxEnv) ctx t) #[] concl with
  | .exists_ n t bi b =>
    withBinder n bi t fun x => do
      return .exists_ (← partOf x) (← conclParts (b.instantiate1 x) listed fuel)
  | .conjuncts cs => return .conjuncts (← cs.toList.mapM partOf) listed
  | .iff l r => return .iff (← partOf l) (← partOf r)
  | .formula e => return .formula (← partOf e)

/-- What the `prose` view of a constant says (`Layout.Prose`): the formulas
of its sentence, each rendered, and which part each plays. The layout,
`Layout.proseLayout`, sets them out; `proseView` is the two together. -/
def proseParts (c : ConstantInfo) (listed : Bool := false) (unfold : Bool := false) :
    RenderIn m (Layout.Prose Part (Layout.Math Part)) := Host.isolated do
  let c ← if unfold then unfoldConst c else pure c
  unless c matches .thmInfo _ | .axiomInfo _ do
    return .define (← mathParts c)
  statementParts c.type fun vars hyps concl => withConventions hyps fun hyps => do
    -- Variables, grouped by type. Each is rendered as a variable, so a
    -- metavariable convention (`\val`) applies to it here too; and a
    -- variable a convention names is bound in the predicate its hidden
    -- premise puts it in, not in its type (`V \in \mathit{Val}`), so the
    -- premise is still said.
    let ranges := (← read).ranges
    let mut groups : Array (Array Expr × Expr) := #[]
    for (_, x, t) in vars do
      let t := ((ranges.find? (·.1 == x.fvarId!)).map (·.2)).getD t
      match groups.back? with
      | some (xs, t') =>
        if t' == t then groups := groups.pop.push (xs.push x, t) else groups := groups.push (#[x], t)
      | none => groups := groups.push (#[x], t)
    let mut gs : Array (Layout.VarGroup Part) := #[]
    for (xs, t) in groups do
      let names ← xs.toList.mapM (partOf ·)
      let kind ← if t.isProp then pure .prop
        else if t.isSort then pure .type
        else pure (.ofType (← partOf t))
      gs := gs.push { names, kind }
    -- Hypotheses, labelled with their names where the paper refers to them
    -- (`\leanhypref{key}{h}`).
    let ctx ← read
    let mut hs : Array (Layout.Hyp Part) := #[]
    for (n, h) in hyps do
      let name := n.eraseMacroScopes.toString
      let referred := ctx.document.hypRefs.contains (ctx.key, name)
      let label := if n.hasMacroScopes || n.isAnonymous || !referred then none else
        some (TeX.escape name).toList
      hs := hs.push { label, formula := ← partOf h }
    return .statement { vars := gs.toList, hyps := hs.toList, concl := ← conclParts concl listed }

/-- What the `prose` view says, each part printed on one line, a definition
as the math view's line (`Layout.mathText`): what the layout sets out. -/
def gatherProse (c : ConstantInfo) (listed : Bool := false) (unfold : Bool := false) :
    RenderIn m (Layout.Prose (List Char) (List Char)) := do
  (← proseParts c listed unfold).mapM printText fun d => do return Layout.mathText (← d.mapM printPart)

/-- The formulas of a sentence, for a report. -/
private def proseFormulas : Layout.Prose (List Char) (List Char) → List (List Char)
  | .define f => [f]
  | .statement s =>
    (s.vars.flatMap fun g => g.names ++ match g.kind with | .ofType t => [t] | _ => []) ++
      s.hyps.map (·.formula) ++ conclFormulas s.concl
where
  conclFormulas : Layout.Concl (List Char) → List (List Char)
    | .formula f => [f]
    | .conjuncts fs _ => fs
    | .iff l r => [l, r]
    | .exists_ w body => w :: conclFormulas body

/-- The `prose` view of a constant: what it says, laid out. The parser reads
the sentence back only when it is plain (`Layout.Prose.Plain`: no dollar in
a formula, no comma-space in a name, no `\in` among a group's names, no
closing brace in a label), so a sentence that is not plain is reported as
not validated (DESIGN §18.4), where the formulas are. `items=list` sets a
conjunction's parts as a list (docs/prose-items.md); `unfold` unfolds the
statement's head first. The series comma is the context's
(`latex_style series_comma`). -/
def proseView (c : ConstantInfo) (width : Nat) (opts : Array (String × String) := #[]) : RenderIn m String := do
  let _ := width
  let pr ← gatherProse c (opts.any (· == ("items", "list"))) (opts.any (·.1 == "unfold"))
  if let some problems := (← read).problems then
    unless pr.plain do
      -- Reported without the links' wrappers, as the reader sees the formula.
      let dollars := ((proseFormulas pr).filter (·.contains '$')
        |>.map fun f => String.ofList (Validate.stripRefs f)).eraseDups
      let what := if dollars.isEmpty then
          "a name holds a comma-space or a group's names \\in, a group has no name, a conjunction no conjunct, or a label a closing brace"
        else s!"{", ".intercalate (dollars.map fun f => s!"${f}$")} {if dollars.length == 1 then "holds" else "hold"} a dollar"
      problems.modify (·.push s!"not plain: {what}, so the sentence does not come apart into its formulas")
  return Layout.proseLayout (← read).seriesComma pr

end Imprimatur.Views
