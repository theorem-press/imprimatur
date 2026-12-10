/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Denote
import Imprimatur.Typing

/-!
# The skeleton of a reading

What a reading denotes before Lean elaborates it (docs/verified-extraction.md,
phase E): the rule's pattern at its children's skeletons, a hole at every
position the text does not write (implicit and instance arguments, universe
levels, proofs, a binder's type the text leaves open), the built-in forms as
the binders and applications they are, an atom as what it names. This is a
pure function of the reading, the rules, the atoms and a view of the
environment (`candidates`): where the elaborator would choose, between
rules of one shape or a chain's two bracketings, it gives every choice.

The denotation `Imprimatur.Denote` computes is a *refinement* of one of
them (`refines`): the skeleton with its holes assigned, a coercion
inserted where a type did not fit (Lean's coercion functions and the
notation's coercion rules, applied around the subterm), and a value
wrapped as `fun h : p => a` where a function from a proof was expected.
That is the whole of what elaboration adds. The extractor records the
skeleton the denotation refines in the bundle, and `imprimatur audit`
checks the refinement again; what elaboration decided is then one of
Lean's judgements the end-to-end theorem is parametrised by, asked of a
term the reading determines.
-/

namespace Imprimatur.Skeleton

open Lean Imprimatur.Denote Validate

/-- The inputs of the build. -/
structure Inputs where
  /-- The environment's view. -/
  env : Gather.Env
  /-- The notation rules in scope. -/
  rules : Array NotationRule
  /-- The formula's atoms. -/
  atoms : Array Atom

/-- Fresh holes and bound variables, by a counter each. -/
structure St where
  /-- Holes made. -/
  holes : Nat := 0
  /-- Bound variables made. -/
  vars : Nat := 0
  /-- The types of the holes whose binder gave one, for reading the type
  of a term over them (a proof binder's type `p a` with `p` a hole). -/
  holeTypes : Std.HashMap MVarId Expr := {}

/-- The build: nondeterministic (every choice the elaborator could make),
with the counters, failing by having no result. -/
def M (α : Type) := Inputs → St → List (α × St)

instance : Monad M where
  pure a := fun _ s => [(a, s)]
  bind x f := fun i s => (x i s).flatMap fun (a, s') => f a i s'

/-- No result. -/
def fail {α : Type} : M α := fun _ _ => []

/-- Every one of `xs`. -/
def choose {α : Type} (xs : List α) : M α := fun _ s => xs.map (·, s)

/-- The inputs. -/
def inputs : M Inputs := fun i s => [(i, s)]

/-- A fresh hole, with its type when the binder it fills gives one. -/
def hole (ty : Option Expr := none) : M Expr := fun _ s =>
  let m : MVarId := ⟨Name.mkNum `h s.holes⟩
  let types := match ty with | some t => s.holeTypes.insert m t | none => s.holeTypes
  [(.mvar m, { s with holes := s.holes + 1, holeTypes := types })]

/-- The environment's view, with the holes' types. -/
def env : M Gather.Env := fun i s => [({ i.env with mvarType? := fun m => s.holeTypes[m]? }, s)]

/-- A fresh universe hole. -/
def levelHole : M Level := fun _ s => [(.mvar ⟨Name.mkNum `u s.holes⟩, { s with holes := s.holes + 1 })]

/-- A fresh bound variable, as a free variable to abstract when its binder
closes. -/
def fresh : M Expr := fun _ s => [(.fvar ⟨Name.mkNum `x s.vars⟩, { s with vars := s.vars + 1 })]

/-- A constant at fresh universe holes. -/
def const (c : Name) : M Expr := do
  let some ci := (← env).find? c | fail
  let us ← ci.levelParams.mapM fun _ => levelHole
  return .const c us

/-- The type of a term, read off it (`Typing.typeOf`), reducible
definitions unfolded; `none` for a bound variable of the skeleton, whose
type is a hole. -/
def typeOf (e : Expr) : M (Option Expr) := do
  let env ← env
  return Typing.typeOf env #[] e >>= Typing.whnfR env

/-- Whether a binder's domain is a proposition, as far as the syntax says,
the holes' types included. -/
def isPropDom (d : Expr) : M Bool := do
  return (Gather.isProp? (← env) #[] d).getD false

/-- A binder closed over a bound variable: the type given, the body
abstracted. -/
def close (kind : Bool) (x : Name) (fv ty body : Expr) : Expr :=
  if kind then .lam x ty (body.abstract #[fv]) .default
  else .forallE x ty (body.abstract #[fv]) .default

/-- `fun x : ty => body`. -/
def lam (x : Name) (fv ty body : Expr) : Expr := close true x fv ty body

/-- `∀ x : ty, body`. -/
def pi (x : Name) (fv ty body : Expr) : Expr := close false x fv ty body

/-- `a → b`. -/
def arrow (a b : Expr) : Expr := .forallE `a a b .default

mutual
  /-- Fill the leading binders the text does not write with holes, up to
  the first explicit one that is not a proof (`Denote.fillImplicits`). -/
  partial def fillImplicits (f : Expr) : M Expr := do
    match ← typeOf f with
    | some (.forallE _ d _ bi) =>
      if bi.isExplicit && !(← isPropDom d) then return f
      fillImplicits (mkApp f (← hole (some d)))
    | _ => return f

  /-- Apply `f` to the explicit arguments the text shows, holes at the
  binders it does not write, proof binders included when `skipProofs`
  (`Denote.applyArgs`). A function whose type the term does not show as a
  function takes its arguments as they are: the elaborator's coercion to a
  function is what refinement allows. -/
  partial def applyArgs (f : Expr) (args : List Expr) (skipProofs : Bool := true) : M Expr := do
    match args with
    | [] => fillImplicits f
    | a :: rest =>
      match ← typeOf f with
      | some (.forallE _ d _ bi) =>
        if bi.isExplicit && !(skipProofs && (← isPropDom d)) then applyArgs (mkApp f a) rest skipProofs
        else applyArgs (mkApp f (← hole (some d))) args skipProofs
      | _ => applyArgs (mkApp f a) rest skipProofs
end

/-- Variables read on demand (`Denote.Thunks`). -/
abbrev Thunks := Array (Name × M Expr)

mutual
  /-- The term a pattern stands for, with `bs` for its variables
  (`Denote.ofPat`): a variable neither binds, and a wildcard, is a hole; a
  literal is itself; a binder's variable is the local `bs` gives it, its
  type a hole. -/
  partial def ofPat (p : Pat) (bs : Array (Name × Expr)) (lazy : Thunks := #[]) : M Expr := do
    match p with
    | .var n =>
      match bs.find? (·.1 == n) with
      | some (_, e) => pure e
      | none =>
        match lazy.find? (·.1 == n) with
        | some (_, k) => k
        | none => hole
    | .wild => hole
    | .lit e => pure e
    | .constrained q _ => ofPat q bs lazy
    | .app h ps => applyPats (← const h) ps.toList bs lazy
    | .lam x body =>
      match bs.find? (·.1 == x) with
      | some (_, fv) => return lam x fv (← hole) (← ofPat body bs lazy)
      | none =>
        let fv ← fresh
        return lam x fv (← hole) (← ofPat body (bs.push (x, fv)) lazy)
    | .pi x dom body =>
      let d ← ofPat dom bs lazy
      match bs.find? (·.1 == x) with
      | some (_, fv) => return pi x fv d (← ofPat body bs lazy)
      | none =>
        let fv ← fresh
        return pi x fv d (← ofPat body (bs.push (x, fv)) lazy)
    | .arrow dom cod => return arrow (← ofPat dom bs lazy) (← ofPat cod bs lazy)

  /-- Apply `f` to the patterns of a rule's explicit arguments
  (`Denote.applyPats`). -/
  partial def applyPats (f : Expr) (ps : List Pat) (bs : Array (Name × Expr)) (lazy : Thunks) : M Expr := do
    match ps with
    | [] => fillImplicits f
    | p :: rest =>
      match ← typeOf f with
      | some (.forallE _ d _ bi) =>
        if bi.isExplicit then applyPats (mkApp f (← ofPat p bs lazy)) rest bs lazy
        else applyPats (mkApp f (← hole (some d))) ps bs lazy
      | _ => applyPats (← applyArgs f [← ofPat p bs lazy] (skipProofs := false)) rest bs lazy
end

/-- A rule's hidden variables, each the pattern it must match. -/
def hiddenBindings (r : NotationRule) : M (Array (Name × Expr)) :=
  r.hides.mapM fun (x, p) => do pure (x, ← ofPat p #[])

/-- A numeral: `OfNat.ofNat` at a type and an instance to be found. -/
def numeral (n : Nat) : M Expr := do
  let u ← levelHole
  let α ← hole
  let inst ← hole
  return mkApp3 (mkConst ``OfNat.ofNat [u]) α (mkRawNatLit n) inst

mutual
  /-- The skeleton of a reading, under the bound variables in scope
  (`Denote.denote`). -/
  partial def denote (r : Reading) (bound : List (String × Expr)) : M Expr := do
    match r with
    | .node name [] => leaf name bound
    | .node name kids => node name kids bound

  /-- A leaf: a bound variable, an atom, or a rule that shows no variable. -/
  partial def leaf (name : String) (bound : List (String × Expr)) : M Expr := do
    if let some (_, e) := bound.find? (·.1 == name) then return e
    if let some a := (← inputs).atoms.find? fun a => a.tex == name && !a.isVar then
      match a.expr with
      | some (.lit (.natVal n)) => numeral n
      | some (.const c _) => fillImplicits (← const c)
      | some e => pure e
      | none => fail
    else ruleNode name [] bound

  /-- A node: a built-in form, or a rule's (`Denote.node`). -/
  partial def node (name : String) (kids : List Reading) (bound : List (String × Expr)) : M Expr := do
    match name, kids with
    | "app", f :: args =>
      let f ← denote f bound
      let args ← args.mapM (denote · bound)
      applyArgs f args
    | "implication", [a, b] | "function type", [a, b] =>
      return arrow (← denote a bound) (← denote b bound)
    | "∀", [.node v [], t, body] =>
      let ty ← denote t bound
      let x ← fresh
      return pi (Name.mkSimple v) x ty (← denote body ((v, x) :: bound))
    | "bounded ∀", [.node v [], s, body] =>
      let s ← denote s bound
      let x ← fresh
      let mem ← applyArgs (← const ``Membership.mem) [s, x]
      return pi (Name.mkSimple v) x (← hole) (arrow mem (← denote body ((v, x) :: bound)))
    | "∃", [.node v [], body] =>
      let x ← fresh
      let p := lam (Name.mkSimple v) x (← hole) (← denote body ((v, x) :: bound))
      applyArgs (← const ``Exists) [p]
    | "∃", [.node v [], t, body] =>
      let ty ← denote t bound
      let x ← fresh
      let p := lam (Name.mkSimple v) x ty (← denote body ((v, x) :: bound))
      applyArgs (← const ``Exists) [p]
    | "bounded ∃", [.node v [], s, body] =>
      let s ← denote s bound
      let x ← fresh
      let mem ← applyArgs (← const ``Membership.mem) [s, x]
      let p := lam (Name.mkSimple v) x (← hole) (mkAnd mem (← denote body ((v, x) :: bound)))
      applyArgs (← const ``Exists) [p]
    | "λ", [.node v [], body] =>
      let x ← fresh
      return lam (Name.mkSimple v) x (← hole) (← denote body ((v, x) :: bound))
    | "λ", [.node v [], t, body] =>
      let ty ← denote t bound
      let x ← fresh
      return lam (Name.mkSimple v) x ty (← denote body ((v, x) :: bound))
    -- A λ over a pattern and a case analysis stand for any subterm.
    | "λ", _ | "case", _ => hole
    -- A cast shown: the term, which the elaborator coerces or not.
    | "ascription", [a, _] => denote a bound
    | "list", elems =>
      let es ← elems.mapM (denote · bound)
      let u ← levelHole
      let α ← hole
      let nil := mkApp (mkConst ``List.nil [u]) α
      return es.foldr (init := nil) fun e acc => mkApp3 (mkConst ``List.cons [u]) α e acc
    | _, _ => ruleNode name kids bound

  /-- A rule's node: every rule whose pattern has this shape, synonyms only
  where no other does (`Denote.ruleNode`). -/
  partial def ruleNode (name : String) (kids : List Reading) (bound : List (String × Expr)) : M Expr := do
    let all := (← inputs).rules
    let rules := all.filter fun r => !r.synonym && r.pat.shape == name
    let rules := if rules.isEmpty then all.filter fun r => r.synonym && r.pat.shape == name else rules
    let r ← choose rules.toList
    ruleWith r kids bound

  /-- A node of rule `r`: a chain, either way round; folded binders; or the
  pattern at its shown variables, with any further children applied
  (`Denote.ruleWith`). -/
  partial def ruleWith (r : NotationRule) (kids : List Reading) (bound : List (String × Expr)) : M Expr := do
    let vars := shownVars r
    if r.flatten then
      if let some (x, p) := r.pat.binder? then
        unless vars == #[x, p] do fail
        let some body := kids.getLast? | fail
        let names ← kids.dropLast.mapM fun
          | .node v [] => pure v
          | _ => fail
        if names.isEmpty then fail
        return ← foldBinders r x p names body bound
      else
        let ops ← kids.mapM (denote · bound)
        let #[a, b] := vars | fail
        if ops.length < 2 then fail
        let hidden ← hiddenBindings r
        let step (l rt : Expr) : M Expr := ofPat r.pat (hidden ++ #[(a, l), (b, rt)])
        let leftward : M Expr := ops.tail!.foldlM (init := ops.head!) step
        let rightward : M Expr := do
          let rev := ops.reverse
          rev.tail!.foldlM (init := rev.head!) fun acc o => step o acc
        let way ← choose [true, false]
        return ← if way then leftward else rightward
    if kids.length < vars.size then fail
    let mine := kids.take vars.size
    let extra := kids.drop vars.size
    let binders := r.pat.binderVars
    let pairs := vars.toList.zip mine
    if pairs.any fun (v, k) => binders.contains v && (match k with | .node _ [] => false | _ => true) then
      return ← hole
    let binderPairs ← pairs.filterMapM fun (v, k) =>
      if binders.contains v then
        match k with
        | .node n [] => pure (some (v, some n))
        | _ => fail
      else pure none
    let hiddenB := binders.filter (!vars.contains ·)
    let binderPairs := binderPairs ++ (hiddenB.map fun v => (v, none)).toList
    let under := underBinder r.pat
    withBinders binderPairs #[] bound fun bs0 bound' => do
      let mut bs := bs0
      let mut lazy : Thunks := #[]
      for (v, k) in pairs do
        unless binders.contains v do
          if under.contains v then lazy := lazy.push (v, denote k bound')
          else bs := bs.push (v, ← denote k bound')
      let e ← ofPat r.pat ((← hiddenBindings r) ++ bs) lazy
      applyArgs e (← extra.mapM (denote · bound'))

  /-- Locals for a rule's binder variables (`Denote.withBinders`). -/
  partial def withBinders (binders : List (Name × Option String)) (acc : Array (Name × Expr))
      (bound : List (String × Expr)) (k : Array (Name × Expr) → List (String × Expr) → M Expr) : M Expr := do
    match binders with
    | [] => k acc bound
    | (v, some n) :: rest =>
      let fv ← fresh
      withBinders rest (acc.push (v, fv)) ((n, fv) :: bound) k
    | (v, none) :: rest =>
      let fv ← fresh
      withBinders rest (acc.push (v, fv)) bound k

  /-- Folded binders, the rule once for each variable, from the inside
  (`Denote.foldBinders`). -/
  partial def foldBinders (r : NotationRule) (x p : Name) (names : List String) (body : Reading)
      (bound : List (String × Expr)) : M Expr := do
    match names with
    | [] => denote body bound
    | n :: rest =>
      let fv ← fresh
      let inner ← foldBinders r x p rest body ((n, fv) :: bound)
      ofPat r.pat ((← hiddenBindings r) ++ #[(x, fv), (p, inner)])
end

/-- The skeletons a reading may have, each once. -/
def candidates (i : Inputs) (r : Reading) : List Expr :=
  let out := (denote r [] i {}).map (·.1)
  out.foldl (fun acc e => if acc.any (· == e) then acc else acc.push e) #[] |>.toList

/-- Whether `d` refines the skeleton `s`: `d` is `s` with its holes filled,
a coercion inserted where a type did not fit (`coe c` gives, for a coercion
function `c`, how many arguments it takes and which is the term coerced:
Lean's registered coercions, and the notation's coercion rules), and a value
wrapped as `fun h : p => a` where a function from a proof was expected. The
rest is the same term, up to binder names, universe levels and metadata. A
hole left open on either side, applied to the binders it was made under
(`?m x y`, as `mkLambdaFVars` abstracts a hole over locals), is consistent
with anything. -/
partial def refines (coe : Name → Option (Nat × Nat)) (s d : Expr) : Bool :=
  let s := s.consumeMData
  let d := d.consumeMData
  if s.getAppFn.isMVar || d.getAppFn.isMVar then true
  else
    -- A coercion around the term, perhaps applied further (`⇑f x`).
    let unwrapped : Bool :=
      match d.getAppFn with
      | .const c _ =>
        match coe c with
        | some (numArgs, i) =>
          let args := d.getAppArgs
          if args.size ≥ numArgs && i < numArgs then
            refines coe s (mkAppN args[i]! (args.extract numArgs args.size))
          else false
        | none => false
      | _ => false
    let wrapped : Bool :=
      match d with
      | .lam _ _ b _ => !s.isLambda && !b.hasLooseBVar 0 && refines coe s (b.lowerLooseBVars 1 1)
      | _ => false
    let structural : Bool :=
      match s, d with
      | .const c _, .const c' _ => c == c'
      | .app .., .app .. =>
        s.getAppNumArgs == d.getAppNumArgs && refines coe s.getAppFn d.getAppFn &&
          (s.getAppArgs.zip d.getAppArgs).all fun (a, b) => refines coe a b
      | .lam _ t b _, .lam _ t' b' _ => refines coe t t' && refines coe b b'
      | .forallE _ t b _, .forallE _ t' b' _ => refines coe t t' && refines coe b b'
      | .letE _ t v b _, .letE _ t' v' b' _ => refines coe t t' && refines coe v v' && refines coe b b'
      | .bvar i, .bvar j => i == j
      | .fvar a, .fvar b => a == b
      | .sort _, .sort _ => true
      | .lit l, .lit l' => l == l'
      | .proj n i e, .proj n' i' e' => n == n' && i == i' && refines coe e e'
      | _, _ => false
    unwrapped || wrapped || structural

/-- Where `d` fails to refine `s`, for a report: the innermost pair of
subterms at which the structural comparison fails, or none when it refines. -/
partial def mismatch (coe : Name → Option (Nat × Nat)) (s d : Expr) : Option (Expr × Expr) :=
  if refines coe s d then none
  else
    let s := s.consumeMData
    let d := d.consumeMData
    let inner : Option (Expr × Expr) :=
      match s, d with
      | .app .., .app .. =>
        if s.getAppNumArgs == d.getAppNumArgs && refines coe s.getAppFn d.getAppFn then
          ((s.getAppArgs.zip d.getAppArgs).find? fun (a, b) => !refines coe a b).bind fun (a, b) =>
            mismatch coe a b
        else if s.getAppNumArgs == d.getAppNumArgs then mismatch coe s.getAppFn d.getAppFn
        else none
      | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ =>
        if refines coe t t' then mismatch coe b b' else mismatch coe t t'
      | _, _ => none
    inner.orElse fun _ => some (s, d)

/-- The coercion functions: Lean's registered ones (`coeExt`), and the heads
of the notation's coercion rules, each with the number of arguments up to
the one coerced, the pattern's variable at the head's first explicit
binder. -/
def coercions (env : Environment) (rules : Array NotationRule) : Name → Option (Nat × Nat) :=
  let lean := Meta.coeExt.getState env
  let own : Array (Name × Nat × Nat) := rules.filterMap fun r =>
    if !isCoercion r then none else
    let h := r.pat.head
    match env.find? h with
    | some ci =>
      let rec firstExplicit : Expr → Nat → Option Nat
        | .forallE _ _ b bi, k => if bi.isExplicit then some k else firstExplicit b (k + 1)
        | _, _ => none
      (firstExplicit ci.type 0).map fun k => (h, k + 1, k)
    | none => none
  fun c =>
    match lean.find? c with
    | some info => some (info.numArgs, info.coercee)
    | none => (own.find? (·.1 == c)).map (·.2)

end Imprimatur.Skeleton
