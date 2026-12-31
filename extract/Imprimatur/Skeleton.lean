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
  /-- Whether an ascription, a λ over a pattern and a case analysis are written out,
  for the completion checker (`Imprimatur.Completion`), and not as what they denote or
  a hole. -/
  forms : Bool := false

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
  def fillImplicitsF (fuel : Nat) (f : Expr) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match ← typeOf f with
    | some (.forallE _ d _ bi) =>
      if bi.isExplicit && !(← isPropDom d) then return f
      fillImplicitsF fuel (mkApp f (← hole (some d)))
    | _ => return f

  /-- Apply `f` to the explicit arguments the text shows, holes at the
  binders it does not write, proof binders included when `skipProofs`
  (`Denote.applyArgs`). A function whose type the term does not show as a
  function takes its arguments as they are: the elaborator's coercion to a
  function is what refinement allows. -/
  def applyArgsF (fuel : Nat) (f : Expr) (args : List Expr) (skipProofs : Bool := true) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match args with
    | [] => fillImplicitsF fuel f
    | a :: rest =>
      match ← typeOf f with
      | some (.forallE _ d _ bi) =>
        if bi.isExplicit && !(skipProofs && (← isPropDom d)) then applyArgsF fuel (mkApp f a) rest skipProofs
        else applyArgsF fuel (mkApp f (← hole (some d))) args skipProofs
      | _ => applyArgsF fuel (mkApp f a) rest skipProofs
end

/-- Variables read on demand (`Denote.Thunks`). -/
abbrev Thunks := Array (Name × M Expr)

mutual
  /-- The term a pattern stands for, with `bs` for its variables
  (`Denote.ofPat`): a variable neither binds, and a wildcard, is a hole; a
  literal is itself; a binder's variable is the local `bs` gives it, its
  type a hole. -/
  def ofPatF (fuel : Nat) (p : Pat) (bs : Array (Name × Expr)) (lazy : Thunks := #[]) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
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
    | .constrained q _ => ofPatF fuel q bs lazy
    | .app h ps => applyPatsF fuel (← const h) ps.toList bs lazy
    | .lam x body =>
      match bs.find? (·.1 == x) with
      | some (_, fv) => return lam x fv (← hole) (← ofPatF fuel body bs lazy)
      | none =>
        let fv ← fresh
        return lam x fv (← hole) (← ofPatF fuel body (bs.push (x, fv)) lazy)
    | .pi x dom body =>
      let d ← ofPatF fuel dom bs lazy
      match bs.find? (·.1 == x) with
      | some (_, fv) => return pi x fv d (← ofPatF fuel body bs lazy)
      | none =>
        let fv ← fresh
        return pi x fv d (← ofPatF fuel body (bs.push (x, fv)) lazy)
    | .arrow dom cod => return arrow (← ofPatF fuel dom bs lazy) (← ofPatF fuel cod bs lazy)

  /-- Apply `f` to the patterns of a rule's explicit arguments
  (`Denote.applyPats`). -/
  def applyPatsF (fuel : Nat) (f : Expr) (ps : List Pat) (bs : Array (Name × Expr)) (lazy : Thunks) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match ps with
    | [] => fillImplicitsF fuel f
    | p :: rest =>
      match ← typeOf f with
      | some (.forallE _ d _ bi) =>
        if bi.isExplicit then applyPatsF fuel (mkApp f (← ofPatF fuel p bs lazy)) rest bs lazy
        else applyPatsF fuel (mkApp f (← hole (some d))) ps bs lazy
      | _ => applyPatsF fuel (← applyArgsF fuel f [← ofPatF fuel p bs lazy] (skipProofs := false)) rest bs lazy
end

/-- A rule's hidden variables, each the pattern it must match. -/
def hiddenBindingsF (fuel : Nat) (r : NotationRule) : M (Array (Name × Expr)) :=
  match fuel with
  | 0 => fail
  | fuel + 1 => r.hides.mapM fun (x, p) => do pure (x, ← ofPatF fuel p #[])

/-- A numeral: `OfNat.ofNat` at a type and an instance to be found. -/
def numeral (n : Nat) : M Expr := do
  let u ← levelHole
  let α ← hole
  let inst ← hole
  return mkApp3 (mkConst ``OfNat.ofNat [u]) α (mkRawNatLit n) inst

mutual
  /-- The skeleton of a reading, under the bound variables in scope
  (`Denote.denote`). -/
  def denoteF (fuel : Nat) (r : Reading) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match r with
    | .node name [] => leafF fuel name bound
    | .node name kids => nodeF fuel name kids bound

  /-- A leaf: a bound variable, an atom, or a rule that shows no variable. -/
  def leafF (fuel : Nat) (name : String) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    if let some (_, e) := bound.find? (·.1 == name) then return e
    if let some a := (← inputs).atoms.find? fun a => a.tex == name && !a.isVar then
      match a.expr with
      | some (.lit (.natVal n)) => numeral n
      | some (.const c _) => fillImplicitsF fuel (← const c)
      | some e => pure e
      | none => fail
    else ruleNodeF fuel name [] bound

  /-- A node: a built-in form, or a rule's (`Denote.node`). -/
  def nodeF (fuel : Nat) (name : String) (kids : List Reading) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match name, kids with
    | "app", f :: args =>
      let f ← denoteF fuel f bound
      let args ← args.mapM (denoteF fuel · bound)
      applyArgsF fuel f args
    | "implication", [a, b] | "function type", [a, b] =>
      return arrow (← denoteF fuel a bound) (← denoteF fuel b bound)
    | "∀", [.node v [], t, body] =>
      let ty ← denoteF fuel t bound
      let x ← fresh
      return pi (Name.mkSimple v) x ty (← denoteF fuel body ((v, x) :: bound))
    | "bounded ∀", [.node v [], s, body] =>
      let s ← denoteF fuel s bound
      let x ← fresh
      let mem ← applyArgsF fuel (← const ``Membership.mem) [s, x]
      return pi (Name.mkSimple v) x (← hole) (arrow mem (← denoteF fuel body ((v, x) :: bound)))
    | "∃", [.node v [], body] =>
      let x ← fresh
      let p := lam (Name.mkSimple v) x (← hole) (← denoteF fuel body ((v, x) :: bound))
      applyArgsF fuel (← const ``Exists) [p]
    | "∃", [.node v [], t, body] =>
      let ty ← denoteF fuel t bound
      let x ← fresh
      let p := lam (Name.mkSimple v) x ty (← denoteF fuel body ((v, x) :: bound))
      applyArgsF fuel (← const ``Exists) [p]
    | "bounded ∃", [.node v [], s, body] =>
      let s ← denoteF fuel s bound
      let x ← fresh
      let mem ← applyArgsF fuel (← const ``Membership.mem) [s, x]
      let p := lam (Name.mkSimple v) x (← hole) (mkAnd mem (← denoteF fuel body ((v, x) :: bound)))
      applyArgsF fuel (← const ``Exists) [p]
    | "λ", [.node v [], body] =>
      let x ← fresh
      return lam (Name.mkSimple v) x (← hole) (← denoteF fuel body ((v, x) :: bound))
    | "λ", [.node v [], t, body] =>
      let ty ← denoteF fuel t bound
      let x ← fresh
      return lam (Name.mkSimple v) x ty (← denoteF fuel body ((v, x) :: bound))
    -- A λ over a pattern and a case analysis stand for any subterm; for the
    -- completion checker they are written out by their patterns.
    | "λ", [pat, body] => do
      unless (← inputs).forms do return ← hole
      let x ← fresh
      return lam `x x (← hole) (← caseOf x (← branchF fuel [pat] body bound))
    | "case", kids => do
      unless (← inputs).forms do return ← hole
      -- the reading does not say how many terms are looked at
      let n ← choose <| (List.range kids.length).filter fun n => n > 0 && kids.length > n && (kids.length - n) % (n + 1) == 0
      let ds ← (kids.take n).mapM (denoteF fuel · bound)
      let mut alts := #[]
      let mut rest := kids.drop n
      for _ in List.range ((kids.length - n) / (n + 1)) do
        let some body := rest[n]? | fail
        alts := alts.push (← branchF fuel (rest.take n) body bound)
        rest := rest.drop (n + 1)
      let some last := alts.back? | fail
      let all ← alts.pop.foldrM (init := last) fun a b => return mkAppN (.const `_case.or []) #[← hole, ← hole, a, b]
      caseOf (← tuple ds) all
    | "λ", _ => hole
    -- A cast shown: the term, which the elaborator coerces or not.
    | "ascription", [a, t] => do
      unless (← inputs).forms do return ← denoteF fuel a bound
      return mkApp2 (.const `_asc []) (← denoteF fuel t bound) (← denoteF fuel a bound)
    | "list", elems =>
      let es ← elems.mapM (denoteF fuel · bound)
      let u ← levelHole
      let α ← hole
      let nil := mkApp (mkConst ``List.nil [u]) α
      return es.foldr (init := nil) fun e acc => mkApp3 (mkConst ``List.cons [u]) α e acc
    | _, _ => ruleNodeF fuel name kids bound

  /-- Terms side by side, as a tuple. -/
  def tuple (ds : List Expr) : M Expr := do
    let some last := ds.getLast? | fail
    ds.dropLast.foldrM (init := last) fun a b => return mkAppN (← const ``Prod.mk) #[← hole, ← hole, a, b]

  /-- A case analysis of `d`. -/
  def caseOf (d alts : Expr) : M Expr := return mkAppN (.const `_case.of []) #[← hole, ← hole, d, alts]

  /-- A branch: its patterns' variables bound, in the order they are read. -/
  def branchF (fuel : Nat) (pats : List Reading) (body : Reading) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    let i ← inputs
    let isVar (n : String) : Bool := !(i.atoms.any fun a => a.tex == n && a.fvar.isNone && !a.isVar && a.expr.isSome) &&
      !(i.rules.any fun r => r.pat.shape == n)
    let mut xs : List (String × Expr) := []
    let mut ds := []
    for p in pats do
      let (p, new) ← namesF fuel isVar p
      xs := xs ++ new
      let d ← denoteF fuel p (new ++ bound)
      -- a pattern is a variable, a literal, or what a constructor makes
      let e ← env
      let ok := match d.getAppFn with
        | .const c _ => c == ``OfNat.ofNat || (e.find? c matches some (.ctorInfo _))
        | .fvar _ | .lit _ => true
        | _ => false
      unless ok do fail
      ds := ds ++ [d]
    let b ← denoteF fuel body (xs.reverse ++ bound)
    let env ← env
    let pat := (← tuple ds).replace fun
      | .const c us => if env.find? c matches some (.ctorInfo _) then some (.const (c ++ `_pat) us) else none
      | _ => none
    let alt := mkAppN (.const `_case.alt []) #[← hole, ← hole, pat, mkAppN (.const `_case.gives []) #[← hole, b]]
    xs.foldrM (init := alt) fun (n, x) b => return mkAppN (.const `_case.bind []) #[← hole, ← hole, ← hole, lam (Name.mkSimple n) x (← hole) b]

  /-- The variables of a pattern, each `_` renamed to be one of its own. -/
  def namesF (fuel : Nat) (isVar : String → Bool) (p : Reading) : M (Reading × List (String × Expr)) := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match p with
    | .node n [] =>
      unless isVar n do return (p, [])
      let x ← fresh
      let n := if n == "\\_" then s!"_ {(repr x).pretty}" else n
      return (.node n [], [(n, x)])
    | .node n kids =>
      let mut out := []
      let mut xs := []
      for k in kids do
        let (k, new) ← namesF fuel isVar k
        out := out ++ [k]
        xs := xs ++ new
      return (.node n out, xs)

  /-- A rule's node: every rule whose pattern has this shape, synonyms only
  where no other does (`Denote.ruleNode`). -/
  def ruleNodeF (fuel : Nat) (name : String) (kids : List Reading) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    let all := (← inputs).rules
    let rules := all.filter fun r => !r.synonym && r.pat.shape == name
    let rules := if rules.isEmpty then all.filter fun r => r.synonym && r.pat.shape == name else rules
    let r ← choose rules.toList
    ruleWithF fuel r kids bound

  /-- A node of rule `r`: a chain, either way round; folded binders; or the
  pattern at its shown variables, with any further children applied
  (`Denote.ruleWith`). -/
  def ruleWithF (fuel : Nat) (r : NotationRule) (kids : List Reading) (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    let vars := shownVars r
    if r.flatten then
      if let some (x, p) := r.pat.binder? then
        unless vars == #[x, p] do fail
        let some body := kids.getLast? | fail
        let names ← kids.dropLast.mapM fun
          | .node v [] => pure v
          | _ => fail
        if names.isEmpty then fail
        return ← foldBindersF fuel r x p names body bound
      else
        let ops ← kids.mapM (denoteF fuel · bound)
        let #[a, b] := vars | fail
        if ops.length < 2 then fail
        let hidden ← hiddenBindingsF fuel r
        let step (l rt : Expr) : M Expr := ofPatF fuel r.pat (hidden ++ #[(a, l), (b, rt)])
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
    withBindersF fuel binderPairs #[] bound fun bs0 bound' => do
      let mut bs := bs0
      let mut lazy : Thunks := #[]
      for (v, k) in pairs do
        unless binders.contains v do
          if under.contains v then lazy := lazy.push (v, denoteF fuel k bound')
          else bs := bs.push (v, ← denoteF fuel k bound')
      let e ← ofPatF fuel r.pat ((← hiddenBindingsF fuel r) ++ bs) lazy
      applyArgsF fuel e (← extra.mapM (denoteF fuel · bound'))

  /-- Locals for a rule's binder variables (`Denote.withBinders`). -/
  def withBindersF (fuel : Nat) (binders : List (Name × Option String)) (acc : Array (Name × Expr))
      (bound : List (String × Expr)) (k : Array (Name × Expr) → List (String × Expr) → M Expr) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match binders with
    | [] => k acc bound
    | (v, some n) :: rest =>
      let fv ← fresh
      withBindersF fuel rest (acc.push (v, fv)) ((n, fv) :: bound) k
    | (v, none) :: rest =>
      let fv ← fresh
      withBindersF fuel rest (acc.push (v, fv)) bound k

  /-- Folded binders, the rule once for each variable, from the inside
  (`Denote.foldBinders`). -/
  def foldBindersF (fuel : Nat) (r : NotationRule) (x p : Name) (names : List String) (body : Reading)
      (bound : List (String × Expr)) : M Expr := match fuel with
  | 0 => fail
  | fuel + 1 => do
    match names with
    | [] => denoteF fuel body bound
    | n :: rest =>
      let fv ← fresh
      let inner ← foldBindersF fuel r x p rest body ((n, fv) :: bound)
      ofPatF fuel r.pat ((← hiddenBindingsF fuel r) ++ #[(x, fv), (p, inner)])
end

/-- The skeleton's fuel: `Gather.maxFuel`. -/
def maxFuel : Nat := Gather.maxFuel

/-- `fillImplicitsF`, with the fuel. -/
def fillImplicits (f : Expr) : M Expr := fillImplicitsF maxFuel f
/-- `applyArgsF`, with the fuel. -/
def applyArgs (f : Expr) (args : List Expr) (skipProofs : Bool := true) : M Expr :=
  applyArgsF maxFuel f args skipProofs
/-- `ofPatF`, with the fuel. -/
def ofPat (p : Pat) (bs : Array (Name × Expr)) (lazy : Thunks := #[]) : M Expr := ofPatF maxFuel p bs lazy
/-- `denoteF`, with the fuel. -/
def denote (r : Reading) (bound : List (String × Expr)) : M Expr := denoteF maxFuel r bound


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
def refinesF (fuel : Nat) (coe : Name → Option (Nat × Nat)) (s d : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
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
            refinesF fuel coe s (mkAppN args[i]! (args.extract numArgs args.size))
          else false
        | none => false
      | _ => false
    let wrapped : Bool :=
      match d with
      | .lam _ _ b _ => !s.isLambda && !b.hasLooseBVar 0 && refinesF fuel coe s (b.lowerLooseBVars 1 1)
      | _ => false
    let structural : Bool :=
      match s, d with
      | .const c _, .const c' _ => c == c'
      | .app .., .app .. =>
        s.getAppNumArgs == d.getAppNumArgs && refinesF fuel coe s.getAppFn d.getAppFn &&
          (s.getAppArgs.zip d.getAppArgs).all fun (a, b) => refinesF fuel coe a b
      | .lam _ t b _, .lam _ t' b' _ => refinesF fuel coe t t' && refinesF fuel coe b b'
      | .forallE _ t b _, .forallE _ t' b' _ => refinesF fuel coe t t' && refinesF fuel coe b b'
      | .letE _ t v b _, .letE _ t' v' b' _ => refinesF fuel coe t t' && refinesF fuel coe v v' && refinesF fuel coe b b'
      | .bvar i, .bvar j => i == j
      | .fvar a, .fvar b => a == b
      | .sort _, .sort _ => true
      | .lit l, .lit l' => l == l'
      | .proj n i e, .proj n' i' e' => n == n' && i == i' && refinesF fuel coe e e'
      | _, _ => false
    unwrapped || wrapped || structural

/-- Where `d` fails to refine `s`, for a report: the innermost pair of
subterms at which the structural comparison fails, or none when it refines. -/
def mismatchF (fuel : Nat) (coe : Name → Option (Nat × Nat)) (s d : Expr) : Option (Expr × Expr) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
  if refinesF fuel coe s d then none
  else
    let s := s.consumeMData
    let d := d.consumeMData
    let inner : Option (Expr × Expr) :=
      match s, d with
      | .app .., .app .. =>
        if s.getAppNumArgs == d.getAppNumArgs && refinesF fuel coe s.getAppFn d.getAppFn then
          ((s.getAppArgs.zip d.getAppArgs).find? fun (a, b) => !refinesF fuel coe a b).bind fun (a, b) =>
            mismatchF fuel coe a b
        else if s.getAppNumArgs == d.getAppNumArgs then mismatchF fuel coe s.getAppFn d.getAppFn
        else none
      | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ =>
        if refinesF fuel coe t t' then mismatchF fuel coe b b' else mismatchF fuel coe t t'
      | _, _ => none
    inner.orElse fun _ => some (s, d)

/-- Whether `d` refines `s` (`refinesF`, with the fuel). -/
def refines (coe : Name → Option (Nat × Nat)) (s d : Expr) : Bool := refinesF maxFuel coe s d

/-- Where `d` fails to refine `s` (`mismatchF`, with the fuel). -/
def mismatch (coe : Name → Option (Nat × Nat)) (s d : Expr) : Option (Expr × Expr) := mismatchF maxFuel coe s d

/-- The coercion functions, as a table: Lean's registered ones (`coeExt`),
and the heads of the notation's coercion rules, each with the number of
arguments up to the one coerced, the pattern's variable at the head's first
explicit binder. Built once per view (`Render.Ctx.coe`): a lookup is a
`NameMap.find?`, and not a scan of the rules, which it was when the table
was a `let` under a lambda, so that every lookup built it again
(the paper's nightly timing of 2026-12-15). -/
def coercionTable (env : Environment) (rules : Array NotationRule) : NameMap (Nat × Nat) :=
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
  -- Lean's coercions first, so that a notation rule's head that Lean also
  -- registers is answered as Lean has it, as `coercions` answered before.
  let t : NameMap (Nat × Nat) := own.foldl (fun t (h, k) => t.insert h k) {}
  lean.foldl (fun t n info => t.insert n (info.numArgs, info.coercee)) t

/-- The coercion functions (`coercionTable`), as the lookup the renderer's
context carries. The table is `t`, built by the caller once. -/
def coercions (t : NameMap (Nat × Nat)) (c : Name) : Option (Nat × Nat) := t.find? c

end Imprimatur.Skeleton
