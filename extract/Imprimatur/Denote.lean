/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Notation
import Imprimatur.Commands
import Imprimatur.Validate

/-!
# What a reading denotes

DESIGN §18.4. A reading of a formula's TeX (`Validate.Reading`) is a tree:
the shapes of the notation rules' patterns, the built-in forms, and atoms.
Its *denotation* is the Lean term a reader who knows the notation takes it
for:

- a rule's node is its pattern instantiated at its children's denotations,
  with a fresh metavariable at every position the notation does not write
  (implicit and instance arguments, universe levels, hidden arguments and
  proofs);
- a built-in form is the binder, arrow or application it is;
- an atom is the variable, constant or literal it names, a numeral at a
  type to be found;
- and where a type does not fit, Lean's own coercion is inserted
  (`Meta.coerce?`), as a reader inserts it; the operands of a rule whose
  holes share a type are first brought to one type, as `binop%` does.

A reading is *well typed* when its denotation type-checks at the formula's
type, its instances found. `Render.validate` then asks that exactly one
reading be well typed, and that its denotation be definitionally equal, at
reducible transparency, to the expression rendered.

A λ over a pattern and a `case` analysis are not rebuilt: each denotes a
fresh metavariable, which takes whatever the formula has there, so the rest
of the formula is still checked. A form the denotation does not cover
otherwise raises an error, and the formula is reported as not validated.
-/

namespace Imprimatur

open Lean Meta

/-- An atom of a formula: what the formula's text names directly. -/
structure Atom where
  /-- Its TeX. -/
  tex : String
  /-- Its sort (`Validate`). -/
  sort : String
  /-- A bound variable's name, at its binder. -/
  isVar : Bool := false
  /-- The variable it is, if it is one. -/
  fvar : Option FVarId := none
  /-- The variable's name. -/
  name : String := ""
  /-- What it denotes (`Denote`): the variable, constant or literal it is;
  none for a bound variable's name at its binder. -/
  expr : Option Expr := none

namespace Denote

open Validate

/-- What the denotation of a formula's readings has to go on. -/
structure Ctx where
  /-- The notation rules in scope. -/
  rules : Array NotationRule
  /-- The coercion rules among them: a template that is one variable. -/
  coercions : Array NotationRule
  /-- The formula's atoms. -/
  atoms : Array Atom
  /-- The instance metavariables made so far. -/
  insts : IO.Ref (Array MVarId)
  /-- The fits put off until a sibling fixes a type (`fit`,
  `resolvePostponed`): a placeholder, the term it stands for, the depth of
  the fit, and whether it waits past the end of its node (`late`). -/
  postponed : IO.Ref (Array (Expr × Expr × Nat × Bool))
  /-- The ascriptions put off until their term's type is known (`node`,
  `"ascription"`): a placeholder of the type written, the term, and that
  type. `(N : ℝ)` on a bound `N` whose type nothing has fixed yet would
  make `N` real, where a later use, `F N` with `F : ℕ → ℕ`, makes it a
  natural and the ascription a cast. -/
  ascribed : IO.Ref (Array (Expr × Expr × Expr))
  /-- How many nodes denote no term in particular, a metavariable standing
  for any subterm: a λ over a pattern, a case analysis (#41's remaining
  gap). A formula with one is not validated when the metavariable does not
  unify with the formula's subterm, rather than misread. -/
  gaps : IO.Ref Nat
  /-- Whether `fit` may put a fit off; not while the postponed are resolved. -/
  postpone : Bool := true
  /-- Whether a fit put off for an open type expected waits past its node:
  the elements of a list literal do, since the list's type comes from where
  the list is. -/
  late : Bool := false

/-- Denotation: `MetaM` with the context. Errors are readings the
denotation does not cover, or ill-typed ones. -/
abbrev DenoteM := ReaderT Ctx MetaM

/-- The variables a rule shows, in pattern order: those its template
mentions and it does not hide. -/
def shownVars (r : NotationRule) : Array Name :=
  let inTemplate : Array String := match splitTemplate r.template (r.pat.vars.map (·.toString)) with
    | .ok parts => parts.filterMap fun | .inr v => some v | _ => none
    | .error _ => r.pat.vars.map (·.toString)
  r.pat.vars.filter fun v => inTemplate.contains v.toString && !(r.hides.any (·.1 == v))

/-- The variables of a pattern under one of its binders. -/
partial def underBinder : Pat → Array Name
  | .app _ args => args.foldl (· ++ underBinder ·) #[]
  | .constrained p _ => underBinder p
  | .lam _ b => b.vars
  | .pi _ d b => d.vars ++ b.vars
  | .arrow d c => underBinder d ++ underBinder c
  | _ => #[]

/-- Whether a rule's production is a coercion: it shows one variable and
nothing else. The rule that writes a numeral as its value (`OfNat.ofNat n`
as `n`) is no coercion: a variable is not a numeral, and `OfNat.ofNat a`
at a type with `OfNat` for every `n` would be well typed, and not the cast
`↑a` the text stands for. -/
def isCoercion (r : NotationRule) : Bool :=
  (Validate.ofRule r).any (·.coercion) && r.pat.head != ``OfNat.ofNat

/-- The coercion rules of notations seen so far, by the notation's size and
a hash of what `isCoercion` reads of each rule (its template, head,
variables, hidden variables, and whether a synonym or flattened): each denotation asks
for them, and finding them parses every rule's template. -/
initialize coercionCache : IO.Ref (Array ((Nat × UInt64) × Array NotationRule)) ← IO.mkRef #[]

/-- The rules that are invisible coercions (`isCoercion`), computed once per
notation (`coercionCache`). -/
def coercionsOf (rules : Array NotationRule) : IO (Array NotationRule) := do
  let key := (rules.size, hash (rules.map fun r =>
    (r.template, r.pat.head.toString, r.pat.vars.map (·.toString), r.synonym, r.flatten,
     r.hides.map (·.1.toString))))
  if let some (_, cs) := (← coercionCache.get).find? (·.1 == key) then return cs
  let cs := rules.filter isCoercion
  coercionCache.modify (·.push (key, cs))
  return cs

/-- Whether an instance problem is ready to be solved: its arguments other
than the class's out-parameters are known. Searching with an open argument
(`AddCommMonoid ?β`) would try every instance there is. -/
def readyToSynth (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  let .const cls _ := t.getAppFn | return !t.hasExprMVar
  let outs := (getOutParamPositions? (← getEnv) cls).getD #[]
  let args := t.getAppArgs
  for i in [0:args.size] do
    unless outs.contains i do
      -- An argument with a head constant is enough to search by, as Lean's
      -- resolution does for `Membership ℤ (List ?β)`, whose one instance
      -- fixes `?β`; a bare hole is not.
      let a := args[i]!
      if a.hasExprMVar && !(a.getAppFn.isConst && !a.getAppFn.hasExprMVar) then return false
  return true

/-- The hole an instance's hole stands for: itself; or, once a binder it was
made under has closed, the hole over the binder's variable that
`elimMVarDeps` made of it and assigned it to (`?m' n`). -/
def pendingHole (m : MVarId) : MetaM (Option MVarId) := do
  if ← m.isAssigned then
    let e ← instantiateMVars (mkMVar m)
    match e.getAppFn with
    | .mvar m' =>
      if e.getAppArgs.all (·.isFVar) && !(← m'.isAssigned) then pure (some m') else pure none
    | _ => pure none
  else pure (some m)

/-- Find the instances made so far whose problems are ready; a stuck one
waits. As Lean's elaborator does, this fixes the out-parameters (`HAdd ℕ ℕ
?γ` gives `?γ := ℕ`), so that types are known when the next operand is fit. -/
def synthPendingInsts : DenoteM Unit := do
  -- An attempt rolled back leaves its metavariables behind in the list.
  let mctx ← getMCtx
  (← read).insts.modify (·.filter fun m => (mctx.findDecl? m).isSome)
  for m in ← (← read).insts.get do
    let some m' ← pendingHole m | continue
    -- Under the binders it was abstracted over, in its own context.
    discard <| m'.withContext do forallTelescope (← instantiateMVars (← m'.getType)) fun xs t => do
      unless ← readyToSynth t do return false
      match ← (observing? (synthInstance? t) : MetaM (Option (Option Expr))) with
      | some (some v) =>
        if xs.isEmpty then discard <| isDefEq (mkMVar m') v
        else m'.assign (← mkLambdaFVars xs v)
        return true
      | _ => return false

/-- IMPRIMATUR_DENOTE_TRACE=1 prints each step of a denotation, to see
where one that exhausts its budget was. -/
def trace (msg : MetaM String) : MetaM Unit := do
  if (← (IO.getEnv "IMPRIMATUR_DENOTE_TRACE" : IO _)) == some "1" then IO.eprintln s!"denote: {← msg}"

/-- The head constant of a function's result type, if it has one: what a
coercion rule can turn its argument into. -/
def resultHead (c : Name) : MetaM (Option Name) := do
  let some ci := (← getEnv).find? c | return none
  let mut ty := ci.type
  while ty.isForall do ty := ty.bindingBody!
  return ty.getAppFn.constName?

/-- A fresh metavariable for a binder the notation does not write. -/
def implicitMVar (d : Expr) (bi : BinderInfo) : DenoteM Expr := do
  let m ← mkFreshExprMVar d
  if bi.isInstImplicit then (← read).insts.modify (·.push m.mvarId!)
  pure m

/-- Whether `d` is a proposition: a proof is never written, so a binder
over one is filled by a metavariable. -/
def isPropDomain (d : Expr) : DenoteM Bool := do
  try isProp d catch _ => pure false

/-- A node the denotation does not read: a metavariable for any subterm,
counted (`Ctx.gaps`). -/
def gap : DenoteM Expr := do
  (← read).gaps.modify (· + 1)
  mkFreshExprMVar none

mutual
  /-- `a` where `d` is expected: as it is when its type unifies with `d`; as
  `fun h : c => a` where a function from a proof is expected, a branch of
  `if` being written as its value; else through the coercion Lean finds,
  else (if `coerce`) through a coercion rule of the notation whose result
  fits. -/
  partial def fit (a d : Expr) (depth : Nat := 3) : DenoteM Expr := do
    trace do return s!"fit {← ppExpr a} : {← ppExpr (← inferType a)} to {← ppExpr d}"
    let ta ← inferType a
    -- A value where a function from a proof is expected, before `ta`, which
    -- may be open, is unified with the function type.
    if let .forallE _ dom body _ := ← whnf d then
      if !body.hasLooseBVars && !(← whnf ta).isForall && (← isPropDomain dom) then
        if ← isDefEq ta body then return .lam `h dom a .default
    -- A fit a sibling may decide is put off (`resolvePostponed`), a
    -- placeholder standing in: an operand of known type where the type
    -- expected is still open (`"and" :: y`, where `y` fixes the element
    -- type, and `"and"` is then coerced to it); and an operand of open type
    -- (a bound variable at its first use) where a constructor the notation
    -- hides could take it to the type expected (`stmt(k) = S` for
    -- `W.stmt k = some S`, with `S` a statement by its next use). Unifying
    -- at once would fix the type the wrong way round.
    if (← read).postpone then
      let ta ← instantiateMVars ta
      let d' ← instantiateMVars d
      let hides ← match d'.getAppFn.constName? with
        | some h => (← read).coercions.anyM fun c => do return (← resultHead c.pat.head) == some h
        | none => pure false
      -- The first waits for the rest of its node's arguments, the second
      -- for the rest of the binder's scope.
      let byNode := d'.isMVar && !ta.hasExprMVar
      let byScope := ta.isMVar && !d'.isMVar && hides
      if byNode || byScope then
        let m ← mkFreshExprMVar d'
        (← read).postponed.modify (·.push (m, a, depth, byScope || (← read).late))
        trace do return s!"put off {← ppExpr a} : {← ppExpr ta} where {← ppExpr d'} is expected"
        return m
    if ← isDefEq ta d then return a
    -- A pair where a pair type is expected: each component fit, so that a
    -- coercion the notation hides inside `(C, V)` is found there.
    if a.isAppOfArity ``Prod.mk 4 then
      if let .app (.app (.const `Prod _) α) β := ← whnf d then
        let x ← fit (a.getArg! 2) α depth
        let y ← fit (a.getArg! 3) β depth
        return ← mkAppOptM ``Prod.mk #[some α, some β, some x, some y]
    -- Coercions nest (`some (C, V)` with `V` itself coerced), to a depth.
    if depth == 0 then throwError "{← ppExpr a} : {← ppExpr ta} where {← ppExpr d} is expected"
    -- The notation's coercion rules first, those whose result can be `d`
    -- by its head; Lean's own search, which is costly, last, and only on
    -- closed types.
    let d ← instantiateMVars d
    let dHead := d.getAppFn.constName?
    for c in (← read).coercions do
      if let some h := dHead then
        if let some h' ← resultHead c.pat.head then
          if h != h' then continue
      let s ← (saveState : MetaM Meta.SavedState)
      let before ← (← read).insts.get
      try
        -- The coercion's result is `d` first, so that its argument is fit
        -- knowing what it must be (`some (c, v, i)` against an `Option` of
        -- a product with `v` coerced inside).
        let bare := match c.pat with
          | .app _ #[.var _] | .constrained (.app _ #[.var _]) _ => true
          | _ => false
        let a' ← if bare then do
            let f ← fillImplicits (← mkConstWithFreshMVarLevels c.pat.head)
            if let .forallE _ _ b _ := ← whnf (← inferType f) then
              if !b.hasLooseBVars then discard <| isDefEq b d
            applyArgs f [a] (coerced := true) (depth := depth - 1)
          else do
            -- A coercion whose pattern has fixed parts (`List.cons h List.nil`
            -- written `#h`, a one-element list as its element): the head
            -- applied to `a` and to the fixed parts, which must be constants.
            let strip : Pat → Pat := fun | .constrained q _ => q | q => q
            let .app _ pargs := strip c.pat | throwError "a coercion that is not an application"
            let args ← pargs.toList.mapM fun q => match strip q with
              | .var _ => pure a
              | .lit e => pure e
              | .app k #[] => do fillImplicits (← mkConstWithFreshMVarLevels k)
              | _ => throwError "a coercion with a part that is not a constant"
            let f ← fillImplicits (← mkConstWithFreshMVarLevels c.pat.head)
            applyArgs f args (coerced := true) (depth := depth - 1)
        if ← isDefEq (← inferType a') d then
          -- The coercion's instances must exist: `Int.cast` into `ℕ` does not.
          synthPendingInsts
          let mut ok := true
          for m in ← (← read).insts.get do
            if before.contains m then continue
            unless ← m.isAssigned do ok := false
          if ok then return a'
          trace do return s!"coercion {c.pat.head}: an instance is missing"
        else trace do return s!"coercion {c.pat.head}: {← ppExpr (← inferType a')} is not {← ppExpr d}"
      catch ex => trace do return s!"coercion {c.pat.head}: {← ex.toMessageData.toString}"
      (restoreState s : MetaM Unit)
    if !ta.hasExprMVar && !d.hasExprMVar then
      match ← coerce? a d with
      | .some a' => return a'
      | _ => pure ()
    throwError "{← ppExpr a} : {← ppExpr ta} where {← ppExpr d} is expected"

  /-- Fill the leading binders of `f` the notation does not write, up to its
  first explicit one that is not a proof. -/
  partial def fillImplicits (f : Expr) : DenoteM Expr := do
    let ty ← whnf (← inferType f)
    match ty with
    | .forallE _ d _ bi =>
      if bi.isExplicit && !(← isPropDomain d) then synthPendingInsts; pure f
      else fillImplicits (mkApp f (← implicitMVar d bi))
    | _ => synthPendingInsts; pure f

  /-- Apply `f` to the explicit arguments the text shows, in order: implicit
  and instance binders are filled by metavariables, and so are proof binders
  when `skipProofs` (the text never shows a proof; a pattern's arguments
  stand for every explicit binder); a function that is not one by its type
  is coerced to one, by Lean's coercion or by a coercion rule of the
  notation (once: `coerced`). -/
  partial def applyArgs (f : Expr) (args : List Expr) (coerced : Bool := false)
      (skipProofs : Bool := true) (depth : Nat := 3) : DenoteM Expr := do
    trace do return s!"apply {← ppExpr f} to {args.length} arguments"
    match args with
    | [] => fillImplicits f
    | a :: rest =>
      let ty ← whnf (← inferType f)
      match ty with
      | .forallE _ d _ bi =>
        if bi.isExplicit && !(skipProofs && (← isPropDomain d)) then
          let f' := mkApp f (← fit a d depth)
          synthPendingInsts
          applyArgs f' rest coerced skipProofs depth
        else applyArgs (mkApp f (← implicitMVar d bi)) args coerced skipProofs depth
      | .mvar _ =>
        -- Anything applied is a function of anything.
        let α ← mkFreshTypeMVar
        let β ← mkFreshTypeMVar
        unless ← isDefEq ty (← mkArrow α β) do throwError "{← ppExpr f} is applied, but is not a function"
        applyArgs f args coerced skipProofs depth
      | _ =>
        if let some f' ← coerceToFunction? f then return ← applyArgs f' args coerced skipProofs depth
        if coerced then throwError "{← ppExpr f} is applied, but is not a function"
        for c in (← read).coercions do
          let s ← (saveState : MetaM Meta.SavedState)
          try
            let f' ← applyArgs (← mkConstWithFreshMVarLevels c.pat.head) [f] (coerced := true)
            if (← whnf (← inferType f')).isForall then
              return ← applyArgs f' args (coerced := true) skipProofs
          catch _ => pure ()
          (restoreState s : MetaM Unit)
        throwError "{← ppExpr f} is applied, but is not a function"
end

/-- What Lean makes of an ascription `(a : τ)`: `a` as it is when its type
unifies with `τ`; else through the coercion Lean finds, as the source that
wrote `(a : τ)` or `↑a` was elaborated; failing that, fit as an argument is
to its binder's type, through the notation's rules. -/
def ascribe (a τ : Expr) : DenoteM Expr := do
  let ta ← instantiateMVars (← inferType a)
  let τ' ← instantiateMVars τ
  if ← isDefEq ta τ' then return a
  if !ta.hasExprMVar && !τ'.hasExprMVar then
    if let .some a' ← coerce? a τ' then return a'
  withReader (fun c => { c with postpone := false }) (fit a τ')

/-- Resolve the ascriptions put off (`Ctx.ascribed`) whose placeholder `may`
be, in the order they were met, once the fits put off have fixed the types
they can. -/
def resolveAscriptions (may : MVarId → Bool := fun _ => true) : DenoteM Unit := do
  let ref := (← read).ascribed
  let entries ← ref.get
  ref.set #[]
  let mut keep := #[]
  for (m, a, τ) in entries do
    let m' ← instantiateMVars m
    unless m'.isMVar do continue
    unless may m.mvarId! do
      keep := keep.push (m, a, τ)
      continue
    trace do return s!"ascribe ({← ppExpr a} : {← ppExpr τ})"
    let a' ← ascribe a τ
    unless ← isDefEq m' a' do throwError "({← ppExpr a} : {← ppExpr τ}) is not of that type"
  ref.modify (keep ++ ·)

/-- Resolve the fits put off (`fit`), at the end of a node: each whose
types are now known, each that waited for this node's arguments, and, when
`force`, each that `may` be forced, is fit as it stands, through a coercion
where one is needed; the rest wait on. The instances the types decide are
then found, as after any argument. Placeholders of attempts rolled back are
dropped. -/
def resolvePostponed (force : Bool) (may : MVarId → Bool := fun _ => true) : DenoteM Unit := do
  let ref := (← read).postponed
  let mctx ← getMCtx
  let mut pending := (← ref.get).filter fun (m, _, _, _) => (mctx.findDecl? m.mvarId!).isSome
  ref.set #[]
  let mut keep := #[]
  let mut resolved := false
  -- A variable of open type used at several types, each able to hide a
  -- constructor (`qs` in `ctors(S) = qs ∧ … print*(qs)`, for `some qs` and
  -- `qs`): its type is the one of its uses at which the others fit, through
  -- the constructors they hide. The first use would otherwise decide.
  if force then
    let mut solved : Array MVarId := #[]
    for (_, a, _, late) in pending do
      let group := pending.filter fun (m', a', _, _) => a' == a && !solved.contains m'.mvarId!
      if group.size < 2 || !late then continue
      let ta ← instantiateMVars (← inferType a)
      unless ta.isMVar do continue
      for (mc, _, _, _) in group do
        let st ← (saveState : MetaM Meta.SavedState)
        let ok ← try
            let dc ← instantiateMVars (← inferType mc)
            unless ← isDefEq ta dc do throwError "no"
            for (m, a, depth, _) in group do
              let d ← instantiateMVars (← inferType m)
              let a' ← withReader (fun c => { c with postpone := false }) (fit a d depth)
              unless ← isDefEq m a' do throwError "no"
            pure true
          catch _ => pure false
        if ok then
          trace do return s!"{← ppExpr a} is of the type {← ppExpr (← instantiateMVars (← inferType mc))}"
          solved := solved ++ group.map (·.1.mvarId!)
          resolved := true
          break
        else (restoreState st : MetaM Unit)
    pending := pending.filter fun (m, _, _, _) => !solved.contains m.mvarId!
  for (m, a, depth, late) in pending do
    -- A placeholder unified with another hole (`Fin ?n` against `Fin ?n'`)
    -- is that hole now, and the fit is still to do; one assigned a term
    -- is decided.
    let m ← instantiateMVars m
    unless m.isMVar do continue
    let ta ← instantiateMVars (← inferType a)
    let d ← instantiateMVars (← inferType m)
    if (d.isMVar || ta.isMVar) && late && !(force && may m.mvarId!) then
      keep := keep.push (m, a, depth, late)
      continue
    trace do return s!"resolve {← ppExpr a} : {← ppExpr ta} where {← ppExpr d} is expected"
    let a' ← withReader (fun c => { c with postpone := false }) (fit a d depth)
    unless ← isDefEq m a' do throwError "{← ppExpr a'} is not of the type {← ppExpr d}"
    resolved := true
  ref.modify (keep ++ ·)
  if resolved then synthPendingInsts

/-- A computation under a binder: the fits put off inside it are resolved
before the binder closes, since they may mention its variable. -/
def inScope (x : DenoteM Expr) : DenoteM Expr := do
  let before := (← (← read).postponed.get).map (·.1.mvarId!)
  let beforeA := (← (← read).ascribed.get).map (·.1.mvarId!)
  let e ← x
  resolvePostponed (force := true) (may := fun m => !before.contains m)
  resolveAscriptions (may := fun m => !beforeA.contains m)
  instantiateMVars e

/-- A variable's denotation, to be computed when the binder it is under has
its type: the body of `fun i => f` is read with `i`'s type known. -/
abbrev Thunks := Array (Name × DenoteM Expr)

mutual
  /-- The term a pattern stands for, with `bs` for its variables and `lazy`
  for those read on demand: a variable neither binds, and a wildcard, is a
  fresh metavariable; a literal is itself; a binder's variable is the local
  `bs` gives it, typed by `expected` when that is a function type. -/
  partial def ofPat (p : Pat) (bs : Array (Name × Expr)) (lazy : Thunks := #[])
      (expected : Option Expr := none) : DenoteM Expr := do
    match p with
    | .var n =>
      match bs.find? (·.1 == n) with
      | some (_, e) => pure e
      | none =>
        match lazy.find? (·.1 == n) with
        | some (_, k) => k
        | none => mkFreshExprMVar none
    | .wild => mkFreshExprMVar none
    | .lit e => pure e
    | .constrained q cs =>
      let e ← ofPat q bs lazy expected
      let args := e.getAppArgs
      for (i, c) in cs do
        let some a := args[i]? | throwError "a constrained argument is missing"
        let ce ← ofPat c bs lazy
        unless ← isDefEq a ce do throwError "a constrained argument does not match"
      pure e
    | .app h ps => applyPats (← mkConstWithFreshMVarLevels h) ps.toList bs lazy
    | .lam x body =>
      -- A binder the rule's node did not bind (one inside a constraint,
      -- `(fun _ => ENNReal)`) is a local of its own.
      let some (_, fv) := bs.find? (·.1 == x)
        | withLocalDeclD x (← mkFreshTypeMVar) fun fv => do
            mkLambdaFVars #[fv] (← inScope (ofPat body (bs.push (x, fv)) lazy))
      if let some d := expected then
        if let .forallE _ dom _ _ := ← whnf d then discard <| isDefEq (← inferType fv) dom
      mkLambdaFVars #[fv] (← ofPat body bs lazy)
    | .pi x dom body =>
      let d ← ofPat dom bs lazy
      let some (_, fv) := bs.find? (·.1 == x)
        | withLocalDeclD x d fun fv => do mkForallFVars #[fv] (← inScope (ofPat body (bs.push (x, fv)) lazy))
      unless ← isDefEq (← inferType fv) d do throwError "the binder's type does not match"
      mkForallFVars #[fv] (← ofPat body bs lazy)
    | .arrow dom cod => mkArrow (← ofPat dom bs lazy) (← ofPat cod bs lazy)

  /-- Apply `f` to the patterns of a rule's explicit arguments, each read
  where its binder's type is known. -/
  partial def applyPats (f : Expr) (ps : List Pat) (bs : Array (Name × Expr)) (lazy : Thunks) :
      DenoteM Expr := do
    match ps with
    | [] => fillImplicits f
    | p :: rest =>
      let ty ← whnf (← inferType f)
      match ty with
      | .forallE _ d _ bi =>
        if bi.isExplicit then
          let a ← ofPat p bs lazy (some d)
          let f' := mkApp f (← fit a d)
          synthPendingInsts
          applyPats f' rest bs lazy
        else applyPats (mkApp f (← implicitMVar d bi)) ps bs lazy
      | _ =>
        let a ← ofPat p bs lazy
        applyPats (← applyArgs f [a] (skipProofs := false)) rest bs lazy
end

/-- Bindings for a rule's hidden variables: the pattern each must match,
instantiated (`hide ρ := Fin.elim0` gives that constant; `hide h := _` a
metavariable). -/
def hiddenBindings (r : NotationRule) : DenoteM (Array (Name × Expr)) :=
  r.hides.mapM fun (x, p) => do pure (x, ← ofPat p #[])

/-- A numeral: `OfNat.ofNat` at a type to be found. -/
def numeral (n : Nat) : DenoteM Expr := do
  let u ← mkFreshLevelMVar
  let α ← mkFreshExprMVar (mkSort (mkLevelSucc u))
  let inst ← mkFreshExprMVar (mkApp2 (mkConst ``OfNat [u]) α (mkRawNatLit n))
  (← read).insts.modify (·.push inst.mvarId!)
  pure (mkApp3 (mkConst ``OfNat.ofNat [u]) α (mkRawNatLit n) inst)

/-- The variables of a rule's pattern that a default instance of its head's
class makes of one type, as `binop%` does for `a ++ b`: `HAppend.hAppend a
b` has `a : α` and `b : β`, and the default `HAppend α α α` ties them.
Empty when the head has no class with a default instance, or the pattern
is not the head at variables. -/
def defaultGroup (r : NotationRule) : MetaM (Array Name) := do
  let .app h args := r.pat | return #[]
  let some ci := (← getEnv).find? h | return #[]
  let (ms, bis, _) ← forallMetaTelescope ci.type
  let some i := bis.findIdx? (·.isInstImplicit) | return #[]
  let ty ← instantiateMVars (← inferType ms[i]!)
  let some cls := ty.getAppFn.constName? | return #[]
  let params := ty.getAppArgs
  for (inst, _) in ← getDefaultInstances cls do
    let (_, _, ity) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels inst))
    let cargs := ity.getAppArgs
    if cargs.size != params.size then continue
    -- The parameters the default instance makes one: those at positions
    -- whose arguments are the same metavariable as the first's.
    let tied := (List.range cargs.size).filter fun k => cargs[k]! == cargs[0]!
    if tied.length < 2 then continue
    let tiedParams := tied.map fun k => params[k]!
    -- The explicit binders typed by one of them, and the pattern's
    -- variables at those binders.
    let mut vars := #[]
    let mut e := 0
    for j in [0:bis.size] do
      unless bis[j]!.isExplicit do continue
      let d ← instantiateMVars (← inferType ms[j]!)
      if tiedParams.any (· == d) then
        if let some (Pat.var v) := args[e]? then vars := vars.push v
      e := e + 1
    if vars.size ≥ 2 then return vars
  return #[]

/-- Bring the operands of a rule whose holes share a type variable to one
type, as `binop%` does: when their types differ, the first type every
operand fits, through a coercion where needed. -/
def homogenise (r : NotationRule) (bs : Array (Name × Expr)) : DenoteM (Array (Name × Expr)) := do
  let mut bs := bs
  let mut groups : Array (String × Array Name) := r.holeSorts.foldl (init := #[]) fun acc (v, s) =>
    if !isTyVar s || s.any (· == '(') then acc
    else match acc.findIdx? (·.1 == s) with
      | some i => acc.modify i fun (s, vs) => (s, vs.push v)
      | none => acc.push (s, #[v])
  -- Holes of their own type variables that the head's default instance
  -- ties (`a ++ b`).
  if groups.all (·.2.size < 2) then
    let tied ← defaultGroup r
    if tied.size ≥ 2 then groups := groups.push ("default", tied)
  for (_, vs) in groups do
    let members := vs.filterMap fun v => bs.find? (·.1 == v)
    if members.size < 2 then continue
    let tys ← members.mapM fun (_, e) => do instantiateMVars (← inferType e)
    let concrete := tys.filter fun t => !t.hasExprMVar
    let some t₀ := concrete[0]? | continue
    let mut same := true
    for t in concrete do
      unless ← isDefEq t t₀ do same := false
    if same then
      -- An operand whose type is open takes the others', or is coerced to
      -- it (`Subtype.mk a` beside `a`, through `Subtype.val`).
      for ((v, e), t) in members.zip tys do
        if t.hasExprMVar then
          try
            let e' ← fit e t₀
            bs := bs.map fun (v', e'') => if v' == v then (v, e') else (v', e'')
          catch _ => pure ()
      continue
    let mut chosen : Option Expr := none
    let ctx ← read
    for t in concrete do
      if chosen.isSome then break
      let test : MetaM Bool := withoutModifyingState do
        try
          for (_, e) in members do discard <| (fit e t).run { ctx with postpone := false }
          pure true
        catch _ => pure false
      if ← test then chosen := some t
    if let some t := chosen then
      for (v, e) in members do
        let e' ← fit e t
        bs := bs.map fun (v', e'') => if v' == v then (v, e') else (v', e'')
  pure bs

mutual
  /-- What a reading denotes, under the bound variables in scope. -/
  partial def denote (r : Reading) (bound : List (String × Expr)) : DenoteM Expr := do
    trace do return s!"reading {r.text}"
    match r with
    | .node name [] => leaf name bound
    | .node name kids =>
      let e ← node name kids bound
      resolvePostponed (force := false)
      pure e

  /-- A leaf: a bound variable, an atom, or a rule that shows no variable. -/
  partial def leaf (name : String) (bound : List (String × Expr)) : DenoteM Expr := do
    if let some (_, e) := bound.find? (·.1 == name) then return e
    -- Variables nothing uses all print as `_`: where they are several, the
    -- text does not say which one it is, and it reads as a hole.
    if name == "\\_" then
      let vs := (← read).atoms.filter fun a => a.tex == name && !a.isVar
      if vs.any fun a => vs.any fun b => a.fvar != b.fvar then return ← mkFreshExprMVar none
    if let some a := (← read).atoms.find? fun a => a.tex == name && !a.isVar then
      match a.expr with
      | some (.lit (.natVal n)) => numeral n
      | some (.const c _) => fillImplicits (← mkConstWithFreshMVarLevels c)
      | some e => pure e
      | none => throwError "the atom {name} denotes nothing"
    else ruleNode name [] bound

  /-- A node: a built-in form, or a rule's. -/
  partial def node (name : String) (kids : List Reading) (bound : List (String × Expr)) :
      DenoteM Expr := do
    match name, kids with
    | "app", f :: args =>
      let f ← denote f bound
      let args ← args.mapM (denote · bound)
      applyArgs f args
    | "implication", [a, b] | "function type", [a, b] =>
      mkArrow (← denote a bound) (← denote b bound)
    | "∀", [.node v [], t, body] =>
      let ty ← denote t bound
      withLocalDeclD (Name.mkSimple v) ty fun x =>
        do mkForallFVars #[x] (← inScope (denote body ((v, x) :: bound)))
    | "bounded ∀", [.node v [], s, body] =>
      let s ← denote s bound
      withLocalDeclD (Name.mkSimple v) (← mkFreshTypeMVar) fun x => do
        let mem ← applyArgs (← mkConstWithFreshMVarLevels ``Membership.mem) [s, x]
        mkForallFVars #[x] (← inScope do mkArrow mem (← denote body ((v, x) :: bound)))
    | "∃", [.node v [], body] =>
      withLocalDeclD (Name.mkSimple v) (← mkFreshTypeMVar) fun x => do
        let p ← mkLambdaFVars #[x] (← inScope (denote body ((v, x) :: bound)))
        applyArgs (← mkConstWithFreshMVarLevels ``Exists) [p]
    | "∃", [.node v [], t, body] =>
      let ty ← denote t bound
      -- A binder over a class (`∃ (_ : Finite P), …`) is a local instance,
      -- as Lean makes it, so that what the body needs of it is found.
      let bi := if (← isClass? (← instantiateMVars ty)).isSome then BinderInfo.instImplicit else .default
      withLocalDecl (Name.mkSimple v) bi ty fun x => do
        let p ← mkLambdaFVars #[x] (← inScope (denote body ((v, x) :: bound)))
        applyArgs (← mkConstWithFreshMVarLevels ``Exists) [p]
    | "bounded ∃", [.node v [], s, body] =>
      let s ← denote s bound
      withLocalDeclD (Name.mkSimple v) (← mkFreshTypeMVar) fun x => do
        let mem ← applyArgs (← mkConstWithFreshMVarLevels ``Membership.mem) [s, x]
        let p ← mkLambdaFVars #[x] (← inScope do return mkAnd mem (← denote body ((v, x) :: bound)))
        applyArgs (← mkConstWithFreshMVarLevels ``Exists) [p]
    | "λ", [.node v [], body] =>
      withLocalDeclD (Name.mkSimple v) (← mkFreshTypeMVar) fun x =>
        do mkLambdaFVars #[x] (← inScope (denote body ((v, x) :: bound)))
    | "λ", [.node v [], t, body] =>
      let ty ← denote t bound
      withLocalDeclD (Name.mkSimple v) ty fun x =>
        do mkLambdaFVars #[x] (← inScope (denote body ((v, x) :: bound)))
    -- A λ over a pattern and a case analysis stand for any subterm: the
    -- metavariable takes what the formula has there (#41's remaining gap).
    | "λ", _ => gap
    | "case", _ => gap
    -- A cast shown, `(x : τ)`: what Lean makes of the ascription
    -- (`ascribe`), once `x`'s type is known; put off while it is open.
    | "ascription", [a, t] =>
      let τ ← denote t bound
      let a ← denote a bound
      let ta ← instantiateMVars (← inferType a)
      if ta.isMVar && (← read).postpone then
        let m ← mkFreshExprMVar τ
        (← read).ascribed.modify (·.push (m, a, τ))
        trace do return s!"put off ({← ppExpr a} : {← ppExpr τ}), its type open"
        return m
      ascribe a τ
    | "list", elems =>
      let es ← elems.mapM (denote · bound)
      let u ← mkFreshLevelMVar
      let α ← mkFreshExprMVar (mkSort (mkLevelSucc u))
      let nil := mkApp (mkConst ``List.nil [u]) α
      -- The elements wait for the list's type, which comes from where the
      -- list is: `[" be types"]` where tokens are expected.
      withReader (fun c => { c with late := true }) do
        es.foldrM (init := nil) fun e acc => do
          pure (mkApp3 (mkConst ``List.cons [u]) α (← fit e α) acc)
    | _, _ => ruleNode name kids bound

  /-- A rule's node: the rules whose pattern has this shape, tried in turn. -/
  partial def ruleNode (name : String) (kids : List Reading) (bound : List (String × Expr)) :
      DenoteM Expr := do
    -- A synonym's pattern reads nothing by itself; a reading rewritten to
    -- its shape (`Render.rewriteSynonyms`) is denoted by it.
    let all := (← read).rules
    let rules := all.filter fun r => !r.synonym && r.pat.shape == name
    let rules := if rules.isEmpty then all.filter fun r => r.synonym && r.pat.shape == name else rules
    if rules.isEmpty then throwError "no rule reads as {name}"
    let mut last : Option Exception := none
    for r in rules do
      let s ← (saveState : MetaM Meta.SavedState)
      try
        return ← ruleWith r kids bound
      catch ex =>
        (restoreState s : MetaM Unit)
        last := some ex
    match last with
    | some ex => throw ex
    | none => throwError "no rule reads as {name}"

  /-- A node of rule `r`: a chain, folded binders, or the pattern at its
  shown variables, with any further children applied as arguments. -/
  partial def ruleWith (r : NotationRule) (kids : List Reading) (bound : List (String × Expr)) :
      DenoteM Expr := do
    trace do return s!"rule {r.pat.head} with {kids.length} parts"
    let vars := shownVars r
    if r.flatten then
      if let some (x, p) := r.pat.binder? then
        unless vars == #[x, p] do throwError "a folded binder with other variables"
        let some body := kids.getLast? | throwError "a fold without a body"
        let names ← kids.dropLast.mapM fun
          | .node v [] => pure v
          | _ => throwError "a folded binder that is not a name"
        if names.isEmpty then throwError "a fold without variables"
        return ← foldBinders r x p names body bound
      else
        let ops ← kids.mapM (denote · bound)
        let #[a, b] := vars | throwError "a chain of a rule without two variables"
        if ops.length < 2 then throwError "a chain with one operand"
        let hidden ← hiddenBindings r
        let step (l rt : Expr) : DenoteM Expr := do
          let bs ← homogenise r #[(a, l), (b, rt)]
          ofPat r.pat (hidden ++ bs)
        -- Bracketed as the rule's associativity has it; where the types
        -- decide otherwise (`(a, b, c)` nests to the right), the other way.
        let leftward : DenoteM Expr := ops.tail!.foldlM (init := ops.head!) step
        let rightward : DenoteM Expr := do
          let rev := ops.reverse
          rev.tail!.foldlM (init := rev.head!) fun acc o => step o acc
        -- Operands of different types (`(a, b, c)`, where the holes have
        -- their own type variables) nest to the right, as Lean's notations do.
        let heterogeneous := (r.holeSorts.filterMap fun (v, so) =>
          if v == a || v == b then some so else none).toList.eraseDups.length > 1
        let (first, second) :=
          if r.assoc == "right" || heterogeneous then (rightward, leftward) else (leftward, rightward)
        let s ← (saveState : MetaM Meta.SavedState)
        try
          return ← first
        catch _ =>
          (restoreState s : MetaM Unit)
          return ← second
    if kids.length < vars.size then throwError "too few parts for the rule"
    let mine := kids.take vars.size
    let extra := kids.drop vars.size
    let binders := r.pat.binderVars
    let pairs := (vars.toList.zip mine)
    -- A binder that is a pattern (`λ (a, b). e`) makes the node stand for
    -- any subterm, as the built-in λ does.
    if pairs.any fun (v, k) => binders.contains v && (match k with | .node _ [] => false | _ => true) then
      return ← gap
    let binderPairs ← pairs.filterMapM fun (v, k) =>
      if binders.contains v then
        match k with
        | .node n [] => pure (some (v, some n))
        | _ => throwError "a binder that is not a name"
      else pure none
    -- A binder the template does not show (`fun _ => t` in a rule for `if`)
    -- is a local with no name in the text.
    let hidden := binders.filter (!vars.contains ·)
    let binderPairs := binderPairs ++ (hidden.map fun v => (v, none)).toList
    -- A variable under a binder is read when the binder's type is known.
    let under := underBinder r.pat
    -- A rule with binders is a scope: what is put off under them is
    -- resolved before they close.
    let scope (x : DenoteM Expr) : DenoteM Expr := if binderPairs.isEmpty then x else inScope x
    withBinders binderPairs #[] bound fun bs0 bound' => scope do
      let mut bs := bs0
      let mut lazy : Thunks := #[]
      for (v, k) in pairs do
        unless binders.contains v do
          if under.contains v then lazy := lazy.push (v, denote k bound')
          else bs := bs.push (v, ← denote k bound')
      trace do return "homogenise"
      let bs' ← homogenise r bs
      trace do return "pattern"
      let e ← ofPat r.pat ((← hiddenBindings r) ++ bs') lazy
      trace do return "extra"

      applyArgs e (← extra.mapM (denote · bound'))

  /-- Locals for a rule's binder variables, each named as the text names it. -/
  partial def withBinders (binders : List (Name × Option String)) (acc : Array (Name × Expr))
      (bound : List (String × Expr))
      (k : Array (Name × Expr) → List (String × Expr) → DenoteM Expr) : DenoteM Expr := do
    match binders with
    | [] => k acc bound
    | (v, some n) :: rest =>
      withLocalDeclD (Name.mkSimple n) (← mkFreshTypeMVar) fun fv =>
        withBinders rest (acc.push (v, fv)) ((n, fv) :: bound) k
    | (v, none) :: rest =>
      withLocalDeclD v (← mkFreshTypeMVar) fun fv =>
        withBinders rest (acc.push (v, fv)) bound k

  /-- Folded binders, `∃ x y, p`: the rule once for each variable, from the inside. -/
  partial def foldBinders (r : NotationRule) (x p : Name) (names : List String) (body : Reading)
      (bound : List (String × Expr)) : DenoteM Expr := do
    match names with
    | [] => denote body bound
    | n :: rest =>
      withLocalDeclD (Name.mkSimple n) (← mkFreshTypeMVar) fun fv => inScope do
        let inner ← foldBinders r x p rest body ((n, fv) :: bound)
        ofPat r.pat ((← hiddenBindings r) ++ #[(x, fv), (p, inner)])
end

/-- What Lean's elaborator makes of the text on its own: the instances
still open at the end are given Lean's default instances, by priority,
until none applies, as `synthesizeUsingDefault` does. `k + 1` with `k`'s
type open takes `instHAdd`, which ties the operands' types, and the
numeral then takes `instOfNatNat`: `2 / 4 = 0` means the naturals'
division unless the text says otherwise, and the renderer shows the type
where it must (`Render.Ctx.explicit`). An instance a default needs is
another to find or default. -/
partial def applyDefaultInstances : DenoteM Unit := do
  -- A hole made under a binder is, once the binder closes, assigned `?m' n`
  -- for a new hole `?m'` over the binder's variable (`elimMVarDeps`): `?m'`
  -- is then the one to fill, under its binders.
  let pending := pendingHole
  -- The default instance `inst` for the hole `m'`, under its binders; the
  -- instances it needs are holes to find or default in turn.
  let apply (m' : MVarId) (inst : Name) : DenoteM Bool := do
    let s ← (saveState : MetaM Meta.SavedState)
    let ok ← try m'.withContext do
        forallTelescope (← instantiateMVars (← m'.getType)) fun xs body => do
          let c ← mkConstWithFreshMVarLevels inst
          let (args, bis, ty) ← forallMetaTelescope (← inferType c)
          if ← isDefEq ty body then
            m'.assign (← mkLambdaFVars xs (mkAppN c args))
            for (a, bi) in args.zip bis do
              if bi.isInstImplicit then (← read).insts.modify (·.push a.mvarId!)
            return true
          return false
      catch _ => pure false
    unless ok do (restoreState s : MetaM Unit)
    return ok
  let mut progress := true
  while progress do
    progress := false
    -- Every default that could apply, the highest priority first across
    -- all the holes: `instHMul`, which ties an operator's types, before
    -- `instOfNatNat`, which would make the numeral a natural first.
    let mut cands : Array (MVarId × Name × Nat) := #[]
    for m in ← (← read).insts.get do
      let some m' ← pending m | continue
      let ty ← m'.withContext do forallTelescope (← instantiateMVars (← m'.getType)) fun _ body => pure body
      let .const cls _ := ty.getAppFn | continue
      for (inst, prio) in ← getDefaultInstances cls do
        cands := cands.push (m', inst, prio)
    let sorted := cands.qsort (fun a b => a.2.2 > b.2.2)
    for (m', inst, _) in sorted do
      if ← apply m' inst then
        progress := true
        break
  synthPendingInsts

/-- With room to unfold: Lean's own elaborator is given more than its
default recursion depth for a statement over a large library. -/
def withDepth {α : Type} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 2048 }) x

/-- A reading's denotation: its term, the instance metavariables made for
it, and the coercions Lean inserted in it. -/
structure Denotation where
  /-- The term. -/
  term : Expr
  /-- The instance metavariables. -/
  insts : Array MVarId
  /-- How many nodes denote no term in particular (`Ctx.gaps`). -/
  gaps : Nat := 0
  /-- The reading denoted: the one read, or its rewriting by the synonyms
  (`Render.rewriteSynonyms`), whose skeleton the term refines. -/
  reading : Reading := .node "" []
  deriving Inhabited

/-- The denotation of a reading; or why the denotation does not cover it,
the metavariable context then as it was. -/
def run (rules : Array NotationRule) (atoms : Array Atom) (r : Reading) (τ : Option Expr := none) :
    MetaM (Except String Denotation) := do
  let insts ← IO.mkRef #[]
  let postponed : IO.Ref (Array (Expr × Expr × Nat × Bool)) ← IO.mkRef #[]
  let gaps ← IO.mkRef 0
  let ascribed : IO.Ref (Array (Expr × Expr × Expr)) ← IO.mkRef #[]
  let coercions ← coercionsOf rules
  trace do return s!"coercions: {coercions.map (·.pat.head)}"
  let s ← saveState
  try
    -- With the elaborator's approximations: a binder's type is found from
    -- a use inside the binder's scope. The whole is fit to the type
    -- expected, as an argument is: a variable `x` written for `Tm.var x`
    -- goes through the coercion rule that hides the constructor.
    let e ← withDepth <| approxDefEq <| (do
      let e ← denote r []
      let e ← match τ with
        | some τ => fit e τ
        | none => pure e
      resolvePostponed (force := true)
      resolveAscriptions
      applyDefaultInstances
      instantiateMVars e).run { rules, coercions, atoms, insts, postponed, gaps, ascribed }
    return .ok { term := e, insts := ← insts.get, gaps := ← gaps.get }
  catch ex =>
    let msg ← ex.toMessageData.toString
    restoreState s
    return .error msg

/-- Whether an instance's type is known as far as finding the instance goes:
nothing is open in it but what its class gives out (`outParam`: the domain and
codomain of `DFunLike F α β`). When there is no instance then, there is none
whatever the open parts are. -/
def instanceKnown (t : Expr) : MetaM Bool := do
  if !t.hasExprMVar then return true
  let some c := t.getAppFn.constName? | return false
  let some outs := getOutParamPositions? (← getEnv) c | return false
  return t.getAppArgs.zipIdx.all fun (a, i) => outs.contains i || !a.hasExprMVar

/-- Whether a denotation is well typed at `τ`: it type-checks, its type
unifies with `τ`, and each instance whose type is known (`instanceKnown`) is
found, so that what is no function is not applied, even where the type of
the result is open. The assignments this makes are kept when it is. -/
def wellTyped (e : Expr) (insts : Array MVarId) (τ : Option Expr) : MetaM Bool := do
  let r ← observing? <| withDepth <| approxDefEq do
    check e
    if let some τ := τ then
      unless ← isDefEq (← inferType e) τ do throwError "not of the type expected"
    let mctx ← getMCtx
    for m in insts do
      if (mctx.findDecl? m).isNone then continue
      if ← m.isAssigned then continue
      let t ← instantiateMVars (← m.getType)
      match ← observing? (synthInstance? t) with
      | some (some v) =>
        unless ← isDefEq (mkMVar m) v do throwError "another instance"
      | _ => if ← instanceKnown t then throwError "no instance"
  return r.isSome

/-- Whether the expression rendered and a denotation agree: definitionally
equal with reducible definitions and instances unfolded, which identifies
`a ≠ b` with `¬ a = b` and `Int.cast i` at `ℤ` with `i`, as Lean's own
`(i : ℤ)` elaborates it, and refuses `n + 0` for `n`. Instances are the
notation's: what `+` or a cast is on a type is never written. Nothing
less: where the text left out a cast that tells `(n : ℝ) = m` from
`n = m`, the renderer shows the cast and the formula is read again
(`Render.validate`, docs/verified-extraction.md). -/
def agrees (orig : Expr) (d : Denotation) : MetaM Bool := do
  let r ← observing? <| withDepth <| approxDefEq do
    unless ← withReducibleAndInstances (isDefEq orig d.term) do throwError "differ"
  return r.isSome

end Denote

end Imprimatur
