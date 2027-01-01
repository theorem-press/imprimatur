/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Export

/-!
# What the completion checker reads

`imprimatur-export --completion FILE` writes, for the checker in `completion/`, what
each block of a document says and what the notation lets a reader make of it: the
readings of its formulas, as terms with holes where the page shows nothing, and the
tables by which the holes are filled. The checker then finds the completion of
the page, with no Lean, and compares it with the statement (docs/completion.md).

It is a pass of its own over the requests: it changes nothing of the bundle.
-/

namespace Imprimatur.Completion

open Lean Render Views

/-! ## Formulas -/

/-- A formula, read back. -/
structure Formula where
  /-- its TeX -/
  tex : String
  /-- the binders in scope, each with its type and the name that the page gives it -/
  scope : Array (FVarId × Name × Expr)
  /-- the term as the notation reads it -/
  stmt : Expr
  /-- its type -/
  sort : Expr
  /-- what its leaves are: variables, constants, literals -/
  atoms : Array Atom := #[]
  deriving Inhabited

/-- What a block shows of one statement. -/
structure Block where
  /-- `prose`, `rule`, or `clause` -/
  kind : String
  /-- the constant whose statement it is -/
  name : Name
  /-- the statement -/
  stmt : Expr
  /-- groups of variables: their names, and what they range over; or a type, if none -/
  vars : List (List Formula × Option Formula) := []
  /-- what is assumed -/
  hyps : List Formula := []
  /-- the conclusion -/
  concl : Layout.Concl Formula
  /-- the variables that a convention's letter stands for, by their places in the
  statement, and what the letter says of each: a proposition over the variable -/
  said : List (Nat × Expr) := []
  /-- the places of what the statement assumes: first what those letters say, then what
  the block shows; empty where they are in order -/
  order : List Nat := []
  deriving Inhabited

/-- What is written so far, and the numbers given to what it speaks of. -/
structure St where
  /-- the lines -/
  out : Array String := #[]
  /-- terms, by their lines -/
  terms : Std.HashMap String Nat := {}
  /-- terms, by themselves -/
  memo : Std.HashMap (Expr × Bool) Nat := {}
  /-- constants -/
  names : Std.HashMap Name Nat := {}
  /-- constants still to be described -/
  queue : Array Name := #[]
  /-- variables -/
  free : Std.HashMap FVarId Nat := {}
  /-- holes -/
  hole : Std.HashMap MVarId Nat := {}
  /-- the next number for a variable or a hole -/
  next : Nat := 0
  /-- the types that the document converts from or to -/
  types : Array Expr := #[]
  /-- the level parameters of the constant that is being described, the outermost first:
  its type and value are written under a binder for each -/
  lparams : List Name := []
  /-- holes for levels -/
  lhole : Std.HashMap LMVarId Nat := {}

/-- Writing the export. -/
abbrev D := StateT St IO

/-- Write a line. -/
def emit (s : String) : D Unit := modify fun st => { st with out := st.out.push s }
/-- A new number. -/
def fresh : D Nat := modifyGet fun st => (st.next, { st with next := st.next + 1 })
/-- A constant's number. -/
def name (n : Name) : D Nat := do
  if let some i := (← get).names[n]? then return i
  let i := (← get).names.size
  modify fun st => { st with names := st.names.insert n i, queue := st.queue.push n }
  emit s!"N {i} {n}"
  return i
/-- A term's number, from its line. -/
def row (s : String) : D Nat := do
  if let some i := (← get).terms[s]? then return i
  let i := (← get).terms.size
  modify fun st => { st with terms := st.terms.insert s i }
  emit s!"T {s}"
  return i

/-- What a type returns. -/
partial def concl : Expr → Expr | .forallE _ _ b _ => concl b | .mdata _ e => concl e | t => t

/-- Whether any two values of the type `d` are equal, being an instance of `Decidable`
or of a class of proofs: a page need not say which is meant. -/
partial def settled (env : Environment) (d : Expr) : Bool :=
  match concl d with
  | d => match d.getAppFn with
    | .const c us => c == ``Decidable || match env.find? c with
      | some (.defnInfo v) => settled env ((v.value.instantiateLevelParams v.levelParams us).beta d.getAppArgs)
      | some ci => isClass env c && (concl ci.type).isProp
      | none => false
    | _ => false

/-- The constants that levels are written with. They are no constants of Lean's. -/
def levelNames : List Name := [`_level, `_level.zero, `_level.succ, `_level.max, `_level.imax]

/-- The level parameters of a constant, or of the constant that one of ours is made from. -/
def lparamsOf (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => ci.levelParams
  | none => match n with
    | .str c "_pat" | .str c "_last" => ((env.find? c).map (·.levelParams)).getD []
    | _ => []

/-- A universe level, as a term. A parameter of the constant that is being described is
the variable of its binder, `depth` binders in; any other is a constant of its name; what
is not known is a hole. -/
partial def level (depth : Nat) : Level → D Nat
  | .zero => do row s!"c {← name `_level.zero}"
  | .succ l => do let f ← row s!"c {← name `_level.succ}"; let a ← level depth l; row s!"a {f} {a}"
  | .max a b => do
    let f ← row s!"c {← name `_level.max}"; let a ← level depth a; let f ← row s!"a {f} {a}"; let b ← level depth b; row s!"a {f} {b}"
  | .imax a b => do
    let f ← row s!"c {← name `_level.imax}"; let a ← level depth a; let f ← row s!"a {f} {a}"; let b ← level depth b; row s!"a {f} {b}"
  | .param n => do
    let ps := (← get).lparams
    match ps.idxOf? n with
    | some i => row s!"v {depth + (ps.length - 1 - i)}"
    | none => row s!"c {← name (`_level.param ++ n)}"
  | .mvar m => do
    let i ← match (← get).lhole[m]? with
      | some i => pure i
      | none => do let i ← fresh; modify fun st => { st with lhole := st.lhole.insert m i }; pure i
    row s!"h {i}"

/-- A term; `ctx` holds the binders' types, for telling proofs. -/
partial def term (env : Environment) (ctx : Array Expr) (e : Expr) : D Nat := do
  -- what depends on the binders around it is written anew each time
  let key := (e, (!ctx.isEmpty && e.hasLooseBVars) || (!(← get).lparams.isEmpty && e.hasLevelParam))
  unless key.2 do if let some i := (← get).memo[key]? then return i
  let gen : Gather.Env := { find? := fun n => env.find? n }
  let i ← match e with
    | .mdata _ e => term env ctx e
    | .app (.app (.const `_asc _) t) a => do row s!"y {← term env ctx t} {← term env ctx a}"
    | .mvar m => do
      let i ← match (← get).hole[m]? with
        | some i => pure i
        | none => do let i ← fresh; modify fun st => { st with hole := st.hole.insert m i }; pure i
      row s!"h {i}"
    | .fvar f => do
      let i ← match (← get).free[f]? with
        | some i => pure i
        | none => do let i ← fresh; modify fun st => { st with free := st.free.insert f i }; pure i
      row s!"x {i}"
    | .bvar i => row s!"v {i}"
    | .sort l => do let s ← row "s"; let l ← level ctx.size l; row s!"a {s} {l}"
    | .const c us => do
      -- a constant takes its levels first; where they are not given, holes
      let mut f ← row s!"c {← name c}"
      let k := (lparamsOf env c).length
      for j in [0:k] do
        let l ← if us.length == k then level ctx.size us[j]! else do row s!"h {← fresh}"
        f ← row s!"a {f} {l}"
      pure f
    | .app f a => do let f ← term env ctx f; let a ← term env ctx a; row s!"a {f} {a}"
    | .lam _ d b _ => do let d' ← term env ctx d; let b ← term env (ctx.push d) b; row s!"l {d'} {b}"
    | .forallE _ d b bi => do
      let k := if settled env d || (Gather.isProp? gen ctx d).getD false then "q" else if bi.isInstImplicit then "i" else "e"
      let d' ← term env ctx d; let b ← term env (ctx.push d) b; row s!"p {k} {d'} {b}"
    | .letE _ _ v b _ => term env ctx (b.instantiate1 v)
    | .lit (.natVal n) => row s!"n {n}"
    | .lit (.strVal s) => row s!"u {(s.replace "\n" "⏎")}"
    | .proj s i e => do let s ← name s; let e ← term env ctx e; row s!"j {s} {i} {e}"
  unless key.2 do modify fun st => { st with memo := st.memo.insert key i }
  return i


/-- Whether values of type `t` are structures with a field that is a type. -/
partial def holdsType (env : Environment) (t : Expr) : Bool := Id.run do
  let some s := t.getAppFn.constName? | return false
  if let some (.defnInfo d) := env.find? s then return holdsType env (d.value.beta t.getAppArgs)
  unless isStructure env s do return false
  let some (.ctorInfo c) := env.find? (getStructureCtor env s).name | return false
  -- a parameter is no field
  return fieldSort c.numParams c.type
where
  fieldSort : Nat → Expr → Bool
    | n + 1, .forallE _ _ b _ => fieldSort n b
    | 0, .forallE _ d b _ => (concl d).isSort || fieldSort 0 b
    | _, _ => false

/-- The instances in a term, each with what it is an instance of. A binder is opened
with a variable of its own. -/
partial def chosen (env : Environment) (coe : NameMap (Nat × Nat)) (e : Expr) (out : Std.HashSet (Expr × Expr)) : D (Std.HashSet (Expr × Expr)) := do
  let binder (d b : Expr) (out : Std.HashSet (Expr × Expr)) := do
    let out ← chosen env coe d out
    chosen env coe (b.instantiate1 (.fvar ⟨.num `binder (← fresh)⟩)) out
  match e with
  | .mdata _ e | .proj _ _ e => chosen env coe e out
  | .lam _ d b _ | .forallE _ d b _ => binder d b out
  | .letE _ _ v b _ => chosen env coe (b.instantiate1 v) out
  | .app .. =>
    let mut out := out
    let f := e.getAppFn
    let mut t : Expr := match f with
      | .const c us => ((env.find? c).map fun (ci : ConstantInfo) => ci.type.instantiateLevelParams ci.levelParams us).getD (.sort .zero)
      | _ => .sort .zero
    unless f.isConst do out ← chosen env coe f out
    let conv := match f with | .const c _ => coe.find? c | _ => none
    for a in e.getAppArgs, i in [0:e.getAppNumArgs] do
      match t with
      | .forallE _ d b bi =>
        if let some (_, k) := conv then if k == i then modify fun s => { s with types := s.types.push d }
        if settled env d then pure ()
        else if bi.isInstImplicit then out := out.insert (d.headBeta, a) else out ← chosen env coe a out
        t := b.instantiate1 a
      | _ => out ← chosen env coe a out
    if conv.isSome then modify fun s => { s with types := s.types.push t }
    return out
  | _ => return out

/-! ## Case analysis

A `match` compiles to a constant of its own, which no page shows. What a page shows is
the term, the patterns, and what each gives. So a case analysis is written with four
constants, whose types are these; the first pattern that matches is meant.
What is looked at is as the page shows it, and so is a pattern: nothing in them is
converted. So a pattern's constructors have names of their own, `c._pat`, and these and
`_case.of` and `_case.alt` are strict. So is the left side of a definition's row. -/

/-- The constants of case analyses and of definitions' rows, with their types. -/
def caseTypes : List (Name × Expr) :=
  let ty := Expr.sort (.succ .zero)
  let alts (a b : Expr) := mkApp2 (.const `_case.Alts []) a b
  let two (e : Expr) : Expr := .forallE `α ty (.forallE `β ty e .implicit) .implicit
  [(`_case.Alts, .forallE `α ty (.forallE `β ty ty .default) .default),
   (`_case.Gives, .forallE `β ty ty .default),
   -- β → Gives β
   (`_case.gives, .forallE `β ty (.forallE `e (.bvar 0) (.app (.const `_case.Gives []) (.bvar 1)) .default) .implicit),
   -- α → Gives β → Alts α β
   (`_case.alt, two (.forallE `p (.bvar 1) (.forallE `e (.app (.const `_case.Gives []) (.bvar 1)) (alts (.bvar 3) (.bvar 2)) .default) .default)),
   -- (γ → Alts α β) → Alts α β
   -- α → Gives α → Prop: a row of a definition
   (`_case.row, .forallE `α ty (.forallE `l (.bvar 0) (.forallE `r (.app (.const `_case.Gives []) (.bvar 1)) (.sort .zero) .default) .default) .implicit),
   (`_case.bind, .forallE `γ ty (two (.forallE `f (.forallE `x (.bvar 2) (alts (.bvar 2) (.bvar 1)) .default) (alts (.bvar 2) (.bvar 1)) .default)) .implicit),
   (`_case.or, two (.forallE `a (alts (.bvar 1) (.bvar 0)) (.forallE `b (alts (.bvar 2) (.bvar 1)) (alts (.bvar 3) (.bvar 2)) .default) .default)),
   (`_case.of, two (.forallE `d (.bvar 1) (.forallE `a (alts (.bvar 2) (.bvar 1)) (.bvar 2) .default) .default))]

/-- What a function returns. -/
partial def bodyOf : Expr → Expr | .lam _ _ b _ => bodyOf b | e => e

/-- A constant's type or value, under a binder for each of its level parameters: `bind` is
`p q` for a type, which takes them as arguments that no page shows, and `l` for a value. -/
def underLevels (env : Environment) (n : Name) (bind : String) (e : Expr) : D Nat := do
  let ps := lparamsOf env n
  modify fun st => { st with lparams := ps }
  let mut t ← term env #[] e
  modify fun st => { st with lparams := [] }
  let lv ← row s!"c {← name `_level}"
  for _ in ps do t ← row s!"{bind} {lv} {t}"
  return t

/-- Describe every constant that is spoken of: its type, its value if it is a type, and
what the checker is told of it besides. -/
def constants (env : Environment) (last : Std.HashMap Name (Array Nat × Expr)) : D Unit := do
  let mut i := 0
  repeat
    let some n := (← get).queue[i]? | break
    i := i + 1
    -- a level, or what levels are made with: of no type of Lean's
    if n == `_level || (`_level).isPrefixOf n then
      let me := (← get).names[n]!
      let lv ← row s!"c {← name `_level}"
      let t ← if n == `_level then row "s"
        else if n == `_level.succ then row s!"p e {lv} {lv}"
        else if n == `_level.max || n == `_level.imax then do let r ← row s!"p e {lv} {lv}"; row s!"p e {lv} {r}"
        else pure lv
      -- the type of levels is a type of its own, equal to no other
      emit s!"K {me} {t} - {if n == `_level then 1 else 0}"
      continue
    if let some t := caseTypes.lookup n then
      if n == `_case.of || n == `_case.alt || n == `_case.row then emit s!"Q {(← get).names[n]!}"
      emit s!"K {(← get).names[n]!} {← term env #[] t} - 1"
      continue
    -- how many levels it takes
    let k := (lparamsOf env n).length
    if k > 0 then emit s!"U {(← get).names[n]!} {k}"
    if let .str c "_pat" := n then if let some ci := env.find? c then
      emit s!"Q {(← get).names[n]!}"
      emit s!"K {(← get).names[n]!} {← underLevels env n "p q" ci.type} - 1"
      continue
    if let .str c "_last" := n then if let some (_, t) := last[c]? then
      emit s!"K {(← get).names[n]!} {← underLevels env n "p q" t} - 0"
      continue
    let some ci := env.find? n | continue
    -- a class, or what abbreviates one: an assumption of it is an instance
    let cls := isClass env n || match ci with
      | .defnInfo d => settled env (.const n (d.levelParams.map .param)) ||
          (match concl (bodyOf d.value) with | e => e.getAppFn.constName?.any (isClass env))
      | _ => false
    if cls then emit s!"M {(← get).names[n]!}"
    let t ← underLevels env n "p q" ci.type
    let v ← match ci with
      | .defnInfo d => if (concl d.type).isSort || holdsType env (concl d.type) then toString <$> underLevels env n "l" d.value else pure "-"
      | _ => pure "-"
    -- a type former, or one of several constructors of data: equal to no other
    let r := match ci with
      | .inductInfo _ | .quotInfo _ => "1"
      | .ctorInfo c => match env.find? c.induct with
        | some (.inductInfo i) => if i.ctors.length > 1 && !(concl i.type).isProp then "1" else "0"
        | _ => "0"
      | _ => "0"
    if let .ctorInfo c := ci then
      if isStructure env c.induct then emit s!"C {(← get).names[n]!} {← name c.induct} {k + c.numParams}"
    emit s!"K {(← get).names[n]!} {t} {v} {r}"

/-- The table's neighbours: each goal with one of its types replaced by another type
of the table, where Lean finds an instance. A reader who knows ℤ knows its
subtraction, whether or not the document subtracts there. -/
def neighbours (env : Environment) (more : Array Expr) (rows : List (Expr × Expr)) : IO (List (Expr × Expr)) := do
  let closed := rows.filter fun (g, _) => !g.hasFVar && !g.hasLooseBVars && !g.hasMVar
  let act : MetaM (List (Expr × Expr)) := do
    let mut types : Array Expr := #[]
    for t in more do
      if !t.hasFVar && !t.hasLooseBVars && !t.hasMVar && !types.contains t then types := types.push t
    for (g, _) in closed do
      for a in g.getAppArgs do
        if (← try pure (← Meta.inferType a).isType catch _ => pure false) && !types.contains a then types := types.push a
    let mut seen : Std.HashSet Expr := closed.foldl (fun s (g, _) => s.insert g) {}
    let mut out := []
    for (g, _) in closed do
      for a in g.getAppArgs do
        if types.contains a then
          for b in types do
            let g' := mkAppN g.getAppFn (g.getAppArgs.map fun x => if x == a then b else x)
            unless seen.contains g' do
              seen := seen.insert g'
              try
                Meta.check g'
                if let .some t ← Meta.trySynthInstance g' then out := (g', ← instantiateMVars t) :: out
              catch _ => pure ()
    return out
  let (r, _) ← (act.run' {}).toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
  return r

/-- A pattern, its constructors so named. -/
def asPattern (isCtor : Name → Bool) (p : Expr) : Expr :=
  p.replace fun
    | .const c us => if isCtor c then some (.const (c ++ `_pat) us) else none
    | _ => none

/-- The equation that a statement ends in, as a row of a definition. -/
def asRow : Expr → Expr
  | .forallE n d b i => .forallE n d (asRow b) i
  | e => match e.eq? with
    | some (α, l, r) => mkAppN (.const `_case.row []) #[α, l, mkAppN (.const `_case.gives []) #[α, r]]
    | none => e

/-- The variables of `xs` in `e`, in the order that they are first met. -/
partial def met (xs : Array Expr) (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  if xs.contains e then if out.contains e then out else out.push e
  else match e with
    | .app f a => met xs a (met xs f out)
    | .mdata _ e | .proj _ _ e => met xs e out
    | .lam _ d b _ | .forallE _ d b _ => met xs b (met xs d out)
    | _ => out

/-- The matchers of a statement written as case analyses. One whose type depends on
what is matched stays as it is, and so does one that Lean gives no equations of. -/
partial def cases (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let some app ← (try Meta.matchMatcherApp? e catch _ => pure none) | return .continue
    let some eqns ← (try some <$> Meta.Match.getEquationsFor app.matcherName catch _ => pure none) | return .continue
    try
      let ty ← Meta.instantiateForall (← Meta.inferType (.const app.matcherName app.matcherLevels.toList)) (app.params.push app.motive)
      let types ← Meta.forallBoundedTelescope ty app.discrs.size fun xs _ => do
        let ts ← xs.mapM Meta.inferType
        if ts.any fun t => xs.any fun x => t.containsFVar x.fvarId! then throwError "dependent"
        pure ts
      let β := (app.motive.beta app.discrs).headBeta
      let β' ← Meta.lambdaTelescope app.motive fun xs b => do
        if xs.any fun x => b.containsFVar x.fvarId! then throwError "dependent"
        pure b
      if β.hasLooseBVars || β'.hasLooseBVars then throwError "dependent"
      let lv := Level.zero
      let tupleT (ts : Array Expr) : Expr := ts.pop.foldr (init := ts.back!) fun a b => mkApp2 (.const ``Prod [lv, lv]) a b
      let rec tuple : List (Expr × Expr) → Expr
        | [] => .sort .zero
        | [(d, _)] => d
        | (d, t) :: rest => mkAppN (.const ``Prod.mk [lv, lv]) #[t, tupleT (rest.map (·.2)).toArray, d, tuple rest]
      let α := tupleT types
      let mut alts := #[]
      for eqn in eqns.eqnNames do
        let ty ← Meta.inferType (.const eqn app.matcherLevels.toList)
        let ty ← Meta.instantiateForall ty app.params
        let alt ← Meta.forallTelescope ty fun xs body => do
          let some (_, lhs, rhs) := body.eq? | throwError "no equation"
          let args := lhs.getAppArgs
          let nP := app.params.size
          let pats := args.extract (nP + 1) (nP + 1 + app.discrs.size)
          let some k := (args.extract (nP + 1 + app.discrs.size) args.size).findIdx? (· == rhs.getAppFn) | throwError "no alternative"
          let rhs := (app.alts[k]!).beta rhs.getAppArgs
          let env ← getEnv
          let p := asPattern (fun c => env.find? c matches some (.ctorInfo _)) <| tuple (pats.toList.zip types.toList)
          let ys := met xs p
          let alt := mkAppN (.const `_case.alt []) #[α, β, p, mkAppN (.const `_case.gives []) #[β, rhs]]
          ys.foldrM (init := alt) fun y b => do
            return mkAppN (.const `_case.bind []) #[← Meta.inferType y, α, β, ← Meta.mkLambdaFVars #[y] b]
        alts := alts.push alt
      let some last := alts.back? | throwError "no alternative"
      let all := alts.pop.foldr (init := last) fun a b => mkAppN (.const `_case.or []) #[α, β, a, b]
      return .visit (mkAppN (mkAppN (.const `_case.of []) #[α, β, tuple (app.discrs.toList.zip types.toList), all]) app.remaining)
    catch _ => return .continue)

/-! ## Functions given as arguments

In `map (fun x => x.2) o`, what `x` is depends on `o`. Lean waits: it reads such a
function last. The checker reads from left to right. So where a statement gives a
constant a `fun`, that argument is put last, on both sides, and the constant is written
with a name of its own and its type in that order. Nothing else is changed. -/

/-- For each constant that some term gives a `fun`: the order of its arguments, and its
type in that order. -/
def lates (es : Array Expr) : MetaM (Std.HashMap Name (Array Nat × Expr)) := do
  let mut out := {}
  let mut seen : Std.HashSet Name := {}
  for e in es do
    let found ← IO.mkRef (#[] : Array Name)
    e.forEach' fun s => do
      if let .const c _ := s.getAppFn then
        if s.getAppArgs.any (·.consumeMData.isLambda) then found.modify (·.push c)
      return true
    for c in ← found.get do
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := (← getEnv).find? c | continue
      let r ← Meta.forallTelescope ci.type fun xs body => do
        let mut late := #[]
        for x in xs, j in [0:xs.size] do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isExplicit && d.type.isForall && !d.type.getForallBody.isSort && !body.containsFVar x.fvarId! then
            let mut free := true
            for y in xs.extract (j + 1) xs.size do
              if (← Meta.inferType y).containsFVar x.fvarId! then free := false
            if free then late := late.push j
        let early := (Array.range xs.size).filter fun j => !late.contains j
        let order := early ++ late
        if order == Array.range xs.size then return none
        return some (order, ← Meta.mkForallFVars (order.map (xs[·]!)) body)
      if let some r := r then out := out.insert c r
  return out

/-- The term with those arguments last. -/
partial def reorder (m : Std.HashMap Name (Array Nat × Expr)) (e : Expr) : Expr :=
  match e with
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs.map (reorder m)
    match f with
    | .const c us => match m[c]? with
      | some (order, _) =>
        if as.size < order.size then mkAppN f as
        else mkAppN (.const (c ++ `_last) us) (order.map (as[·]!) ++ as.extract order.size as.size)
      | none => mkAppN f as
    | _ => mkAppN (reorder m f) as
  | .lam n d b i => .lam n (reorder m d) (reorder m b) i
  | .forallE n d b i => .forallE n (reorder m d) (reorder m b) i
  | .letE n d v b x => .letE n (reorder m d) (reorder m v) (reorder m b) x
  | .mdata _ e => reorder m e
  | .proj s i e => .proj s i (reorder m e)
  | e => e

/-! ## Reading the blocks -/

/-- A part printed and read back, every reading with its skeletons. -/
def formula (p : Part) : RenderIn MetaM Formula := Host.isolated <| withPart p fun e => do
  let (doc, some rd) ← renderTop e | Host.fail "a formula is not read back: validation is off"
  let stmt ← Host.instantiate (← normalise e)
  let sort ← Host.inferType stmt
  return { tex := doc.render 100000, scope := (← read).scope, stmt, sort, atoms := rd.atoms }

/-- A statement as its notation reads it, unless that would leave out a variable or an
assumption. -/
def asRead (e : Expr) : RenderIn MetaM Expr := do
  let e' ← normalise e
  return if e'.getForallBinderNames.length == e.getForallBinderNames.length then e' else e

/-- A theorem's block in words; for what is no theorem, its formulas alone. -/
def proseBlock (c : ConstantInfo) (opts : Array (String × String)) : RenderIn MetaM (List Block × List Formula) := do
  let unfold := opts.any (·.1 == "unfold")
  match ← proseParts c (opts.any (· == ("items", "list"))) unfold with
  | .define d =>
    let fs ← IO.mkRef []
    discard <| d.mapM fun p => do let f ← formula p; fs.modify (f :: ·)
    return ([], (← fs.get).reverse)
  | .statement s =>
    let c ← if unfold then unfoldConst c else pure c
    let vars ← s.vars.mapM fun g => do
      return (← g.names.mapM formula, ← match g.kind with | .ofType t => some <$> formula t | _ => pure none)
    let hyps ← s.hyps.mapM (formula ·.formula)
    return ([{ kind := "prose", name := c.name, stmt := ← asRead c.type, vars, hyps, concl := ← s.concl.mapM formula }], [])

/-- What the letters of the conventions say in a rule: for each variable that one of
them names, its place and what is said of it; and the places of the premises, those that
are left out first (`Views.ruleParts`). -/
def letters (type : Expr) : RenderIn MetaM (List (Nat × Expr) × List Nat) := do
  let parts ← Gather.statement (m := RenderIn MetaM) (fun ctx t => do propOracle (← ctxEnv) ctx t) type
  go parts.binders.toList #[] #[] #[] []
where
  go (bs : List Gather.Binder) (xs : Array Expr) (hid seen : Array Nat) (said : List (Nat × Expr)) :
      RenderIn MetaM (List (Nat × Expr) × List Nat) := do
    match bs with
    | [] => return (said.reverse, (hid ++ seen).toList)
    | b :: rest =>
      let t := b.type.instantiateRev xs
      withBinder b.name b.bi t fun x => do
        unless b.bi.isExplicit && b.role == .hyp do return ← go rest (xs.push x) hid seen said
        let mut hidden := false
        let mut said := said
        for cv in (← read).conventions do
          if let some ms ← (cv.pat.matchExpr (← matchHost) t : MetaM _) then
            hidden := true
            if let some (v, _) := cv.metavar then
              if let some (_, .fvar f) := ms.find? (·.1 == v) then
                if let some i := xs.findIdx? (· == .fvar f) then said := (i, t.abstract #[.fvar f]) :: said
        go rest (xs.push x) (if hidden then hid.push xs.size else hid) (if hidden then seen else seen.push xs.size) said

/-- A rule's block. -/
def ruleBlock (c : ConstantInfo) : RenderIn MetaM Block := do
  let r ← ruleParts c none
  let (said, order) ← letters c.type
  return { kind := "rule", name := c.name, stmt := ← asRead c.type, hyps := ← r.premises.mapM formula,
           concl := .formula (← formula r.concl), said, order }

/-- The rows of definitions, each a block, but for a row that is no equation. -/
def clauseBlocks (decls : Array Name) (incl excl : Array String) : RenderIn MetaM (List Block × List Formula) := do
  let mut bs := #[]
  let mut fs := #[]
  for d in decls do
    let some es ← Host.eqnTypes? d | continue
    for e in es do
      let b := eqnBody e
      unless !b.isAppOfArity ``Eq 3 || selectEqn b.appFn!.appArg! incl excl do continue
      let eqn ← nameEqnBinders (restoreEqnNames e) d
      match ← equationParts eqn with
      | (l, some r) =>
        bs := bs.push { kind := "clause", name := d, stmt := ← asRead eqn, concl := .iff (← formula l) (← formula r) }
      | (l, none) => fs := fs.push (← formula l)
  return (bs.toList, fs.toList)

/-- What a view shows of a statement: its blocks, and the formulas of what is not
compared as a block. `none` for a view whose text is not read back. -/
def viewBlocks (env : Environment) (c : Option ConstantInfo) (g : Option RuleGroup) (ds : Option (Array Name))
    (spec : ViewSpec) : RenderIn MetaM (Option (List Block × List Formula)) := do
  let incl := spec.opt "include"
  let excl := spec.opt "exclude"
  let rules (ctors : Array Name) := do
    let cs := (selectCtors ctors incl excl).filterMap env.find?
    return some (← cs.toList.mapM ruleBlock, [])
  match c, ds, g, spec.base with
  | some c, _, _, "prose" => some <$> proseBlock c spec.opts
  | some c, _, _, "math" =>
    let fs ← IO.mkRef []
    discard <| (← mathPartsWith c spec.opts).mapM fun p => do let f ← formula p; fs.modify (f :: ·)
    return some ([], (← fs.get).reverse)
  | some c, _, _, "rules" => rules (match c with | .inductInfo i => i.ctors.toArray | .ctorInfo _ => #[c.name] | _ => #[])
  | none, _, some g, "rules" => rules g.ctors
  | some c, _, _, "clauses" => some <$> clauseBlocks #[c.name] incl excl
  | none, some ds, _, "clauses" => some <$> clauseBlocks ds incl excl
  | _, _, _, "grammar" =>
    let some tys := (match c with | some c => if spec.opts.any (·.1 == "display") then some #[c.name] else none | none => ds)
      | return none
    let fs ← IO.mkRef []
    for p in ← displayGrammarParts tys incl excl do
      discard <| p.mapM fun q => do let f ← formula q; fs.modify (f :: ·)
    return some ([], (← fs.get).reverse)
  | _, _, _, _ => return none

/-- The text of a view that has blocks, as the bundle has it. -/
def viewText (env : Environment) (c : Option ConstantInfo) (g : Option RuleGroup) (ds : Option (Array Name))
    (spec : ViewSpec) : RenderIn MetaM String := do
  let incl := spec.opt "include"
  let excl := spec.opt "exclude"
  let rules (ctors : Array Name) := rulesView ((selectCtors ctors incl excl).filter env.contains)
  match c, ds, g, spec.base with
  | some c, _, _, "prose" => proseView c 100000 spec.opts
  | some c, _, _, "rules" => rules (match c with | .inductInfo i => i.ctors.toArray | .ctorInfo _ => #[c.name] | _ => #[])
  | none, _, some g, "rules" => rules g.ctors
  | some c, _, _, "clauses" => clausesView #[c.name] spec.types incl excl
  | none, some ds, _, "clauses" => clausesView ds spec.types incl excl
  | _, _, _, _ => return ""

/-! ## The notation

What a reader is told: the productions of the notation, and for each what it stands for,
as a term with holes for what it does not show. The checker reads the page's TeX by these
(`Completion/Page.lean`), and not by what is found here. -/

/-- The notation that a view is printed in. -/
structure Notation where
  /-- what tells it from another: the variant and the forms it writes -/
  key : String := ""
  /-- its rules -/
  rules : Array NotationRule := #[]
  /-- its productions -/
  prods : Array Validate.Prod := #[]
  /-- the texts that stand for something else by definition -/
  synonyms : Array (NotationRule × Validate.Reading) := #[]
  deriving Inhabited

/-- The notation of a context. -/
def notationOf (ctx : Render.Ctx MetaM) : Notation :=
  let rules := ctx.rules.filter fun r => r.variant.isNone || r.variant == ctx.variant
  { key := s!"{ctx.variant.getD "-"} {ctx.callVars} {ctx.subscriptVars} {ctx.casesMatch} {ctx.listLiterals}", rules
    prods := rules.filterMap Validate.ofRule ++ Validate.builtins ctx.callVars ctx.subscriptVars ctx.casesMatch ctx.listLiterals
    synonyms := ctx.synonymTemplates }

/-- A text as one word of a line. -/
def word (s : String) : String :=
  if s.isEmpty then "␀" else ((s.replace " " "␣").replace "\n" "⏎").replace "|" "¦"

/-- A symbol of a production, in words. -/
partial def symWords : Validate.Sym → String
  | .tok t => s!"t {word t}"
  | .hole s p => s!"h {word s} {p}"
  | .var => "v"
  | .list es ss m => s!"l {es.length} {" ".intercalate (es.map symWords)} {ss.length} {" ".intercalate (ss.map word)} {m}"

/-- A production, in words. -/
def prodWords (p : Validate.Prod) : String :=
  let order := match p.order with | some o => s!"{o.size} {" ".intercalate (o.toList.map toString)}" | none => "-"
  s!"{if p.coercion then 1 else 0} {if p.chain then 1 else 0} {p.prec} {word p.name} {word p.sort} {order} {p.syms.length} {" ".intercalate (p.syms.map symWords)}"

/-- A reading, in words. -/
partial def readingWords : Validate.Reading → String
  | .node n ks => s!"{word n} {ks.length} {" ".intercalate (ks.map readingWords)}"

/-- The variables that a pattern binds around each of its variables. -/
partial def around (p : Pat) (bs : List Name := []) : List (Name × List Name) :=
  match p with
  | .var n => [(n, bs)]
  | .app _ args => args.toList.flatMap (around · bs)
  | .constrained p _ => around p bs
  | .lam x b => around b (bs ++ [x])
  | .pi x d b => around d bs ++ around b (bs ++ [x])
  | .arrow d c => around d bs ++ around c bs
  | _ => []

/-- What a rule stands for: a line, or none where the pattern gives no one term. A
variable under a binder of the pattern is applied to what is bound. -/
def ruleWords (env : Environment) (r : NotationRule) (i : Nat) : D (Option String) := do
  let vars := Denote.shownVars r
  let binders := r.pat.binderVars
  let under := around r.pat
  let local_ (v : Name) : Expr := .fvar ⟨.num (.num `_kid i) (vars.size + (binders.idxOf v))⟩
  let scopeOf (v : Name) : List Name := ((under.lookup v).getD []).filter vars.contains
  let bs : Array (Name × Expr) := vars.mapIdx fun k v =>
    (v, if binders.contains v then local_ v else mkAppN (.fvar ⟨.num (.num `_kid i) k⟩) ((scopeOf v).map local_).toArray)
  let inputs : Skeleton.Inputs := { env := { find? := fun n => env.find? n }, rules := #[], atoms := #[] }
  let build : Skeleton.M Expr := do
    Skeleton.ofPat r.pat ((← Skeleton.hiddenBindingsF Skeleton.maxFuel r) ++ bs)
  let [(e, _)] := build inputs {} | return none
  let kind := if r.flatten then (if r.pat.binder?.isSome then "fold" else "chain") else "plain"
  let mut out := s!"{word r.pat.shape} {kind} {if r.synonym then 1 else 0} {vars.size}"
  for v in vars, k in [0:vars.size] do
    if binders.contains v then out := out ++ " b" else
      let _ ← term env #[] (.fvar ⟨.num (.num `_kid i) k⟩)
      let id := ((← get).free[(⟨.num (.num `_kid i) k⟩ : FVarId)]?).getD 0
      let ys := scopeOf v
      out := out ++ s!" e {id} {ys.length} {" ".intercalate (ys.map fun y => toString (vars.idxOf y))}"
  return some s!"{out} {← term env #[] e}"

/-- For each constant, which of its arguments a page writes: `e`, or `i` for one that is
implicit, an instance, or a proof. -/
def shownArgs (c : ConstantInfo) : MetaM String :=
  Meta.withReducible <| Meta.forallTelescopeReducing c.type fun xs _ => do
    let ks ← xs.toList.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return if d.binderInfo.isExplicit && !(← Meta.isProp d.type) then "e" else "i"
    return String.join ks

/-! ## Writing it -/

/-- What was read of a document: for each view of each key, its blocks and formulas. -/
structure Shown where
  /-- the key and the view -/
  source : String
  /-- the blocks -/
  blocks : List Block
  /-- the formulas of the blocks, and those besides -/
  formulas : List Formula
  /-- the notation that it is in -/
  notn : Notation := {}
  /-- the view's text, where it has blocks -/
  text : String := ""
  deriving Inhabited

/-- The formulas of a conclusion. -/
def conclFormulas : Layout.Concl Formula → List Formula
  | .formula f => [f]
  | .conjuncts fs _ => fs
  | .iff l r => [l, r]
  | .exists_ w c => w :: conclFormulas c

/-- The formulas of a block. -/
def Block.formulas (b : Block) : List Formula :=
  b.vars.flatMap (fun (ns, t) => ns ++ t.toList) ++ b.hyps ++ conclFormulas b.concl

/-- Write the blocks and the formulas, and the tables that they need. -/
def write (env : Environment) (coe : NameMap (Nat × Nat)) (shown : Array Shown) : IO (Array String) := do
  let meta' {α : Type} (x : MetaM α) : IO α := do
    let (r, _) ← (x.run' {}).toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
    return r
  let formulas := shown.toList.flatMap fun s => s.formulas.map (s.source, ·)
  let keys := (shown.map (·.notn.key)).toList.eraseDups
  let notnOf (source : String) : Nat := (shown.find? (·.source == source)).elim 0 fun s => keys.idxOf s.notn.key
  -- what the leaves of a formula stand for, its variables `xs` taken for `vars`
  let letters (atoms : Array Atom) (xs : Array FVarId) (vars : Array Expr) : D (Array String) := do
    let to (e : Expr) : Expr := (e.abstract (xs.map .fvar)).instantiateRev vars
    let mut out : Array String := #[]
    for (x, v) in xs.zip vars do
      for a in atoms do
        if a.fvar == some x then
          let _ ← term env #[] v
          let l := s!"n {word a.tex} {word a.sort} {((← get).free[v.fvarId!]?).getD 0}"
          unless out.contains l do out := out.push l
    for a in atoms do
      let l ← match a.fvar, a.expr with
        | some x, _ => pure (if xs.contains x then none else some s!"b {word a.tex}")
        | none, some e => if e.hasFVar then some <$> (return s!"o {word a.tex} {word a.sort} {← term env #[] (to e)}") else pure none
        | none, none => pure (if a.isVar then some s!"b {word a.tex}" else none)
      if let some l := l then unless out.contains l do out := out.push l
    return out
  let blocks := shown.toList.flatMap fun s => s.blocks.map (s.source, ·)
  let fstmts ← formulas.mapM fun (_, f) => meta' (cases f.stmt)
  let bstmts ← blocks.mapM fun (_, b) => meta' (cases b.stmt)
  let last ← meta' (lates (fstmts ++ bstmts).toArray)
  let last := coe.toList.foldl (fun m (c, _) => m.erase c) last
  let act : D Unit := do
    -- the notation, but for what no formula has the signs of
    let mut told := #[]
    let used := shown.flatMap fun s => s.formulas.toArray.map fun f => Validate.tokenize f.tex
    for key in keys do
      let some s := shown.find? (·.notn.key == key) | continue
      let prods := s.notn.prods.filter fun p => used.any (Validate.present · p)
      let synonyms := s.notn.synonyms
      let names := prods.map (·.name) ++ synonyms.map (·.1.pat.shape)
      told := told.push s!"G {word key}"
      for p in prods do told := told.push s!"P {prodWords p}"
      for r in s.notn.rules, i in [0:s.notn.rules.size] do
        unless names.contains r.pat.shape do continue
        match ← ruleWords env r (100000 * told.size + i) with
        | some l => told := told.push s!"R {l}"
        | none => told := told.push s!"R {word r.pat.shape} none 0 0 0"
      for (r, t) in synonyms do
        let vs := Denote.shownVars r
        told := told.push s!"Y {word r.pat.shape} {vs.size} {" ".intercalate (vs.toList.map fun v => word s!"?{v}")} {readingWords t}"
    -- a constructor in a pattern has a name of its own
    if shown.any fun s => s.notn.prods.any (·.name == "case") then
      for (n, _) in (← get).names.toList do
        if env.find? n matches some (.ctorInfo _) then discard <| name (n ++ `_pat)
    let mut closed : Std.HashSet String := {}
    for (_, f) in formulas do
      for a in f.atoms do
        if let some e := a.expr then
          unless a.isVar || e.hasFVar || e.hasMVar || e.hasLooseBVars do
            let l := s!"O {word a.tex} {word a.sort} {← term env #[] e}"
            unless closed.contains l do
              closed := closed.insert l
              told := told.push l
    let mut fs := #[]
    let mut ds : Std.HashSet (Expr × Expr) := {}
    for ((source, f), stmt) in formulas.zip fstmts do
      let s ← term env #[] (reorder last stmt)
      ds ← chosen env coe stmt ds
      let τ ← term env #[] f.sort
      let mut scope := ""
      for (x, _, t) in f.scope do
        let _ ← term env #[] (.fvar x)
        scope := scope ++ s!" {(← get).free[x]!} {← term env #[] t}"
      let ls ← letters f.atoms (f.scope.map (·.1)) (f.scope.map fun (x, _) => .fvar x)
      fs := fs.push s!"F {notnOf source} {τ} {s} {f.scope.size}{scope} {ls.size} {" ".intercalate ls.toList} | {source} | {f.tex.replace "\n" " "}"
    let mut bs := #[]
    let mut texts : Std.HashMap String String := shown.foldl (fun m s => m.insert s.source s.text) {}
    for (((source, b), stmt), k) in (blocks.zip bstmts).zipIdx do
      -- the variables of the block, by position
      let var (j : Nat) : Expr := .fvar ⟨.num (.num `_block k) j⟩
      let ids ← (List.range b.stmt.getForallBinderNames.length).mapM fun j => do
        let _ ← term env #[] (var j)
        return toString ((← get).free[(var j).fvarId!]!)
      let s ← term env #[] ((if b.kind == "clause" then asRow else id) (reorder last stmt))
      let mut ls : Array String := #[]
      for f in b.formulas do
        for l in ← letters f.atoms (f.scope.map (·.1)) ((Array.range f.scope.size).map var) do
          unless ls.contains l do ls := ls.push l
      let mut out := s!"B {b.kind} {s} {notnOf source} {ids.length} {" ".intercalate ids} {b.said.length}"
      for (j, p) in b.said do out := out ++ s!" {← term env #[] (reorder last (p.instantiate1 (var j)))}"
      out := out ++ s!" {b.order.length} {" ".intercalate (b.order.filterMap (ids[·]?))} {ls.size} {" ".intercalate ls.toList} | {source} | {b.name}"
      if texts.contains source then bs := bs.push s!"X {word source} {b.kind} | {(texts[source]?.getD "").replace "\n" "␤"}"
      texts := texts.erase source
      bs := bs.push out
      ds ← chosen env coe stmt ds
    for n in [``Membership.mem, ``List.nil, ``List.cons, ``Prod.mk] ++ caseTypes.map (·.1) do discard <| name n
    let words ← [``Nat, ``String, ``CoeFun, ``OfNat.ofNat, ``instOfNatNat, ``OfNat, ``And, ``Iff, ``Exists, ``False,
      `_case.row, `_case.gives, `_level, `_level.zero, `_level.succ].mapM name
    let mut vs := #[]
    for (g, a) in ds.toList ++ (← neighbours env (← get).types ds.toList) do vs := vs.push s!"D {← term env #[] g} {← term env #[] a}"
    for (n, (num, k)) in coe.toList do
      if (env.find? n).isSome then
        let lv := (lparamsOf env n).length
        vs := vs.push s!"V {← name n} {lv + num} {lv + k}"
    constants env last
    for v in vs do emit v
    -- what a page writes of each constant's arguments, and patterns' constructors
    let names := (← get).names.toList
    for (n, i) in names do
      if let some ci := env.find? n then
        emit s!"A {i} {word (String.join (ci.levelParams.map fun _ => "i") ++ (← meta' (shownArgs ci)))}"
      if let .str c "_pat" := n then if let some j := (← get).names[c]? then emit s!"E {j} {i}"
    for (c, (order, _)) in last.toList do
      if let (some i, some j) := ((← get).names[c]?, (← get).names[c ++ `_last]?) then
        -- the levels come first, in either order
        let lv := (lparamsOf env c).length
        let order := (List.range lv) ++ order.toList.map (· + lv)
        emit s!"L {i} {j} {order.length} {" ".intercalate (order.map toString)}"
    for l in told do emit l
    emit s!"S {(← get).next} {" ".intercalate (words.map toString)}"
    for f in fs do emit f
    for b in bs do emit b
  let (_, st) ← act.run {}
  return st.out

/-- Read every requested view that is read back, as the checker takes it, and write
FILE. What cannot be read is said, and left out: the answer is what was read, and what
was not. -/
def run (env : Environment) (root : System.FilePath) (s : Settings) (reqs : Array Request) (file : String) :
    IO (Nat × Array String) := do
  let options := Lean.maxHeartbeats.set ({} : Options) s.maxHeartbeats
  let coreCtx : Core.Context := { fileName := "<imprimatur>", fileMap := default, maxHeartbeats := s.maxHeartbeats * 1000, options }
  let mut shown := #[]
  let mut failed := #[]
  let coe ← IO.mkRef ({} : NameMap (Nat × Nat))
  let notn ← IO.mkRef ({} : Notation)
  let text ← IO.mkRef ""
  for r in reqs do
    let entry := (projectEntries env).find? (·.1 == r.key)
    let extra := (entry.map (·.2.2)).getD #[]
    let ds := ((projectDisplays env).find? (·.1 == r.key)).map (·.2)
    let c := match entry, ds with
      | some (_, d, _), _ => env.find? d
      | none, some _ => none
      | none, none => env.find? (toName r.key)
    let g := (projectGroups env).find? (·.title == r.key)
    for v in r.views do
      let spec := parseViewSpec v
      if (projectViews env).any (·.1 == spec.base) then continue
      let spec := { spec with opts := spec.opts ++ extra.filter (fun (o : String × String) => o.1 != "names") }
      let act : MetaM (Option (List Block × List Formula)) := do
        for ns in s.openScoped do activateScoped ns
        let ctx ← renderCtx s spec.variant (← IO.mkRef #[]) r.key root
        coe.set (Skeleton.coercionTable env ctx.rules)
        let ctx ← validatingCtx { ctx with view := v, problems := some (Render.Cell.ofRef (← IO.mkRef #[])) }
        notn.set (notationOf ctx)
        let shown ← (viewBlocks env c g ds spec).run ctx
        if shown.any (!·.1.isEmpty) then text.set (← (viewText env c g ds spec).run ctx)
        return shown
      let source := s!"{r.key}/{v}"
      match ← ((act.run' {} {}).toIO coreCtx { env }).toBaseIO with
      | .ok (some (bs, fs), _) => shown := shown.push { source, blocks := bs, formulas := bs.flatMap (·.formulas) ++ fs, notn := ← notn.get, text := ← text.get }
      | .ok (none, _) => pure ()
      | .error e => failed := failed.push s!"{source}: {e}"
  IO.FS.writeFile file ("\n".intercalate (← write env (← coe.get) shown).toList ++ "\n")
  return ((shown.map (·.blocks.length)).foldl (· + ·) 0, failed)

end Imprimatur.Completion
