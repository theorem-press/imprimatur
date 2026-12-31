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
tables by which the holes are filled. The checker then finds the least completion of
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
  /-- the skeletons of its readings -/
  readings : List Expr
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

/-- The occurrences of the variables `xs` in `e`, from left to right: the first is the
first of them, and so on. -/
partial def apart (xs : List Expr) (e : Expr) : Expr := (go e xs).1
where
  go (e : Expr) (left : List Expr) : Expr × List Expr :=
    if xs.contains e then match left with
      | x :: left => (x, left)
      | [] => (e, [])
    else match e with
      | .app f a => let (f, l) := go f left; let (a, l) := go a l; (.app f a, l)
      | .lam n d b i => let (d, l) := go d left; let (b, l) := go b l; (.lam n d b i, l)
      | .forallE n d b i => let (d, l) := go d left; let (b, l) := go b l; (.forallE n d b i, l)
      | .mdata _ e => go e left
      | _ => (e, left)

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

/-- A term; `ctx` holds the binders' types, for telling proofs. -/
partial def term (env : Environment) (ctx : Array Expr) (e : Expr) : D Nat := do
  let key := (e, !ctx.isEmpty && e.hasLooseBVars)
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
    | .sort _ => row "s"
    | .const c _ => do row s!"c {← name c}"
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

/-- Describe every constant that is spoken of: its type, its value if it is a type, and
what the checker is told of it besides. -/
def constants (env : Environment) (last : Std.HashMap Name (Array Nat × Expr)) : D Unit := do
  let mut i := 0
  repeat
    let some n := (← get).queue[i]? | break
    i := i + 1
    if let some t := caseTypes.lookup n then
      if n == `_case.of || n == `_case.alt || n == `_case.row then emit s!"Q {(← get).names[n]!}"
      emit s!"K {(← get).names[n]!} {← term env #[] t} - 1"
      continue
    if let .str c "_pat" := n then if let some ci := env.find? c then
      emit s!"Q {(← get).names[n]!}"
      emit s!"K {(← get).names[n]!} {← term env #[] ci.type} - 1"
      continue
    if let .str c "_last" := n then if let some (_, t) := last[c]? then
      emit s!"K {(← get).names[n]!} {← term env #[] t} - 0"
      continue
    let some ci := env.find? n | continue
    -- a class, or what abbreviates one: an assumption of it is an instance
    let cls := isClass env n || match ci with
      | .defnInfo d => settled env (.const n (d.levelParams.map .param)) ||
          (match concl (bodyOf d.value) with | e => e.getAppFn.constName?.any (isClass env))
      | _ => false
    if cls then emit s!"M {(← get).names[n]!}"
    let t ← term env #[] ci.type
    let v ← match ci with
      | .defnInfo d => if (concl d.type).isSort || holdsType env (concl d.type) then toString <$> term env #[] d.value else pure "-"
      | _ => pure "-"
    -- a type former, or one of several constructors of data: equal to no other
    let r := match ci with
      | .inductInfo _ | .quotInfo _ => "1"
      | .ctorInfo c => match env.find? c.induct with
        | some (.inductInfo i) => if i.ctors.length > 1 && !(concl i.type).isProp then "1" else "0"
        | _ => "0"
      | _ => "0"
    if let .ctorInfo c := ci then
      if isStructure env c.induct then emit s!"C {(← get).names[n]!} {c.numParams}"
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
    let mut cs : Array Name := #[]
    let found ← IO.mkRef #[]
    e.forEach' fun s => do
      if let .const c _ := s.getAppFn then
        if s.getAppArgs.any (·.consumeMData.isLambda) then found.modify (·.push c)
      return true
    cs ← found.get
    for c in cs do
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
  let ctx ← read
  let (doc, some rd) ← renderTop e | Host.fail "a formula is not read back: validation is off"
  let stmt ← Host.instantiate (← normalise e)
  let rules := ctx.rules.filter fun r => r.variant.isNone || r.variant == ctx.variant
  let inputs : Skeleton.Inputs := { env := ← ctxEnv, rules, atoms := rd.atoms, forms := true }
  let sort ← Host.inferType stmt
  -- a text that is ill typed as it reads means what the notation's synonyms say it means
  -- (`v ∈ Val` for `IsValue v`); so then it is given both ways (`Render.readFormula`)
  let mut readings := []
  for r in rd.rs do
    let typed ← match ← Host.denote rules rd.atoms r (some sort) with
      | .ok d => Host.wellTyped d.term d.insts (some sort)
      | .error _ => pure false
    let rs := if typed then [r] else [r, Synonyms.rewriteSynonyms ctx.synonymTemplates r].eraseDups
    readings := readings ++ rs.flatMap (Skeleton.candidates inputs)
  return { tex := doc.render 100000, scope := ctx.scope, stmt, sort, readings }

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

/-! ## Writing it -/

/-- What was read of a document: for each view of each key, its blocks and formulas. -/
structure Shown where
  /-- the key and the view -/
  source : String
  /-- the blocks -/
  blocks : List Block
  /-- the formulas of the blocks, and those besides -/
  formulas : List Formula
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
  let blocks := shown.toList.flatMap fun s => s.blocks.map (s.source, ·)
  let fstmts ← formulas.mapM fun (_, f) => meta' (cases f.stmt)
  let bstmts ← blocks.mapM fun (_, b) => meta' (cases b.stmt)
  let last ← meta' (lates (fstmts ++ bstmts).toArray)
  let last := coe.toList.foldl (fun m (c, _) => m.erase c) last
  -- variables that nothing uses all print as `_`: each `_` is one of its own
  let skeletons (f : Formula) (vars : Array Expr) : List Expr :=
    let xs := f.scope.map fun (x, _) => Expr.fvar x
    let blanks := (List.range f.scope.size).filter fun j => (f.scope[j]?.map (·.2.1)) == some `_
    let to (e : Expr) : Expr :=
      let e := (e.abstract xs).instantiateRev vars
      if blanks.length < 2 then e else apart (blanks.filterMap (vars[·]?)) e
    (f.readings.map to).eraseDups
  let act : D Unit := do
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
      let es ← (skeletons f (f.scope.map fun (x, _) => .fvar x)).mapM fun e => term env #[] (reorder last e)
      fs := fs.push s!"F {τ} {s} {es.length} {" ".intercalate (es.map toString)}{scope} | {source}: {f.tex.replace "\n" " "}"
    let mut bs := #[]
    for (((source, b), stmt), k) in (blocks.zip bstmts).zipIdx do
      -- the variables of the block, by position
      let var (j : Nat) : Expr := .fvar ⟨.num (.num `_block k) j⟩
      let piece (f : Formula) : D String := do
        let ts ← (skeletons f ((Array.range f.scope.size).map var)).mapM fun e => term env #[] (reorder last e)
        return s!"{ts.length} {" ".intercalate (ts.map toString)}"
      let rec concl : Layout.Concl Formula → D String
        | .formula p => do return s!"F {← piece p}"
        | .conjuncts ps _ => do return s!"J {ps.length} {" ".intercalate (← ps.mapM piece)}"
        | .iff p q => do return s!"I {← piece p} {← piece q}"
        | .exists_ w c => do return s!"E {← piece w} {← concl c}"
      let ids ← (List.range b.stmt.getForallBinderNames.length).mapM fun j => do
        let _ ← term env #[] (var j)
        return toString ((← get).free[(var j).fvarId!]!)
      let s ← term env #[] ((if b.kind == "clause" then asRow else id) (reorder last stmt))
      let mut out := s!"B {b.kind} {s} {ids.length} {" ".intercalate ids} {b.vars.length}"
      for (ns, t) in b.vars do
        out := out ++ s!" {ns.length} {" ".intercalate (← ns.mapM piece)} {← match t with | some t => (s!"T {·}") <$> piece t | none => pure "S"}"
      out := out ++ s!" {b.hyps.length} {" ".intercalate (← b.hyps.mapM piece)} {← concl b.concl} {b.said.length}"
      for (j, p) in b.said do out := out ++ s!" {← term env #[] (reorder last (p.instantiate1 (var j)))}"
      out := out ++ s!" {b.order.length} {" ".intercalate (b.order.filterMap (ids[·]?))} | {source}: {b.name}"
      bs := bs.push out
      ds ← chosen env coe stmt ds
    let words ← [``Nat, ``String, ``CoeFun, ``OfNat.ofNat, ``instOfNatNat, ``OfNat, ``And, ``Iff, ``Exists, ``False,
      `_case.row, `_case.gives].mapM name
    let mut vs := #[]
    for (g, a) in ds.toList ++ (← neighbours env (← get).types ds.toList) do vs := vs.push s!"D {← term env #[] g} {← term env #[] a}"
    for (n, (num, k)) in coe.toList do
      if (env.find? n).isSome then vs := vs.push s!"V {← name n} {num} {k}"
    constants env last
    for v in vs do emit v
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
        (viewBlocks env c g ds spec).run ctx
      let source := s!"{r.key}/{v}"
      match ← ((act.run' {} {}).toIO coreCtx { env }).toBaseIO with
      | .ok (some (bs, fs), _) => shown := shown.push { source, blocks := bs, formulas := bs.flatMap (·.formulas) ++ fs }
      | .ok (none, _) => pure ()
      | .error e => failed := failed.push s!"{source}: {e}"
  IO.FS.writeFile file ("\n".intercalate (← write env (← coe.get) shown).toList ++ "\n")
  return ((shown.map (·.blocks.length)).foldl (· + ·) 0, failed)

end Imprimatur.Completion
