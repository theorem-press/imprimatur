/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImprimaturBundle.ReadBack
import ImprimaturBundle.Layout
import Completion.Block

/-!
# Reading the page

The TeX of a formula, read by the published notation: the parser
(`ImprimaturBundle.ReadBack`, which `splice/SpliceModel` proves to miss no reading) gives
the trees, and this module what each tree stands for. A production of the notation has a
*meaning*, a term with a place for each part that the page shows, and holes for what it
hides; what a formula stands for is its parts' meanings put together.

It is given no sorts of the variables and no type of the whole. So it may find more
readings than a reader who knows them would, and typing decides among them.
-/

namespace Completion

open Std (HashMap)
open Imprimatur.Validate (Prod Sym)

/-- A tree that the parser finds. -/
abbrev Tree := Imprimatur.Validate.Reading

/-- A part that a production shows. -/
inductive Part where
  /-- the name of a variable that it binds -/
  | binder
  /-- a term: the variable that stands for it in the meaning, which is applied there to
  the variables that these parts bind -/
  | term (place : Nat) (under : List Nat)
deriving Repr, Inhabited

/-- How a production's parts are put together. -/
inductive Shape where
  /-- each in its place -/
  | plain
  /-- a chain: two at a time, from the left or from the right -/
  | chain
  /-- several binders, one inside another -/
  | fold
  /-- nothing that can be said -/
  | none
deriving DecidableEq, Repr, Inhabited

/-- What a production stands for. -/
structure Meaning where
  /-- how its parts are put together -/
  shape : Shape
  /-- whether it writes a constant as what it is by definition -/
  synonym : Bool
  /-- its parts -/
  parts : List Part
  /-- the term -/
  term : Term
deriving Repr, Inhabited

/-- What a reader is told of the notation. -/
structure Notn where
  /-- the productions -/
  prods : Array Prod := #[]
  /-- what each stands for, by name; several rules may share a name -/
  meanings : HashMap String (List Meaning) := {}
  /-- the texts that stand for something else by definition: its name, the variables in
  their order, and the tree of the text -/
  synonyms : List (String × List String × Tree) := []
deriving Inhabited

/-- What is known of constants, for reading. -/
structure Lexicon where
  /-- the constants, by name -/
  named : HashMap String Nat := {}
  /-- of a constant's arguments, in order, whether the page writes it -/
  shown : HashMap Nat (List Bool) := {}
  /-- a constructor's name in a pattern -/
  pattern : HashMap Nat Nat := {}
  /-- a constant that takes its arguments in another order: its name there, and the order -/
  last : HashMap Nat (Nat × List Nat) := {}
  /-- the constants that are written by their names, and the literals: what each text may
  stand for -/
  atoms : HashMap String (List Term) := {}
  /-- their productions, one for each text and sort -/
  signs : Array Prod := #[]
  /-- `OfNat.ofNat` -/
  ofNat : Nat := 0
  /-- how many universe levels a constant takes, before its other arguments -/
  levels : HashMap Nat Nat := {}
deriving Inhabited

/-- The lexicon with one text more, of this sort, and what it stands for. -/
def Lexicon.add (l : Lexicon) (text sort : String) (t : Term) : Lexicon :=
  let ts := (l.atoms[text]?).getD []
  let p := Imprimatur.Validate.atomProd text sort
  { l with atoms := if ts.contains t then l.atoms else l.atoms.insert text (ts ++ [t])
           signs := if l.signs.contains p then l.signs else l.signs.push p }

/-- What a formula's own letters stand for. -/
structure Letters where
  /-- its variables: a name, its sort, and the variable; `_` may be several -/
  vars : List (String × String × Nat) := []
  /-- the names that it binds -/
  bound : List String := []
  /-- text that is Lean's own, as one sign -/
  code : List (String × String × Term) := []
deriving Inhabited

/-! ## Trees to terms -/

/-- What the trees are read with. -/
structure Env where
  /-- the notation -/
  notn : Notn
  /-- the constants -/
  lex : Lexicon
  /-- the letters -/
  letters : Letters

/-- Reading: every way, with the next number for a hole or a variable. -/
def Rd (α : Type) := Env → Nat → List (α × Nat)

instance : Monad Rd where
  pure a := fun _ n => [(a, n)]
  bind x f := fun e n => (x e n).flatMap fun (a, n) => f a e n

namespace Rd

/-- No way. -/
def fail {α : Type} : Rd α := fun _ _ => []
/-- One of these. -/
def choose {α : Type} (xs : List α) : Rd α := fun _ n => xs.map (·, n)
/-- What it is read with. -/
def env : Rd Env := fun e n => [(e, n)]
/-- A new number. -/
def fresh : Rd Nat := fun _ n => [(n, n + 1)]
/-- A hole. -/
def hole : Rd Term := Term.hole <$> fresh
/-- A constant, by name. -/
def const (c : String) : Rd Term := do
  let some i := (← env).lex.named[c]? | fail
  return .const i

/-- A constant with a hole for each of its universe levels: no page writes one. -/
def leveled (c : Nat) : Rd Term := do
  let k := ((← env).lex.levels[c]?).getD 0
  return Term.apps (.const c) (← (List.range k).mapM fun _ => hole)

/-- A constant, by name, with a hole for each of its levels. -/
def named (c : String) : Rd Term := do
  let some i := (← env).lex.named[c]? | fail
  leveled i

end Rd

open Rd

/-- A term with its loose variables from `k` on raised by `n`. -/
def Term.raise (n : Nat) : Term → (k : Nat := 0) → Term
  | .var i, k => .var (if i < k then i else i + n)
  | .app f a, k => .app (f.raise n k) (a.raise n k)
  | .lam d b, k => .lam (d.raise n k) (b.raise n (k + 1))
  | .pi c d b, k => .pi c (d.raise n k) (b.raise n (k + 1))
  | .proj s i e, k => .proj s i (e.raise n k)
  | .asc t e, k => .asc (t.raise n k) (e.raise n k)
  | t, _ => t

/-- The term with each variable `x` of `σ` replaced, under `k` binders. -/
def Term.subst (σ : List (Nat × Term)) : Term → (k : Nat := 0) → Term
  | .free x, k => match σ.lookup x with | some t => t.raise k | none => .free x
  | .app f a, k => .app (f.subst σ k) (a.subst σ k)
  | .lam d b, k => .lam (d.subst σ k) (b.subst σ (k + 1))
  | .pi c d b, k => .pi c (d.subst σ k) (b.subst σ (k + 1))
  | .proj s i e, k => .proj s i (e.subst σ k)
  | .asc t e, k => .asc (t.subst σ k) (e.subst σ k)
  | t, _ => t

/-- Put the parts in their places: `ps` gives for a place its term, and the variables in
it that the meaning binds there, and applies the place to. -/
def Term.plug (ps : List (Nat × List Nat × Term)) (t : Term) : Term := go t []
where
  /-- `as` are the arguments that the term has. -/
  go : Term → List Term → Term
    | .app f a, as => go f (go a [] :: as)
    | .free x, as => match ps.lookup x with
      | some (ys, t) => Term.apps (t.subst (ys.zip as)) (as.drop ys.length)
      | none => Term.apps (.free x) as
    | .lam d b, as => Term.apps (.lam (go d []) (go b [])) as
    | .pi k d b, as => Term.apps (.pi k (go d []) (go b [])) as
    | .proj s i e, as => Term.apps (.proj s i (go e [])) as
    | .asc t e, as => Term.apps (.asc (go t []) (go e [])) as
    | t, as => Term.apps t as

/-- A meaning with its parts in place and holes of its own. -/
def instantiate (m : Meaning) (ps : List (Nat × List Nat × Term)) : Rd Term := fun _ n =>
  let hs := m.term.holes []
  let most := hs.foldl max 0
  let least := hs.foldl min most
  [((m.term.mapHoles fun i => .hole (n + (i - least))).plug ps, n + (most - least) + 1)]

/-- Apply a function to what the page shows, with a hole for each argument that the page
does not write. -/
def applyTo (shown : HashMap Nat (List Bool)) (f : Term) (as : List Term) : Rd Term :=
  let left := match f.head with
    | .const c => (shown[c]?.getD []).drop f.args.length
    | _ => []
  go left f as
where
  go : List Bool → Term → List Term → Rd Term
    | true :: left, f, a :: as => go left (.app f a) as
    | true :: _, f, [] => return f
    | false :: left, f, as => do go left (.app f (← hole)) as
    | [], f, as => return as.foldl .app f

/-- Terms side by side, as a tuple. -/
def tuple : List Term → Rd Term
  | [] => fail
  | [t] => return t
  | t :: ts => do return Term.apps (← named "Prod.mk") [← hole, ← hole, t, ← tuple ts]

/-- A case analysis of `d`. -/
def caseOf (d alts : Term) : Rd Term := do return Term.apps (← named "_case.of") [← hole, ← hole, d, alts]

/-- The names that a tree holds, each `_` made one of its own; what is no name of a
constant or of the notation is a variable. -/
def names : (fuel : Nat) → Tree → Rd (Tree × List (String × Nat))
  | 0, _ => fail
  | _ + 1, .node n [] => do
    let e ← env
    if e.lex.atoms.contains n || e.letters.code.any (·.1 == n) || e.notn.meanings.contains n then return (.node n [], [])
    let x ← fresh
    let n := if n == "\\_" then s!"_ {x}" else n
    return (.node n [], [(n, x)])
  | fuel + 1, .node n ks => do
    let ks ← ks.mapM (names fuel)
    return (.node n (ks.map (·.1)), ks.flatMap (·.2))

/-- What a tree stands for, where `bound` are the variables bound around it. -/
def meant : (fuel : Nat) → Tree → (bound : List (String × Nat)) → Rd Term
  | 0, _, _ => fail
  | fuel + 1, .node n [], bound => do
    let e ← env
    if let some x := bound.lookup n then return .free x
    if let some (_, x) := e.letters.vars.lookup n then return .free x
    if let some (_, t) := e.letters.code.lookup n then return t
    let ts := (e.lex.atoms[n]?).getD []
    if !ts.isEmpty then
      match ← choose ts with
      | .num k => return Term.apps (← leveled e.lex.ofNat) [← hole, .num k, ← hole]
      | t => match t.head with
        -- a constant at its levels, and no more: what else the page does not write is holes
        | .const c => if t.args.length = (e.lex.levels[c]?).getD 0 then return ← applyTo e.lex.shown t [] else return t
        | _ => return t
    rule fuel n [] bound
  | fuel + 1, .node n ks, bound => do
    let e ← env
    let close (x : Nat) (b : Term) := b.close x
    let here (t : Tree) := meant fuel t bound
    let under (v : String) (x : Nat) (t : Tree) := meant fuel t ((v, x) :: bound)
    match n, ks with
    | "app", f :: as => applyTo e.lex.shown (← here f) (← as.mapM here)
    | "implication", [a, b] | "function type", [a, b] => return .pi .plain (← here a) (← here b)
    | "∀", [.node v [], t, b] =>
      let t ← here t
      let x ← fresh
      return .pi .plain t (close x (← under v x b))
    | "bounded ∀", [.node v [], s, b] =>
      let s ← here s
      let x ← fresh
      let mem ← applyTo e.lex.shown (← named "Membership.mem") [s, .free x]
      return .pi .plain (← hole) (.pi .plain (close x mem) ((close x (← under v x b)).raise 1))
    | "∃", [.node v [], b] =>
      let x ← fresh
      applyTo e.lex.shown (← named "Exists") [.lam (← hole) (close x (← under v x b))]
    | "∃", [.node v [], t, b] =>
      let t ← here t
      let x ← fresh
      applyTo e.lex.shown (← named "Exists") [.lam t (close x (← under v x b))]
    | "bounded ∃", [.node v [], s, b] =>
      let s ← here s
      let x ← fresh
      let mem ← applyTo e.lex.shown (← named "Membership.mem") [s, .free x]
      let both := Term.apps (← named "And") [mem, ← under v x b]
      applyTo e.lex.shown (← named "Exists") [.lam (← hole) (close x both)]
    | "λ", [.node v [], b] =>
      let x ← fresh
      return .lam (← hole) (close x (← under v x b))
    | "λ", [.node v [], t, b] =>
      let t ← here t
      let x ← fresh
      return .lam t (close x (← under v x b))
    | "λ", [p, b] =>
      let x ← fresh
      return .lam (← hole) (close x (← caseOf (.free x) (← branch fuel [p] b bound)))
    | "case", ks =>
      -- the tree does not say how many terms are looked at
      let m ← choose <| (List.range ks.length).filter fun m => m > 0 && ks.length > m && (ks.length - m) % (m + 1) == 0
      let ds ← (ks.take m).mapM here
      let alts ← (List.range ((ks.length - m) / (m + 1))).mapM fun i => do
        let row := (ks.drop (m + i * (m + 1))).take (m + 1)
        let some b := row[m]? | fail
        branch fuel (row.take m) b bound
      let some l := alts.getLast? | fail
      caseOf (← tuple ds) (← alts.dropLast.foldrM (init := l) fun a b => do
        return Term.apps (← named "_case.or") [← hole, ← hole, a, b])
    | "λ", _ => hole
    | "ascription", [a, t] => do return .asc (← here t) (← here a)
    | "list", as => do
      let as ← as.mapM here
      let α ← hole
      let nil := Term.app (← named "List.nil") α
      let cons ← named "List.cons"
      return as.foldr (init := nil) fun a l => Term.apps cons [α, a, l]
    | n, ks => rule fuel n ks bound
where
  /-- A production of the notation. -/
  rule : (fuel : Nat) → String → List Tree → List (String × Nat) → Rd Term
    | 0, _, _, _ => fail
    | fuel + 1, n, ks, bound => do
      let e ← env
      let all := (e.notn.meanings[n]?).getD []
      let m ← choose (if all.any (!·.synonym) then all.filter (!·.synonym) else all)
      match m.shape, m.parts with
      | .none, _ => fail
      | .fold, [.binder, .term p _] =>
        let some b := ks.getLast? | fail
        let vs ← ks.dropLast.mapM fun | .node v [] => pure v | _ => fail
        if vs.isEmpty then fail
        let xs ← vs.mapM fun v => return (v, ← fresh)
        let b ← meant fuel b (xs.reverse ++ bound)
        xs.foldrM (init := b) fun (_, x) b => instantiate m [(p, [x], b)]
      | .chain, [.term p _, .term q _] =>
        let ts ← ks.mapM (meant fuel · bound)
        if ts.length < 2 then fail
        let two (l r : Term) := instantiate m [(p, [], l), (q, [], r)]
        if ← choose [true, false] then
          let t :: ts := ts | fail
          ts.foldlM two t
        else
          let some t := ts.getLast? | fail
          ts.dropLast.foldrM two t
      | .plain, ps =>
        if ks.length < ps.length then fail
        let mine := ps.zip ks
        if mine.any fun | (.binder, .node _ (_ :: _)) => true | _ => false then return ← hole
        let xs ← mine.mapM fun | (.binder, .node v []) => return (v, ← fresh) | _ => return ("", 0)
        let inside := (xs.filter (·.1 ≠ "")).reverse ++ bound
        let ts ← mine.filterMapM fun
          | (.term p us, k) => do return some (p, us.map fun u => (xs.getD u ("", 0)).2, ← meant fuel k inside)
          | _ => return none
        applyTo e.lex.shown (← instantiate m ts) (← (ks.drop ps.length).mapM (meant fuel · inside))
      | _, _ => fail
  /-- A branch: its patterns' variables bound, in the order they are read. -/
  branch : (fuel : Nat) → List Tree → Tree → List (String × Nat) → Rd Term
    | 0, _, _, _ => fail
    | fuel + 1, ps, b, bound => do
      let e ← env
      let qs ← ps.mapM (names (fuel + 1))
      let xs := qs.flatMap (·.2)
      let ds ← qs.mapM fun (p, new) => do
        let d ← meant fuel p (new ++ bound)
        -- a pattern is a variable, a literal, or what a constructor makes
        let ok := match d.head with
          | .const c => c == e.lex.ofNat || e.lex.pattern.contains c
          | .free _ | .num _ | .str _ => true
          | _ => false
        if ok then return d else fail
      let b ← meant fuel b (xs.reverse ++ bound)
      let p := pats e.lex (← tuple ds)
      let alt := Term.apps (← named "_case.alt") [← hole, ← hole, p, Term.apps (← named "_case.gives") [← hole, b]]
      xs.foldrM (init := alt) fun (_, x) b => do
        return Term.apps (← named "_case.bind") [← hole, ← hole, ← hole, .lam (← hole) (b.close x)]
  /-- A pattern, its constructors so named. -/
  pats (l : Lexicon) : Term → Term
    | .const c => .const (l.pattern[c]?.getD c)
    | .app f a => .app (pats l f) (pats l a)
    | .lam d b => .lam (pats l d) (pats l b)
    | t => t

/-! ## Synonyms -/

/-- A tree matched against a synonym's, whose leaves `?v` match anything. -/
def matchTree : (fuel : Nat) → Tree → Tree → List (String × Tree) → Option (List (String × Tree))
  | 0, _, _, _ => none
  | fuel + 1, .node n ks, r, acc =>
    if ks.isEmpty && n.startsWith "?" then some ((n, r) :: acc) else
    match r with
    | .node n' ks' =>
      if n != n' || ks.length != ks'.length then none
      else (ks.zip ks').foldlM (init := acc) fun acc (k, k') => matchTree fuel k k' acc

/-- A tree with each text of a synonym read as what it stands for. -/
def synonyms (ss : List (String × List String × Tree)) : (fuel : Nat) → Tree → Tree
  | 0, t => t
  | fuel + 1, .node n ks =>
    let t := .node n (ks.map (synonyms ss fuel))
    match ss.findSome? fun (m, vs, s) => (matchTree fuel s t []).map fun bs => (m, vs.filterMap (bs.lookup ·)) with
    | some (m, ks) => .node m ks
    | none => t

/-! ## The order of arguments, and `_` -/

/-- The term with a `fun` given as an argument put last, where the table says so. -/
def Term.late (last : HashMap Nat (Nat × List Nat)) (t : Term) : Term := go t []
where
  /-- `as` are the arguments that the term has. -/
  go : Term → List Term → Term
    | .app f a, as => go f (go a [] :: as)
    | .const c, as => match last[c]? with
      | some (c', order) =>
        if as.length < order.length then Term.apps (.const c) as
        else Term.apps (.const c') (order.filterMap (as[·]?) ++ as.drop order.length)
      | none => Term.apps (.const c) as
    | .lam d b, as => Term.apps (.lam (go d []) (go b [])) as
    | .pi k d b, as => Term.apps (.pi k (go d []) (go b [])) as
    | .proj s i e, as => Term.apps (.proj s i (go e [])) as
    | .asc t e, as => Term.apps (.asc (go t []) (go e [])) as
    | t, as => Term.apps t as

/-- The occurrences of the variables `xs` from left to right: the first is the first of
them, and so on. -/
def Term.apart (xs : List Nat) (t : Term) : Term := (go t xs).1
where
  /-- those left are `left` -/
  go : Term → List Nat → Term × List Nat
    | .free x, left => if xs.contains x then match left with | y :: left => (.free y, left) | [] => (.free x, []) else (.free x, left)
    | .app f a, left => let (f, left) := go f left; let (a, left) := go a left; (.app f a, left)
    | .lam d b, left => let (d, left) := go d left; let (b, left) := go b left; (.lam d b, left)
    | .pi k d b, left => let (d, left) := go d left; let (b, left) := go b left; (.pi k d b, left)
    | .asc t e, left => let (t, left) := go t left; let (e, left) := go e left; (.asc t e, left)
    | .proj s i e, left => let (e, left) := go e left; (.proj s i e, left)
    | t, left => (t, left)

/-! ## A formula -/

/-- How deep a tree may be. -/
def tall : Nat := 2000

/-- The grammar that a formula's signs `ts` are read in: the notation, the lexicon, and the
formula's letters. -/
def grammarOf (N : Notn) (l : Lexicon) (ls : Letters) (ts : Array String) : Imprimatur.Validate.Grammar :=
  let sorted := ls.vars.map (fun (t, s, _) => (t, s)) ++ ls.bound.map (·, "*") ++ ls.code.map (fun (t, s, _) => (t, s))
  let atoms := sorted.eraseDups.map (fun (t, s) => Imprimatur.Validate.atomProd t s) ++
    ls.bound.eraseDups.map fun t => Imprimatur.Validate.atomProd t "*" true
  let atoms := (atoms.toArray ++ l.signs).filter fun p => !p.syms.isEmpty && Imprimatur.Validate.present ts p
  Imprimatur.Validate.formulaGrammar N.prods atoms ts

/-- The trees of a formula's TeX, or none where the parser gave up: every one that the
grammar has (`Imprimatur.Model.trees_all`, in `model/`). -/
def trees (N : Notn) (l : Lexicon) (ls : Letters) (tex : String) : Option (List Tree) :=
  let ts := Imprimatur.Validate.tokenize tex
  let g := grammarOf N l ls ts
  let (rs, flags) := Imprimatur.Validate.readBackWith Imprimatur.Validate.leanSorts g ts "*"
  if flags.any then none else some rs.toList

/-- What a tree may stand for, its holes numbered from `n`. -/
def termsOf (N : Notn) (l : Lexicon) (ls : Letters) (n : Nat) (t : Tree) : List Term :=
  let blanks := (ls.vars.filter (·.1 == "\\_")).map (·.2.2)
  let ts := ((meant tall t []) ⟨N, l, ls⟩ n).map fun (t, _) => t.late l.last
  (if blanks.length < 2 then ts else ts.map (·.apart blanks)).eraseDups

end Completion
