/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap

/-!
# Is there one way to complete a reading?

A reading of a formula denotes a term with *holes*: the types, the implicit
arguments, the instances, and the conversions that the page does not show. This
module lists the ways to complete it. It asks nothing of Lean: it is a pure and
total function of the reading and of the tables that the document publishes.

`Rules.lean` says, as rules, what a way to complete a reading is; `Search.lean`
proves that this module misses none.
-/

namespace Completion

open Std (HashMap HashSet)

/-- What a function's binder is to the page. -/
inductive Kind where
  /-- an argument, shown or hidden -/
  | plain
  /-- an instance, found by search -/
  | inst
  /-- a proof, which the page never shows and nobody needs to know -/
  | proof
deriving DecidableEq, Repr, Inhabited, Hashable

/-- Terms. Names and scope variables are numbers. A term is locally nameless: a
binder is opened with a `free` variable. -/
inductive Term where
  /-- a hole, by its number -/
  | hole (i : Nat)
  /-- a bound variable, by de Bruijn index -/
  | var (i : Nat)
  /-- a variable of the formula's scope, or of an opened binder -/
  | free (x : Nat)
  /-- a sort -/
  | sort
  /-- a constant -/
  | const (n : Nat)
  /-- an application -/
  | app (t u : Term)
  /-- a λ -/
  | lam (B t : Term)
  /-- a function type -/
  | pi (κ : Kind) (B B' : Term)
  /-- a numeral -/
  | num (n : Nat)
  /-- a string -/
  | str (s : String)
  /-- a field of a structure's value -/
  | proj (s i : Nat) (t : Term)
  /-- `(t : B)`: a type that the page shows -/
  | asc (B t : Term)
deriving DecidableEq, Repr, Inhabited, Hashable

/-- A constant, as far as types go. -/
structure Const where
  /-- its type -/
  type : Term
  /-- the value of a definition that computes a type -/
  value : Option Term := none
  /-- whether it is an inductive type, or `Quot`: equal to no other type former -/
  rigid : Bool := false
deriving Inhabited

/-- A conversion that the notation hides: the function, the number of its
arguments, and the place of the one converted. -/
structure Conv where
  /-- the function -/
  fn : Nat
  /-- how many arguments it is given -/
  args : Nat
  /-- which of them is converted -/
  at_ : Nat
deriving Inhabited

/-- What the paper publishes beside its grammar. -/
structure Table where
  /-- the constants -/
  const : Nat → Option Const
  /-- for a structure's constructor, the structure, and how many parameters come before the fields -/
  ctor : Nat → Option (Nat × Nat) := fun _ => none
  /-- the conversions -/
  convs : List Conv
  /-- the instances: what each is an instance of, and the instance, over variables
  that are holes, numbered from 0 -/
  insts : List (Term × Term) := []
  /-- the constants whose arguments are as the page shows them, never converted: what a
  pattern is made of, and what a case analysis looks at -/
  strict : Nat → Bool := fun _ => false
  /-- the type of numerals and strings written as literals -/
  nat : Nat
  /-- the type of strings -/
  string : Nat
  /-- `OfNat.ofNat`, and its instance for ℕ, by which a literal is written -/
  ofNat : Nat := 0
  /-- the instance for ℕ -/
  ofNatNat : Nat := 0
  /-- the type of universe levels, which is no type of Lean's -/
  level : Nat := 0
  /-- the level zero -/
  lzero : Nat := 0
  /-- the successor of a level -/
  lsucc : Nat := 0

/-! ## Terms -/

/-- Replace the variable `k` by `v`, which has no loose variables. -/
def Term.inst : Term → (v : Term) → (k : Nat := 0) → Term
  | .var i, v, k => if i = k then v else if i > k then .var (i - 1) else .var i
  | .app f a, v, k => .app (f.inst v k) (a.inst v k)
  | .lam d b, v, k => .lam (d.inst v k) (b.inst v (k + 1))
  | .pi c d b, v, k => .pi c (d.inst v k) (b.inst v (k + 1))
  | .proj s i e, v, k => .proj s i (e.inst v k)
  | .asc t e, v, k => .asc (t.inst v k) (e.inst v k)
  | t, _, _ => t

/-- Replace the free variable `x` by the bound variable `k`. -/
def Term.close (x : Nat) : Term → (k : Nat := 0) → Term
  | .free i, k => if i = x then .var k else .free i
  | .var i, k => if i ≥ k then .var (i + 1) else .var i
  | .app f a, k => .app (f.close x k) (a.close x k)
  | .lam d b, k => .lam (d.close x k) (b.close x (k + 1))
  | .pi c d b, k => .pi c (d.close x k) (b.close x (k + 1))
  | .proj s i e, k => .proj s i (e.close x k)
  | .asc t e, k => .asc (t.close x k) (e.close x k)
  | t, _ => t

/-- Whether the variable `k` occurs. -/
def Term.uses : Term → (k : Nat := 0) → Bool
  | .var i, k => i = k
  | .app f a, k => f.uses k || a.uses k
  | .lam d b, k | .pi _ d b, k => d.uses k || b.uses (k + 1)
  | .proj _ _ e, k => e.uses k
  | .asc t e, k => t.uses k || e.uses k
  | _, _ => false

/-- What a term applies. -/
def Term.head : Term → Term
  | .app f _ => f.head
  | t => t

/-- What a term is applied to. -/
def Term.args (t : Term) : List Term := go t []
where
  go : Term → List Term → List Term
    | .app f a, acc => go f (a :: acc)
    | _, acc => acc

/-- A term applied to several. -/
def Term.apps (f : Term) (as : List Term) : Term := as.foldl .app f

/-- Replace each hole by what `f` says of it. -/
def Term.mapHoles (f : Nat → Term) : Term → Term
  | .hole i => f i
  | .app g a => .app (g.mapHoles f) (a.mapHoles f)
  | .lam d b => .lam (d.mapHoles f) (b.mapHoles f)
  | .pi k d b => .pi k (d.mapHoles f) (b.mapHoles f)
  | .proj s i e => .proj s i (e.mapHoles f)
  | .asc t e => .asc (t.mapHoles f) (e.mapHoles f)
  | t => t

/-- How deep a type is unfolded or compared, and an instance searched for. -/
def depth : Nat := 40

/-- The holes a term leaves open. -/
def Term.holes : Term → List Nat → List Nat
  | .hole i, acc => if acc.contains i then acc else acc ++ [i]
  | .app f a, acc => a.holes (f.holes acc)
  | .lam d b, acc | .pi _ d b, acc => b.holes (d.holes acc)
  | .proj _ _ e, acc => e.holes acc
  | .asc t e, acc => e.holes (t.holes acc)
  | _, acc => acc

/-- One more than the largest hole of a term. -/
def Term.top : Term → Nat
  | .hole i => i + 1
  | .app f a => max f.top a.top
  | .lam d b | .pi _ d b => max d.top b.top
  | .proj _ _ e => e.top
  | .asc t e => max t.top e.top
  | _ => 0

/-- Whether a term has no loose variable, with `k` binders around it. -/
def Term.closed : Term → (k : Nat := 0) → Bool
  | .var i, k => i < k
  | .app f a, k => f.closed k && a.closed k
  | .lam d b, k | .pi _ d b, k => d.closed k && b.closed (k + 1)
  | .proj _ _ e, k => e.closed k
  | .asc t e, k => t.closed k && e.closed k
  | _, _ => true

/-- What is known of the holes. A value has no loose variable, and `bound` is over
every hole in it. -/
structure Asg where
  /-- the holes that are filled, each with what fills it -/
  map : HashMap Nat Term := {}
  /-- over every hole that it speaks of -/
  bound : Nat := 0
  /-- the bound holds, and what fills a hole has no loose variable -/
  ok : ∀ i v, map[i]? = some v → i < bound ∧ v.top ≤ bound ∧ v.closed = true := by simp

instance : Inhabited Asg := ⟨{}⟩

/-- Learn that the hole `i` is `v`. -/
def Asg.set (a : Asg) (i : Nat) (v : Term) : Asg :=
  if h : v.closed = true then
    { map := a.map.insert i v, bound := max a.bound (max (i + 1) v.top)
      ok := by
        intro j w hw
        rw [HashMap.getElem?_insert] at hw
        split at hw
        · next e =>
          cases hw
          have := eq_of_beq e
          exact ⟨by omega, by omega, h⟩
        · have := a.ok j w hw
          exact ⟨by omega, by omega, this.2.2⟩ }
  else a

/-- Fill the assigned holes, and theirs. -/
def fill (asg : Asg) : (fuel : Nat) → Term → Term
  | 0, t => t
  | fuel + 1, t => t.mapHoles fun i => match asg.map[i]? with
    | some v => fill asg fuel v
    | none => .hole i

/-- A type with its head shown: holes filled, abbreviations unfolded. -/
def whnf (T : Table) (asg : Asg) : (fuel : Nat) → Term → Term
  | 0, t => t
  | fuel + 1, t =>
    match t.head with
    | .hole i => match asg.map[i]? with
      | some v => whnf T asg fuel (v.apps t.args)
      | none => t
    | .lam _ b => match t.args with
      | a :: as => if a.closed then whnf T asg fuel ((b.inst a).apps as) else t
      | [] => t
    | .const n => match (T.const n).bind (·.value) with
      | some v => whnf T asg fuel (v.apps t.args)
      | none => t
    | .proj s i e =>
      -- a field of a structure that is written out
      let e := whnf T asg fuel e
      let field := match e.head with
        | .const c => (T.ctor c).bind fun (s', n) => if s' = s then e.args[n + i]? else none
        | _ => none
      match field with
      | some v => whnf T asg fuel (v.apps t.args)
      | none => (Term.proj s i e).apps t.args
    | _ => t

/-- What a type is headed by, when nothing else could equal it. -/
inductive Head where
  /-- a sort -/
  | sort
  /-- a function type -/
  | pi
  /-- a constant that is equal to no other -/
  | rigid (n : Nat)
  /-- a variable -/
  | free (i : Nat)
  /-- a field of a variable: the structure, which of its fields, and the variable -/
  | field (s i x : Nat)
deriving DecidableEq, Repr

/-- Whether types with these heads are never equal. A variable's type has one structure, so
two fields of a variable that name two structures are not both typed as Lean types them, and
nothing is said of them. -/
def Head.apart : Head → Head → Bool
  | .field s i x, .field s' i' x' => x != x' || (s == s' && i != i')
  | h, h' => h != h'

/-- The head of a type in head normal form; `none` where it might be anything. -/
def headOf (T : Table) (t : Term) : Option Head :=
  match t.head with
  | .sort => some .sort
  | .pi .. => some .pi
  | .const n => if ((T.const n).map (·.rigid)).getD false then some (.rigid n) else none
  | .free i => some (.free i)
  | .proj s i e => match e.head with
    | .free x => some (.field s i x)
    | _ => none
  | _ => none

/-- Which of a function's arguments are types, by its type. -/
def Term.typeArgs : Term → List Bool
  | .pi _ d b => (match d.head with | .sort => true | _ => false) :: b.typeArgs
  | _ => []

/-- Which arguments of a type former are types. -/
def kindsOf (T : Table) : Head → List Bool
  | .rigid n => ((T.const n).map fun (c : Const) => c.type.typeArgs).getD []
  | _ => []

/-- Whether a head is a type former's. Where it is a variable's, two terms may be equal
that do not look it: any two of a type with one value are. -/
def Head.former : Head → Bool
  | .sort | .pi | .rigid _ => true
  | _ => false

/-- A type former is apart from every other head. -/
theorem Head.eq_of_former {h h' : Head} (ha : h.apart h' = false) (hf : (h.former || h'.former) = true) : h = h' := by
  cases h <;> cases h' <;> simp_all [Head.apart, Head.former]

theorem Head.apart_self (h : Head) : h.apart h = false := by
  cases h <;> simp [Head.apart]

/-- The variable that a function type is opened with, to compare it. -/
def probe (fuel : Nat) : Nat := 1000000000 + fuel

mutual
/-- What makes `a` and `b` equal: `none` only if nothing does. `type` says that they
are types. -/
def unify (T : Table) : (fuel : Nat) → (type : Bool) → Asg → Term → Term → Option Asg
  | 0, _, asg, _, _ => some asg
  | fuel + 1, type, asg, a, b =>
    let a := whnf T asg depth (fill asg depth a)
    let b := whnf T asg depth (fill asg depth b)
    if a = b then some asg else
    match a, b with
    | .hole i, b => some (asg.set i b)
    | a, .hole i => some (asg.set i a)
    | .num _, .num _ | .str _, .str _ => none
    | a, b =>
      match headOf T a, headOf T b with
      | some h, some h' =>
        if type || h.former || h'.former then
          if h = h' then
            match a, b with
            | .pi _ d r, .pi _ d' r' =>
              match unify T fuel type asg d d' with
              | some asg =>
                if r.uses 0 || r'.uses 0 then some asg else
                unify T fuel type asg (r.inst (.free (probe fuel))) (r'.inst (.free (probe fuel)))
              | none => none
            | a, b =>
              -- nothing is learnt from the levels of two sorts
              if h = .pi || h = .sort then some asg else
              unifyAll T fuel (if type then kindsOf T h else []) asg a.args b.args
          else if h.apart h' then none else some asg
        else some asg
      | _, _ => some asg
/-- The same for the arguments of one type former. -/
def unifyAll (T : Table) : (fuel : Nat) → List Bool → Asg → List Term → List Term → Option Asg
  | 0, _, asg, _, _ => some asg
  | fuel + 1, ks, asg, x :: xs, y :: ys =>
    match unify T fuel (ks.headD false) asg x y with
    | some asg => unifyAll T fuel ks.tail asg xs ys
    | none => none
  | _ + 1, _, asg, _, _ => some asg
end

/-! ## Readings -/

/-- A reading, each of its binders with a variable of its own. A hole stands for what
the page hides. -/
inductive Reading where
  /-- a variable -/
  | free (x : Nat)
  /-- a constant -/
  | const (n : Nat)
  /-- a sort -/
  | sort
  /-- a numeral -/
  | num (n : Nat)
  /-- a string -/
  | str (s : String)
  /-- something that the reading does not say -/
  | gap (i : Nat)
  /-- a function and an argument that the page hides -/
  | hid (q : Reading) (i : Nat)
  /-- an application -/
  | app (q₁ q₂ : Reading)
  /-- a λ, its variable named -/
  | lam (x : Nat) (q₁ q₂ : Reading)
  /-- a function type, its variable named -/
  | pi (κ : Kind) (x : Nat) (q₁ q₂ : Reading)
  /-- a function type whose value does not matter to the rest, as an implication -/
  | imp (κ : Kind) (q₁ q₂ : Reading)
  /-- `(q₂ : q₁)`: a type that the page shows -/
  | asc (q₁ q₂ : Reading)
deriving DecidableEq, Repr, Inhabited

/-- The holes of a reading. -/
def Reading.holes : Reading → List Nat
  | .gap i => [i]
  | .hid f i => i :: f.holes
  | .app f a => f.holes ++ a.holes
  | .lam _ d b | .pi _ _ d b | .imp _ d b => d.holes ++ b.holes
  | .asc t e => t.holes ++ e.holes
  | _ => []

/-- A binder that is opened, with its variable. -/
def Term.lamOf (x : Nat) (d b : Term) : Term := .lam (.asc (.free x) d) b
/-- `∀ x : d, b`, with the name of `x` kept. -/
def Term.piOf (k : Kind) (x : Nat) (d b : Term) : Term := .pi k (.asc (.free x) d) b

/-- The types of the variables in scope, the innermost first. -/
abbrev Scope := List (Nat × Term)

/-- The type of a variable. -/
def Scope.find (Γ : Scope) (x : Nat) : Option Term := (List.lookup x Γ)

/-- The holes of the types in scope. -/
def Scope.holes (Γ : Scope) : List Nat := Γ.foldr (fun p acc => p.2.holes [] ++ acc) []

/-- A conversion, and the place where it is: the steps down to it, the last first. -/
structure Site where
  /-- where in the reading, from the inside out -/
  path : List Nat
  /-- the function that converts -/
  fn : Nat
deriving DecidableEq, Repr, Inhabited

/-- One way to complete a part of a reading. -/
structure Way where
  /-- its type -/
  type : Term
  /-- the term completed, its conversions written in -/
  term : Term
  /-- what fills its holes -/
  asg : Asg
  /-- the conversions -/
  sites : List Site := []
deriving Inhabited

/-- The holes that a way speaks of, but for what its assignment says. -/
def Way.holes (w : Way) : List Nat :=
  w.type.holes [] ++ w.term.holes []

/-- A number over every hole of the list and of the assignment. -/
def above (n : Nat) (asg : Asg) (hs : List Nat) : Nat := hs.foldl (fun n i => max n (i + 1)) (max n asg.bound)

/-- How many ways are kept at each step; beyond it there is no answer. -/
def width : Nat := 1024

/-! ## Instances -/

/-- Whether two types have different heads, so that nothing makes them equal. -/
def apart (T : Table) (a b : Term) : Bool :=
  match headOf T a, headOf T b with
  | some h, some h' => h.apart h'
  | _, _ => false

/-- Where the numbers begin of the variables that a λ binds without a type. The page
does not say what they are, so none is taken for an instance. -/
def quiet : Nat := 1 <<< 60

/-- The ways to find one instance: a variable in scope, or the table's. -/
def solve (T : Table) (Γ : Scope) (n : Nat) (w : Way) (i : Nat) (d : Term) : List Way :=
  let d' := whnf T w.asg depth (fill w.asg depth d)
  let scope := Γ.filterMap fun (x, t) =>
    if quiet ≤ x || apart T d' t then none else
    ((unify T depth true w.asg t d).bind fun asg => unify T depth false asg (.hole i) (.free x)).map fun asg => { w with asg }
  let m := above n w.asg (i :: d.holes [] ++ w.holes)
  let d := d'
  let rows := T.insts.filterMap fun (g, t) =>
    if apart T d g then none else
    let up := Term.mapHoles fun j => .hole (m + j)
    ((unify T depth true w.asg d (up g)).bind fun asg => unify T depth false asg (.hole i) (up t)).map fun asg => { w with asg }
  scope ++ rows

/-- Find instances, one after another. -/
def settle (T : Table) (Γ : Scope) (n : Nat) : List (Nat × Term) → Way → List Way
  | [], w => [w]
  | (i, d) :: gs, w => (solve T Γ n w i d).flatMap (settle T Γ n gs)

/-! ## Dropping what needs more -/

/-- Whether an assignment holds of itself, filled: then what it leaves open may be
anything. -/
def Asg.sound (a : Asg) : Bool := a.map.toList.all fun (i, v) => fill a depth (.hole i) == fill a depth v

/-- Whether the conversions of `a` are among those of `b`. -/
def within (a b : List Site) : Bool := a.all fun s => a.count s ≤ b.count s

/-- Whether `v` may be left out for `w`: it says the same of the type and
of the holes that matter elsewhere (`keep`), and `w` has
fewer conversions, or is the same term. `exact` asks for the same term. No hole of `w`
is assigned to itself. -/
def Way.beats (exact : Bool) (keep : Nat → Bool) (w v : Way) : Bool :=
  let same (t t' : Term) : Bool := fill w.asg depth t == fill v.asg depth t'
  within w.sites v.sites && same w.type v.type
    && (same w.term v.term || (!exact && !within v.sites w.sites))
    && (w.asg.map.toList.all fun (i, _) => !keep i || same (.hole i) (.hole i))
    && (v.asg.map.toList.all fun (i, _) => !keep i || same (.hole i) (.hole i))
    && w.asg.sound
    && (w.asg.map.toList.all fun (i, _) => fill w.asg depth (.hole i) != .hole i)

/-- Keep the ways that none before them beats. -/
def pruneInto (exact : Bool) (keep : Nat → Bool) : List Way → List Way → List Way
  | kept, [] => kept
  | kept, v :: vs =>
    if kept.any fun w => w.beats exact keep v then pruneInto exact keep kept vs
    else pruneInto exact keep (kept ++ [v]) vs

/-- Those with fewer conversions first, and then no way that another beats. -/
def prune (exact : Bool) (keep : Nat → Bool) (ws : List Way) : List Way :=
  match ws with
  | [] | [_] => ws
  | ws => pruneInto exact keep [] (ws.mergeSort fun a b => a.sites.length ≤ b.sites.length)

/-- The type of `Sort`, which takes a level: `Sort ℓ` is a `Sort (ℓ + 1)`. -/
def Table.sortType (T : Table) : Term := .pi .plain (.const T.level) (.app .sort (.app (.const T.lsucc) (.var 0)))

/-- The sort of propositions. -/
def Table.prop (T : Table) : Term := .app .sort (.const T.lzero)

/-- Whether a type may be a sort: its head is `Sort`, or is not known. -/
def sorted (T : Table) (asg : Asg) (t : Term) : Bool :=
  match headOf T (whnf T asg depth (fill asg depth t)) with
  | some h => h == .sort
  | none => true

/-- The sort of a function type: one that is not known, with the hole `m` for its level. -/
def Table.over (m : Nat) : Term := .app .sort (.hole m)

/-- The ways, if they are not too many. -/
def cap (ws : List Way) : Option (List Way) := if ws.length ≤ width then some ws else none

/-! ## Completing a reading -/

/-- A function's type opened with holes: what it takes, as many as `k`, and what it
returns. -/
def Term.tele : (k : Nat) → (m : Nat) → Term → Option (List (Kind × Term) × Term)
  | 0, _, t => some ([], t)
  | k + 1, m, .pi c d b => (Term.tele k (m + 1) (b.inst (.hole m))).map fun (ds, r) => ((c, d) :: ds, r)
  | _ + 1, _, _ => none

/-- How many arguments a type takes, as it is written. -/
def Term.arity : Term → Nat
  | .pi _ _ b => b.arity + 1
  | _ => 0

/-- The ways to convert a value once: its holes are numbered from `m`. -/
def convert (T : Table) (Γ : Scope) (path : List Nat) (m : Nat) (w : Way) (c : Conv) : Option (List Way) := do
  let k ← T.const c.fn
  let (ds, r) ← Term.tele c.args m k.type
  let (_, src) ← ds[c.at_]?
  let asg ← unify T depth true w.asg w.type src
  let args := (List.range c.args).map fun j => if j = c.at_ then w.term else .hole (m + j)
  let goals := ds.zipIdx.filterMap fun ((k, d), j) => if k = .inst then some (m + j, d) else none
  return settle T Γ (m + c.args) goals { asg, type := r, term := (Term.const c.fn).apps args, sites := ⟨path, c.fn⟩ :: w.sites }

/-- Every way a value might be of type `d`: as it is, or converted, at most `k` times. -/
def fit (T : Table) (Γ : Scope) (path : List Nat) (d : Term) (n : Nat) : (k : Nat) → Way → List Way
  | k, w =>
    let plain := match unify T depth true w.asg w.type d with
      | some asg => [{ w with asg, type := d }]
      | none => []
    match k with
    | 0 => plain
    | k + 1 => plain ++ (T.convs.filterMap (convert T Γ path (above n w.asg w.holes) w)).flatten.flatMap (fit T Γ path d n k)

/-- The function's type opened: what kind of argument it takes, its type, and what it
returns, given the argument. `none` if it is no function's; where it is not known,
new holes. -/
def takes (T : Table) (_n : Nat) (w : Way) : Option (Option (Kind × Term × Term)) :=
  match whnf T w.asg depth (fill w.asg depth w.type) with
  | .pi k d r => some (some (k, d, r))
  | t => match headOf T t with
    | none | some .pi => some none
    | some _ => none

/-- Learn also what another assignment says. -/
def merge (T : Table) : Asg → List (Nat × Term) → Option Asg
  | asg, [] => some asg
  | asg, (i, t) :: rest =>
    if asg.map[i]? = some t then merge T asg rest else
    match unify T depth false asg (.hole i) t with
    | some asg => merge T asg rest
    | none => none

/-- The holes that an assignment speaks of. -/
def Asg.holes (a : Asg) : List Nat := a.map.toList.foldr (fun p acc => p.1 :: p.2.holes [] ++ acc) []

/-- What the type of a part must be, once it is given some arguments more: how many, and
the types that would do. -/
abbrev Want := Option (Nat × List Term)

/-- What is wanted of a function, whose application this is wanted of. -/
def Want.under : Want → Want := Option.map fun (k, ds) => (k + 1, ds)

/-- How many conversions there may be at one place where the page shows the type. -/
def convs : Nat := 1

/-- How many there may be where it does not: none. The page hides no conversion. -/
def hidden : Nat := 0

/-- The constant that a reading applies; 0 for none. -/
def Reading.lead : Reading → Nat
  | .const c => c
  | .app f _ | .hid f _ => f.lead
  | _ => 0

/-- How many conversions there may be of an argument of `f`. -/
def allow (T : Table) (f : Reading) : Nat := if T.strict f.lead then 0 else hidden

/-- What a value may be if the conversion `c` is to make a `d` of it. -/
def source (T : Table) (Γ : Scope) (m : Nat) (asg : Asg) (d : Term) (c : Conv) : Option Term := do
  let k ← T.const c.fn
  let (ds, r) ← Term.tele c.args m k.type
  let (_, src) ← ds[c.at_]?
  let asg ← unify T depth true asg r d
  let found := ds.zipIdx.all fun ((k, g), j) =>
    k != .inst || !(solve T Γ (m + c.args) { type := .sort, term := .sort, asg } (m + j) g).isEmpty
  if found then some (fill asg depth src) else none

/-- The types that a value may have where a `d` is wanted, if it is converted at most
`k` times. New holes are numbered from `n` at least. -/
def sources (T : Table) (Γ : Scope) (n : Nat) (asg : Asg) (d : Term) : (k : Nat) → List Term
  | 0 => [d]
  | k + 1 =>
    let ds := sources T Γ n asg d k
    let m := above n asg (ds.flatMap (·.holes []))
    ds ++ ds.flatMap fun d => T.convs.filterMap (source T Γ m asg d)

/-- What is wanted of a value where a `d` is, if the head of `d` is known. -/
def wants (T : Table) (Γ : Scope) (n : Nat) (asg : Asg) (d : Term) (c : Nat := hidden) : Want :=
  if (headOf T (whnf T asg depth (fill asg depth d))).isSome then some (0, sources T Γ n asg d c)
  else none

/-- Learn from what is wanted of a type; `none` if it cannot be so. -/
def expect (T : Table) (d : Term) : (k : Nat) → (m : Nat) → Asg → Term → Option Asg
  | 0, _, asg, t => unify T depth true asg t d
  | k + 1, m, asg, t => match whnf T asg depth (fill asg depth t) with
    | .pi _ _ r =>
      let m := above m asg (r.holes [])
      expect T d k (m + 1) asg (r.inst (.hole m))
    | _ => some asg

/-- A way that may be what is wanted, with what that says of its type. -/
def Way.expect (T : Table) (n : Nat) (want : Want) (w : Way) : Option Way :=
  match want with
  | none => some w
  | some (k, ds) =>
    let ask (d : Term) := Completion.expect T d k (above n w.asg (d.holes [] ++ w.holes)) w.asg w.type
    match ds with
    | [] => none
    | d :: ds =>
      if ds.any fun d => (ask d).isSome then some w
      else (ask d).map fun asg =>
        -- nothing is learnt in terms of the arguments to come
        let m := above n w.asg (d.holes [] ++ w.holes)
        if asg.holes.any fun i => m ≤ i then w else { w with asg }


/-- A function's type, as `takes` finds it: whether what it returns depends on the
argument. -/
def depends : Option (Option (Kind × Term × Term)) → Bool
  | some (some (_, _, r)) => r.uses
  | _ => false

/-- What is wanted of an argument, where there is one way to see its function. -/
def aims (T : Table) (Γ : Scope) (c : Nat) (m : Nat) : List (Way × Option (Option (Kind × Term × Term))) → Want
  | [(w, some (some (_, d, _)))] => wants T Γ m w.asg d c
  | _ => none

/-- The holes of what is wanted. -/
def Want.holes : Want → List Nat
  | none => []
  | some (_, ds) => ds.flatMap (·.holes [])

/-- The ways to apply a function, whose type is seen as `t`, to an argument. -/
def apply (T : Table) (Γ : Scope) (c : Nat) (path : List Nat) (m : Nat) (w : Way) (t : Option (Option (Kind × Term × Term))) (v : Way) : List Way :=
  match t, merge T w.asg v.asg.map.toList with
  | some none, some both =>
    let k := above m both (w.holes ++ v.holes)
    (fit T Γ (3 :: path) (.hole k) (k + 2) c { v with asg := both }).map fun v' =>
      { type := (Term.hole (k + 1)).inst v'.term, term := .app w.term v'.term, asg := v'.asg, sites := w.sites ++ v'.sites }
  | some (some (_, d, r)), some both =>
    let k := above m both (w.holes ++ v.holes ++ (d.holes [] ++ r.holes []))
    (fit T Γ (3 :: path) d (k + 2) c { v with asg := both }).map fun v' =>
      { type := r.inst v'.term, term := .app w.term v'.term, asg := v'.asg, sites := w.sites ++ v'.sites }
  | _, _ => []

/-- Of the types that would do, those that might be a function's. -/
def functions (T : Table) (w : Way) (ds : List Term) : List Term :=
  ds.filter fun d => match headOf T (whnf T w.asg depth (fill w.asg depth d)) with
    | none | some .pi => true
    | _ => false

/-- What is wanted of a function says what it takes. -/
def learn (T : Table) (want : Want) (w : Way) : Option Way :=
  match want with
  | some (0, ds) => match functions T w ds with
    | [d] => match whnf T w.asg depth (fill w.asg depth d) with
      | .pi _ a _ => (unify T depth true w.asg w.term a).map fun asg => { w with asg }
      | _ => some w
    | _ => some w
  | _ => some w

/-- What is wanted of a function's body, where its type does not depend on the variable. -/
def inner (T : Table) (want : Want) (w : Way) : Want :=
  match want with
  | some (0, ds) => match functions T w ds with
    | [d] => match whnf T w.asg depth (fill w.asg depth d) with
      | .pi _ _ r => if r.closed then some (0, [r]) else none
      | _ => none
    | _ => none
  | _ => none

/-- Whether a reading has a λ in it. -/
def Reading.hasLam : Reading → Bool
  | .lam .. => true
  | .app f a => f.hasLam || a.hasLam
  | .hid f _ => f.hasLam
  | .asc t e => t.hasLam || e.hasLam
  | _ => false

/-- The ways to complete a reading. `Γ` gives the types of the variables in scope,
`keep` the holes that matter elsewhere, and `n` is over every hole in use. `exact`
says that the term matters, not its type alone. `none`: too many. -/
def ways (T : Table) : Reading → (exact : Bool) → (Γ : Scope) → (keep : Nat → Bool) → (n : Nat) →
    Asg → (path : List Nat) → (want : Want) → Option (List Way)
  | .free x, _, Γ, _, n, asg, _, _ =>
    match Γ.find x with
    | some t => some [{ type := t, term := .free x, asg }]
    | none => some [{ type := .hole (max n asg.bound), term := .free x, asg }]
  | .const c, _, _, _, n, asg, _, _ =>
    match T.const c with
    | some k => some [{ type := k.type, term := .const c, asg }]
    | none => some [{ type := .hole (max n asg.bound), term := .const c, asg }]
  | .sort, _, _, _, _, asg, _, _ => some [{ type := T.sortType, term := .sort, asg }]
  | .num k, _, _, _, _, asg, _, _ => some [{ type := .const T.nat, term := .num k, asg }]
  | .str s, _, _, _, _, asg, _, _ => some [{ type := .const T.string, term := .str s, asg }]
  | .gap i, _, _, _, n, asg, _, _ => some [{ type := .hole (max n asg.bound), term := .hole i, asg }]
  | .hid f i, exact, Γ, keep, n, asg, path, want => do
    let fs ← ways T f exact Γ (fun j => j = i || keep j) n asg (2 :: path) want.under
    let out := fs.flatMap fun w =>
      match takes T n w with
      | none => []
      | some (some (k, d, r)) =>
        let w := { w with type := r.inst (.hole i), term := .app w.term (.hole i) }
        match w.expect T (above n {} (i :: d.holes [])) want with
        | some w => if k = .inst then solve T Γ n w i d else [w]
        | none => []
      | some none =>
        [{ w with type := .hole (above n w.asg w.holes), term := .app w.term (.hole i) }]
    cap (prune exact keep out)
  | .app f a, exact, Γ, keep, n, asg, path, want => do
    let fs ← ways T f exact Γ (fun j => (a.holes ++ asg.holes).contains j || keep j) (max n asg.bound) asg (2 :: path) want.under
    -- the argument's ways are found once, whatever the function's; but a λ needs to be
    -- told what it takes, so what has one is looked at for each
    let outs ← (if a.hasLam || fs.isEmpty then fs.map ([·]) else [fs]).mapM fun fs => do
      let ts := fs.map fun w => (w, takes T n w)
      let exact' := exact || ts.any fun p => depends p.2
      let mine := asg.holes ++ Γ.holes ++ fs.flatMap fun w => w.asg.holes ++ w.holes
      let m := above n asg mine
      let aim := aims T Γ (allow T f) m ts
      let mine := aim.holes ++ mine
      let m := above m {} mine
      let as ← ways T a exact' Γ (fun j => mine.contains j || keep j) m asg (3 :: path) aim
      return ts.flatMap fun p => as.flatMap (apply T Γ (allow T f) path m p.1 p.2)
    cap (prune exact keep outs.flatten)
  | .lam x d b, exact, Γ, keep, n, asg, path, want => do
    let outs ← ((← domain T d b true Γ keep n asg path).filterMap (learn T want)).mapM fun w => do
      let aim := inner T want w
      let m := above n w.asg (w.holes ++ aim.holes)
      let mine := w.holes ++ Γ.holes ++ aim.holes
      return (← ways T b exact ((x, w.term) :: Γ) (fun j => mine.contains j || keep j) m w.asg (1 :: path) aim).map fun v =>
        let r := fill v.asg depth v.type
        { v with
          type := if (r.holes []).isEmpty then .pi .plain w.term (r.close x) else .hole (above m v.asg v.holes)
          term := .lamOf x w.term v.term, sites := w.sites ++ v.sites }
    cap (prune exact keep outs.flatten)
  | .pi k x d b, exact, Γ, keep, n, asg, path, _ => do
    let outs ← (← domain T d b true Γ keep n asg path).mapM fun w => do
      let m := above n w.asg w.holes
      let mine := w.holes ++ Γ.holes
      return (← ways T b exact ((x, w.term) :: Γ) (fun j => mine.contains j || keep j) m w.asg (1 :: path) none).filterMap fun v =>
        if sorted T v.asg v.type then
          some { type := Table.over (above m v.asg v.holes), term := .piOf k x w.term v.term, asg := v.asg, sites := w.sites ++ v.sites }
        else none
    cap (prune exact keep outs.flatten)
  | .imp k d b, exact, Γ, keep, n, asg, path, _ => do
    let outs ← (← domain T d b exact Γ keep n asg path).mapM fun w => do
      let m := above n w.asg w.holes
      let mine := w.holes ++ Γ.holes
      return (← ways T b exact Γ (fun j => mine.contains j || keep j) m w.asg (1 :: path) none).filterMap fun v =>
        if sorted T v.asg v.type then
          some { type := Table.over (above m v.asg v.holes), term := .pi k w.term v.term, asg := v.asg, sites := w.sites ++ v.sites }
        else none
    cap (prune exact keep outs.flatten)
  | .asc t e, exact, Γ, keep, n, asg, path, _ => do
    let outs ← (← domain T t e true Γ keep n asg path).mapM fun w => do
      let m := above n w.asg w.holes
      let mine := w.holes ++ Γ.holes
      let keep' := fun j => mine.contains j || keep j
      let vs := (← ways T e exact Γ keep' m w.asg (1 :: path) none).flatMap (fit T Γ (1 :: path) w.term m convs)
      return vs.map fun v => { v with type := w.term, sites := w.sites ++ v.sites }
    cap (prune exact keep outs.flatten)
where
  /-- The ways to complete a type that stands before the rest, `b`. -/
  domain (T : Table) (d b : Reading) (exact : Bool) (Γ : Scope) (keep : Nat → Bool) (n : Nat) (asg : Asg) (path : List Nat) :
      Option (List Way) := do
    let ds ← ways T d exact Γ (fun j => b.holes.contains j || keep j) n asg (0 :: path) none
    return ds.filter fun w => sorted T w.asg w.type
