/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Ways

/-!
# What a page says, and whether it is the statement
-/

namespace Completion

/-- The number that a term is, as a literal or by ℕ's `OfNat`. -/
def Term.literal (T : Table) : Term → Option Nat
  | .num n => some n
  | .app (.app (.app (.app (.const c) _) (.const t)) (.num n)) (.app (.const i) (.num m)) =>
    if c = T.ofNat && t = T.nat && i = T.ofNatNat && n = m then some n else none
  | _ => none

/-- Which of a function's arguments are proofs, by its type. -/
def Term.proofArgs : Term → List Bool
  | .pi k _ b => (k = .proof) :: b.proofArgs
  | _ => []

/-- The holes of a term that is filled, but for those in a place for a proof. -/
def Term.open_ (T : Table) (t : Term) : List Nat := go t []
where
  /-- `ps` says which of the arguments to come are proofs -/
  spine : Term → List Nat × List Bool
    | .const n => ([], ((T.const n).map fun (c : Const) => c.type.proofArgs).getD [])
    -- a sort's level is as a proof is: the page shows none
    | .sort => ([], [true])
    | .app f a =>
      let (hs, ps) := spine f
      (if ps.headD false then hs else hs ++ go a [], ps.tail)
    | t => (go t [], [])
  go : Term → List Nat → List Nat
    | .app f a, acc =>
      let (hs, ps) := spine f
      acc ++ hs ++ (if ps.headD false then [] else go a [])
    | .lam d b, acc | .pi _ d b, acc => go b (go d acc)
    | .proj _ _ e, acc => go e acc
    | .asc t e, acc => go e (go t acc)
    | .hole i, acc => acc ++ [i]
    | _, acc => acc

/-- What the check says of a formula. -/
inductive Verdict where
  /-- one way, with nothing left open, and it is the statement -/
  | one
  /-- one way, but the page leaves these holes open -/
  | open_ (holes : List Nat) (w : Way)
  /-- the statement's, but it is not found to follow the rules -/
  | untyped (w : Way)
  /-- several ways -/
  | several (ws : List Way)
  /-- one way, but the statement is another -/
  | other (w : Way)
  /-- no way: the reading is not well typed -/
  | none
  /-- too many ways to list -/
  | over

/-- Whether the formula passes. -/
def Verdict.isOne : Verdict → Bool
  | .one => true
  | _ => false

/-- The ways to complete a reading at the type `τ`. `Γ` gives the types of the variables.
A way is dropped only for another that is the same: the same term, type, and assignment.
So every way that the search goes on with is one that it found, and none stands for
another with more conversions. -/
def completions (T : Table) (Γ : Scope) (e : Reading) (τ : Option Term) : Option (List Way) := do
  let hs := match τ with | some τ => τ.holes [] | none => []
  let n := above 0 {} (e.holes ++ Γ.holes ++ hs)
  let want : Want := τ.bind (wants T Γ n {})
  let hs := want.holes ++ hs
  let n := above n {} hs
  let ws ← ways T e true Γ (fun _ => true) n {} [] want
  let ws := match τ with
    | some τ => ws.flatMap (fit T Γ [] τ n hidden)
    | none => ws
  cap (prune true (fun _ => true) ws)

/-- **What the page says**, found from the page and the tables: the statement is not
asked. -/
def decode (T : Table) (Γ : Scope) (e : Reading) (τ : Option Term) : Except Verdict Way :=
  match completions T Γ e τ with
  | none => .error .over
  | some [] => .error .none
  | some [w] =>
    let left := (fill w.asg depth w.term).open_ T
    if !left.isEmpty then .error (.open_ left w)
    else .ok w
  | some ws => .error (.several ws)

/-- Whether what the page says is the statement. What the page shows is the
statement's own, up to the writing of literals. What it hides (`hidden`, inside a
hole) is the statement's up to the unfolding of abbreviations. -/
def same (T : Table) (asg : Asg) : (fuel : Nat) → (hidden : Bool) → (a s : Term) → Bool
  | 0, _, _, _ => false
  | fuel + 1, hidden, a, s =>
    match a, s with
    | .hole i, _ => match asg.map[i]? with
      | some t => same T asg fuel true t s
      | none => false
    | .lam (.asc (.free x) d) b, .lam d' b' => same T asg fuel hidden d d' && same T asg fuel hidden b (b'.inst (.free x))
    | .pi _ (.asc (.free x) d) b, .pi _ d' b' => same T asg fuel hidden d d' && same T asg fuel hidden b (b'.inst (.free x))
    | .lam d b, .lam d' b' | .pi _ d b, .pi _ d' b' => same T asg fuel hidden d d' && same T asg fuel hidden b b'
    | .proj _ i e, .proj _ j e' => i = j && same T asg fuel hidden e e'
    | _, _ =>
      if a = s then true else
      let proofs := match a.head with
        | .const n => ((T.const n).map fun (c : Const) => c.type.proofArgs).getD []
        | .sort => [true]
        | _ => []
      let here := a.args.length = s.args.length && !a.args.isEmpty && same T asg fuel hidden a.head s.head &&
        (a.args.zip s.args).zipIdx.all fun ((x, y), i) => proofs.getD i false || same T asg fuel hidden x y
      if here then true
      else
        let a := fill asg depth a
        if (a.literal T).isSome then a.literal T = s.literal T
        else if hidden then
          let a' := whnf T {} depth a
          let s' := whnf T {} depth s
          if a' = a && s' = s then false else same T asg fuel hidden a' s'
        else false

/-- **The check**: the page says something, and it is the statement `s`. -/
def check (T : Table) (Γ : Scope) (e : Reading) (s : Term) (τ : Option Term) : Verdict :=
  match decode T Γ e τ with
  | .error v => v
  | .ok w => if same T w.asg 10000 false w.term s then .one else .other w

/-! ## A reading, from a term with holes -/

/-- Give each binder a variable of its own, from `m`. `xs` are those already open. -/
def Reading.of : Term → (xs : List Nat) → (m : Nat) → Reading × Nat
  | .hole i, _, m => (.gap i, m)
  | .var i, xs, m => (.free (xs.getD i 0), m)
  | .free i, _, m => (.free i, m)
  | .sort, _, m => (.sort, m)
  | .const n, _, m => (.const n, m)
  | .num n, _, m => (.num n, m)
  | .str s, _, m => (.str s, m)
  | .app f (.hole i), xs, m => let (f, m) := of f xs m; (.hid f i, m)
  | .app f a, xs, m =>
    let (f, m) := of f xs m
    let (a, m) := of a xs m
    (.app f a, m)
  | .lam d b, xs, m =>
    let (d, m) := of d xs m
    let x := if d matches .gap _ then quiet + m else m
    let (b, k) := of b (x :: xs) (m + 1)
    (.lam x d b, k)
  | .pi c d b, xs, m =>
    let (d, m) := of d xs m
    let used := b.uses
    let (b, k) := of b (m :: xs) (m + 1)
    (if used then .pi c m d b else .imp c d b, k)
  | .asc t e, xs, m =>
    let (t, m) := of t xs m
    let (e, m) := of e xs m
    (.asc t e, m)
  | .proj .., _, m => (.gap m, m + 1)

/-- Make a hole of each variable, and of each field of one that is a type or
instance of its own; `f` numbers them. -/
def Term.general (f : Term → Term) : Term → Term
  | .free i => f (.free i)
  | .app g a => .app (g.general f) (a.general f)
  | .lam d b => .lam (d.general f) (b.general f)
  | .pi k d b => .pi k (d.general f) (b.general f)
  | .proj s i e => if e.head matches .free _ && e.closed then f (.proj s i e) else .proj s i (e.general f)
  | .asc t e => .asc (t.general f) (e.general f)
  | t => t

/-- What `general` makes holes of, in order. -/
def Term.parts : Term → List Term → List Term
  | .free i, acc => if acc.contains (.free i) then acc else acc ++ [.free i]
  | .app f a, acc => a.parts (f.parts acc)
  | .lam d b, acc | .pi _ d b, acc => b.parts (d.parts acc)
  | .proj s i e, acc =>
    if e.head matches .free _ && e.closed then (if acc.contains (.proj s i e) then acc else acc ++ [.proj s i e]) else e.parts acc
  | .asc t e, acc => e.parts (t.parts acc)
  | _, acc => acc

mutual
/-- A type with every type in it in head normal form. -/
def normal (T : Table) : (fuel : Nat) → Term → Term
  | 0, t => t
  | fuel + 1, t =>
    let w := whnf T {} depth t
    let w := if (headOf T w).isSome then w else t
    match w with
    | .app f a => .app (normalSpine T fuel f) (normal T fuel a)
    | .pi k d b => .pi k (normal T fuel d) (normal T fuel b)
    | w => w
/-- The arguments of a head that is normal already. -/
def normalSpine (T : Table) : (fuel : Nat) → Term → Term
  | 0, t => t
  | fuel + 1, t => match t with
    | .app f a => .app (normalSpine T fuel f) (normal T fuel a)
    | t => t
end

/-- A term with its numerals replaced. -/
def Term.mapNums (f : Nat → Term) : Term → Term
  | .num n => f n
  | .app g a => .app (g.mapNums f) (a.mapNums f)
  | t => t

/-- A row of the table of instances: its variables are made holes, from 0. An
instance of `OfNat`, the class `lit`, is the same for every number. -/
def row (T : Table) (lit : Nat) (g t : Term) : Term × Term :=
  let g := normal T depth g
  let t := normal T depth t
  let (g, t) := match g with
    | .app (.app (.app (.const c) _) _) (.num n) =>
      let f (k : Nat) : Term := if k = n then .free 0xffffffff else .num k
      if c = lit then (g.mapNums f, t.mapNums f) else (g, t)
    | _ => (g, t)
  -- the levels that Lean left open are holes already: they are numbered first
  let hs := (t.holes (g.holes [])).eraseDups
  let xs := t.parts (g.parts [])
  let f (e : Term) : Term :=
    (e.mapHoles fun j => .hole (hs.findIdx (· == j))).general fun x => .hole (hs.length + xs.findIdx (· == x))
  (f g, f t)

end Completion
