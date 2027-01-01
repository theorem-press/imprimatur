/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Valid

/-!
# A block, as one reading of a statement

A block of prose says: let there be these variables, assume this, then that. Put
together, its formulas read as one closed statement: `∀`, `→`, and what the words of the
conclusion say. So what is proved of a formula holds of a block, with nothing in scope:
the types of the variables are read from the page too.
-/

namespace Completion

variable {T : Table}

/-- What a conclusion says, in words. -/
inductive Claim (α : Type) where
  /-- a formula -/
  | formula (f : α)
  /-- (1) …, (2) …, and … -/
  | all (fs : List α)
  /-- … if and only if … -/
  | iff (l r : α)
  /-- the two sides of a definition's row -/
  | row (l r : α)
  /-- there is `x` such that … -/
  | exists_ (x : α) (c : Claim α)
deriving Repr, Inhabited

/-- What a block says of one statement, over its formulas. A variable that has no type
is one that a rule or a definition uses without a word. -/
structure Sentence (α : Type) where
  /-- the variables, each with what it ranges over -/
  vars : List (α × Option α) := []
  /-- in a rule or a definition, the type of each variable, which the page gives beside
  it, in its tooltip; `none` where the sentence declares its variables -/
  given : Option (List (Nat × Term)) := none
  /-- what is assumed: what the letters of a convention say, and what the block shows -/
  hyps : List α := []
  /-- the statement's assumptions in that order, by name; empty where they are in order -/
  order : List Nat := []
  /-- what is concluded -/
  concl : Claim α
deriving Repr, Inhabited

/-- A claim, over what is made of its formulas. -/
def Claim.map {α β : Type} (f : α → β) : Claim α → Claim β
  | .formula x => .formula (f x)
  | .all xs => .all (xs.map f)
  | .iff l r => .iff (f l) (f r)
  | .row l r => .row (f l) (f r)
  | .exists_ x c => .exists_ (f x) (c.map f)

/-- The constants that the words stand for. -/
structure Words where
  /-- `And` -/
  and : Nat
  /-- `Iff` -/
  iff : Nat
  /-- `Exists` -/
  exists_ : Nat
  /-- `False` -/
  false_ : Nat
  /-- what a row of a definition says: its left side is the right, and is not converted -/
  row : Nat
  /-- the right side of a row: what it gives -/
  gives : Nat
  /-- the classes: an assumption of one is an instance, on which the rest may rest -/
  classes : List Nat := []

/-- What a claim denotes. Holes for what the words do not say are numbered from `m`. -/
def Claim.reading (W : Words) : Claim Reading → (m : Nat) → Option Reading
  | .formula f, _ => some f
  | .all fs, _ => conj fs
  | .iff l r, _ => some (.app (.app (.const W.iff) l) r)
  | .row l r, m => some (.app (.app (.hid (.const W.row) m) l) (.app (.hid (.const W.gives) (m + 1)) r))
  | .exists_ (.free x) c, m => do some (.app (.hid (.const W.exists_) m) (.lam x (.gap (m + 1)) (← c.reading W (m + 2))))
  | .exists_ _ _, _ => none
where
  conj : List Reading → Option Reading
    | [] => none
    | [f] => some f
    | f :: fs => do some (.app (.app (.const W.and) f) (← conj fs))

/-- The variables of a reading that are not bound in it, in order. -/
def Reading.frees : Reading → List Nat
  | .free x => [x]
  | .hid f _ => f.frees
  | .app f a => f.frees ++ a.frees
  | .lam x d b | .pi _ x d b => d.frees ++ b.frees.filter (· ≠ x)
  | .imp _ d b => d.frees ++ b.frees
  | .asc t e => t.frees ++ e.frees
  | _ => []

/-- The variables of a term. -/
def Term.frees : Term → List Nat → List Nat
  | .free i, acc => if acc.contains i then acc else i :: acc
  | .app f a, acc => a.frees (f.frees acc)
  | .lam d b, acc | .pi _ d b, acc => b.frees (d.frees acc)
  | .proj _ _ e, acc => e.frees acc
  | .asc t e, acc => e.frees (t.frees acc)
  | _, acc => acc

/-- **The one reading of a block.** With it, the variables in the order the page has
them. -/
def Sentence.reading (T : Table) (W : Words) (s : Sentence Reading) (m : Nat) : Option (Reading × List Nat) := do
  let c ← s.concl.reading W m
  let body := s.hyps.zipIdx.foldr (fun (h, i) b =>
    if W.classes.contains h.lead then .pi .plain (m + 60000 + i) h b else .imp .plain h b) c
  let vs ← match s.given with
    | none => s.vars.mapM fun (x, t) => match x with | .free x => some (x, t.getD .sort) | _ => none
    | some ts =>
      -- those that the formulas use, and those that their types use
      let need := ts.foldr (fun (x, t) xs => if xs.contains x then t.frees xs else xs) body.frees
      some ((ts.filter fun (x, _) => need.contains x).map fun (x, t) => (x, (Reading.of t [] (m + 1000 * (x + 1))).1))
  -- in `V ∈ Val`, `Val` may be no type, but say something of `V`
  let odd (t : Reading) : Bool := s.given.isNone && match completions T [] t (some .sort) with | some [] => true | _ => false
  let vs' := vs.map fun (x, t) => (x, t, odd t)
  let body := vs'.foldr (fun (x, t, o) b => if o then .imp .plain (.app t (.free x)) b else b) body
  return (vs'.foldr (fun (x, t, o) b => .pi .plain x (if o then .gap (m + 50000 + x) else t) b) body, vs.map (·.1))

/-! ## A formula of several readings -/

/-- The one reading of `rs` that anything completes, if there is one and no other. -/
def alone (T : Table) (Γ : Scope) (τ : Option Term) (rs : List Reading) : Option Reading :=
  match rs.filter fun r => match completions T Γ r τ with | some [] => false | _ => true with
  | [r] => some r
  | _ => none

/-- Of the readings of a formula, all but the one that `alone` finds say nothing. With
`page_determines`, which is of that one, the formula determines its statement. -/
theorem alone_ok (hS : T.Sane) (hT : T.Clean) {Γ : Scope} {τ : Option Term} {rs : List Reading} {r : Reading} (hp : Plain Γ τ)
    (h : alone T Γ τ rs = some r) :
    r ∈ rs ∧ ∀ r' ∈ rs, r' ≠ r → ¬ ∃ σ t C, Closed σ ∧ Reads (conversion hS) σ Γ r' τ t C := by
  unfold alone at h
  split at h
  · next r₀ hf =>
    cases h
    have mem : ∀ r', r' ∈ rs.filter _ ↔ r' = r := fun r' => by rw [hf]; simp
    refine ⟨(List.mem_filter.mp ((mem r).mpr rfl)).1, fun r' hr hne => ?_⟩
    apply refused hT hp
    cases hc : completions T Γ r' τ with
    | none => exact absurd ((mem r').mp (List.mem_filter.mpr ⟨hr, by simp [hc]⟩)) hne
    | some ws => cases ws with
      | nil => rfl
      | cons w ws => exact absurd ((mem r').mp (List.mem_filter.mpr ⟨hr, by simp [hc]⟩)) hne
  · cases h

/-! ## The statement, as a block shows it -/

/-- A statement opened: its variables, what it assumes, and its conclusion. -/
structure Opened where
  /-- each with its type -/
  vars : List (Nat × Term) := []
  /-- each with a name, for one that is an instance may be used in what follows -/
  hyps : List (Nat × Term) := []
  /-- what it concludes -/
  concl : Term
deriving Repr, Inhabited, BEq

/-- Open a statement with the variables `ids`. -/
def Term.opened : List Nat → Term → Opened → Opened
  | x :: ids, .pi k d b, o =>
    let o := if k = .plain then { o with vars := o.vars ++ [(x, d)] } else { o with hyps := o.hyps ++ [(x, d)] }
    Term.opened ids (b.inst (.free x)) o
  | _, t, o => { o with concl := t }

/-- The statement again, its variables in the order `xs`, and then what it assumes, in
the order `hs`, or as it is if that is empty. This
says the same, for the order of quantifiers and of assumptions does not matter where
none rests on a later one: then the result has no variable left. -/
def Opened.shown (o : Opened) (xs hs : List Nat) : Option Term := do
  guard (xs.length = o.vars.length && xs.eraseDups.length = xs.length)
  let vs ← xs.mapM fun x => (o.vars.lookup x).map ((x, ·))
  let hs := if hs.isEmpty then o.hyps.map (·.1) else hs
  guard (hs.length = o.hyps.length && hs.eraseDups.length = hs.length)
  let ps ← hs.mapM fun h => (o.hyps.lookup h).map ((h, ·))
  let body := ps.foldr (fun (h, p) b => .pi .plain p (b.close h)) o.concl
  let t := vs.foldr (fun (x, d) b => .pi .plain d (b.close x)) body
  guard (t.pure && t.closed)
  return t

/-! ## The check -/

/-- In a definition whose rows are read in order, a row says that no row above it
applies: for all of these variables, not this pattern. -/
def Term.denies (false_ : Nat) : Term → Bool
  | .pi _ _ b => b == .const false_ || b.denies false_
  | _ => false

/-- What the check says of a block. -/
inductive BlockVerdict where
  /-- it says one thing, and that is the statement -/
  | one
  /-- the same, for a row of a definition, where no row above it applies -/
  | first
  /-- the page does not show every variable of the statement, or not in an order that may be -/
  | hidden
  /-- no reading is recorded for some formula -/
  | unread
  /-- how many ways to read the block's formulas give a statement -/
  | readings (n : Nat)
  /-- it is the statement's, but is not found to follow the rules -/
  | untyped
  /-- it has one, but -/
  | not (v : Verdict)

/-- Whether the block passes. -/
def BlockVerdict.passed : BlockVerdict → Bool
  | .one | .first => true
  | _ => false

/-- Every choice of one from each. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => (choices rest).flatMap fun ys => xs.map (· :: ys)

/-- The sentence with a choice of readings for its formulas, which it numbers. -/
def Sentence.at_ (s : Sentence Nat) (rs : List Reading) : Sentence Reading :=
  let f (i : Nat) := rs.getD i .sort
  { vars := s.vars.map fun (x, t) => (f x, t.map f), given := s.given, order := s.order, hyps := s.hyps.map f, concl := s.concl.map f }

/-- The reading with its holes numbered from `m`. -/
def Reading.shift (m : Nat) : Reading → Reading
  | .gap i => .gap (m + i)
  | .hid f i => .hid (f.shift m) (m + i)
  | .app f a => .app (f.shift m) (a.shift m)
  | .lam x d b => .lam x (d.shift m) (b.shift m)
  | .pi k x d b => .pi k x (d.shift m) (b.shift m)
  | .imp k d b => .imp k (d.shift m) (b.shift m)
  | .asc t e => .asc (t.shift m) (e.shift m)
  | r => r

/-- Whether a choice of readings might be a statement: whether anything completes it. -/
def alive (T : Table) (W : Words) (s : Sentence Nat) (m : Nat) (rs : List Reading) : Bool :=
  match (s.at_ rs).reading T W m with
  | none => false
  | some (r, _) => match completions T [] r (some .sort) with
    | some [] => false
    | _ => true

/-- In a definition, whose rows are read in order, a row's statement also says that no
row above it applies; what it assumes besides is left out. -/
def Opened.asRow (W : Words) (s : Sentence Nat) (o : Opened) : Option Opened :=
  match s.concl with
  | .row .. => if s.hyps.isEmpty && !o.hyps.isEmpty && o.hyps.all (·.2.denies W.false_) then some { o with hyps := [] } else none
  | _ => none

/-- How many choices of readings are looked at, at the most. -/
def most : Nat := 1024

/-- Check a block: `fs` are the readings of its formulas, which `s` numbers, and `o` is
the statement, opened. -/
def checkBlock (T : Table) (W : Words) (s : Sentence Nat) (fs : List (List Reading)) (o : Opened) (m : Nat) : BlockVerdict :=
  if fs.any (·.isEmpty) then .unread else
  let n := fs.foldl (fun n rs => n * rs.length) 1
  if n > most then .readings n else
  match (choices fs).filter (alive T W s m) with
  | [rs] => match (s.at_ rs).reading T W m with
    | none => .unread
    | some (r, xs) =>
      let row := o.asRow W s
      match (row.getD o).shown xs s.order with
      | none => .hidden
      | some t =>
        if passes T [] r t (some .sort) then (if row.isSome then .first else .one) else
        match check T [] r t (some .sort) with
        | .one => .untyped
        | v => .not v
  | live => .readings live.length

/-! ## What the check shows -/

/-- What `page_determines` says of a reading `r` and a statement `t`, with nothing in
scope. -/
def Settles {T : Table} (hS : T.Sane) (r : Reading) (t : Term) : Prop :=
  ∃ w, decode T [] r (some .sort) = .ok w ∧ same T w.asg 10000 false w.term t = true ∧
    (∃ σ C, Closed σ ∧ Reads (conversion hS) σ [] r (some .sort) (fill w.asg depth w.term) C ∧ Among C w.sites ∧ Among w.sites C) ∧
    (fill w.asg depth w.term).open_ T = [] ∧
    ∀ σ t C, Closed σ → Reads (conversion hS) σ [] r (some .sort) t C →
      Among w.sites C ∧ (Among C w.sites → ∃ σ', Closed σ' ∧ Conv' T t ((fill w.asg depth w.term).sub σ'))

/-- No term completes what the block says when its formulas are read as `rs`. -/
def Dead {T : Table} (hS : T.Sane) (W : Words) (s : Sentence Nat) (m : Nat) (rs : List Reading) : Prop :=
  ∀ r xs, (s.at_ rs).reading T W m = some (r, xs) → ¬ ∃ σ t C, Closed σ ∧ Reads (conversion hS) σ [] r (some .sort) t C

theorem dead (hS : T.Sane) (hT : T.Clean) {W : Words} {s : Sentence Nat} {m : Nat} {rs : List Reading}
    (h : alive T W s m rs = false) : Dead hS W s m rs := by
  intro r xs hr
  unfold alive at h
  rw [hr] at h
  dsimp only at h
  split at h
  · next hc => exact refused hT plain_sort hc
  · cases h
where
  plain_sort : Plain [] (some .sort) := ⟨by simp, by simp [Term.top]⟩

/-- **A block determines its statement.** Where the check passes, one choice `rs` of the
readings of its formulas makes of the block a closed reading `r`; the statement, with its
variables in the page's order, is the least completion of `r`; and by no other choice
does the block say anything. For a row of a definition, the statement is without the
assumption that no row above it applies. -/
theorem block_determines (hS : T.Sane) (hT : T.Clean) {W : Words} {s : Sentence Nat} {fs : List (List Reading)} {o : Opened} {m : Nat}
    (h : (checkBlock T W s fs o m).passed = true) :
    ∃ rs ∈ choices fs, ∃ r xs t, (s.at_ rs).reading T W m = some (r, xs) ∧
      ((o.asRow W s).getD o).shown xs s.order = some t ∧ Settles hS r t ∧
      ∀ rs' ∈ choices fs, rs' ≠ rs → Dead hS W s m rs' := by
  unfold checkBlock at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · next rs hf =>
    have mem : ∀ rs', rs' ∈ (choices fs).filter (alive T W s m) ↔ rs' = rs := by intro rs'; rw [hf]; simp
    split at h
    · cases h
    · next r xs hr =>
      split at h
      · cases h
      · next t ht =>
        split at h
        · next hp =>
          refine ⟨rs, (List.mem_filter.mp ((mem rs).mpr rfl)).1, r, xs, t, hr, ht, page_determines hS hT dead.plain_sort hp, ?_⟩
          intro rs' hm hne
          apply dead hS hT
          cases ha : alive T W s m rs' with
          | false => rfl
          | true => exact absurd ((mem rs').mp (List.mem_filter.mpr ⟨hm, ha⟩)) hne
        · split at h <;> cases h
  · cases h

end Completion
