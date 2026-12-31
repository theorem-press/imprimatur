/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Block

/-!
# The file that the extractor writes

`imprimatur-export --completion FILE` writes a line for each thing it says
(docs/completion.md, The file). This module reads it, checks what the theorems ask of the
tables, and checks each formula and each block. All of it is a function of the text.
-/

namespace Completion

open Std (HashMap)

/-- What the file says. -/
structure File where
  /-- the terms, by number -/
  terms : Array Term := #[]
  /-- the names of the constants -/
  names : HashMap Nat String := {}
  /-- the constants -/
  consts : HashMap Nat Const := {}
  /-- the constructors of structures, each with how many parameters it takes -/
  ctors : HashMap Nat Nat := {}
  /-- the conversions -/
  convs : List Conv := []
  /-- the instances that the document uses, and their neighbours -/
  rows : List (Term × Term) := []
  /-- the classes -/
  classes : List Nat := []
  /-- the constants that take their arguments as the page shows them -/
  strict : List Nat := []
  /-- the first number that is no variable's and no hole's -/
  next : Nat := 0
  /-- the constants by which literals are typed: ℕ, strings, `OfNat.ofNat`, its instance
  for ℕ, and its class -/
  literals : Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0)
  /-- the constants that the words of a block stand for -/
  words : Words := { and := 0, iff := 0, exists_ := 0, false_ := 0, row := 0, gives := 0 }
  /-- the lines of the formulas and of the blocks -/
  items : Array (List String × String) := #[]
deriving Inhabited

/-- Reading the words of a line; `none` where they are not what is expected. -/
abbrev Tok := StateT (List String) Option

/-- The next word. -/
def Tok.word : Tok String := fun
  | [] => none
  | w :: ws => some (w, ws)

/-- A number. -/
def Tok.num : Tok Nat := do (← word).toNat?

/-- As many as the next number says. -/
def Tok.many {α : Type} (p : Tok α) : Tok (List α) := do (List.range (← num)).mapM fun _ => p

/-- One of the file's terms. -/
def File.term (d : File) : Tok Term := do d.terms[← Tok.num]?

/-- A term's line. -/
def File.termLine (d : File) : Tok Term := do
  match ← Tok.word with
  | "h" => return .hole (← Tok.num)
  | "v" => return .var (← Tok.num)
  | "x" => return .free (← Tok.num)
  | "s" => return .sort
  | "c" => return .const (← Tok.num)
  | "a" => return .app (← d.term) (← d.term)
  | "l" => return .lam (← d.term) (← d.term)
  | "p" =>
    let k ← match ← Tok.word with
      | "i" => pure Kind.inst | "q" => pure .proof | "e" => pure .plain | _ => failure
    return .pi k (← d.term) (← d.term)
  | "n" => return .num (← Tok.num)
  | "j" => return .proj (← Tok.num) (← Tok.num) (← d.term)
  | "y" => return .asc (← d.term) (← d.term)
  | "u" => fun ws => some (.str (" ".intercalate ws), [])
  | _ => failure

/-- A line, whatever it is. -/
def File.line (d : File) (l : String) : Option File := do
  let (ws, said) := match l.splitOn " | " with
    | w :: rest => (w.splitOn " ", " | ".intercalate rest)
    | [] => ([], "")
  let get {α : Type} (p : Tok α) (ws : List String) : Option α := do
    let (a, []) ← p.run ws | none
    return a
  match ws with
  | "T" :: _ => return { d with terms := d.terms.push (← get d.termLine ((l.splitOn " ").drop 1)) }
  | "N" :: i :: n => return { d with names := d.names.insert (← i.toNat?) (" ".intercalate n) }
  | ["K", n, t, v, r] =>
    let value ← if v = "-" then pure none else some <$> get d.term [v]
    return { d with consts := d.consts.insert (← n.toNat?) { type := ← get d.term [t], value, rigid := r = "1" } }
  | ["C", c, n] => return { d with ctors := d.ctors.insert (← c.toNat?) (← n.toNat?) }
  | ["V", f, a, i] => return { d with convs := d.convs ++ [⟨← f.toNat?, ← a.toNat?, ← i.toNat?⟩] }
  | ["Q", c] => return { d with strict := (← c.toNat?) :: d.strict }
  | ["M", c] => return { d with classes := (← c.toNat?) :: d.classes }
  | "D" :: ws => return { d with rows := (← get (do return (← d.term, ← d.term)) ws) :: d.rows }
  | "S" :: ws => get (do
      let next ← Tok.num
      let [nat, str, _, ofNat, ofNatNat, ofNatC, and, iff, ex, no, row, gives] ← (List.range 12).mapM fun _ => Tok.num | failure
      return { d with next, literals := (nat, str, ofNat, ofNatNat, ofNatC), words := { and, iff, exists_ := ex, false_ := no, row, gives } }) ws
  | "F" :: _ | "B" :: _ => return { d with items := d.items.push (ws.filter (· ≠ ""), said) }
  | [""] => return d
  | _ => none

/-- Read a file; or the number of the first line that cannot be read. -/
def File.parse (ls : Array String) : Except Nat File :=
  ls.toList.zipIdx.foldlM (init := {}) fun d (l, i) => match d.line l with
    | some d => .ok d
    | none => .error (i + 1)

/-- The tables, with `rows` for instances. -/
def File.table (d : File) (rows : List (Term × Term)) : Table :=
  let (nat, string, ofNat, ofNatNat, _) := d.literals
  { const := (d.consts[·]?), ctor := (d.ctors[·]?), convs := d.convs, nat, string, insts := rows, strict := d.strict.contains, ofNat, ofNatNat }

/-- Whether the instance `t` of `g` has `t'` of `g'` for a case. -/
def covers (T : Table) (g t g' t' : Term) : Bool :=
  let up := Term.mapHoles fun j => .hole (1000000 + j)
  let still := Term.mapHoles fun j => .free (2000000 + j)
  match unify T depth true {} (still g') (up g) with
  | some asg => fill asg depth (up t) == still t'
  | none => false

/-- The rows of the table: the instances, each over its variables, but for those that
another has for a case; and that of a numeral of ℕ, whether or not one is written. -/
def File.instances (d : File) : List (Term × Term) :=
  let T := d.table []
  let (nat, _, _, ofNatNat, ofNatC) := d.literals
  let rows := ((.app (.app (.const ofNatC) (.const nat)) (.hole 0), .app (.const ofNatNat) (.hole 0)) ::
    d.rows.map fun (g, t) => row T ofNatC g t).eraseDups
  rows.zipIdx.filterMap fun ((g, t), i) =>
    if rows.zipIdx.any fun ((g', t'), j) => i != j && covers T g' t' g t && (j < i || !covers T g t g' t') then none else some (g, t)

/-- What the theorems ask of the tables (`Table.Clean`, `Table.Sane`): the constants, and
the instances and conversions, of which it does not hold. -/
def File.faults (d : File) (rows : List (Term × Term)) : List String :=
  let name (n : Nat) := d.names.getD n (toString n)
  (d.consts.toList.filterMap fun (n, c) =>
    let ok := c.type.top == 0 && c.type.closed && match c.value with
      | some v => v.top == 0 && v.closed && v.pure && !c.rigid && (d.ctors[n]?).isNone
      | none => true
    if ok then none else some (name n)) ++
  (rows.filterMap fun (g, t) => if g.closed && t.closed then none else some "an instance") ++
  d.convs.filterMap fun c => match d.consts[c.fn]? with
    | some k => if c.args ≤ k.type.arity then none else some (name c.fn)
    | none => none

/-! ## The items -/

/-- What the check says of an item, in words, with the ways or the terms that bear it
out. -/
structure Said where
  /-- whether it passes -/
  ok : Bool
  /-- the verdict -/
  verdict : String
  /-- the terms that show why -/
  terms : List Term := []
deriving Inhabited

/-- What a verdict says. -/
def Verdict.said : Verdict → Said
  | .one => ⟨true, "it is the statement", []⟩
  | .other w => ⟨false, "it says something else", [fill w.asg depth w.term]⟩
  | .open_ _ w => ⟨false, "it leaves something open", [fill w.asg depth w.term]⟩
  | .untyped w => ⟨false, "it is not found to follow the rules", [fill w.asg depth w.term]⟩
  | .several ws => ⟨false, "it says several things", ws.map fun w => fill w.asg depth w.term⟩
  | .none => ⟨false, "it says nothing", []⟩
  | .over => ⟨false, "it may say too many things to list", []⟩

/-- What a block's verdict says. -/
def BlockVerdict.said : BlockVerdict → Said
  | .one => ⟨true, "it is the statement", []⟩
  | .first => ⟨true, "it is the statement, where no row above applies", []⟩
  | .untyped => ⟨false, "it is not found to follow the rules", []⟩
  | .hidden => ⟨false, "it does not show every variable", []⟩
  | .unread => ⟨false, "a formula has no reading", []⟩
  | .readings 0 => ⟨false, "it says nothing, however its formulas are read", []⟩
  | .readings n => ⟨false, if n > most then "it may be read in too many ways" else "it may be read in several ways", []⟩
  | .not v => v.said

/-- A formula: its type, the term, its readings, and the variables in scope. -/
def File.formula (d : File) (T : Table) : Tok (Said × Term) := do
  let τ ← d.term
  let s ← d.term
  let es ← Tok.many d.term
  let ws ← get
  let Γ ← (List.range (ws.length / 2)).mapM fun _ => return (← Tok.num, ← d.term)
  let plain := τ.top == 0 && Γ.all fun (_, t) => t.top == 0 && t.closed
  if !plain then return (⟨false, "its types are not plain", []⟩, s)
  let rs := (es.map fun e => (Reading.of e [] (d.next + 1)).1).eraseDups
  match rs.filter fun r => match completions T Γ r (some τ) with | some [] => false | _ => true with
  | [r] => return (if passes T Γ r s (some τ) then Verdict.one.said else match check T Γ r s (some τ), decode T Γ r (some τ) with
      | .one, .ok w => (Verdict.untyped w).said
      | v, _ => v.said, s)
  | [] => return (Verdict.none.said, s)
  | _ => return (⟨false, "it may be read in several ways", []⟩, s)

/-- A conclusion, over the numbers of its readings' terms. -/
def claim : (fuel : Nat) → Tok (Claim (List Nat))
  | 0 => failure
  | fuel + 1 => do
    let piece := Tok.many Tok.num
    match ← Tok.word with
    | "F" => return .formula (← piece)
    | "J" => return .all (← Tok.many piece)
    | "I" => return .iff (← piece) (← piece)
    | "E" => return .exists_ (← piece) (← claim fuel)
    | _ => failure

/-- The formulas of a conclusion. -/
def Claim.parts {α : Type} : Claim α → List α
  | .formula f => [f]
  | .all fs => fs
  | .iff l r | .row l r => [l, r]
  | .exists_ x c => x :: c.parts

/-- A sentence with its formulas numbered, and the formulas. -/
def Sentence.numbered (s : Sentence (List Nat)) : Sentence Nat × List (List Nat) :=
  let fs := (s.vars.flatMap (fun (x, t) => x :: t.toList) ++ s.hyps ++ s.concl.parts).eraseDups
  let at_ (f : List Nat) := fs.findIdx (· == f)
  ({ vars := s.vars.map fun (x, t) => (at_ x, t.map at_), given := s.given, order := s.order, hyps := s.hyps.map at_, concl := s.concl.map at_ }, fs)

/-- A block: its kind, the statement with the numbers of its variables, and the sentence.
Each formula's variables and holes are numbered apart. -/
def File.block (d : File) (T : Table) : Tok (Said × Term) := do
  let kind ← Tok.word
  let s ← d.term
  let ids ← Tok.many Tok.num
  let piece := Tok.many Tok.num
  let groups ← Tok.many do
    let ns ← Tok.many piece
    let t ← match ← Tok.word with
      | "S" => pure none
      | "T" => some <$> piece
      | _ => failure
    return (ns, t)
  let hyps ← Tok.many piece
  let c ← claim 64
  let c := match c with | .iff l r => if kind = "clause" then .row l r else .iff l r | c => c
  -- what the letters say comes first
  let said ← Tok.many Tok.num
  let order ← Tok.many Tok.num
  let (shape, fs) := Sentence.numbered { vars := groups.flatMap fun (ns, t) => ns.map (·, t), hyps := said.map ([·]) ++ hyps, order, concl := c }
  let base := d.next + 1
  let rs ← fs.zipIdx.mapM fun (f, i) => do
    let ts ← f.mapM fun t => (d.terms[t]? : Option Term)
    return (ts.map fun t => (Reading.of t [] (base + 10000 * i)).1.shift (base + 2000000 + 100000 * i)).eraseDups
  let o := Term.opened ids s { concl := .sort }
  let shape := if kind = "prose" then shape else { shape with given := some o.vars }
  return ((checkBlock T { d.words with classes := d.classes } shape rs o (base + 1000000)).said, s)

/-- What the check says of a line: `none` where the line cannot be read. -/
def File.item (d : File) (T : Table) (ws : List String) : Option (Said × Term) := do
  let (r, []) ← (match ws with
    | "F" :: ws => (d.formula T).run ws
    | "B" :: ws => (d.block T).run ws
    | _ => none) | none
  return r

/-- A term, to be read: `at_` is 1 for what is applied, 2 for an argument, and else 0. -/
def File.show (d : File) : Term → (at_ : Nat := 0) → String
  | .hole i, _ => s!"?{i}" | .var i, _ => s!"#{i}" | .free i, _ => s!"x{i}" | .sort, _ => "Sort"
  | .const n, _ => d.names.getD n (toString n)
  | .app f a, k => wrap (k = 2) s!"{d.show f 1} {d.show a 2}"
  | .lam t b, k => wrap (k ≠ 0) s!"fun ({d.show t}) => {d.show b}"
  | .pi _ t b, k => wrap (k ≠ 0) s!"({d.show t}) → {d.show b}"
  | .num n, _ => toString n | .str s, _ => s.quote | .proj _ i e, _ => s!"{d.show e 2}.{i + 1}"
  -- a binder's variable and its type, or a term and the type that the page shows
  | .asc (.free x) t, _ => s!"x{x} : {d.show t}"
  | .asc t e, _ => s!"({d.show e} : {d.show t})"
where
  /-- in parentheses, where they are needed -/
  wrap (b : Bool) (s : String) : String := if b then s!"({s})" else s

end Completion
