/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Page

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
  /-- the constructors of structures, each with its structure and how many parameters it takes -/
  ctors : HashMap Nat (Nat × Nat) := {}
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
  /-- the constants that levels are written with: their type, zero, and the successor -/
  levels : Nat × Nat × Nat := (0, 0, 0)
  /-- the constants that the words of a block stand for -/
  words : Words := { and := 0, iff := 0, exists_ := 0, false_ := 0, row := 0, gives := 0 }
  /-- the notations of the document -/
  notns : Array Notn := #[]
  /-- what is known of constants, for reading -/
  lex : Lexicon := {}
  /-- the texts of the views, each with its name and its kind -/
  texts : Array (String × String × String) := #[]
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

/-- A word of the page, which was written without spaces. -/
def unword (w : String) : String := if w == "␀" then "" else ((w.replace "␣" " ").replace "⏎" "\n").replace "¦" "|"

/-- A word of the page. -/
def Tok.text : Tok String := unword <$> Tok.word

open Imprimatur.Validate (Prod Sym) in
/-- A symbol of a production. -/
def Tok.sym : (fuel : Nat) → Tok Sym
  | 0 => failure
  | fuel + 1 => do
    match ← Tok.word with
    | "t" => return .tok (← Tok.text)
    | "h" => return .hole (← Tok.text) (← Tok.num)
    | "v" => return .var
    | "l" => return .list (← Tok.many (Tok.sym fuel)) (← Tok.many Tok.text) (← Tok.num)
    | _ => failure

open Imprimatur.Validate (Prod) in
/-- A production. -/
def Tok.prod : Tok Prod := do
  let coercion := (← Tok.num) == 1
  let chain := (← Tok.num) == 1
  let prec ← Tok.num
  let name ← Tok.text
  let sort ← Tok.text
  let order ← fun
    | "-" :: ws => some (none, ws)
    | ws => (Tok.many Tok.num ws).map fun (o, ws) => (some o.toArray, ws)
  return { name, sort, prec, coercion, chain, order, syms := ← Tok.many (Tok.sym 50) }

/-- A tree. -/
def Tok.tree : (fuel : Nat) → Tok Tree
  | 0 => failure
  | fuel + 1 => do return .node (← Tok.text) (← Tok.many (Tok.tree fuel))

/-- What a production stands for, with its name. -/
def File.meaning (d : File) : Tok (String × Meaning) := do
  let name ← Tok.text
  let shape ← match ← Tok.word with
    | "plain" => pure Shape.plain | "chain" => pure .chain | "fold" => pure .fold | "none" => pure .none | _ => failure
  let synonym := (← Tok.num) == 1
  let parts ← Tok.many do
    match ← Tok.word with
    | "b" => return Part.binder
    | "e" => return .term (← Tok.num) (← Tok.many Tok.num)
    | _ => failure
  if shape = .none then let _ ← Tok.num; return (name, { shape, synonym, parts, term := .sort })
  return (name, { shape, synonym, parts, term := ← d.term })

/-- What a formula's letters stand for. -/
def File.letters (d : File) : Tok Letters := do
  let ls ← Tok.many do
    match ← Tok.word with
    | "n" => do let t ← Tok.text; let s ← Tok.text; let x ← Tok.num; return fun (l : Letters) => { l with vars := l.vars ++ [(t, s, x)] }
    | "b" => do let t ← Tok.text; return fun l => { l with bound := l.bound ++ [t] }
    | "o" => do let t ← Tok.text; let s ← Tok.text; let e ← d.term; return fun l => { l with code := l.code ++ [(t, s, e)] }
    | _ => failure
  return ls.foldl (fun l f => f l) {}

/-- Change the last notation. -/
def File.notn (d : File) (f : Notn → Notn) : File := { d with notns := d.notns.modify (d.notns.size - 1) f }

/-- A line, whatever it is. -/
def File.line (d : File) (l : String) : Option File := do
  let (ws, said) := match l.splitOn " | " with
    | w :: rest => ((w.splitOn " ").filter (· ≠ ""), " | ".intercalate rest)
    | [] => ([], "")
  let get {α : Type} (p : Tok α) (ws : List String) : Option α := do
    let (a, []) ← p.run ws | none
    return a
  match ws with
  | "T" :: _ => return { d with terms := d.terms.push (← get d.termLine ((l.splitOn " ").drop 1)) }
  | "N" :: i :: n => return { d with lex := { d.lex with named := d.lex.named.insert (" ".intercalate n) (← i.toNat?) }, names := d.names.insert (← i.toNat?) (" ".intercalate n) }
  | ["K", n, t, v, r] =>
    let value ← if v = "-" then pure none else some <$> get d.term [v]
    return { d with consts := d.consts.insert (← n.toNat?) { type := ← get d.term [t], value, rigid := r = "1" } }
  | ["C", c, s, n] => return { d with ctors := d.ctors.insert (← c.toNat?) (← s.toNat?, ← n.toNat?) }
  | ["V", f, a, i] => return { d with convs := d.convs ++ [⟨← f.toNat?, ← a.toNat?, ← i.toNat?⟩] }
  | ["U", c, k] => return { d with lex := { d.lex with levels := d.lex.levels.insert (← c.toNat?) (← k.toNat?) } }
  | ["Q", c] => return { d with strict := (← c.toNat?) :: d.strict }
  | ["M", c] => return { d with classes := (← c.toNat?) :: d.classes }
  | "D" :: ws => return { d with rows := (← get (do return (← d.term, ← d.term)) ws) :: d.rows }
  | "S" :: ws => get (do
      let next ← Tok.num
      let [nat, str, _, ofNat, ofNatNat, ofNatC, and, iff, ex, no, row, gives, level, lzero, lsucc] ← (List.range 15).mapM fun _ => Tok.num | failure
      return { d with next, levels := (level, lzero, lsucc), lex := { d.lex with ofNat }, literals := (nat, str, ofNat, ofNatNat, ofNatC), words := { and, iff, exists_ := ex, false_ := no, row, gives } }) ws
  | ["G", _] => return { d with notns := d.notns.push {} }
  | "P" :: ws => do
    let p ← get Tok.prod ws
    return d.notn fun n => { n with prods := n.prods.push p }
  | "R" :: ws => do
    let (name, m) ← get d.meaning ws
    return d.notn fun n => { n with meanings := n.meanings.insert name ((n.meanings[name]?).getD [] ++ [m]) }
  | "Y" :: ws => do
    let y ← get (do return (← Tok.text, ← Tok.many Tok.text, ← Tok.tree 500)) ws
    return d.notn fun n => { n with synonyms := n.synonyms ++ [y] }
  | ["O", t, s, e] => return { d with lex := d.lex.add (unword t) (unword s) (← get d.term [e]) }
  | ["A", c, s] => return { d with lex := { d.lex with shown := d.lex.shown.insert (← c.toNat?) ((unword s).toList.map (· == 'e')) } }
  | ["E", c, c'] => return { d with lex := { d.lex with pattern := d.lex.pattern.insert (← c.toNat?) (← c'.toNat?) } }
  | "L" :: ws => do
    let (c, c', order) ← get (do return (← Tok.num, ← Tok.num, ← Tok.many Tok.num)) ws
    return { d with lex := { d.lex with last := d.lex.last.insert c (c', order) } }
  | ["X", source, kind] => return { d with texts := d.texts.push (unword source, kind, said.replace "␤" "\n") }
  | "F" :: _ | "B" :: _ => return { d with items := d.items.push (ws, said) }
  | [] => return d
  | _ => none

/-- Read a file; or the number of the first line that cannot be read. -/
def File.parse (ls : Array String) : Except Nat File :=
  ls.toList.zipIdx.foldlM (init := {}) fun d (l, i) => match d.line l with
    | some d => .ok d
    | none => .error (i + 1)

/-- Read a file's text, line by line. -/
def File.ofText (text : String) : Except Nat File := File.parse (text.splitOn "\n").toArray

/-- The tables, with `rows` for instances. -/
def File.table (d : File) (rows : List (Term × Term)) : Table :=
  let (nat, string, ofNat, ofNatNat, _) := d.literals
  let (level, lzero, lsucc) := d.levels
  { const := (d.consts[·]?), ctor := (d.ctors[·]?), convs := d.convs, nat, string, insts := rows, strict := d.strict.contains, ofNat, ofNatNat,
    level, lzero, lsucc }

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
  let rows := ((.app (.app (.app (.const ofNatC) (.const d.levels.2.1)) (.const nat)) (.hole 0), .app (.const ofNatNat) (.hole 0)) ::
    d.rows.map fun (g, t) => row T ofNatC g t).eraseDups
  rows.zipIdx.filterMap fun ((g, t), i) =>
    if rows.zipIdx.any fun ((g', t'), j) => i != j && covers T g' t' g t && (j < i || !covers T g t g' t') then none else some (g, t)

/-- Whether a constant is as the theorems ask. -/
def File.sound (d : File) (n : Nat) (c : Const) : Bool :=
  c.type.top == 0 && c.type.closed && c.value.all fun v =>
    v.top == 0 && v.closed && v.pure && !c.rigid && (d.ctors[n]?).isNone

/-- What the theorems ask of the tables (`Table.Clean`, `Table.Sane`): the constants, and
the instances and conversions, of which it does not hold. -/
def File.faults (d : File) (rows : List (Term × Term)) : List String :=
  let name (n : Nat) := d.names.getD n (toString n)
  (d.consts.toList.filterMap fun (n, c) => if d.sound n c then none else some (name n)) ++
  (rows.filterMap fun (g, t) => if g.closed && t.closed then none else some "an instance") ++
  d.convs.filterMap fun c => match d.consts[c.fn]? with
    | some k => if c.args ≤ k.type.arity then none else some (name c.fn)
    | none => none

/-- The tables, with the document's instances. -/
def File.tables (d : File) : Table := d.table d.instances

/-- **Where there is no fault, the tables are what the theorems ask.** -/
theorem File.faults_ok {d : File} {rows : List (Term × Term)} (h : d.faults rows = []) :
    (d.table rows).Sane ∧ (d.table rows).Clean := by
  unfold File.faults at h
  simp only [List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  obtain ⟨⟨hc, hi⟩, hv⟩ := h
  have consts : ∀ (n : Nat) (c : Const), d.consts[n]? = some c → c.type.top = 0 ∧ c.type.closed = true ∧
      ∀ v : Term, c.value = some v → v.top = 0 ∧ v.closed = true ∧ v.pure = true ∧ c.rigid = false ∧ d.ctors[n]? = none := by
    intro n c hn
    have h1 := hc (n, c) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hn)
    have hok : d.sound n c = true := by
      cases hs : d.sound n c with
      | true => rfl
      | false => simp [hs] at h1
    unfold File.sound at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨hok.1.1, hok.1.2, fun v hv => ?_⟩
    have h2 := hok.2
    rw [hv] at h2
    simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n c v hn hv
    exact ⟨((consts n c hn).2.2 v hv).2.1, ((consts n c hn).2.2 v hv).2.2.1⟩
  · intro n c hn hr
    cases hv : c.value with
    | none => rfl
    | some v => rw [((consts n c hn).2.2 v hv).2.2.2.1] at hr; cases hr
  · intro n m c hm hn
    cases hv : c.value with
    | none => rfl
    | some v => exact absurd (((consts n c hn).2.2 v hv).2.2.2.2.symm.trans hm) (by simp)
  · intro n c hn
    exact ⟨(consts n c hn).1, (consts n c hn).2.1⟩
  · intro n c v hn hv
    exact ⟨((consts n c hn).2.2 v hv).1, ((consts n c hn).2.2 v hv).2.1⟩
  · intro g t hm
    have := hi (g, t) hm
    dsimp only at this
    split at this
    · next hok => simpa using hok
    · cases this
  · intro c K hm hK
    have := hv c hm
    rw [show d.consts[c.fn]? = some K from hK] at this
    dsimp only at this
    split at this
    · next hok => exact hok
    · cases this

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

/-- What a formula's TeX may say, as terms; `Γ` are the types of its variables, as far as
they are known, and `τ` is its own. A text that says nothing as it is read says what it
stands for by the notation's synonyms. `none` where the parser gave up. -/
def File.reads (d : File) (T : Table) (N : Notn) (ls : Letters) (Γ : Scope) (τ : Option Term) (tex : String) : Option (List Term) := do
  let n := d.next + 1
  let ts ← trees N d.lex ls tex
  let says (e : Term) : Bool := match completions T Γ (Reading.of e [] (n + 100000)).1 τ with | some [] => false | _ => true
  return (ts.flatMap fun t =>
    let es := termsOf N d.lex ls n t
    if es.any says then es else es ++ termsOf N d.lex ls n (synonyms N.synonyms tall t)).eraseDups

/-- What is asked of a formula: its words give its notation, its type, the statement's
term, the variables in scope, and its letters. What the parser or the words leave unsaid
comes back as the reason. -/
def File.formula (d : File) (T : Table) (tex : String) : Tok (Except String Question × Term) := do
  let some N := d.notns[← Tok.num]? | failure
  let τ ← d.term
  let s ← d.term
  let Γ ← Tok.many do return (← Tok.num, ← d.term)
  let ls ← d.letters
  let some es := d.reads T N ls Γ (some τ) tex | return (.error "its parser gave up", s)
  let rs := (es.map fun e => (Reading.of e [] (d.next + 100000)).1).eraseDups
  return (.ok { scope := Γ, type := some τ, asks := rs.map fun r => ⟨r, some s⟩ }, s)

/-! ## The text of a block -/

open Imprimatur.Layout in
/-- A conclusion, over its formulas' TeX. -/
def claimOf : Concl (List Char) → Claim String
  | .formula f => .formula (String.ofList f)
  | .conjuncts fs _ => .all (fs.map String.ofList)
  | .iff l r => .iff (String.ofList l) (String.ofList r)
  | .exists_ w c => .exists_ (String.ofList w) (claimOf c)

open Imprimatur.Layout in
/-- What a sentence says, over its formulas' TeX; none of a definition. -/
def proseOf (text : String) : Option (Sentence String) := do
  let .statement s ← proseSentence text.toList | none
  return { vars := s.vars.flatMap fun g => g.names.map fun x =>
             (String.ofList x, match g.kind with | .ofType t => some (String.ofList t) | _ => none)
           hyps := s.hyps.map (String.ofList ·.formula), concl := claimOf s.concl }

open Imprimatur.Layout in
/-- What the rules of a figure say. -/
def rulesOf (text : String) : Option (List (Sentence String)) := do
  return (← figure text.toList).map fun r => { hyps := r.premises.map String.ofList, concl := .formula (String.ofList r.concl) }

/-- What is between the braces that open a text, and what comes after. -/
def braced (cs : List Char) : Option (List Char × List Char) := do
  let '{' :: cs := cs | none
  let n := Imprimatur.Validate.toClose cs 1
  guard (cs[n - 1]? = some '}')
  return (cs.take (n - 1), cs.drop n)

/-- What the rows of definitions say: of each, its two sides. A row without `\deq` says
what the definition takes and gives, or is a formula, and is left out. Before the first
row of a type there is the letter that ranges over it. -/
def rowsOf (text : String) : Option (List (Sentence String)) := do
  let body ← (text.dropPrefix? "\\begin{LeanDisplay}\n").bind fun t => t.dropSuffix? "\n\\end{LeanDisplay}"
  let rows ← (body.toString.splitOn "\\\\\n").mapM fun row => do
    let row ← row.dropPrefix? "\\LeanClause"
    let (row, _) ← braced row.toString.toList
    return String.ofList row
  return rows.filterMap fun row => match row.splitOn " \\;\\deq\\; " with
    | l :: r :: rest =>
      let l := match l.splitOn " \\in " with | [_, l'] => if "\\LeanVar".isPrefixOf l' || row.startsWith "\\LeanVar" then l else l' | _ => l
      some { concl := .row l ((" \\;\\deq\\; ".intercalate (r :: rest)).replace " \\\\ &\\qquad " " ") }
    | _ => none

/-- The blocks of a text of this kind. -/
def blocksOf (kind text : String) : Option (List (Sentence String)) :=
  match kind with
  | "prose" => (proseOf text).map ([·])
  | "rule" => rulesOf text
  | "clause" => rowsOf text
  | _ => none

/-- The formulas of a conclusion. -/
def Claim.parts {α : Type} : Claim α → List α
  | .formula f => [f]
  | .all fs => fs
  | .iff l r | .row l r => [l, r]
  | .exists_ x c => x :: c.parts

/-- The formulas of a sentence. -/
def Sentence.parts {α : Type} (s : Sentence α) : List α :=
  s.vars.flatMap (fun (x, t) => x :: t.toList) ++ s.hyps ++ s.concl.parts

/-- What a text shows, by its view and its words alone: its blocks. The view `prose` shows
one sentence, and of a definition none; `rules` shows a block for each rule, and `clauses`
for each row that is an equation. Of any other view nothing is said: it has no blocks.
`none` where the text does not come apart as its view's do. -/
def shownBy (base text : String) : Option (List (Sentence String)) :=
  match base with
  | "prose" => match Imprimatur.Layout.proseSentence text.toList with
    | some (.define _) => some []
    | _ => (proseOf text).map ([·])
  | "rules" => rulesOf text
  | "clauses" => rowsOf text
  | _ => some []

/-- A sentence with its formulas numbered, and the formulas. -/
def Sentence.numbered {α : Type} [BEq α] (s : Sentence α) : Sentence Nat × List α :=
  let fs := s.parts.eraseDups
  let at_ (f : α) := fs.findIdx (· == f)
  ({ vars := s.vars.map fun (x, t) => (at_ x, t.map at_), given := s.given, order := s.order, hyps := s.hyps.map at_, concl := s.concl.map at_ }, fs)

/-- What is asked of a block, whose text says `said?`: its words give its kind, the
statement, its notation, the numbers of the statement's variables, what the letters of
conventions say, the order of what it assumes, and its letters. Each formula's variables and
holes are numbered apart. -/
def File.block (d : File) (T : Table) (said? : Option (Sentence String)) : Tok (Except String Question × Term) := do
  let kind ← Tok.word
  let s ← d.term
  let some N := d.notns[← Tok.num]? | failure
  let ids ← Tok.many Tok.num
  let said ← Tok.many d.term
  let order ← Tok.many Tok.num
  let ls ← d.letters
  let some text := said? | return (.error "its text does not come apart", s)
  let o := Term.opened ids s { concl := .sort }
  let base := d.next + 100000
  let (shape, fs) := Sentence.numbered text
  let some es := fs.mapM (d.reads T N ls (o.vars ++ o.hyps) none ·) | return (.error "its parser gave up", s)
  -- what the letters say comes first
  let k := fs.length
  let shape := { shape with hyps := (List.range said.length).map (k + ·) ++ shape.hyps, order }
  let rs := (es ++ said.map ([·])).zipIdx.map fun (ts, i) =>
    (ts.map fun t => (Reading.of t [] (base + 10000 * i)).1.shift (base + 2000000 + 200000 * i)).eraseDups
  let shape := if kind = "prose" then shape else { shape with given := some o.vars }
  let W := { d.words with classes := d.classes }
  match shape.asks T W rs o (base + 1000000) with
  | some asks => return (.ok { asks, below := (o.asRow W shape).isSome }, s)
  | none => return (.error "it may be read in too many ways", s)

/-- A line that is to be checked. -/
structure Line where
  /-- whether it is a block -/
  block : Bool
  /-- its words -/
  words : List String
  /-- its name; for a formula its TeX too -/
  said : String
  /-- for a block, what its text says, if it comes apart -/
  text : Option (Sentence String) := none

/-- The lines of the document that are to be checked. The blocks of a view are those of its
text, in order, and as many; and where they are not, none of them is taken to come apart. -/
def File.lines (d : File) : List Line :=
  let source (said : String) := (said.splitOn " | ").headD ""
  let blocks := d.items.toList.filter (·.1.head? == some "B")
  (d.items.toList.filter (·.1.head? == some "F")).map (fun (ws, said) => { block := false, words := ws, said }) ++
  (d.texts.toList.flatMap fun (src, kind, text) =>
    let mine := blocks.filter fun (_, said) => source said == src
    let has := (blocksOf kind text).filter (·.length == mine.length)
    mine.zipIdx.map fun ((ws, said), i) => { block := true, words := ws, said, text := has.bind (·[i]?) }) ++
  (blocks.filter fun (_, said) => !d.texts.any (·.1 == source said)).map fun (ws, said) => { block := true, words := ws, said }

/-- What is asked of a line: `none` where the line cannot be read. -/
def File.ask (d : File) (T : Table) (l : Line) : Option (Except String Question × Term) := do
  let (r, []) ← (match l.words with
    | "F" :: ws => (d.formula T ((l.said.splitOn " | ").getD 1 "")).run ws
    | "B" :: ws => (d.block T l.text).run ws
    | _ => none) | none
  return r

/-- Whether a line passes. -/
def File.passes (d : File) (T : Table) (l : Line) : Bool :=
  match d.ask T l with
  | some (.ok q, _) => q.passes T
  | _ => false

/-- Why a question passes or not, in words: a report, of which nothing is proved but that
it says that a question passes when it does (`Question.passes`). -/
def Question.said (T : Table) (q : Question) : Said :=
  if q.passes T then ⟨true, if q.below then "it is the statement, where no row above applies" else "it is the statement", []⟩ else
  if !q.plain then ⟨false, "its types are not plain", []⟩ else
  match q.alone T with
  | some ⟨r, some s⟩ => match check T q.scope r s q.type, decode T q.scope r q.type with
    | .one, .ok w => (Verdict.untyped w).said
    | v, _ => v.said
  | some ⟨_, none⟩ => ⟨false, "it does not show every variable", []⟩
  | none => if q.asks.any (q.live T) then ⟨false, "it may be read in several ways", []⟩ else Verdict.none.said

/-- What the check says of a line, and the statement: `none` where the line cannot be
read. -/
def File.says (d : File) (T : Table) (l : Line) : Option (Said × Term) :=
  (d.ask T l).map fun (q, s) => (match q with | .ok q => q.said T | .error e => ⟨false, e, []⟩, s)

/-- Whether `xs` is somewhere in `ys`, in one piece. -/
def piece (xs : List String) : List String → Bool
  | [] => xs.isEmpty
  | y :: ys => xs.isPrefixOf (y :: ys) || piece xs ys

/-- The views whose text here is not that of the bundle, `views`: of a view with blocks
all of it must be, and each formula must be a part of its view's. -/
def File.strays (d : File) (views : HashMap String String) : List String :=
  let signs (s : String) := (Imprimatur.Validate.tokenize s).toList
  let blocks := d.texts.toList.filterMap fun (src, _, text) => if views[src]? == some text then none else some src
  let read := views.map fun _ text => signs text
  let formulas := d.items.toList.filterMap fun (ws, said) => match ws, said.splitOn " | " with
    | "F" :: _, src :: tex => if piece (signs (" | ".intercalate tex)) ((read[src]?).getD []) then none else some src
    | _, _ => none
  (blocks ++ formulas).eraseDups

/-- The views of the bundle that the file says nothing of, by name, but for those that are
Lean's own text or data about it (`lean`, `meta`). -/
def File.unread (d : File) (views : HashMap String String) : List String :=
  let has := d.texts.toList.map (·.1) ++ d.items.toList.map fun (_, said) => (said.splitOn " | ").headD ""
  ((views.toList.map (·.1)).filter fun v => !has.contains v && !v.endsWith "/lean" && !v.endsWith "/meta").mergeSort

/-! ## A view's text -/

/-- The name of a line's view: its key and its view. -/
def Line.source (l : Line) : String := (l.said.splitOn " | ").headD ""

/-- The signs of a text. -/
def signs (s : String) : List String := (Imprimatur.Validate.tokenize s).toList

/-- The TeX of a formula's line. -/
def Line.tex (l : Line) : String := " | ".intercalate ((l.said.splitOn " | ").drop 1)

/-- The line is a block of this view, and its text says this. -/
def Line.IsBlock (l : Line) (src : String) (s : Sentence String) : Prop := l.block = true ∧ l.source = src ∧ l.text = some s

/-- The line is a formula of this view, with the signs of this one. -/
def Line.IsFormula (l : Line) (src tex : String) : Prop := l.block = false ∧ l.source = src ∧ signs l.tex = signs tex

instance (l : Line) (src : String) (s : Sentence String) : Decidable (l.IsBlock src s) := by unfold Line.IsBlock; infer_instance
instance (l : Line) (src tex : String) : Decidable (l.IsFormula src tex) := by unfold Line.IsFormula; infer_instance

/-- Whether the lines leave out nothing that a text shows: there is a line for each of its
blocks (`shownBy`), and for each formula of those. -/
def coversBy (ls : List Line) (src base text : String) : Bool :=
  let mine := ls.filter fun l => l.source == src
  (shownBy base text).any fun ss => ss.all fun s =>
    (mine.any fun l => l.IsBlock src s) && s.parts.all fun f => mine.any fun l => l.IsFormula src f

/-- Whether the file is about this text of this view: it has something to check of it; the
text that it has for the view's blocks is this one; and each formula that it has of the
view is in it. -/
def File.holdsBy (d : File) (ls : List Line) (src text : String) : Bool :=
  (ls.any fun l => l.source == src) &&
  (d.texts.all fun (src', _, text') => src' != src || text' == text) &&
  d.items.all fun (ws, said) => match ws, said.splitOn " | " with
    | "F" :: _, src' :: tex => src' != src || piece (signs (" | ".intercalate tex)) (signs text)
    | _, _ => true

/-- `holdsBy`, of the file's own lines. -/
def File.holds (d : File) (src text : String) : Bool := d.holdsBy d.lines src text

/-- The check of a view's text, given the tables and the lines, which are then made once for
all the views. -/
def File.acceptsBy (d : File) (T : Table) (ls : List Line) (src base text : String) : Bool :=
  d.holdsBy ls src text && coversBy ls src base text && ls.all fun l => l.source != src || d.passes T l

/-- **The check of a view's text:** the file is about it and leaves out nothing that it
shows, and every line of it passes. `src` is the view's name, and `base` its kind, such as
`prose`. -/
def File.accepts (d : File) (src base text : String) : Bool := d.acceptsBy d.tables d.lines src base text

/-- A line of the file asks a question. -/
def File.Asks (d : File) (l : Line) (q : Question) : Prop := ∃ s, d.ask d.tables l = some (.ok q, s)

/-- The text of a line fixes the statement that the file has of it. -/
def File.FixesLine (d : File) (l : Line) : Prop := ∃ q, d.Asks l q ∧ q.Fixes d.tables

/-- **A view's text fixes what it shows.** The file is about it. The text comes apart into
blocks, and for each of these, and for each formula in one, the file has a statement, which
the text fixes. And the text fixes every other statement that the file has of it. -/
structure File.Fixes (d : File) (src base text : String) : Prop where
  /-- the file is about this text -/
  holds : d.holds src text = true
  /-- nothing that the text shows is left out, and each is fixed -/
  shown : ∃ ss, shownBy base text = some ss ∧ ∀ s ∈ ss,
    (∃ l ∈ d.lines, l.IsBlock src s ∧ d.FixesLine l) ∧
    ∀ f ∈ s.parts, ∃ l ∈ d.lines, l.IsFormula src f ∧ d.FixesLine l
  /-- what the file has of the text is fixed -/
  lines : ∀ l ∈ d.lines, l.source = src → d.FixesLine l

/-- What `coversBy` says. -/
theorem coversBy_lines {ls : List Line} {src base text : String} (h : coversBy ls src base text = true) :
    ∃ ss, shownBy base text = some ss ∧ ∀ s ∈ ss,
      (∃ l ∈ ls, l.IsBlock src s) ∧ ∀ f ∈ s.parts, ∃ l ∈ ls, l.IsFormula src f := by
  unfold coversBy at h
  simp only [Option.any_eq_true, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨ss, he, h⟩ := h
  refine ⟨ss, he, fun s hs => ?_⟩
  obtain ⟨⟨l, hl, hb⟩, hf⟩ := h s hs
  refine ⟨⟨l, hl.1, hb⟩, fun f hm => ?_⟩
  obtain ⟨l, hl, hb⟩ := hf f hm
  exact ⟨l, hl.1, hb⟩

/-- **What the check of a view's text shows.** -/
theorem File.accepts_fixes {d : File} {src base text : String} (hf : d.faults d.instances = [])
    (h : d.accepts src base text = true) : d.Fixes src base text := by
  obtain ⟨hS, hT⟩ := File.faults_ok hf
  unfold File.accepts File.acceptsBy at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hl : ∀ l ∈ d.lines, l.source = src → d.FixesLine l := by
    intro l hl hs
    have hp := h.2 l hl
    simp only [hs, bne_self_eq_false, Bool.false_or] at hp
    unfold File.passes at hp
    split at hp
    · next q s hq => exact ⟨q, ⟨s, hq⟩, Question.passes_fixes hS hT hp⟩
    · cases hp
  obtain ⟨ss, he, hc⟩ := coversBy_lines h.1.2
  refine ⟨h.1.1, ⟨ss, he, fun s hs => ?_⟩, hl⟩
  obtain ⟨⟨l, hm, hb⟩, hp⟩ := hc s hs
  refine ⟨⟨l, hm, hb, hl l hm hb.2.1⟩, fun f hf' => ?_⟩
  obtain ⟨l, hm, hb⟩ := hp f hf'
  exact ⟨l, hm, hb, hl l hm hb.2.1⟩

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
