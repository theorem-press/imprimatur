/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpliceModel.ReadBackComplete
import SpliceModel.Views

/-!
# The development, the notation, and the world they present

What the extractor reads is two things, written by different hands: the
`Development`, the Lean the paper is about, and the `Notation`, the module
its authors write to say how a part of a statement is printed and read. The
world the paper is true or false of is a function of the two
(`Development.world`): a rendering reads back as a statement in a view
when the validator accepts everything the notation at the view (a variant
of the rules, with the view's options) prints of it in that view
(`AcceptsView`): each formula returns readings of which exactly one is
well typed, with no flag set, and that one denotes the part it was printed
from (`Denote`: its term, up to what the notation leaves implicit, is the
part's), and the sentence or figure is plain, so that the parser undoes its
layout. By `readBack_sound` and `readBack_complete`
(`SpliceModel.ReadBackSound`, `SpliceModel.ReadBackComplete`), an accepted
formula then has, in the grammar, that well-typed reading and no other, and the two reading-back
assumptions of `Anatomy.Sound` (`SpliceModel.Views`)
are theorems, as are its layout clauses, since the world prints by
definition as the anatomy says: `Development.sound`, with no hypothesis.
Theorem 1's `prose_true`, `rules_true`, `math_true`, `clauses_true` and
`grammar_true` then say of a document that checks clean (`document_pollack`,
`document_pollack_rules`, `document_pollack_math`,
`document_pollack_clauses`, `document_pollack_grammar`) that each formula of
each block in a prose, rules or math view, each side of each equation of a
block in a clauses view, and each alternative and each field's type that a
block in a `grammar|display` view shows as a formula, reads, in the
notation's grammar, only as the part it was printed from; of a block in any
other view (the plain `grammar` view, a custom view), Theorem 1 says it is
the statement's rendering, and no more.
-/

namespace SpliceModel

open Imprimatur Imprimatur.Layout Imprimatur.Validate

/-- What the validator knows of a world's parts: a grammar, an algebra of
sorts, and for each part its sort, which readings are well typed as it, and
which denote it. The last two are Lean's judgement of a reading's
denotation (`Imprimatur.Denote`): its term type-checks at the part's type;
its term is the part's, up to what the notation leaves implicit. They are
the model's parameters, as the sorts are. -/
structure Validator (Part : Type) where
  /-- the sorts -/
  A : SortAlgebra
  /-- the grammar a part's formula is read in: the notation's productions,
  and the part's atoms (its variables, literals and constants without
  notation) as productions of their own; the extractor keeps of the
  notation only the productions whose tokens all occur in the formula
  (`Imprimatur.Validate.formulaGrammar`), which read the same
  (`SpliceModel.GrammarPruning`, `Validator.accepts_readsOnly_unpruned`) -/
  grammar : Part → Grammar
  /-- the sort a part is read at -/
  sort : Part → String
  /-- whether a reading's denotation is well typed as the part -/
  typed : Part → Reading → Bool
  /-- whether a reading's denotation is the part -/
  denotes : Part → Reading → Bool

namespace Validator

variable {Part : Type} (V : Validator Part)

/-- The tokens of a formula. -/
def tokens (t : List Char) : Array String := tokenize (String.ofList t)

/-- A reading of a formula as a part: a derivation of its tokens in the
part's grammar, as an expression of the part's sort. -/
def IsReading (t : List Char) (q : Part) (rd : Validate.Reading) : Prop :=
  ∃ σ, Exp V.A (V.grammar q) (tokens t) (V.sort q) 0 none (V.grammar q).chain0 0 (tokens t).size rd σ

/-- A formula reads back as a part: it has exactly one reading that is well
typed, and that one denotes the part. -/
def ReadsPart (t : List Char) (q : Part) : Prop :=
  ∃ rd, V.IsReading t q rd ∧ V.typed q rd = true ∧ V.denotes q rd = true ∧
    ∀ rd', V.IsReading t q rd' → V.typed q rd' = true → rd' = rd

/-- A formula reads only as a part: every reading of it that is well typed
denotes the part. It is half of `ReadsPart`, and does not say that there is a
reading. -/
def ReadsOnly (t : List Char) (q : Part) : Prop :=
  ∀ rd, V.IsReading t q rd → V.typed q rd = true → V.denotes q rd = true

theorem ReadsPart.only {V : Validator Part} {t : List Char} {q : Part} (h : V.ReadsPart t q) : V.ReadsOnly t q := by
  obtain ⟨rd, -, -, hd, hu⟩ := h
  intro rd' hr hty
  rw [hu rd' hr hty]
  exact hd

/-- The validator accepts a formula as a part: the parser returns its
readings with no flag set, exactly one of them is well typed, and that one
denotes the part. This is what `Render.validate` checks of each formula it
emits. -/
def Accepts (t : List Char) (q : Part) : Prop :=
  ∃ rd, ((readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).1.filter (V.typed q)).toList = [rd] ∧
    (readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).2.any = false ∧ V.denotes q rd = true

/-- **A formula the validator accepts reads back as its part.** The reading
it accepted is one in the grammar, since the parser invents none
(`readBack_sound`); and any other in the grammar is among those the parser
returned, since it misses none (`readBack_complete`), so that a well-typed one
is the one accepted. -/
theorem accepts_readsPart {t : List Char} {q : Part} (h : V.Accepts t q) : V.ReadsPart t q := by
  obtain ⟨rd, h1, h2, h3⟩ := h
  have hrd : rd ∈ ((readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).1.filter (V.typed q)).toList := by
    rw [h1]; simp
  rw [Array.mem_toList_iff, Array.mem_filter] at hrd
  refine ⟨rd, readBack_sound (V.sort q) hrd.1, hrd.2, h3, ?_⟩
  rintro rd' ⟨σ, hexp⟩ hty
  have : rd' ∈ ((readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).1.filter (V.typed q)).toList := by
    rw [Array.mem_toList_iff, Array.mem_filter]
    exact ⟨readBack_complete (V.sort q) h2 hexp, hty⟩
  rw [h1] at this
  simpa using this

end Validator

/-! ## The two inputs

What the extractor reads is two things, written by different hands: the
development, the Lean the paper is about, and the notation, the module its
authors write to say how a part of a statement is printed. The model keeps
them apart: a `Development` says nothing of how anything is printed, a
`Notation` nothing of what is proved, and the world the paper is true or
false of is a function of the two. -/

/-- The development, as the extractor reads it: the Lean environment (what
each key names and states, whether its proof is trusted, how a statement is
hashed), and which subterms each view shows of a statement. Nothing here
depends on the notation. -/
structure Development where
  /-- statements -/
  Stmt : Type
  /-- what a key names -/
  kind : Key → Kind
  /-- what a key states, if it is declared -/
  stmt : Key → Option Stmt
  /-- whether a key's proof is trusted -/
  trusted : Key → Bool
  /-- the hash of a statement's meaning -/
  hash : Stmt → Hash
  /-- the hash of a statement as written -/
  sig : Stmt → Hash
  /-- a part of a statement: a subterm a view shows as a formula -/
  Part : Type
  /-- what the prose view says of a statement, by the view as the document
  writes it (`prose`, `prose|items=list`, `prose|unfold`): its parts, in
  their places; of a definition, what the math view says -/
  gather : View → Stmt → Option (Layout.Prose Part (Layout.Math Part))
  /-- what the rules view says of an inductive predicate, by the view as the
  document writes it (`rules`, `rules|include=…`, `rules|exclude=…`): its
  constructors, as rules -/
  ctors : View → Stmt → Option (List (Layout.Rule Part))
  /-- what the math view says of a statement, in each of its forms
  (`Layout.Math`: hypotheses over a conclusion, a definition, `name :
  type`, one formula, a rule, equations), by the view as the document
  writes it (`math`, `math|def=`, …) -/
  math : View → Stmt → Option (Layout.Math Part)
  /-- what the clauses view says of a statement, by the view as the document
  writes it (`clauses`, `clauses|include=…`, `clauses|types=`): its
  definitions, each with the equations the view selects, a left-hand side
  with its right-hand side -/
  clauses : View → Stmt → Option (List (Layout.Clause Part))
  /-- what the `grammar|display` view says of a statement: its types, each
  with its rows, an alternative of an inductive type or a field's type;
  nothing for the plain `grammar` view -/
  grammar : View → Stmt → Option (List (Layout.Production Part))
  /-- the width the math view breaks its formulas at -/
  width : Nat
  /-- a statement rendered in a view outside the model's anatomy (the plain
  `grammar` view, a notation module's custom view), as the extractor prints it:
  a parameter, of which the model says nothing but that the view is the
  statement's rendering -/
  other : View → Stmt → Option Body

/-- A notation for the parts of a development, as its authors write it: how
a part is printed, and, read as a grammar, what the validator knows (the
sorts, the grammar, and for each part the sort it is read at and the
reading the renderer expects). -/
structure Notation (Part : Type) extends Validator Part where
  /-- a part printed as a formula: a document, which the layouts break -/
  print : Part → Layout.Doc
  /-- whether a list of three or more in a sentence has a comma before its
  *and* (`latex_style series_comma`) -/
  series : Bool

/-- The notation at each view: a view names a variant of the rules, and its
options may change the printing (`names=full` strips no namespace), so what
a block is printed and read in is the view's. -/
abbrev Notations (Part : Type) := View → Notation Part

/-- A part printed on one line: the text the validator reads back. -/
def Notation.text {Part : Type} (N : Notation Part) (q : Part) : List Char :=
  ((N.print q).render 100000).toList

/-- What the notation prints of what the prose view says: each part on one
line, a definition as the math view's one line (`Anatomy.printProse`). -/
def Notation.prose {Part : Type} (N : Notation Part) (u : Layout.Prose Part (Layout.Math Part)) :
    Layout.Prose (List Char) (List Char) :=
  u.map N.text fun d => mathText (d.map N.print)

namespace Development

variable (L : Development) (N : Notations L.Part)

/-- A statement rendered in a view, by the notation at the view (a view
names a variant of the rules, and its options may change the printing:
`names=full` strips no namespace), the view dispatched
on its base as the extractor dispatches it (`parseViewSpec`): in a `prose`
view, the parts the view says, each printed, and the sentence set out by
the layout; in a `rules` view, the constructors as rules, each formula
printed, and the figure set out by the layout; in a `math` view, what the
view says, each part printed as a document, and the formula set out by the
math layout at the development's width; in a `clauses` view, the
definitions the view says, each side of each equation printed as a
document, and the rows set out by the clauses layout; in a `grammar`
view of which the development says the parts (`grammar|display`), the types
the view says, each row's formula printed as a document, and the rows set
out by the grammar's layout; in any other view, what the development's
`other` says. -/
def render (v : View) (S : L.Stmt) : Option Body :=
  match (parseViewSpec v).base with
  | "prose" => (L.gather v S).map fun u => [.gen (proseLayout (N v).series ((N v).prose u))]
  | "rules" => (L.ctors v S).map fun qs => [.gen (figureLayout (ruleItems (qs.map (Layout.Rule.map (N v).text))))]
  | "math" => (L.math v S).map fun u => [.gen (mathLayout (u.map (N v).print) L.width)]
  | "clauses" => (L.clauses v S).map fun u => [.gen (clausesLayout (u.map (Layout.Clause.map (N v).print)))]
  | "grammar" =>
    match L.grammar v S with
    | some u => some [.gen (displayGrammarLayout (u.map (Layout.Production.map (N v).print)))]
    | none => L.other v S
  | _ => L.other v S

theorem render_prose {v : View} (hv : (parseViewSpec v).base = "prose") (S : L.Stmt) :
    L.render N v S = (L.gather v S).map fun u => [.gen (proseLayout (N v).series ((N v).prose u))] := by
  unfold render
  rw [hv]
  rfl

theorem render_rules {v : View} (hv : (parseViewSpec v).base = "rules") (S : L.Stmt) :
    L.render N v S =
      (L.ctors v S).map fun qs => [.gen (figureLayout (ruleItems (qs.map (Layout.Rule.map (N v).text))))] := by
  unfold render
  rw [hv]
  rfl

theorem render_math {v : View} (hv : (parseViewSpec v).base = "math") (S : L.Stmt) :
    L.render N v S = (L.math v S).map fun u => [.gen (mathLayout (u.map (N v).print) L.width)] := by
  unfold render
  rw [hv]
  rfl

theorem render_clauses {v : View} (hv : (parseViewSpec v).base = "clauses") (S : L.Stmt) :
    L.render N v S =
      (L.clauses v S).map fun u => [.gen (clausesLayout (u.map (Layout.Clause.map (N v).print)))] := by
  unfold render
  rw [hv]
  rfl

theorem render_grammar {v : View} (hv : (parseViewSpec v).base = "grammar") (S : L.Stmt) :
    L.render N v S =
      match L.grammar v S with
      | some u => some [.gen (displayGrammarLayout (u.map (Layout.Production.map (N v).print)))]
      | none => L.other v S := by
  unfold render
  rw [hv]
  rfl

theorem render_other {v : View} (hp : (parseViewSpec v).base ≠ "prose") (hr : (parseViewSpec v).base ≠ "rules")
    (hm : (parseViewSpec v).base ≠ "math") (hc : (parseViewSpec v).base ≠ "clauses")
    (hg : (parseViewSpec v).base ≠ "grammar") (S : L.Stmt) :
    L.render N v S = L.other v S := by
  unfold render
  split <;> simp_all

/-- The validator accepts what the notation prints of a statement in a
view: in a prose view, the sentence is plain and each of its formulas is
accepted; in a rules view, each rule is plain and each of its formulas is
accepted; in a math view, each formula is accepted; in a clauses view,
each side of each equation is accepted; in a grammar view, each formula
of each row the development says it shows is accepted; of any other view
nothing is asked. This is what the extractor checks of a statement in a
view before it writes the rendering. -/
def AcceptsView (v : View) (S : L.Stmt) : Prop :=
  match (parseViewSpec v).base with
  | "prose" => ∀ u, L.gather v S = some u →
      ((N v).prose u).Plain ∧ ∀ q ∈ u.parts, (N v).toValidator.Accepts ((N v).text q) q
  | "rules" => ∀ qs, L.ctors v S = some qs →
      ∀ q ∈ qs, (q.map (N v).text).Plain ∧ ∀ p ∈ q.parts, (N v).toValidator.Accepts ((N v).text p) p
  | "math" => ∀ u, L.math v S = some u → ∀ q ∈ u.parts, (N v).toValidator.Accepts ((N v).text q) q
  | "clauses" => ∀ u, L.clauses v S = some u →
      ∀ c ∈ u, ∀ q ∈ c.parts, (N v).toValidator.Accepts ((N v).text q) q
  | "grammar" => ∀ u, L.grammar v S = some u →
      ∀ g ∈ u, ∀ q ∈ g.parts, (N v).toValidator.Accepts ((N v).text q) q
  | _ => True

theorem acceptsView_prose {v : View} (hv : (parseViewSpec v).base = "prose") (S : L.Stmt) :
    L.AcceptsView N v S =
      ∀ u, L.gather v S = some u →
        ((N v).prose u).Plain ∧ ∀ q ∈ u.parts, (N v).toValidator.Accepts ((N v).text q) q := by
  unfold AcceptsView
  rw [hv]
  rfl

theorem acceptsView_rules {v : View} (hv : (parseViewSpec v).base = "rules") (S : L.Stmt) :
    L.AcceptsView N v S = ∀ qs, L.ctors v S = some qs →
      ∀ q ∈ qs, (q.map (N v).text).Plain ∧ ∀ p ∈ q.parts, (N v).toValidator.Accepts ((N v).text p) p := by
  unfold AcceptsView
  rw [hv]
  rfl

theorem acceptsView_math {v : View} (hv : (parseViewSpec v).base = "math") (S : L.Stmt) :
    L.AcceptsView N v S = ∀ u, L.math v S = some u → ∀ q ∈ u.parts, (N v).toValidator.Accepts ((N v).text q) q := by
  unfold AcceptsView
  rw [hv]
  rfl

theorem acceptsView_clauses {v : View} (hv : (parseViewSpec v).base = "clauses") (S : L.Stmt) :
    L.AcceptsView N v S = ∀ u, L.clauses v S = some u →
      ∀ c ∈ u, ∀ q ∈ c.parts, (N v).toValidator.Accepts ((N v).text q) q := by
  unfold AcceptsView
  rw [hv]
  rfl

theorem acceptsView_grammar {v : View} (hv : (parseViewSpec v).base = "grammar") (S : L.Stmt) :
    L.AcceptsView N v S = ∀ u, L.grammar v S = some u →
      ∀ g ∈ u, ∀ q ∈ g.parts, (N v).toValidator.Accepts ((N v).text q) q := by
  unfold AcceptsView
  rw [hv]
  rfl

theorem acceptsView_other {v : View} (hp : (parseViewSpec v).base ≠ "prose") (hr : (parseViewSpec v).base ≠ "rules")
    (hm : (parseViewSpec v).base ≠ "math") (hc : (parseViewSpec v).base ≠ "clauses")
    (hg : (parseViewSpec v).base ≠ "grammar") (S : L.Stmt) :
    L.AcceptsView N v S := by
  unfold AcceptsView
  split <;> simp_all

/-- The world the development presents in the notation: what the
development states and proves, rendered by the notation, where a rendering
reads back as a statement in a view when the validator accepts everything
printed of it in that view. -/
def world : World :=
  { Stmt := L.Stmt, kind := L.kind, stmt := L.stmt, trusted := L.trusted, hash := L.hash, sig := L.sig,
    render := L.render N, Reads := fun v _ S => L.AcceptsView N v S }

/-- The anatomy of the world's statements at a view: the development's
parts, printed by the notation at the view, and read as a part when every
reading in the view's grammar is the expected one. -/
def anatomy (v : View) : Anatomy (L.world N) :=
  { Part := L.Part, ReadsPart := (N v).toValidator.ReadsPart, print := (N v).text, printDoc := (N v).print,
    gather := L.gather, ctors := L.ctors, math := L.math, clauses := L.clauses, grammar := L.grammar, width := L.width,
    series := (N v).series }

/-- **The anatomy is sound.** The world prints as the anatomy says by
definition, and what the validator accepts is plain and reads back formula
by formula: nothing is assumed. -/
theorem sound : Anatomy.Sound (L.anatomy N) where
  plain := fun v S _ hv _ hR u hu => by
    have hR := (L.acceptsView_prose N hv S).mp hR
    exact (hR u hu).1
  prose := fun v S r hv hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_prose N hv S).symm.trans hr)
    exact ⟨u, hu, rfl⟩
  formulas := fun v S _ hv _ hR u hu q hq => by
    have hR := (L.acceptsView_prose N hv S).mp hR
    exact (N v).toValidator.accepts_readsPart ((hR u hu).2 q hq)
  rulesPlain := fun v S _ hv _ hR qs hqs q hq => by
    have hR := (L.acceptsView_rules N hv S).mp hR
    exact (hR qs hqs q hq).1
  rules := fun v S r hv hr => by
    obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_rules N hv S).symm.trans hr)
    exact ⟨qs, hqs, rfl⟩
  ruleFormulas := fun v S _ hv _ hR qs hqs p hp => by
    have hR := (L.acceptsView_rules N hv S).mp hR
    obtain ⟨ps, hps, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hps
    exact (N v).toValidator.accepts_readsPart ((hR qs hqs q hq).2 p hp)
  math := fun v S r hv hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_math N hv S).symm.trans hr)
    exact ⟨u, hu, rfl⟩
  mathFormulas := fun v S _ hv _ hR u hu q hq => by
    have hR := (L.acceptsView_math N hv S).mp hR
    exact (N v).toValidator.accepts_readsPart (hR u hu q hq)
  clauses := fun v S r hv hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_clauses N hv S).symm.trans hr)
    exact ⟨u, hu, rfl⟩
  clauseFormulas := fun v S _ hv _ hR u hu c hc q hq => by
    have hR := (L.acceptsView_clauses N hv S).mp hR
    exact (N v).toValidator.accepts_readsPart (hR u hu c hc q hq)
  grammar := fun v S r hv hr u hu => by
    have h := (L.render_grammar N hv S).symm.trans hr
    rw [show L.grammar v S = some u from hu] at h
    exact (Option.some.inj h).symm
  grammarFormulas := fun v S _ hv _ hR u hu g hg q hq => by
    have hR := (L.acceptsView_grammar N hv S).mp hR
    exact (N v).toValidator.accepts_readsPart (hR u hu g hg q hq)

section
variable {b : Bundle} {d : Doc}

/-- **Pollack-consistency of a document, prose.** If the bundle is true of
the world, and `check` reports nothing, a prose block names a statement Lean
proved, is its rendering, and its sentence comes apart into the formulas
printed from the statement's parts, each of which reads, in the notation's
grammar, only as the reading expected of its part. -/
theorem document_pollack (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View} {r : Body}
    (hv : (parseViewSpec v).base = "prose") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧
      (L.world N).render v S = some r ∧ (L.anatomy N v).Prose v r S :=
  prose_true (L.sound N) hb hc hv hp

/-- **Pollack-consistency of a document, rules.** The same of a rules
block: each rule's formulas read only as the constructor's parts. -/
theorem document_pollack_rules (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View} {r : Body}
    (hv : (parseViewSpec v).base = "rules") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧
      (L.world N).render v S = some r ∧ (L.anatomy N v).Rules v r S :=
  rules_true (L.sound N) hb hc hv hp

/-- **Pollack-consistency of a document, math.** The same of a block of a
math view: the block is the math layout of the parts the view says, each
printed, and each part's formula reads, in the notation's grammar, only as
the part it was printed from. -/
theorem document_pollack_math (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View}
    {r : Body} (hv : (parseViewSpec v).base = "math") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧ (L.world N).render v S = some r ∧
      (L.anatomy N v).Math v r S :=
  math_true (L.sound N) hb hc hv hp

/-- **Pollack-consistency of a document, clauses.** The same of a block of a
clauses view: the block is the clauses layout of the definitions the view
says, each with the equations it selects, and each side's formula reads, in
the notation's grammar, only as the part it was printed from. -/
theorem document_pollack_clauses (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View}
    {r : Body} (hv : (parseViewSpec v).base = "clauses") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧ (L.world N).render v S = some r ∧
      (L.anatomy N v).Clauses v r S :=
  clauses_true (L.sound N) hb hc hv hp

/-- **Pollack-consistency of a document, grammars.** Of a block of a grammar
view: where the development says what the view shows (the
`grammar|display` view), the block is the layout of the types the view
says, and each row's formula, an alternative or a field's type, reads, in
the notation's grammar, only as the part it was printed from. -/
theorem document_pollack_grammar (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View}
    {r : Body} (hv : (parseViewSpec v).base = "grammar") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧ (L.anatomy N v).Grammar v r S :=
  grammar_true (L.sound N) hb hc hv hp

end

end Development

end SpliceModel
