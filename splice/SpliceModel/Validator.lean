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
(`Development.world`): a rendering reads back as a statement when the
validator accepts everything the notation prints of it (`AcceptsAll`): each
formula returns readings of which exactly one is well typed, with no flag
set, and that one denotes the part it was printed from (`Denote`: its term,
up to what the notation leaves implicit, is the part's), and the sentence or
figure is plain, so that the parser undoes its layout. By `readBack_complete`
(`SpliceModel.ReadBackComplete`), an accepted formula then has, in the
grammar, no well-typed reading but that one, and the two reading-back
assumptions of `Anatomy.Sound` (`SpliceModel.Views`)
are theorems, as are its layout clauses, since the world prints by
definition as the anatomy says: `Development.sound`, with no hypothesis.
Theorem 1's `prose_true` and `rules_true` then say of a document that checks
clean (`document_pollack`, `document_pollack_rules`, and
`document_pollack_formula` for the views that show one formula) that each
formula of each block reads, in the notation's grammar, only as the part it
was printed from.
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
  (`SpliceModel.GrammarPruning`, `Validator.accepts_readsPart_unpruned`) -/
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

/-- A formula reads back as a part: every reading of it in the grammar, as
an expression of the part's sort, that is well typed denotes the part. -/
def ReadsPart (t : List Char) (q : Part) : Prop :=
  ∀ rd σ, Exp V.A (V.grammar q) (tokens t) (V.sort q) 0 none (V.grammar q).chain0 0 (tokens t).size rd σ →
    V.typed q rd = true → V.denotes q rd = true

/-- The validator accepts a formula as a part: the parser returns its
readings with no flag set, exactly one of them is well typed, and that one
denotes the part. This is what `Render.validate` checks of each formula it
emits. -/
def Accepts (t : List Char) (q : Part) : Prop :=
  ∃ rd, ((readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).1.filter (V.typed q)).toList = [rd] ∧
    (readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).2.any = false ∧ V.denotes q rd = true

/-- **A formula the validator accepts reads back as its part.** Every
reading in the grammar is among those the parser returned
(`readBack_complete`); a well-typed one is then the one accepted. -/
theorem accepts_readsPart {t : List Char} {q : Part} (h : V.Accepts t q) : V.ReadsPart t q := by
  obtain ⟨rd, h1, h2, h3⟩ := h
  intro rd' σ hexp hty
  have hmem := readBack_complete (V.sort q) h2 hexp
  have : rd' ∈ ((readBackWith V.A (V.grammar q) (tokens t) (V.sort q)).1.filter (V.typed q)).toList := by
    rw [Array.mem_toList_iff, Array.mem_filter]
    exact ⟨hmem, hty⟩
  rw [h1] at this
  simp at this
  subst this
  exact h3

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
  /-- what the prose view says of a statement: its parts, in their places;
  of a definition, what the math view says -/
  gather : Stmt → Option (Layout.Prose Part (Layout.Math Part))
  /-- what the rules view says of an inductive predicate: its constructors,
  as rules -/
  ctors : Stmt → Option (List (Layout.Rule Part))
  /-- what the math view says of a statement, in each of its forms
  (`Layout.Math`: hypotheses over a conclusion, a definition, `name :
  type`, one formula, a rule, equations), by the view as the document
  writes it (`math`, `math|def=`, …); the view the extractor sets as
  one formula with a layout, and which this model gives every view that is
  neither prose nor rules -/
  math : View → Stmt → Option (Layout.Math Part)
  /-- the width the math view breaks its formulas at -/
  width : Nat

/-- A notation for the parts of a development, as its authors write it: how
a part is printed, and, read as a grammar, what the validator knows (the
sorts, the grammar, and for each part the sort it is read at and the
reading the renderer expects). -/
structure Notation (Part : Type) extends Validator Part where
  /-- a part printed as a formula: a document, which the layouts break -/
  print : Part → Layout.Doc

/-- A part printed on one line: the text the validator reads back. -/
def Notation.text {Part : Type} (N : Notation Part) (q : Part) : List Char :=
  ((N.print q).render 100000).toList

/-- What the notation prints of what the prose view says: each part on one
line, a definition as the math view's one line (`Anatomy.printProse`). -/
def Notation.prose {Part : Type} (N : Notation Part) (u : Layout.Prose Part (Layout.Math Part)) :
    Layout.Prose (List Char) (List Char) :=
  u.map N.text fun d => mathText (d.map N.print)

namespace Development

variable (L : Development) (N : Notation L.Part)

/-- A statement rendered in a view, by the notation: in `prose`, the parts
the view says, each printed, and the sentence set out by the layout; in
`rules`, the constructors as rules, each formula printed, and the figure
set out by the layout; in any other view, what the math view says, each
part printed as a document, and the formula set out by the math layout at
the development's width. -/
def render (v : View) (S : L.Stmt) : Option Body :=
  match v with
  | "prose" => (L.gather S).map fun u => [.gen (proseLayout (N.prose u))]
  | "rules" => (L.ctors S).map fun qs => [.gen (figureLayout (ruleItems (qs.map (Layout.Rule.map N.text))))]
  | _ => (L.math v S).map fun u => [.gen (mathLayout (u.map N.print) L.width)]

theorem render_prose (S : L.Stmt) :
    L.render N "prose" S = (L.gather S).map fun u => [.gen (proseLayout (N.prose u))] := rfl

theorem render_rules (S : L.Stmt) :
    L.render N "rules" S =
      (L.ctors S).map fun qs => [.gen (figureLayout (ruleItems (qs.map (Layout.Rule.map N.text))))] := rfl

theorem render_math {v : View} (hv : v ≠ "prose") (hw : v ≠ "rules") (S : L.Stmt) :
    L.render N v S = (L.math v S).map fun u => [.gen (mathLayout (u.map N.print) L.width)] := by
  unfold render
  split <;> simp_all

/-- The validator accepts what the notation prints of a statement: the
sentence of the prose view is plain and each of its formulas is accepted;
each rule of the rules view is plain and each of its formulas is accepted;
and the one formula of each other view is accepted. This is what the
extractor checks of a statement before it writes its renderings. -/
def AcceptsAll (S : L.Stmt) : Prop :=
  (∀ u, L.gather S = some u → (N.prose u).Plain ∧ ∀ q ∈ u.parts, N.toValidator.Accepts (N.text q) q) ∧
  (∀ qs, L.ctors S = some qs →
    ∀ q ∈ qs, (q.map N.text).Plain ∧ ∀ p ∈ q.parts, N.toValidator.Accepts (N.text p) p) ∧
  (∀ v u, L.math v S = some u → ∀ q ∈ u.parts, N.toValidator.Accepts (N.text q) q)

/-- The world the development presents in the notation: what the
development states and proves, rendered by the notation, where a rendering
reads back as a statement when the validator accepts everything printed of
it. -/
def world : World :=
  { Stmt := L.Stmt, kind := L.kind, stmt := L.stmt, trusted := L.trusted, hash := L.hash, sig := L.sig,
    render := L.render N, Reads := fun _ S => L.AcceptsAll N S }

/-- The anatomy of the world's statements: the development's parts, printed
by the notation, and read as a part when every reading in the grammar is
the expected one. -/
def anatomy : Anatomy (L.world N) :=
  { Part := L.Part, ReadsPart := N.toValidator.ReadsPart, print := N.text, printDoc := N.print,
    gather := L.gather, ctors := L.ctors, math := L.math, width := L.width }

/-- **The anatomy is sound.** The world prints as the anatomy says by
definition, and what the validator accepts is plain and reads back formula
by formula: nothing is assumed. -/
theorem sound : (L.anatomy N).Sound where
  plain := fun _ _ _ hR u hu => ((hR : L.AcceptsAll N _).1 u hu).1
  prose := fun S r hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_prose N S).symm.trans hr)
    exact ⟨u, hu, rfl⟩
  formulas := fun _ _ _ hR u hu q hq => N.toValidator.accepts_readsPart (((hR : L.AcceptsAll N _).1 u hu).2 q hq)
  rulesPlain := fun _ _ _ hR qs hqs q hq => ((hR : L.AcceptsAll N _).2.1 qs hqs q hq).1
  rules := fun S r hr => by
    obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_rules N S).symm.trans hr)
    exact ⟨qs, hqs, rfl⟩
  ruleFormulas := fun _ _ _ hR qs hqs p hp => by
    obtain ⟨ps, hps, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hps
    exact N.toValidator.accepts_readsPart (((hR : L.AcceptsAll N _).2.1 qs hqs q hq).2 p hp)
  math := fun v S r hv hw hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ((L.render_math N hv hw S).symm.trans hr)
    exact ⟨u, hu, rfl⟩
  mathFormulas := fun v _ _ _ _ _ hR u hu q hq =>
    N.toValidator.accepts_readsPart ((hR : L.AcceptsAll N _).2.2 v u hu q hq)

section
variable {b : Bundle} {d : Doc}

/-- **Pollack-consistency of a document, prose.** If the bundle is true of
the world, and `check` reports nothing, a prose block names a statement Lean
proved, is its rendering, and its sentence comes apart into the formulas
printed from the statement's parts, each of which reads, in the notation's
grammar, only as the reading expected of its part. -/
theorem document_pollack (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {r : Body}
    (hp : Piece.block k "prose" r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧
      (L.world N).render "prose" S = some r ∧ (L.anatomy N).Prose r S :=
  prose_true (L.sound N) hb hc hp

/-- **Pollack-consistency of a document, rules.** The same of a rules
block: each rule's formulas read only as the constructor's parts. -/
theorem document_pollack_rules (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {r : Body}
    (hp : Piece.block k "rules" r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧
      (L.world N).render "rules" S = some r ∧ (L.anatomy N).Rules r S :=
  rules_true (L.sound N) hb hc hp

/-- **Pollack-consistency of a document, math.** The same of a block of any
other view, which shows its statement as the math view does: the block is
the math layout of the parts the view says, each printed, and each part's
formula reads, in the notation's grammar, only as the part it was printed
from. -/
theorem document_pollack_math (hb : b.True (L.world N) id) (hc : check b d = []) {k : Key} {v : View}
    {r : Body} (hv : v ≠ "prose") (hw : v ≠ "rules") (hp : Piece.block k v r ∈ d) :
    ∃ S, (L.world N).stmt k = some S ∧ (L.world N).trusted k = true ∧ (L.world N).render v S = some r ∧
      (L.anatomy N).Math v r S :=
  math_true (L.sound N) hb hc hv hw hp

end

end Development

end SpliceModel
