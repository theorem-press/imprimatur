/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpliceModel.Validator

/-!
# The results, at the top level

The paper's introduction states its results in terms of two inputs, the
development `L` and the notation `N` (`SpliceModel.Validator`), and three
functions: the extractor's (`Development.extract`, the bundle it writes of
the development in the notation), the splicer's `apply` (which regenerates a
document's blocks from a bundle) and its `check` (what is wrong with a
document, against a bundle). This module gives the extractor's function and
the property the results are about, `Development.Pollack` (every formula of
a document reads only as what it was printed from), and composes the
paper's theorems into the introduction's:

- `extract_true`: the bundle the extractor writes is true;
- `clean_true`: a document that checks clean against a true bundle is true
  of the development;
- `check_sound`: and reads only as Lean's: the second arrow of the
  introduction's diagram, of a true bundle;
- `apply_laws`: building changes the document's blocks only, at once, and
  leaves nothing stale;
- `paper_true`: a document that checks clean against the bundle the
  extractor writes is true of the development, and Pollack-consistent.

Nothing is assumed of the extractor beyond the model itself: that it
renders as `Development.render` says, and that it reports a rendering it
does not accept.
-/

namespace SpliceModel

open Imprimatur

/-- **Building regenerates blocks, once.** On a well-formed bundle, `apply` changes nothing but the
blocks' bodies, changes nothing a second time, and leaves no block stale. -/
theorem apply_laws {b : Bundle} (hb : WF b) (d : Doc) :
    (apply b d).map outline = d.map outline ∧ apply b (apply b d) = apply b d ∧
      ∀ k, Diag.stale k ∉ check b (apply b d) :=
  ⟨apply_outline b d, apply_apply hb d, not_stale_after_apply hb d⟩

/-- **Building settles.** On a well-formed bundle, `apply` keeps the document's
outline; what `check` then reports is what it reported before, less *stale*,
so a build answers exactly the stale blocks and leaves what is the bundle's or
the authors' to answer; and a document `check` passes is one `apply` leaves
alone. -/
theorem build_settles {b : Bundle} (hb : WF b) (d : Doc) :
    (apply b d).map outline = d.map outline ∧ check b (apply b d) = unstale (check b d) ∧
      (check b d = [] → apply b d = d) :=
  ⟨apply_outline b d, check_apply hb d, apply_of_check_nil⟩

namespace Development

variable (L : Development) (N : Notations L.Part)

open Classical in
/-- What the validator reports of a statement in a view: nothing when it
accepts everything printed of the statement in that view, else that it does
not. -/
noncomputable def problems (v : View) (S : L.Stmt) : Array String :=
  if L.AcceptsView N v S then #[] else #["not validated"]

/-- The bundle the extractor writes of the development in the notation, for
the requests `rs`: each key a document cites, its statement hashed and
rendered in the views the document shows it in, with what the validator
reports of it. -/
noncomputable def extract (rs : List (Key × List View)) : Bundle :=
  bundleOf (L.world N) (L.problems N) rs

/-- A block of a view with base `base` reads as its key's statement, formula by
formula. A prose sentence, or a rules figure, comes apart into formulas,
each of which has, in the notation's grammar, exactly one well-typed reading,
and that one denotes the part of the statement it was printed from; a block of a math view is the math layout of
the parts the view says, each of which reads only as its part; a block of
a clauses view is the clauses layout of the definitions the view says, each
with the equations it selects, and each side of each reads only as its
part; a block of a `grammar|display` view is the layout of the types the
view says, each with its rows, and each alternative, and each field's type
that does not mention the structure's instance, reads only as its part; of
a block in any other view (the plain `grammar` view, a custom view) nothing
is said here, beyond what Theorem 1 says of every block. -/
def ReadsAsBase (base : String) (v : View) (r : Body) (k : Key) : Prop :=
  match base with
  | "prose" => ∀ S, L.stmt k = some S → (L.anatomy N v).Prose v r S
  | "rules" => ∀ S, L.stmt k = some S → (L.anatomy N v).Rules v r S
  | "math" => ∀ S, L.stmt k = some S → (L.anatomy N v).Math v r S
  | "clauses" => ∀ S, L.stmt k = some S → (L.anatomy N v).Clauses v r S
  | "grammar" => ∀ S, L.stmt k = some S → (L.anatomy N v).Grammar v r S
  | _ => True

/-- A block of view `v` reads as its key's statement: by the view's base
(`ReadsAsBase`). -/
def ReadsAs (v : View) (r : Body) (k : Key) : Prop :=
  L.ReadsAsBase N (parseViewSpec v).base v r k

theorem readsAs_prose {v : View} (hv : (parseViewSpec v).base = "prose") (r : Body) (k : Key) :
    L.ReadsAs N v r k = ∀ S, L.stmt k = some S → (L.anatomy N v).Prose v r S := by
  unfold ReadsAs ReadsAsBase
  rw [hv]
  rfl

theorem readsAs_rules {v : View} (hv : (parseViewSpec v).base = "rules") (r : Body) (k : Key) :
    L.ReadsAs N v r k = ∀ S, L.stmt k = some S → (L.anatomy N v).Rules v r S := by
  unfold ReadsAs ReadsAsBase
  rw [hv]
  rfl

theorem readsAs_math {v : View} (hv : (parseViewSpec v).base = "math") (r : Body) (k : Key) :
    L.ReadsAs N v r k = ∀ S, L.stmt k = some S → (L.anatomy N v).Math v r S := by
  unfold ReadsAs ReadsAsBase
  rw [hv]
  rfl

theorem readsAs_clauses {v : View} (hv : (parseViewSpec v).base = "clauses") (r : Body) (k : Key) :
    L.ReadsAs N v r k = ∀ S, L.stmt k = some S → (L.anatomy N v).Clauses v r S := by
  unfold ReadsAs ReadsAsBase
  rw [hv]
  rfl

theorem readsAs_grammar {v : View} (hv : (parseViewSpec v).base = "grammar") (r : Body) (k : Key) :
    L.ReadsAs N v r k = ∀ S, L.stmt k = some S → (L.anatomy N v).Grammar v r S := by
  unfold ReadsAs ReadsAsBase
  rw [hv]
  rfl

theorem readsAs_other {v : View} (hp : (parseViewSpec v).base ≠ "prose") (hr : (parseViewSpec v).base ≠ "rules")
    (hm : (parseViewSpec v).base ≠ "math") (hc : (parseViewSpec v).base ≠ "clauses")
    (hg : (parseViewSpec v).base ≠ "grammar") (r : Body) (k : Key) :
    L.ReadsAs N v r k := by
  unfold ReadsAs ReadsAsBase
  split <;> simp_all

/-- A document is Pollack-consistent: each of its blocks reads only as its
key's statement. -/
def Pollack (d : Doc) : Prop :=
  ∀ k v r, Piece.block k v r ∈ d → L.ReadsAs N v r k

/-- **Extraction is true.** The bundle the extractor writes is true of the
world the development presents in the notation. -/
theorem extract_true {rs : List (Key × List View)} {b : Bundle} (hb : b = L.extract N rs) :
    b.True (L.world N) id :=
  hb ▸ bundleOf_true fun _ S _ h _ => by
    unfold problems at h
    split at h
    · assumption
    · simp at h

/-- **A paper that checks clean is true.** If `check` reports nothing against a
bundle that is true of the world, the document is true of it: the splicer's
main theorem (`document_true`), for the world of a development. -/
theorem clean_true {b : Bundle} {d : Doc} (hb : b.True (L.world N) id) (hc : check b d = []) :
    d.True (L.world N) :=
  document_true hb hc

/-- A document that checks clean against a true bundle is Pollack-consistent. -/
theorem pollack_of_check {b : Bundle} {d : Doc} (hb : b.True (L.world N) id)
    (hc : check b d = []) : L.Pollack N d := by
  intro k v r hp
  by_cases hv : (parseViewSpec v).base = "prose"
  · rw [L.readsAs_prose N hv]
    intro S hS
    obtain ⟨S', hS', -, -, hP⟩ := L.document_pollack N hb hc hv hp
    rw [show (L.world N).stmt k = L.stmt k from rfl, hS] at hS'
    cases hS'
    exact hP
  by_cases hw : (parseViewSpec v).base = "rules"
  · rw [L.readsAs_rules N hw]
    intro S hS
    obtain ⟨S', hS', -, -, hP⟩ := L.document_pollack_rules N hb hc hw hp
    rw [show (L.world N).stmt k = L.stmt k from rfl, hS] at hS'
    cases hS'
    exact hP
  by_cases hm : (parseViewSpec v).base = "math"
  · rw [L.readsAs_math N hm]
    intro S hS
    obtain ⟨S', hS', -, -, hP⟩ := L.document_pollack_math N hb hc hm hp
    rw [show (L.world N).stmt k = L.stmt k from rfl, hS] at hS'
    cases hS'
    exact hP
  by_cases hcl : (parseViewSpec v).base = "clauses"
  · rw [L.readsAs_clauses N hcl]
    intro S hS
    obtain ⟨S', hS', -, -, hP⟩ := L.document_pollack_clauses N hb hc hcl hp
    rw [show (L.world N).stmt k = L.stmt k from rfl, hS] at hS'
    cases hS'
    exact hP
  by_cases hgr : (parseViewSpec v).base = "grammar"
  · rw [L.readsAs_grammar N hgr]
    intro S hS
    obtain ⟨S', hS', -, hP⟩ := L.document_pollack_grammar N hb hc hgr hp
    rw [show (L.world N).stmt k = L.stmt k from rfl, hS] at hS'
    cases hS'
    exact hP
  · exact L.readsAs_other N hv hw hm hcl hgr r k

/-- **Checking is sound.** If `check` reports nothing against a bundle that
is true of the world the development presents in the notation, the document
is true of it, and each of its formulas reads only as the part of the
statement it was printed from: what the second arrow of the introduction's
diagram claims, given the first. -/
theorem check_sound {b : Bundle} {d : Doc} (hb : b.True (L.world N) id)
    (hc : check b d = []) : d.True (L.world N) ∧ L.Pollack N d :=
  ⟨L.clean_true N hb hc, L.pollack_of_check N hb hc⟩

/-- **A paper that checks clean is true, and reads only as Lean's.** If
`check` reports nothing against the bundle the extractor writes, the
document is true of the development, and each of its formulas reads only as
the part of the statement it was printed from: the two arrows of the
introduction's diagram, composed. -/
theorem paper_true {rs : List (Key × List View)} {b : Bundle} {d : Doc}
    (hb : b = L.extract N rs) (hc : check b d = []) : d.True (L.world N) ∧ L.Pollack N d :=
  L.check_sound N (L.extract_true N hb) hc

end Development

end SpliceModel
