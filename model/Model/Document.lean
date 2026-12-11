/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Adequacy
import Model.Accepted

/-!
# A bundle the record replays is true, and a clean paper against it is true of Lean

The splicer's theorems take a bundle true of a world (`Bundle.True`) and a
document that checks clean against it, and conclude the document true of
the world and Pollack-consistent (`SpliceModel.Development.check_sound`).
This module supplies the bundle's truth for the world the record presents
(`Development.ofEnv` in `Notation.ofRules`, `Model.world`), from what
`imprimatur replay` checks of a bundle: that each view of each entry,
rendered again over the pure host that answers from the record, in the
view's context, answers the bundle's text, and logs no problem where the
bundle records none (`Entry.Replays`). The views are the ones the model
covers (`viewRun`: `math` and `prose` of a declaration, `rules` of the
constructors the view selects), and a rules view's names are all
constructors, since the model's figure has rules only. Then each entry is
true of the world (`entry_true`): its views are the world's renderings, by
the adequacy theorems (`Model.Adequacy`; a `math` or `prose` view that
answers has parts, `math_some_of_ok`, `prose_some_of_ok`), and a view
recorded clean reads back, by the acceptance theorems (`Model.Accepted`).
The document-level statement follows (`paper_true_of_replays`,
docs/verified-extraction.md, phase F, step 5): a paper that checks clean
against a bundle the record replays is true of the record's world, and each
of its formulas reads only as the part it was printed from.
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-! ## Answers -/

/-- A bind that answers has its first part answer, and its second answer
from the state the first left. -/
theorem ok_bind {α β : Type} (env : Env) (s : State) (x : ReplayM α) (k : α → ReplayM β) {b : β} {s' : State}
    (h : Replay.run env s (x >>= k) = (.ok b, s')) :
    ∃ a s₁, Replay.run env s x = (.ok a, s₁) ∧ Replay.run env s₁ (k a) = (.ok b, s') := by
  rw [run_bind] at h
  rcases hx : Replay.run env s x with ⟨r, s₁⟩
  rw [hx] at h
  cases r with
  | ok a => exact ⟨a, s₁, rfl, h⟩
  | error e => simp at h

/-- An isolated computation that answers answers as the record's own. -/
theorem ok_isolated {α : Type} (env : Env) (s : State) (x : ReplayM α) {a : α} {s' : State}
    (h : Replay.run env s (Replay.isolated x) = (.ok a, s')) : (Replay.run env (initial env) x).1 = .ok a := by
  rw [run_isolated] at h
  exact (Prod.mk.inj h).1

/-- A `math` view that answers has parts: the model's development says what
it shows. -/
theorem math_some_of_ok (R : Record) (E : Meta) (c : ConstantInfo) (width : Nat) (v : View) {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s ((mathViewWith c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    ∃ u, (Development.ofEnv E R width).math v (.decl c) = some u := by
  unfold mathViewWith at ht
  have body : ∀ s₁, Replay.run R.env s₁ ((do return Layout.mathLayout (← (← mathPartsWith c (parseViewSpec v).opts).mapM printPart) width :
      RenderIn ReplayM String).run (R.view v).ctx) = (.ok t, s') →
      ∃ u s₂, Replay.run R.env s₁ ((mathPartsWith c (parseViewSpec v).opts).run (R.view v).ctx) = (.ok u, s₂) := by
    intro s₁ h₂
    have h₂' : Replay.run R.env s₁ ((mathPartsWith c (parseViewSpec v).opts).run (R.view v).ctx >>= fun u =>
        (u.mapM printPart).run (R.view v).ctx >>= fun d => pure (Layout.mathLayout d width)) = (.ok t, s') := h₂
    obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s₁ _ _ h₂'
    exact ⟨u, s₂, h₃⟩
  have ⟨s₁, u, s₂, h₃⟩ : ∃ s₁ u s₂,
      Replay.run R.env s₁ ((mathPartsWith c (parseViewSpec v).opts).run (R.view v).ctx) = (.ok u, s₂) := by
    split at ht
    · simp only [ReaderT.run_bind, run_withReader, viewCtx_full] at ht
      obtain ⟨_, s₁, -, h₂⟩ := ok_bind R.env s _ _ ht
      obtain ⟨u, s₂, h₃⟩ := body s₁ h₂
      exact ⟨s₁, u, s₂, h₃⟩
    · simp only [run_withReader, viewCtx_full] at ht
      obtain ⟨u, s₂, h₃⟩ := body s ht
      exact ⟨s, u, s₂, h₃⟩
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) ((mathPartsWith c (parseViewSpec v).opts).run (R.view v).ctx)).1.toOption =
    some u
  unfold mathPartsWith at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [run_isolated, ok_isolated R.env s₁ _ h₃]
  rfl

/-- A `prose` view that answers has parts: the model's development says
what it shows. -/
theorem prose_some_of_ok (R : Record) (E : Meta) (c : ConstantInfo) (width : Nat) (v : View) {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s ((proseView c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    ∃ u, (Development.ofEnv E R width).gather v (.decl c) = some u := by
  unfold proseView at ht
  simp only [ReaderT.run_bind] at ht
  obtain ⟨pr, s₁, h₂, -⟩ := ok_bind R.env s _ _ ht
  unfold gatherProse at h₂
  simp only [ReaderT.run_bind] at h₂
  obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s _ _ h₂
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) ((proseOf v c).run (R.view v).ctx)).1.toOption = some u
  unfold proseOf
  unfold proseParts at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [run_isolated, ok_isolated R.env s _ h₃]
  rfl

/-! ## What the replay checks -/

/-- The computation the extractor runs for a view of a statement, among the
views the model computes (`ReplayRun.renderView`, `Entry.groupEntry`): the
`math` or `prose` view of a declaration, the `rules` view of the
constructors the view selects, and the `clauses` and `grammar` views
(`otherRun`); none of a view the model does not compute, or of a view that
does not apply to the statement. -/
def viewRun (width : Nat) (v : View) (S : Stmt) : Option (RenderIn ReplayM String) :=
  match (parseViewSpec v).base with
  | "math" => match S with
    | .decl c => some (mathViewWith c width (parseViewSpec v).opts)
    | _ => none
  | "prose" => match S with
    | .decl c => some (proseView c width (parseViewSpec v).opts)
    | _ => none
  | "rules" => (rulesCtors v S).map rulesView
  | _ => otherRun v S

theorem viewRun_math (width : Nat) {v : View} (S : Stmt) (h : (parseViewSpec v).base = "math") :
    viewRun width v S = match S with
      | .decl c => some (mathViewWith c width (parseViewSpec v).opts)
      | _ => none := by
  unfold viewRun
  rw [h]
  rfl

theorem viewRun_prose (width : Nat) {v : View} (S : Stmt) (h : (parseViewSpec v).base = "prose") :
    viewRun width v S = match S with
      | .decl c => some (proseView c width (parseViewSpec v).opts)
      | _ => none := by
  unfold viewRun
  rw [h]
  rfl

theorem viewRun_rules (width : Nat) {v : View} (S : Stmt) (h : (parseViewSpec v).base = "rules") :
    viewRun width v S = (rulesCtors v S).map rulesView := by
  unfold viewRun
  rw [h]
  rfl

theorem viewRun_other (width : Nat) {v : View} (S : Stmt) (hm : (parseViewSpec v).base ≠ "math")
    (hp : (parseViewSpec v).base ≠ "prose") (hr : (parseViewSpec v).base ≠ "rules") :
    viewRun width v S = otherRun v S := by
  unfold viewRun
  split <;> simp_all

/-- What `otherRun` runs is isolated. -/
theorem otherRun_isolated {v : View} {S : Stmt} {x : RenderIn ReplayM String} (hx : otherRun v S = some x) :
    ∃ y, x = Host.isolated y := by
  unfold otherRun at hx
  split at hx
  · split at hx
    · cases hx; exact ⟨_, rfl⟩
    · split at hx <;> cases hx <;> exact ⟨_, rfl⟩
    · cases hx
  · split at hx
    · cases hx; exact ⟨_, rfl⟩
    · cases hx; exact ⟨_, rfl⟩
    · cases hx
  · cases hx

/-- `otherRun` runs nothing for a view that is neither `clauses` nor `grammar`. -/
theorem otherRun_none {v : View} (S : Stmt) (hc : (parseViewSpec v).base ≠ "clauses")
    (hg : (parseViewSpec v).base ≠ "grammar") : otherRun v S = none := by
  unfold otherRun
  split
  · split <;> simp_all
  · split <;> simp_all
  · rfl

/-- An isolated computation that answers evaluates to its answer. -/
theorem eval_of_ok_isolated {α : Type} (R : Record) (y : RenderIn ReplayM α) {s : State} {a : α} {s' : State}
    (ht : Replay.run R.env s ((Host.isolated y).run R.ctx) = (.ok a, s')) : eval R (Host.isolated y) = .ok a := by
  rw [run_renderIn_isolated] at ht
  unfold eval
  rw [run_renderIn_isolated, run_isolated]
  exact ok_isolated R.env s _ ht

/-- A view of a statement replays as a body: either it is a view the model
computes, and its computation, run over the pure host from some state in
the view's context, answers the body's text, logging no problem when the
bundle records none for the view (a rules view's names all constructors,
so that the model's figure is the figure, `rulesOf`); or it is a view the
model does not compute (`lean`, an index view, a custom view), and the body
is the rendering the exporter wrote, which the model takes as given. -/
def ViewReplays (E : Meta) (R : Record) (width : Nat) (S : Stmt) (clean : Prop) (v : View) (r : SpliceModel.Body) :
    Prop :=
  (∃ x t s s', viewRun width v S = some x ∧ r = [.gen t] ∧
    Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s') ∧ (clean → s'.logs.problems.isEmpty = true) ∧
    ((parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs)) ∨
  ((parseViewSpec v).base ∉ modelled ∧ E.others v S = some r)

/-- An entry replays over the record: its kind, hashes and verdict are what
the record says of its key, and each of its views replays as the bundle
has it. This is what `imprimatur replay` checks of each entry (the texts
and the verdicts), stated for the model's record. -/
structure Entry.Replays (E : Meta) (R : Record) (width : Nat) (k : Key) (e : SpliceModel.Entry) : Prop where
  /-- the kind is the key's -/
  kind : e.decl.kind = E.kind k
  /-- the key states something, the hashes are its, and each view replays -/
  stmt : ∃ S, E.stmt k = some S ∧ (∀ h, e.statement.stmtHash = some h → h = E.hash S) ∧
    (∀ h, e.statement.sigHash = some h → h = E.sig S) ∧
    ∀ v r, (v, r) ∈ e.statement.views → ViewReplays E R width S (e.statement.problems v = #[]) v r
  /-- the verdict is the record's -/
  verdict : e.verdict = E.trusted k

/-- A bundle replays over the record when each of its entries does. -/
def Bundle.Replays (E : Meta) (R : Record) (width : Nat) (b : SpliceModel.Bundle) : Prop :=
  ∀ k e, b.find? k = some e → Entry.Replays E R width k e

/-- The world the record presents: the development read off the record, in
the notation read off it at each view. -/
def world (E : Meta) (R : Record) (width : Nat) : SpliceModel.World :=
  (Development.ofEnv E R width).world (Notation.ofRules R (Validator.ofRules R))

/-! ## The bundle is true -/

/-- A base outside the modelled ones is none of them. -/
theorem not_modelled {b : String} (h : b ∉ modelled) :
    b ≠ "math" ∧ b ≠ "prose" ∧ b ≠ "rules" ∧ b ≠ "clauses" ∧ b ≠ "grammar" := by
  simp only [modelled, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- A view the model computes, that answers, is the world's rendering. -/
theorem render_of_replays (E : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {x : RenderIn ReplayM String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s'))
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs) :
    (world E R width).render v S = some [.gen t] := by
  by_cases hm : (parseViewSpec v).base = "math"
  · rw [viewRun_math width S hm] at hx
    split at hx
    · rename_i c
      cases hx
      obtain ⟨u, hu⟩ := math_some_of_ok R E c width v ht
      exact math_adequate R E (Validator.ofRules R) hm hu ht
    · cases hx
  by_cases hp : (parseViewSpec v).base = "prose"
  · rw [viewRun_prose width S hp] at hx
    split at hx
    · rename_i c
      cases hx
      obtain ⟨u, hu⟩ := prose_some_of_ok R E c width v ht
      exact prose_adequate R E (Validator.ofRules R) hp hu ht
    · cases hx
  by_cases hr : (parseViewSpec v).base = "rules"
  · rw [viewRun_rules width S hr] at hx
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨qs, hq⟩ := hrules hr
    exact rules_adequate R E (Validator.ofRules R) hr hcs hq ht
  rw [viewRun_other width S hm hp hr] at hx
  rw [show (world E R width).render v S = (Development.ofEnv E R width).other v S from
    SpliceModel.Development.render_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm S]
  obtain ⟨y, rfl⟩ := otherRun_isolated hx
  show (match otherRun v S with
    | some x => (eval (R.view v) x).toOption.map fun t => [SpliceModel.Seg.gen t]
    | none => if (parseViewSpec v).base ∈ (["clauses", "grammar"] : List String) then none
      else E.others v S) = some [.gen t]
  rw [hx]
  simp only [eval_of_ok_isolated (R.view v) y ht]
  rfl

/-- A view the model does not compute renders as the exporter wrote it. -/
theorem render_of_others (E : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {r : SpliceModel.Body}
    (hb : (parseViewSpec v).base ∉ modelled) (ho : E.others v S = some r) : (world E R width).render v S = some r := by
  obtain ⟨hm, hp, hr, hc, hg⟩ := not_modelled hb
  rw [show (world E R width).render v S = (Development.ofEnv E R width).other v S from
    SpliceModel.Development.render_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm S]
  show (match otherRun v S with
    | some x => (eval (R.view v) x).toOption.map fun t => [SpliceModel.Seg.gen t]
    | none => if (parseViewSpec v).base ∈ (["clauses", "grammar"] : List String) then none
      else E.others v S) = some r
  rw [otherRun_none S hc hg]
  have hnot : (parseViewSpec v).base ∉ (["clauses", "grammar"] : List String) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hc, hg⟩
  simp only [hnot, ↓reduceIte]
  exact ho

/-- A view the model computes, that replays clean, reads back as the statement. -/
theorem reads_of_replays (E : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {x : RenderIn ReplayM String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s')) (hc : s'.logs.problems.isEmpty = true) :
    (world E R width).Reads v [.gen t] S := by
  show (Development.ofEnv E R width).AcceptsView (Notation.ofRules R (Validator.ofRules R)) v S
  by_cases hm : (parseViewSpec v).base = "math"
  · rw [viewRun_math width S hm] at hx
    split at hx
    · rename_i c
      cases hx
      exact (SpliceModel.Development.acceptsView_math (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hm (.decl c)).mpr (math_accepts R E ht hc)
    · cases hx
  by_cases hp : (parseViewSpec v).base = "prose"
  · rw [viewRun_prose width S hp] at hx
    split at hx
    · rename_i c
      cases hx
      exact (SpliceModel.Development.acceptsView_prose (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hp (.decl c)).mpr (prose_accepts R E ht hc)
    · cases hx
  by_cases hr : (parseViewSpec v).base = "rules"
  · rw [viewRun_rules width S hr] at hx
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (SpliceModel.Development.acceptsView_rules (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hr S).mpr (rules_accepts R E hcs ht hc)
  exact SpliceModel.Development.acceptsView_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm S

/-- Of a view the model does not compute, nothing is claimed: it reads back
by definition. -/
theorem reads_of_others (E : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {r : SpliceModel.Body}
    (hb : (parseViewSpec v).base ∉ modelled) : (world E R width).Reads v r S := by
  obtain ⟨hm, hp, hr, -, -⟩ := not_modelled hb
  exact SpliceModel.Development.acceptsView_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm S

/-- **An entry that replays is true of the record's world.** -/
theorem entry_true (E : Meta) (R : Record) (width : Nat) {k : Key} {e : SpliceModel.Entry}
    (h : Entry.Replays E R width k e) : Entry.True (world E R width) id k e := by
  obtain ⟨S, hS, hh, hsig, hviews⟩ := h.stmt
  refine ⟨h.kind, ⟨S, hS, ⟨hh, hsig, ?_, ?_⟩⟩, h.verdict⟩
  · intro v r hvr
    rcases hviews v r hvr with ⟨x, t, s, s', hx, rfl, ht, -, hrules⟩ | ⟨hb, ho⟩
    · exact render_of_replays E R width hx ht hrules
    · exact render_of_others E R width hb ho
  · intro v r hvr hcl
    rcases hviews v r hvr with ⟨x, t, s, s', hx, rfl, ht, hc, -⟩ | ⟨hb, -⟩
    · exact reads_of_replays E R width hx ht (hc hcl)
    · exact reads_of_others E R width hb

/-- **A bundle that replays is true of the record's world.** -/
theorem bundle_true (E : Meta) (R : Record) (width : Nat) {b : SpliceModel.Bundle} (hb : Bundle.Replays E R width b) :
    b.True (world E R width) id :=
  fun k e he => entry_true E R width (hb k e he)

/-- **A paper that checks clean against a bundle the record replays is true
of its Lean.** If `check` reports nothing against a
bundle each of whose entries replays over the record, the document is true
of the world the record presents, and each formula of each of its blocks
in a math, prose or rules view reads, in the notation's grammar at the
view, only as the part of the statement it was printed from. -/
theorem paper_true_of_replays (E : Meta) (R : Record) (width : Nat) {b : SpliceModel.Bundle} {d : SpliceModel.Doc}
    (hb : Bundle.Replays E R width b) (hc : SpliceModel.check b d = []) :
    d.True (world E R width) ∧
      (Development.ofEnv E R width).Pollack (Notation.ofRules R (Validator.ofRules R)) d :=
  (Development.ofEnv E R width).check_sound _ (bundle_true E R width hb) hc

/-- **What a block of a clean paper shows.** Against a bundle the record
replays, a block of a paper that checks clean names a statement of the
world the record presents, one the world says is trusted; its body is the
world's rendering of the statement in the block's view, with the authors'
text in the slots; the rendering reads back as the statement in that view;
and the block reads only as its key's statement, formula by formula, in a
math, prose or rules view. -/
theorem block_shows (E : Meta) (R : Record) (width : Nat) {b : SpliceModel.Bundle} {d : SpliceModel.Doc}
    (hb : Bundle.Replays E R width b) (hc : SpliceModel.check b d = []) {k : Key} {v : View} {r : SpliceModel.Body}
    (hp : SpliceModel.Piece.block k v r ∈ d) :
    ∃ (S : (world E R width).Stmt) (r' : SpliceModel.Body), (world E R width).stmt k = some S ∧
      (world E R width).trusted k = true ∧ (world E R width).render v S = some r' ∧
      r = SpliceModel.fill (SpliceModel.slots r) r' ∧ (world E R width).Reads v r' S ∧
      (Development.ofEnv E R width).ReadsAs (Notation.ofRules R (Validator.ofRules R)) v r k := by
  obtain ⟨hd, hpol⟩ := paper_true_of_replays E R width hb hc
  obtain ⟨S, r', hS, ht, hr, hf, hR⟩ := hd _ hp
  exact ⟨S, r', hS, ht, hr, hf, hR, hpol k v r hp⟩

end Imprimatur.Model
