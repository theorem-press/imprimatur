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
theorem math_some_of_ok (R : Record) (M : Meta) (c : ConstantInfo) (width : Nat) (v : View) {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s ((mathViewWith c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    ∃ u, (Development.ofEnv M R width).math v (.decl c) = some u := by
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
theorem prose_some_of_ok (R : Record) (M : Meta) (c : ConstantInfo) (width : Nat) (v : View) {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s ((proseView c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    ∃ u, (Development.ofEnv M R width).gather v (.decl c) = some u := by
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
views the model covers (`ReplayRun.renderView`, `Entry.groupEntry`): the
`math` or `prose` view of a declaration, the `rules` view of the
constructors the view selects; none of a view outside the anatomy, or of a
view that does not apply to the statement. -/
def viewRun (width : Nat) (v : View) (S : Stmt) : Option (RenderIn ReplayM String) :=
  match (parseViewSpec v).base with
  | "math" => match S with
    | .decl c => some (mathViewWith c width (parseViewSpec v).opts)
    | _ => none
  | "prose" => match S with
    | .decl c => some (proseView c width (parseViewSpec v).opts)
    | _ => none
  | "rules" => (rulesCtors v S).map rulesView
  | _ => none

/-- A view of a statement replays as a body: it is a view the model covers,
and its computation, run over the pure host from some state in the view's
context, answers the body's text, logging no problem when the bundle
records none for the view; and a rules view's names are all constructors,
so that the model's figure is the figure (`rulesOf`). -/
def ViewReplays (M : Meta) (R : Record) (width : Nat) (S : Stmt) (clean : Prop) (v : View) (r : SpliceModel.Body) :
    Prop :=
  ∃ x t s s', viewRun width v S = some x ∧ r = [.gen t] ∧
    Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s') ∧ (clean → s'.logs.problems.isEmpty = true) ∧
    ((parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv M R width).ctors v S = some qs)

/-- An entry replays over the record: its kind, hashes and verdict are what
the record says of its key, and each of its views replays as the bundle
has it. This is what `imprimatur replay` checks of each entry (the texts
and the verdicts), stated for the model's record. -/
structure Entry.Replays (M : Meta) (R : Record) (width : Nat) (k : Key) (e : SpliceModel.Entry) : Prop where
  /-- the kind is the key's -/
  kind : e.decl.kind = M.kind k
  /-- the key states something, the hashes are its, and each view replays -/
  stmt : ∃ S, M.stmt k = some S ∧ (∀ h, e.statement.stmtHash = some h → h = M.hash S) ∧
    (∀ h, e.statement.sigHash = some h → h = M.sig S) ∧
    ∀ v r, (v, r) ∈ e.statement.views → ViewReplays M R width S (e.statement.problems v = #[]) v r
  /-- the verdict is the record's -/
  verdict : e.verdict = M.trusted k

/-- A bundle replays over the record when each of its entries does. -/
def Bundle.Replays (M : Meta) (R : Record) (width : Nat) (b : SpliceModel.Bundle) : Prop :=
  ∀ k e, b.find? k = some e → Entry.Replays M R width k e

/-- The world the record presents: the development read off the record, in
the notation read off it at each view. -/
def world (M : Meta) (R : Record) (width : Nat) : SpliceModel.World :=
  (Development.ofEnv M R width).world (Notation.ofRules R (Validator.ofRules R))

/-! ## The bundle is true -/

/-- A view that replays is the world's rendering. -/
theorem render_of_replays (M : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {x : RenderIn ReplayM String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s'))
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv M R width).ctors v S = some qs) :
    (world M R width).render v S = some [.gen t] := by
  unfold viewRun at hx
  split at hx
  · rename_i hb
    split at hx
    · rename_i c
      cases hx
      obtain ⟨u, hu⟩ := math_some_of_ok R M c width v ht
      exact math_adequate R M (Validator.ofRules R) hb hu ht
    · cases hx
  · rename_i hb
    split at hx
    · rename_i c
      cases hx
      obtain ⟨u, hu⟩ := prose_some_of_ok R M c width v ht
      exact prose_adequate R M (Validator.ofRules R) hb hu ht
    · cases hx
  · rename_i hb
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨qs, hq⟩ := hrules hb
    exact rules_adequate R M (Validator.ofRules R) hb hcs hq ht
  · cases hx

/-- A view that replays clean reads back as the statement. -/
theorem reads_of_replays (M : Meta) (R : Record) (width : Nat) {v : View} {S : Stmt} {x : RenderIn ReplayM String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (x.run (R.view v).ctx) = (.ok t, s')) (hc : s'.logs.problems.isEmpty = true) :
    (world M R width).Reads v [.gen t] S := by
  show (Development.ofEnv M R width).AcceptsView (Notation.ofRules R (Validator.ofRules R)) v S
  unfold viewRun at hx
  split at hx
  · rename_i hb
    split at hx
    · rename_i c
      cases hx
      exact (SpliceModel.Development.acceptsView_math (Development.ofEnv M R width)
        (Notation.ofRules R (Validator.ofRules R)) hb (.decl c)).mpr (math_accepts R M ht hc)
    · cases hx
  · rename_i hb
    split at hx
    · rename_i c
      cases hx
      exact (SpliceModel.Development.acceptsView_prose (Development.ofEnv M R width)
        (Notation.ofRules R (Validator.ofRules R)) hb (.decl c)).mpr (prose_accepts R M ht hc)
    · cases hx
  · rename_i hb
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (SpliceModel.Development.acceptsView_rules (Development.ofEnv M R width)
        (Notation.ofRules R (Validator.ofRules R)) hb S).mpr (rules_accepts R M hcs ht hc)
  · cases hx

/-- **An entry that replays is true of the record's world.** -/
theorem entry_true (M : Meta) (R : Record) (width : Nat) {k : Key} {e : SpliceModel.Entry}
    (h : Entry.Replays M R width k e) : Entry.True (world M R width) id k e := by
  obtain ⟨S, hS, hh, hsig, hviews⟩ := h.stmt
  refine ⟨h.kind, ⟨S, hS, ⟨hh, hsig, ?_, ?_⟩⟩, h.verdict⟩
  · intro v r hvr
    obtain ⟨x, t, s, s', hx, rfl, ht, -, hrules⟩ := hviews v r hvr
    exact render_of_replays M R width hx ht hrules
  · intro v r hvr hcl
    obtain ⟨x, t, s, s', hx, rfl, ht, hc, -⟩ := hviews v r hvr
    exact reads_of_replays M R width hx ht (hc hcl)

/-- **A bundle that replays is true of the record's world.** -/
theorem bundle_true (M : Meta) (R : Record) (width : Nat) {b : SpliceModel.Bundle} (hb : Bundle.Replays M R width b) :
    b.True (world M R width) id :=
  fun k e he => entry_true M R width (hb k e he)

/-- **A paper that checks clean against a bundle the record replays is true
of Lean, and reads only as Lean's.** If `check` reports nothing against a
bundle each of whose entries replays over the record, the document is true
of the world the record presents, and each formula of each of its blocks
in a math, prose or rules view reads, in the notation's grammar at the
view, only as the part of the statement it was printed from. -/
theorem paper_true_of_replays (M : Meta) (R : Record) (width : Nat) {b : SpliceModel.Bundle} {d : SpliceModel.Doc}
    (hb : Bundle.Replays M R width b) (hc : SpliceModel.check b d = []) :
    d.True (world M R width) ∧
      (Development.ofEnv M R width).Pollack (Notation.ofRules R (Validator.ofRules R)) d :=
  (Development.ofEnv M R width).check_sound _ (bundle_true M R width hb) hc

end Imprimatur.Model
