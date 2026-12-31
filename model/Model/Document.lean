/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Adequacy
import Model.Accepted

/-!
# A bundle the transcript replays is true, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H): a view replays when its program,
run by the interpreter over the pure host from the transcript, in the context
the export ran it in, answers the bundle's text. This is what the driver
certifies of the run the export makes (`Drive.Drove.replays`), so that
`Bundle.Replays` is of the export's own run.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-- A `math` view that answers has parts: the model's development says what
it shows. -/
theorem math_some_of_ok (R : Transcript) (E : Meta) (c : ConstantInfo) (extra : Array (String × String)) (width : Nat) (v : View)
    (hv : (parseViewSpec v).base = "math") {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s (Prog.run ((mathViewWith c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s')) :
    ∃ u, (Development.ofEnv E R width).math v (.decl c extra) = some u := by
  unfold mathViewWith at ht
  simp only [specOf_names] at ht
  have body : ∀ s₁, Replay.run R.env s₁ (Prog.run ((do return Layout.mathLayout (← (← mathPartsWith c (specOf v extra).opts).mapM printPart) width :
      RenderIn Prog String).run (R.view v).ctx)) = (.ok t, s') →
      ∃ u s₂, Replay.run R.env s₁ (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx)) = (.ok u, s₂) := by
    intro s₁ h₂
    have h₂' : Replay.run R.env s₁ (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx) >>= fun u =>
        Prog.run ((u.mapM printPart).run (R.view v).ctx >>= fun d => pure (Layout.mathLayout d width))) =
          (.ok t, s') := by
      rw [← Prog.run_bind]; exact h₂
    obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s₁ _ _ h₂'
    exact ⟨u, s₂, h₃⟩
  have ⟨s₁, u, s₂, h₃⟩ : ∃ s₁ u s₂,
      Replay.run R.env s₁ (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx)) = (.ok u, s₂) := by
    split at ht
    · simp only [ReaderT.run_bind, run_withReader, viewCtx_full R hv] at ht
      rw [Prog.run_bind] at ht
      obtain ⟨_, s₁, -, h₂⟩ := ok_bind R.env s _ _ ht
      obtain ⟨u, s₂, h₃⟩ := body s₁ h₂
      exact ⟨s₁, u, s₂, h₃⟩
    · simp only [run_withReader, viewCtx_full R hv] at ht
      obtain ⟨u, s₂, h₃⟩ := body s ht
      exact ⟨s, u, s₂, h₃⟩
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx))).1.toOption =
    some u
  unfold mathPartsWith at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [Replay.run_isolated, ok_isolated R.env s₁ _ h₃]
  rfl

/-- A `prose` view that answers has parts: the model's development says
what it shows. -/
theorem prose_some_of_ok (R : Transcript) (E : Meta) (c : ConstantInfo) (extra : Array (String × String)) (width : Nat) (v : View) {s : State} {t : String}
    {s' : State}
    (ht : Replay.run R.env s (Prog.run ((proseView c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s')) :
    ∃ u, (Development.ofEnv E R width).gather v (.decl c extra) = some u := by
  unfold proseView at ht
  simp only [ReaderT.run_bind, Prog.run_bind] at ht
  obtain ⟨pr, s₁, h₂, -⟩ := ok_bind R.env s _ _ ht
  unfold gatherProse at h₂
  simp only [ReaderT.run_bind, Prog.run_bind] at h₂
  obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s _ _ h₂
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) (Prog.run ((proseOf v c extra).run (R.view v).ctx))).1.toOption = some u
  unfold proseOf
  unfold proseParts at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [Replay.run_isolated, ok_isolated R.env s _ h₃]
  rfl

/-! ## What the replay checks -/

/-- The computation the extractor runs for a view of a statement, among the
views the model computes (`Driven.viewAct`, `Entry.groupEntry`): the
`math` or `prose` view of a declaration, the `rules` view of the
constructors the view selects, and the `clauses` and `grammar` views
(`otherRun`); none of a view the model does not compute, or of a view that
does not apply to the statement. -/
def viewRun (width : Nat) (v : View) (S : Stmt) : Option (RenderIn Prog String) :=
  match (parseViewSpec v).base with
  | "math" => match S with
    | .decl c extra => some (mathViewWith c width (specOf v extra).opts)
    | _ => none
  | "prose" => match S with
    | .decl c extra => some (proseView c width (specOf v extra).opts)
    | _ => none
  | "rules" => (rulesCtors v S).map rulesView
  | _ => otherRun v S

theorem viewRun_math (width : Nat) {v : View} (S : Stmt) (h : (parseViewSpec v).base = "math") :
    viewRun width v S = match S with
      | .decl c extra => some (mathViewWith c width (specOf v extra).opts)
      | _ => none := by
  unfold viewRun
  rw [h]
  rfl

theorem viewRun_prose (width : Nat) {v : View} (S : Stmt) (h : (parseViewSpec v).base = "prose") :
    viewRun width v S = match S with
      | .decl c extra => some (proseView c width (specOf v extra).opts)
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

/-- What `otherRun` runs for a `grammar` view: the `grammar|display` view
of what the model's development says the view shows (`grammarOf`), or the
plain `grammar` view, which is isolated and of which `grammarOf` says
nothing. -/
theorem otherRun_grammar {v : View} {S : Stmt} {x : RenderIn Prog String} (hg : (parseViewSpec v).base = "grammar")
    (hx : otherRun v S = some x) :
    (∃ ds incl excl, x = displayGrammarView ds incl excl ∧ grammarOf v S = some (displayGrammarParts ds incl excl)) ∨
      (∃ y, x = Host.isolated y ∧ grammarOf v S = none) := by
  unfold otherRun at hx
  rw [hg] at hx
  cases S with
  | decl c extra =>
    have hx' : (if (specOf v extra).opts.any (·.1 == "display") then
        some (displayGrammarView #[c.name] ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))
      else some (grammarView c ((specOf v extra).opt "include") ((specOf v extra).opt "exclude"))) = some x := hx
    split at hx'
    · rename_i hd
      cases hx'
      exact .inl ⟨_, _, _, rfl, by simp only [grammarOf, hd, ↓reduceIte]⟩
    · rename_i hd
      cases hx'
      exact .inr ⟨_, rfl, by simp only [grammarOf, hd, Bool.false_eq_true, ↓reduceIte]⟩
  | display ds => cases hx; exact .inl ⟨_, _, _, rfl, rfl⟩
  | group g => cases hx

/-- What `otherRun` runs for a `clauses` view is the clauses view of what
the model's development says the view shows (`clausesOf`). -/
theorem otherRun_clauses {v : View} {S : Stmt} {x : RenderIn Prog String} (hc : (parseViewSpec v).base = "clauses")
    (hx : otherRun v S = some x) : ∃ ds types incl excl,
      x = clausesView ds types incl excl ∧ clausesOf v S = some (clausesParts ds types incl excl) := by
  unfold otherRun at hx
  rw [hc] at hx
  cases S with
  | decl c extra => cases hx; exact ⟨_, _, _, _, rfl, rfl⟩
  | display ds => cases hx; exact ⟨_, _, _, _, rfl, rfl⟩
  | group g => cases hx

/-- A `clauses` view that answers has parts: the model's development says
what it shows. -/
theorem clauses_some_of_ok (R : Transcript) (ds : Array Name) (types : Option (Array String)) (incl excl : Array String)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((clausesView ds types incl excl).run R.ctx)) = (.ok t, s')) :
    ∃ u, (eval R (clausesParts ds types incl excl)).toOption = some u := by
  unfold clausesView at ht
  have ht' : Replay.run R.env s (Prog.run ((clausesParts ds types incl excl).run R.ctx) >>= fun u =>
      Prog.run ((u.mapM (Layout.Clause.mapM printPart)).run R.ctx >>= fun d => pure (Layout.clausesLayout d))) =
        (.ok t, s') := by
    rw [← Prog.run_bind]; exact ht
  obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s _ _ ht'
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) (Prog.run ((clausesParts ds types incl excl).run R.ctx))).1.toOption = some u
  unfold clausesParts at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [Replay.run_isolated, ok_isolated R.env s _ h₃]
  rfl

/-- A `grammar|display` view that answers has parts: the model's
development says what it shows. -/
theorem grammar_some_of_ok (R : Transcript) (ds : Array Name) (incl excl : Array String)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((displayGrammarView ds incl excl).run R.ctx)) = (.ok t, s')) :
    ∃ u, (eval R (displayGrammarParts ds incl excl)).toOption = some u := by
  unfold displayGrammarView at ht
  have ht' : Replay.run R.env s (Prog.run ((displayGrammarParts ds incl excl).run R.ctx) >>= fun u =>
      Prog.run ((u.mapM (Layout.Production.mapM printPart)).run R.ctx >>= fun d =>
        pure (Layout.displayGrammarLayout d))) = (.ok t, s') := by
    rw [← Prog.run_bind]; exact ht
  obtain ⟨u, s₂, h₃, -⟩ := ok_bind R.env s _ _ ht'
  refine ⟨u, ?_⟩
  show (Replay.run R.env (initial R.env) (Prog.run ((displayGrammarParts ds incl excl).run R.ctx))).1.toOption = some u
  unfold displayGrammarParts at h₃ ⊢
  rw [run_renderIn_isolated] at h₃ ⊢
  rw [Replay.run_isolated, ok_isolated R.env s _ h₃]
  rfl

/-- `otherRun` runs nothing for a view that is neither `clauses` nor `grammar`. -/
theorem otherRun_none {v : View} (S : Stmt) (hc : (parseViewSpec v).base ≠ "clauses")
    (hg : (parseViewSpec v).base ≠ "grammar") : otherRun v S = none := by
  unfold otherRun
  split
  · split <;> simp_all
  · split <;> simp_all
  · rfl

/-- An isolated computation that answers evaluates to its answer. -/
theorem eval_of_ok_isolated {α : Type} (R : Transcript) (y : RenderIn Prog α) {s : State} {a : α} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((Host.isolated y).run R.ctx)) = (.ok a, s')) : eval R (Host.isolated y) = .ok a := by
  rw [run_renderIn_isolated] at ht
  unfold eval
  rw [run_renderIn_isolated, Replay.run_isolated]
  exact ok_isolated R.env s _ ht

/-- A view of a statement replays as a body: either it is a view the model
computes, and its computation, run over the pure host from some state in
the view's context, answers the body's text, logging no problem when the
bundle records none for the view (a rules view's names all constructors,
so that the model's figure is the figure, `rulesOf`); or it is a view the
model does not compute (`lean`, an index view, a custom view), and the body
is the rendering the exporter wrote, which the model takes as given. -/
def ViewReplays (E : Meta) (R : Transcript) (width : Nat) (S : Stmt) (clean : Prop) (v : View) (r : SpliceModel.Body) :
    Prop :=
  (∃ x t s s', viewRun width v S = some x ∧ r = [.gen t] ∧
    Replay.run R.env s (Prog.run (x.run (R.view v).ctx)) = (.ok t, s') ∧ (clean → s'.logs.problems.isEmpty = true) ∧
    ((parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs)) ∨
  ((parseViewSpec v).base ∉ modelled ∧ E.others v S = some r)

/-- An entry replays over the transcript: its kind, hashes and verdict are what
the transcript says of its key, and each of its views replays as the bundle
has it. This is what `imprimatur replay` checks of each entry (the texts
and the verdicts), stated for the model's record. -/
structure Entry.Replays (E : Meta) (R : Transcript) (width : Nat) (k : Key) (e : SpliceModel.Entry) : Prop where
  /-- the kind is the key's -/
  kind : e.decl.kind = E.kind k
  /-- the key states something, the hashes are its, and each view replays -/
  stmt : ∃ S, E.stmt k = some S ∧ (∀ h, e.statement.stmtHash = some h → h = E.hash S) ∧
    (∀ h, e.statement.sigHash = some h → h = E.sig S) ∧
    ∀ v r, (v, r) ∈ e.statement.views → ViewReplays E R width S (e.statement.problems v = #[]) v r
  /-- the verdict is the transcript's -/
  verdict : e.verdict = E.trusted k

/-- A bundle replays over the transcript when each of its entries does. -/
def Bundle.Replays (E : Meta) (R : Transcript) (width : Nat) (b : SpliceModel.Bundle) : Prop :=
  ∀ k e, b.find? k = some e → Entry.Replays E R width k e

/-- The world the transcript presents: the development read off the transcript, in
the notation read off it at each view. -/
def world (E : Meta) (R : Transcript) (width : Nat) : SpliceModel.World :=
  (Development.ofEnv E R width).world (Notation.ofRules R (Validator.ofRules R))

/-! ## The bundle is true -/

/-- A base outside the modelled ones is none of them. -/
theorem not_modelled {b : String} (h : b ∉ modelled) :
    b ≠ "math" ∧ b ≠ "prose" ∧ b ≠ "rules" ∧ b ≠ "clauses" ∧ b ≠ "grammar" := by
  simp only [modelled, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- A view the model computes, that answers, is the world's rendering. -/
theorem render_of_replays (E : Meta) (R : Transcript) (width : Nat) {v : View} {S : Stmt} {x : RenderIn Prog String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (Prog.run (x.run (R.view v).ctx)) = (.ok t, s'))
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs) :
    (world E R width).render v S = some [.gen t] := by
  by_cases hm : (parseViewSpec v).base = "math"
  · rw [viewRun_math width S hm] at hx
    split at hx
    · rename_i c extra
      cases hx
      obtain ⟨u, hu⟩ := math_some_of_ok R E c extra width v hm ht
      exact math_adequate R E (Validator.ofRules R) hm hu ht
    · cases hx
  by_cases hp : (parseViewSpec v).base = "prose"
  · rw [viewRun_prose width S hp] at hx
    split at hx
    · rename_i c extra
      cases hx
      obtain ⟨u, hu⟩ := prose_some_of_ok R E c extra width v ht
      exact prose_adequate R E (Validator.ofRules R) hp hu ht
    · cases hx
  by_cases hr : (parseViewSpec v).base = "rules"
  · rw [viewRun_rules width S hr] at hx
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨qs, hq⟩ := hrules hr
    exact rules_adequate R E (Validator.ofRules R) hr hcs hq ht
  rw [viewRun_other width S hm hp hr] at hx
  by_cases hcl : (parseViewSpec v).base = "clauses"
  · obtain ⟨ds, types, incl, excl, rfl, hS⟩ := otherRun_clauses hcl hx
    obtain ⟨u, hu⟩ := clauses_some_of_ok (R.view v) ds types incl excl ht
    rw [clausesView_returns (R.view v) ds types incl excl s t s' ht]
    rw [show (world E R width).render v S = _ from
      SpliceModel.Development.render_clauses (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hcl S]
    have hc : (Development.ofEnv E R width).clauses v S = some u := by
      show (clausesOf v S).bind (fun x => (eval (R.view v) x).toOption) = some u
      rw [hS]
      exact hu
    rw [hc, hu]
    rfl
  have hg : (parseViewSpec v).base = "grammar" := Classical.byContradiction fun hg => by
    rw [otherRun_none S hcl hg] at hx
    cases hx
  rw [show (world E R width).render v S = _ from
    SpliceModel.Development.render_grammar (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hg S]
  rcases otherRun_grammar hg hx with ⟨ds, incl, excl, rfl, hS⟩ | ⟨y, rfl, hS⟩
  · obtain ⟨u, hu⟩ := grammar_some_of_ok (R.view v) ds incl excl ht
    rw [displayGrammarView_returns (R.view v) ds incl excl s t s' ht]
    have hgm : (Development.ofEnv E R width).grammar v S = some u := by
      show (grammarOf v S).bind (fun x => (eval (R.view v) x).toOption) = some u
      rw [hS]
      exact hu
    rw [hgm, hu]
    rfl
  have hgm : (Development.ofEnv E R width).grammar v S = none := by
    show (grammarOf v S).bind (fun x => (eval (R.view v) x).toOption) = none
    rw [hS]
    rfl
  rw [hgm]
  show (match otherRun v S with
    | some x => (eval (R.view v) x).toOption.map fun t => [SpliceModel.Seg.gen t]
    | none => if (parseViewSpec v).base ∈ (["clauses", "grammar"] : List String) then none
      else E.others v S) = some [.gen t]
  rw [hx]
  simp only [eval_of_ok_isolated (R.view v) y ht]
  rfl

/-- A view the model does not compute renders as the exporter wrote it. -/
theorem render_of_others (E : Meta) (R : Transcript) (width : Nat) {v : View} {S : Stmt} {r : SpliceModel.Body}
    (hb : (parseViewSpec v).base ∉ modelled) (ho : E.others v S = some r) : (world E R width).render v S = some r := by
  obtain ⟨hm, hp, hr, hc, hg⟩ := not_modelled hb
  rw [show (world E R width).render v S = (Development.ofEnv E R width).other v S from
    SpliceModel.Development.render_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm hc hg S]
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
theorem reads_of_replays (E : Meta) (R : Transcript) (width : Nat) {v : View} {S : Stmt} {x : RenderIn Prog String}
    {t : String} {s s' : State} (hx : viewRun width v S = some x)
    (ht : Replay.run R.env s (Prog.run (x.run (R.view v).ctx)) = (.ok t, s')) (hc : s'.logs.problems.isEmpty = true) :
    (world E R width).Reads v [.gen t] S := by
  show (Development.ofEnv E R width).AcceptsView (Notation.ofRules R (Validator.ofRules R)) v S
  by_cases hm : (parseViewSpec v).base = "math"
  · rw [viewRun_math width S hm] at hx
    split at hx
    · rename_i c extra
      cases hx
      exact (SpliceModel.Development.acceptsView_math (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hm (.decl c extra)).mpr (math_accepts R E hm ht hc)
    · cases hx
  by_cases hp : (parseViewSpec v).base = "prose"
  · rw [viewRun_prose width S hp] at hx
    split at hx
    · rename_i c extra
      cases hx
      exact (SpliceModel.Development.acceptsView_prose (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hp (.decl c extra)).mpr (prose_accepts R E ht hc)
    · cases hx
  by_cases hr : (parseViewSpec v).base = "rules"
  · rw [viewRun_rules width S hr] at hx
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (SpliceModel.Development.acceptsView_rules (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hr S).mpr (rules_accepts R E hcs ht hc)
  by_cases hcl : (parseViewSpec v).base = "clauses"
  · rw [viewRun_other width S hm hp hr] at hx
    obtain ⟨ds, types, incl, excl, rfl, hS⟩ := otherRun_clauses hcl hx
    exact (SpliceModel.Development.acceptsView_clauses (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hcl S).mpr (clauses_accepts R E hS ht hc)
  by_cases hg : (parseViewSpec v).base = "grammar"
  · rw [viewRun_other width S hm hp hr] at hx
    refine (SpliceModel.Development.acceptsView_grammar (Development.ofEnv E R width)
        (Notation.ofRules R (Validator.ofRules R)) hg S).mpr ?_
    rcases otherRun_grammar hg hx with ⟨ds, incl, excl, rfl, hS⟩ | ⟨y, rfl, hS⟩
    · exact grammar_accepts R E hS ht hc
    · intro u hu
      have hgm : (Development.ofEnv E R width).grammar v S = none := by
        show (grammarOf v S).bind (fun x => (eval (R.view v) x).toOption) = none
        rw [hS]
        rfl
      rw [hgm] at hu
      cases hu
  exact SpliceModel.Development.acceptsView_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm hcl hg S

/-- Of a view the model does not compute, nothing is claimed of reading: it
reads back by definition. -/
theorem reads_of_others (E : Meta) (R : Transcript) (width : Nat) {v : View} {S : Stmt} {r : SpliceModel.Body}
    (hb : (parseViewSpec v).base ∉ modelled) : (world E R width).Reads v r S := by
  obtain ⟨hm, hp, hr, hc, hg⟩ := not_modelled hb
  exact SpliceModel.Development.acceptsView_other (Development.ofEnv E R width) (Notation.ofRules R (Validator.ofRules R)) hp hr hm hc hg S

/-- **An entry that replays is true of the transcript's world.** -/
theorem entry_true (E : Meta) (R : Transcript) (width : Nat) {k : Key} {e : SpliceModel.Entry}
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

/-- **A bundle that replays is true of the transcript's world.** -/
theorem bundle_true (E : Meta) (R : Transcript) (width : Nat) {b : SpliceModel.Bundle} (hb : Bundle.Replays E R width b) :
    b.True (world E R width) id :=
  fun k e he => entry_true E R width (hb k e he)

/-- **A paper that checks clean against a bundle the transcript replays is true
of its Lean.** If `check` reports nothing against a
bundle each of whose entries replays over the transcript, the document is true
of the world the transcript presents, and each formula of each of its blocks
in a math, prose or rules view reads, in the notation's grammar at the
view, only as the part of the statement it was printed from. -/
theorem paper_true_of_replays (E : Meta) (R : Transcript) (width : Nat) {b : SpliceModel.Bundle} {d : SpliceModel.Doc}
    (hb : Bundle.Replays E R width b) (hc : SpliceModel.check b d = []) :
    d.True (world E R width) ∧
      (Development.ofEnv E R width).Pollack (Notation.ofRules R (Validator.ofRules R)) d :=
  (Development.ofEnv E R width).check_sound _ (bundle_true E R width hb) hc

/-- **What a block of a clean paper shows.** Against a bundle the transcript
replays, a block of a paper that checks clean names a statement of the
world the transcript presents, one the world says is trusted; its body is the
world's rendering of the statement in the block's view, with the authors'
text in the slots; the rendering reads back as the statement in that view;
and the block reads only as its key's statement, formula by formula, in a
math, prose or rules view. -/
theorem block_shows (E : Meta) (R : Transcript) (width : Nat) {b : SpliceModel.Bundle} {d : SpliceModel.Doc}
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
