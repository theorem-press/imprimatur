/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Document

/-!
# The export's run replays

What the driver (`Imprimatur.Drive`) certifies of a view the export ran
is what `Model.Bundle.Replays` asks of it (docs/verified-extraction.md,
phase H): the view's program, run over the pure host from the transcript in
the view's context, answers the bundle's text (`Runs.run_prog`). A view
driven against the raw transcript as the export had grown it by then replays
against the transcript the export ends with (`Runs.mono`), and a view whose
problems the bundle records as none, after each once-said problem is said
once (`Render.dedupOnce`), logged none (`dedupOnce_eq_empty`).
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog Drive

/-- What is said once, said once, is empty only if nothing was said. -/
theorem dedupOnce_eq_empty {ps : Array String} (h : Render.dedupOnce ps = #[]) : ps = #[] := by
  unfold Render.dedupOnce at h
  rw [← Array.foldl_toList] at h
  rcases ps with ⟨l⟩
  cases l with
  | nil => rfl
  | cons p l =>
    exfalso
    simp only [List.foldl_cons] at h
    have hgrow : ∀ (l : List String) (a : Array String), a.size ≤ (l.foldl
        (fun a p => if onceProblem p && a.contains p then a else a.push p) a).size := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl _
      | cons q l ih =>
        intro a
        simp only [List.foldl_cons]
        refine Nat.le_trans ?_ (ih _)
        split <;> simp
    have h1 := hgrow l (if onceProblem p && (#[] : Array String).contains p then #[] else (#[] : Array String).push p)
    rw [h] at h1
    simp at h1

/-- A math view with `names=full` runs the same whatever its context
strips: it strips nothing (`mathViewWith`). So the export's context for a
view and the model's (`viewCtx`, which strips nothing for such a view) run
the same program. -/
theorem mathView_run_strip (c : ConstantInfo) (w : Nat) (opts : Array (String × String))
    (hn : opts.any (· == ("names", "full")) = true) (ctx : Ctx Prog) (st : Array Name) :
    (mathViewWith c w opts).run { ctx with strip := st } = (mathViewWith c w opts).run ctx := by
  unfold mathViewWith
  simp only [hn, ↓reduceIte]
  split <;> rfl

/-- The model's context for a view runs the view's program as the export's
context does. -/
theorem viewRun_run_viewCtx (R : Transcript) (width : Nat) {v : View} {S : Stmt} {x : RenderIn Prog String}
    (hx : viewRun width v S = some x) : x.run (R.view v).ctx = x.run (R.ctxAt v) := by
  show x.run (viewCtx R v) = x.run (R.ctxAt v)
  unfold viewCtx
  by_cases hf : ((parseViewSpec v).base == "math" && (parseViewSpec v).opts.any (· == ("names", "full"))) = true
  · simp only [hf, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    rw [viewRun_math width S hf.1] at hx
    split at hx
    · rename_i c extra
      cases hx
      exact mathView_run_strip c width _ (by rw [specOf_names]; exact hf.2) _ _
    · cases hx
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]


/-- **The export's dispatch is the model's.** For a declaration with its
entry's options, the computation the export runs for a view
(`Driven.viewAct`) is the model's (`viewRun`). -/
theorem viewAct_decl (width : Nat) (c : ConstantInfo) (extra : Array (String × String)) (v : View) :
    Driven.viewAct (m := Prog) width (some c) none none extra v =
      (viewRun width v (.decl c extra)).map ReaderT.run := by
  unfold Driven.viewAct viewRun
  by_cases hm : (parseViewSpec v).base = "math"
  · simp [hm, specOf]
  by_cases hp : (parseViewSpec v).base = "prose"
  · simp [hp, specOf]
  by_cases hr : (parseViewSpec v).base = "rules"
  · simp only [hr]
    cases c <;> simp [rulesCtors, selectedCtors, specOf, hr, ConstantInfo.name] <;> first | rfl | (split <;> rfl)
  simp only [hm, hp, hr, beq_iff_eq, ↓reduceIte, otherRun, specOf]
  by_cases hc : (parseViewSpec v).base = "clauses"
  · simp [hc]
  by_cases hg : (parseViewSpec v).base = "grammar"
  · simp (config := { decide := true }) only [hg]
    by_cases hd : (((parseViewSpec v).opts ++ Array.filter (fun o => o.fst != "names") extra).any
        fun x => x.fst == "display") = true
    · simp only [hd, Bool.and_true, beq_self_eq_true, ↓reduceIte, Option.map_some]
    · simp only [hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  simp [hc, hg]

/-- The export's dispatch for a group of rules is the model's. -/
theorem viewAct_group (width : Nat) (g : RuleGroup) (v : View) :
    Driven.viewAct (m := Prog) width none (some g) none #[] v = (viewRun width v (.group g)).map ReaderT.run := by
  unfold Driven.viewAct viewRun
  by_cases hm : (parseViewSpec v).base = "math"
  · simp [hm]
  by_cases hp : (parseViewSpec v).base = "prose"
  · simp [hp]
  by_cases hr : (parseViewSpec v).base = "rules"
  · simp [hr, rulesCtors, selectedCtors, specOf]
  simp only [otherRun]
  split <;> simp_all

/-- The export's dispatch for a display is the model's. -/
theorem viewAct_display (width : Nat) (ds : Array Name) (v : View) :
    Driven.viewAct (m := Prog) width none none (some ds) #[] v = (viewRun width v (.display ds)).map ReaderT.run := by
  unfold Driven.viewAct viewRun
  by_cases hm : (parseViewSpec v).base = "math"
  · simp [hm]
  by_cases hp : (parseViewSpec v).base = "prose"
  · simp [hp]
  by_cases hr : (parseViewSpec v).base = "rules"
  · simp [hr, rulesCtors]
  simp only [otherRun, specOf]
  by_cases hc : (parseViewSpec v).base = "clauses"
  · simp [hc]
  by_cases hg : (parseViewSpec v).base = "grammar"
  · simp [hg]
  simp [hc, hg]

/-- A view whose certified run answers `t` replays as the body `t`. -/
theorem viewReplays_of_runs (E : Meta) (R : Transcript) (width : Nat) {S : Stmt} {v : View} {x : RenderIn Prog String}
    (hx : viewRun width v S = some x) {s s' : State} {t : String}
    (hr : Runs R.env s (x.run (R.view v).ctx) (.ok t) s') {clean : Prop}
    (hc : clean → s'.logs.problems.isEmpty = true)
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs) :
    ViewReplays E R width S clean v [.gen t] :=
  Or.inl ⟨x, t, s, s', hx, rfl, hr.run_prog, hc, hrules⟩

/-- **A view the driver ran replays over the transcript the export ends with.**
The drive was made against the raw transcript as it was (`E₀`); the transcript the
export ends with has every raw judgement the drive's had (`RawExt`), and
otherwise is `E₀`. When the drive answered `t`, and the bundle records the
view's problems, once-said ones said once, as none only if it logged
none, the view replays. -/
theorem viewReplays_of_drove (E : Meta) (R : Transcript) (width : Nat) {S : Stmt} {v : View}
    {x : RenderIn Prog String} (hx : viewRun width v S = some x) {E₀ : Env} {s : State} {p : Prog String}
    (hp : x.run (R.view v).ctx = p)
    (d : Drove E₀ s p) (henv : R.env = E₀.withRaw R.env.raw) (hext : RawExt d.raw R.env.raw)
    {t : String} (ht : d.out = .ok t) {recorded : Array String}
    (hrec : recorded = Render.dedupOnce d.final.logs.problems)
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs) :
    ViewReplays E R width S (recorded = #[]) v [.gen t] := by
  subst hp
  have hr : Runs (E₀.withRaw R.env.raw) s (x.run (R.view v).ctx) (.ok t) d.final := by
    have h := d.runs.mono hext
    rw [ht] at h
    exact h
  rw [← henv] at hr
  refine viewReplays_of_runs E R width hx hr (fun hc => ?_) hrules
  rw [hrec] at hc
  rw [dedupOnce_eq_empty hc]
  rfl

/-- The computation the export runs for a view of a statement
(`Driven.viewAct`, with the entry's options for a declaration and none for
a group or a display, as `Entry.entryFor` and `Entry.groupEntry` call it). -/
def exportAct (width : Nat) (v : View) : Stmt → Option (Ctx Prog → Prog String)
  | .decl c extra => Driven.viewAct width (some c) none none extra v
  | .group g => Driven.viewAct width none (some g) none #[] v
  | .display ds => Driven.viewAct width none none (some ds) #[] v

/-- The export's computation for a view is the model's. -/
theorem exportAct_eq (width : Nat) (v : View) (S : Stmt) :
    exportAct width v S = (viewRun width v S).map ReaderT.run := by
  cases S with
  | decl c extra => exact viewAct_decl width c extra v
  | group g => exact viewAct_group width g v
  | display ds => exact viewAct_display width ds v

/-- **A view the export drove replays.** The export ran the view's
computation (`exportAct`) in the context it built for the view
(`Record.ctxAt`) by the driver, against the raw transcript as it had grown it
(`E₀`), and the drive answered `t`; the transcript the export ends with holds
every raw judgement the drive's did and is otherwise `E₀`; the bundle
records the view's problems as the drive logged them, each once-said
problem once (`Render.dedupOnce`). Then the view replays over that transcript
as the bundle has it: H1 and H2, for the export's own run. -/
theorem viewReplays_of_export (E : Meta) (R : Transcript) (width : Nat) {S : Stmt} {v : View}
    {act : Ctx Prog → Prog String} (hact : exportAct width v S = some act) {E₀ : Env} {s : State}
    (d : Drove E₀ s (act (R.ctxAt v))) (henv : R.env = E₀.withRaw R.env.raw) (hext : RawExt d.raw R.env.raw)
    {t : String} (ht : d.out = .ok t) {recorded : Array String}
    (hrec : recorded = Render.dedupOnce d.final.logs.problems)
    (hrules : (parseViewSpec v).base = "rules" → ∃ qs, (Development.ofEnv E R width).ctors v S = some qs) :
    ViewReplays E R width S (recorded = #[]) v [.gen t] := by
  rw [exportAct_eq] at hact
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hact
  have hp : x.run (R.view v).ctx = x.run (R.ctxAt v) := viewRun_run_viewCtx R width hx
  exact viewReplays_of_drove E R width hx hp d henv hext ht hrec hrules

end Imprimatur.Model
