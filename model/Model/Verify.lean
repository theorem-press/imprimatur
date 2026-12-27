/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Document

/-!
# The replay, decided

`Model.Bundle.Replays` is the hypothesis of `paper_true_of_replays`: each
view of each entry, run over the pure host from the transcript, answers the
bundle's text. This module decides it (docs/verified-extraction.md,
phase I). `replayOk` is a function of what the verifier reads of the
environment (`Inputs`), a transcript and a bundle as their files parse, and
`replays_of_replayOk` says that when it answers `true` the bundle replays
over the transcript: the hypothesis is then a computation on the files, and
nothing is assumed of the export that wrote them.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-- What the verifier reads of the environment: where the math view breaks
a line, what each key states, and the renderer's context for each view (the
notation's rules and the settings, as data). -/
structure Inputs where
  /-- where the math view breaks a line -/
  width : Nat
  /-- what a key states: a constant, a group or a display -/
  stmt : Key → Option Stmt
  /-- the renderer's context for a view, before the verifier sets its cells,
  its grammar and its synonyms -/
  base : View → Render.Ctx Prog

/-- The synonym equations of a view's variant, as the transcript has them. -/
def synonymsOf (env : Replay.Env) (c : Render.Ctx Prog) :
    Except String (Array (NotationRule × Lean.Meta.AbstractMVarsResult)) :=
  (Replay.run env (Replay.initial env) (Replay.synonyms c.rules c.variant)).1

/-- The context a view is replayed in: the base context, with the syntax's
problems cell, no atoms, the notation grammar of its rules at its variant,
and the synonym equations the transcript holds (`Replay.runView`). -/
def ctxFor (I : Inputs) (env : Replay.Env) (v : View) : Render.Ctx Prog :=
  let c := I.base v
  let g := Validate.notationGrammar c.rules c.variant c.callVars c.subscriptVars c.casesMatch c.listLiterals
  { c with view := v, problems := some Prog.problemsCell, atoms := none, grammar := some g,
           synonyms := (synonymsOf env c).toOption.getD #[],
           synonymTemplates := Synonyms.synonymTemplates c.rules c.variant g }

/-- The transcript a file gives: its judgements over its table of terms, and
each view's context. -/
def transcriptOf (I : Inputs) (terms : Array Node) (judgements : Array Judgement) : Transcript :=
  let env := Replay.envOf terms judgements
  { env, ctx := ctxFor I env "", ctxAt := ctxFor I env,
    ctxAt_problems := fun _ => rfl, ctxAt_atoms := fun _ => rfl, ctxAt_grammar := fun _ => Or.inr rfl }

/-- A name for a statement, by which the bundle's word about it is looked
up: any function would do, since what is looked up is then checked. -/
def Stmt.id : Stmt → String
  | .decl c extra => s!"decl {c.name} {extra}"
  | .group g => s!"group {g.title}"
  | .display ds => s!"display {ds}"

/-- A bundle as its file parses. -/
abbrev FileBundle := Bundle (Image TeX) Verdict

/-- A view's text as the model's body: generated text, no slot. -/
def gen (t : TeX) : SpliceModel.Body := [.gen t]

/-- An image with each view's text as a body. -/
def genImage (i : Image TeX) : Image SpliceModel.Body :=
  { stmtHash := i.stmtHash, sigHash := i.sigHash, views := i.views.map fun (v, t) => (v, gen t),
    errors := i.errors, validation := i.validation, macros := i.macros, stmt := i.stmt, levels := i.levels,
    formulas := i.formulas }

/-- The bundle as the model holds it: each view's text a body, each verdict
read as trusted or not under the permitted axioms. -/
def modelOf (permitted : Array String) (b : FileBundle) : SpliceModel.Bundle :=
  b.map genImage (Verdict.trusted permitted)

/-- The first thing the bundle says, by `f`, of an entry whose key states a
statement named as `S` is. -/
def lookup {α : Type} (I : Inputs) (b : FileBundle) (S : Stmt) (f : Image TeX → Option α) : Option α :=
  b.entries.findSome? fun (k, e) =>
    if (I.stmt k).map Stmt.id = some S.id then f e.statement else none

/-- What the bundle says of the keys: the exporter's word, read off the
file. A key's kind and verdict are its entry's; a statement's hashes, and
its rendering in a view the model does not compute, are those of the first
entry that states it. -/
def metaOf (I : Inputs) (permitted : Array String) (b : FileBundle) : Meta where
  kind := fun k => ((b.find? k).map (·.decl.kind)).getD .theorem
  stmt := I.stmt
  trusted := fun k => ((b.find? k).map fun e => Verdict.trusted permitted e.verdict).getD false
  hash := fun S => (lookup I b S (·.stmtHash)).getD ""
  sig := fun S => (lookup I b S (·.sigHash)).getD ""
  others := fun v S => (lookup I b S (·.view? v)).map gen

/-- Whether a view of a statement replays as the text `t`: its program, run
over the pure host from the transcript in the view's context, answers `t`, logs
no problem when the bundle records none (`clean`), found every answer it
asked for on the transcript (no question missed, which a failure caught would
otherwise hide: `Model.viewOk_agrees` needs it), and, for a rules view,
names constructors; or the model does not compute the view, and `t` is what
the bundle holds for the statement. -/
def viewOk (I : Inputs) (R : Transcript) (E : Meta) (S : Stmt) (clean : Bool) (v : View) (t : TeX) : Bool :=
  match viewRun I.width v S with
  | some x =>
    match Replay.run R.env (Replay.initial R.env) (Prog.run (x.run (R.view v).ctx)) with
    | (.ok t', s') =>
      t' == t && (!clean || s'.logs.problems.isEmpty) && s'.logs.missing.isEmpty &&
        ((parseViewSpec v).base != "rules" || ((Development.ofEnv E R I.width).ctors v S).isSome)
    | (.error _, _) => false
  | none => decide ((parseViewSpec v).base ∉ modelled) && decide (E.others v S = some (gen t))

/-- Whether an entry replays: its key states something, its hashes are what
the bundle says of that statement, and each of its views replays. -/
def entryOk (I : Inputs) (R : Transcript) (E : Meta) (k : Key) (e : Entry (Image TeX) Verdict) : Bool :=
  match I.stmt k with
  | none => false
  | some S =>
    (match e.statement.stmtHash with | some h => h == E.hash S | none => true) &&
    (match e.statement.sigHash with | some h => h == E.sig S | none => true) &&
    e.statement.views.all fun (v, t) => viewOk I R E S (decide (e.statement.problems v = #[])) v t

/-- **The replay, decided.** Whether every entry of the bundle replays over
the record. -/
def replayOk (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle) : Bool :=
  b.entries.all fun (k, e) => entryOk I R (metaOf I permitted b) k e

/-! ## It decides the hypothesis -/

theorem genImage_problems (i : Image TeX) (v : View) : (genImage i).problems v = i.problems v := rfl

/-- The entry the model's bundle has for a key is the file's, mapped. -/
theorem modelOf_find? (permitted : Array String) (b : FileBundle) (k : Key) :
    (modelOf permitted b).find? k = (b.find? k).map (·.map genImage (Verdict.trusted permitted)) := by
  unfold modelOf Bundle.map Bundle.find?
  simp only [Array.find?_map, Option.map_map]
  congr 1

/-- An entry the bundle has for a key is one of its entries. -/
theorem mem_of_find? {b : FileBundle} {k : Key} {e : Entry (Image TeX) Verdict} (h : b.find? k = some e) :
    (k, e) ∈ b.entries := by
  unfold Bundle.find? at h
  obtain ⟨⟨k', e'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  have hk : k' = k := by simpa using Array.find?_some hf
  cases he
  subst hk
  exact Array.mem_of_find?_eq_some hf

/-- A view that passes replays. -/
theorem viewReplays_of_viewOk (I : Inputs) (R : Transcript) (E : Meta) (S : Stmt) (clean : Prop) [Decidable clean]
    (v : View) (t : TeX) (h : viewOk I R E S (decide clean) v t = true) :
    ViewReplays E R I.width S clean v (gen t) := by
  unfold viewOk at h
  split at h
  · rename_i x hx
    split at h
    · rename_i t' s' hrun
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_false_iff_not,
        bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨⟨rfl, hclean⟩, -⟩, hrules⟩ := h
      refine Or.inl ⟨x, t', Replay.initial R.env, s', hx, rfl, hrun, fun hc => ?_, fun hb => ?_⟩
      · rcases hclean with hn | hp
        · exact absurd hc hn
        · exact hp
      · rcases hrules with hn | hs
        · exact absurd hb (by simpa using hn)
        · exact Option.isSome_iff_exists.mp hs
    · exact absurd h (by simp)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr h

/-- An entry that passes replays. -/
theorem entryReplays_of_entryOk (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle)
    {k : Key} {e : Entry (Image TeX) Verdict} (hf : b.find? k = some e)
    (h : entryOk I R (metaOf I permitted b) k e = true) :
    Entry.Replays (metaOf I permitted b) R I.width k (e.map genImage (Verdict.trusted permitted)) := by
  unfold entryOk at h
  split at h
  · exact absurd h (by simp)
  · rename_i S hS
    simp only [Bool.and_eq_true, Array.all_eq_true'] at h
    obtain ⟨⟨hh, hsig⟩, hviews⟩ := h
    refine ⟨?_, ⟨S, hS, ?_, ?_, ?_⟩, ?_⟩
    · show e.decl.kind = ((b.find? k).map (·.decl.kind)).getD .theorem
      rw [hf]; rfl
    · intro h' he
      have he : e.statement.stmtHash = some h' := he
      rw [he] at hh
      exact eq_of_beq hh
    · intro h' he
      have he : e.statement.sigHash = some h' := he
      rw [he] at hsig
      exact eq_of_beq hsig
    · intro v r hvr
      have hvr : (v, r) ∈ e.statement.views.map fun (v, t) => (v, gen t) := hvr
      obtain ⟨⟨v', t⟩, hmem, heq⟩ := Array.mem_map.mp hvr
      cases heq
      exact viewReplays_of_viewOk I R _ S _ v t (hviews (v, t) hmem)
    · show Verdict.trusted permitted e.verdict = ((b.find? k).map fun e => Verdict.trusted permitted e.verdict).getD false
      rw [hf]; rfl

/-- **A bundle that passes the replay replays.** If `replayOk` answers
`true`, the bundle, as the model holds it, replays over the transcript, with
the keys' data read off the bundle. -/
theorem replays_of_replayOk (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle)
    (h : replayOk I permitted R b = true) :
    Bundle.Replays (metaOf I permitted b) R I.width (modelOf permitted b) := by
  intro k e' he'
  rw [modelOf_find?] at he'
  obtain ⟨e, hf, rfl⟩ := Option.map_eq_some_iff.mp he'
  unfold replayOk at h
  rw [Array.all_eq_true'] at h
  exact entryReplays_of_entryOk I permitted R b hf (h (k, e) (mem_of_find? hf))

/-- **A paper that checks clean against a bundle that passes the replay is
true of the transcript's world**, and each formula of its blocks reads only as
the part of the statement it was printed from: `paper_true_of_replays`,
its hypothesis decided. -/
theorem paper_true_of_replayOk (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle)
    {d : SpliceModel.Doc} (h : replayOk I permitted R b = true)
    (hc : SpliceModel.check (modelOf permitted b) d = []) :
    d.True (world (metaOf I permitted b) R I.width) ∧
      (Development.ofEnv (metaOf I permitted b) R I.width).Pollack (Notation.ofRules R (Validator.ofRules R)) d :=
  paper_true_of_replays _ R I.width (replays_of_replayOk I permitted R b h) hc

end Imprimatur.Model
