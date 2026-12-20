/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Verify
import SpliceModel.Theorem1

/-!
# Of the files: what a clean check shows, against a bundle that replays

`SpliceModel.Theorem1.checkDoc_sound` is of the `check` that runs, on the
files as scanned, and assumes the bundle true of a world whose renderings
are \TeX{}. `Model.bundle_true` gives the bundle true of the world the
record presents, whose renderings are the model's bodies. This module joins
them (docs/verified-extraction.md, phase I): the record's world with its
renderings as \TeX{} (`worldTeX`), of which a bundle that passes the replay
is true (`true_of_replayOk`); so every item of the files makes its claim
(`claims_of_replayOk`), and a typeset block reads only as its key's
statement (`readsAs_of_replayOk`), which the splicer's model proves of its
own documents and is here of the files.
-/

namespace SpliceModel.Development

variable (L : Development) (N : Notations L.Part)

/-- **A rendering that reads back reads only as its statement.** What the
world renders of a key's statement in a view, when it reads back, reads as
the key's statement, formula by formula: Pollack-consistency, of the
rendering, with no document in sight (`pollack_of_check` is this of each
block of a document that checks clean). -/
theorem readsAs_of_render {k : Imprimatur.Key} {v : Imprimatur.View} {S : L.Stmt} {r : Body}
    (hS : L.stmt k = some S) (hr : (L.world N).render v S = some r) (hR : (L.world N).Reads v r S) :
    L.ReadsAs N v r k := by
  by_cases hv : (Imprimatur.parseViewSpec v).base = "prose"
  · rw [L.readsAs_prose N hv]
    intro S' hS'
    rw [hS] at hS'
    cases hS'
    exact (L.sound N).proseShows hv hr hR
  by_cases hw : (Imprimatur.parseViewSpec v).base = "rules"
  · rw [L.readsAs_rules N hw]
    intro S' hS'
    rw [hS] at hS'
    cases hS'
    exact (L.sound N).rulesShow hw hr hR
  by_cases hm : (Imprimatur.parseViewSpec v).base = "math"
  · rw [L.readsAs_math N hm]
    intro S' hS'
    rw [hS] at hS'
    cases hS'
    exact (L.sound N).mathShows hm hr hR
  · exact L.readsAs_other N hv hw hm r k

end SpliceModel.Development

namespace Imprimatur.Model

open Lean Splice SpliceModel.Theorem1

/-- The text of a body that is generated text and no slot. -/
def unGen : SpliceModel.Body → Option TeX
  | [.gen t] => some t
  | _ => none

theorem unGen_gen (t : TeX) : unGen (gen t) = some t := rfl

theorem eq_gen_of_unGen {r : SpliceModel.Body} {t : TeX} (h : unGen r = some t) : r = gen t := by
  unfold unGen at h
  split at h
  · cases h; rfl
  · cases h

/-- **The world the record presents, its renderings as \TeX{}.** The same
statements, kinds, verdicts and hashes; a view's rendering is the text of
the model's, which is generated text; and a text reads back as a statement
when the model's body of it does. -/
def worldTeX (E : Meta) (R : Record) (width : Nat) : Imprimatur.World TeX :=
  { Stmt := (world E R width).Stmt, kind := (world E R width).kind, stmt := (world E R width).stmt,
    trusted := (world E R width).trusted, hash := (world E R width).hash, sig := (world E R width).sig,
    render := fun v S => ((world E R width).render v S).bind unGen,
    Reads := fun v t S => (world E R width).Reads v (gen t) S }

/-- A bundle whose model is true of the record's world is true of that
world with its renderings as \TeX{}. -/
theorem true_of_model_true (E : Meta) (R : Record) (width : Nat) (permitted : Array String) (b : FileBundle)
    (h : (modelOf permitted b).True (world E R width) id) :
    b.True (worldTeX E R width) (Verdict.trusted permitted) := by
  intro k e he
  have hm : (modelOf permitted b).find? k = some (e.map genImage (Verdict.trusted permitted)) := by
    rw [modelOf_find?, he]; rfl
  obtain ⟨hk, ⟨S, hS, hi⟩, hv⟩ := h k _ hm
  refine ⟨hk, ⟨S, hS, ⟨hi.stmtHash, hi.sigHash, fun v t hvt => ?_, fun v t hvt hp => ?_⟩⟩, hv⟩
  · have hmem : (v, gen t) ∈ (genImage e.statement).views :=
      Array.mem_map.mpr ⟨(v, t), hvt, rfl⟩
    show ((world E R width).render v S).bind unGen = some t
    rw [hi.views v (gen t) hmem]
    rfl
  · have hmem : (v, gen t) ∈ (genImage e.statement).views :=
      Array.mem_map.mpr ⟨(v, t), hvt, rfl⟩
    exact hi.faithful v (gen t) hmem hp

/-- **A bundle that passes the replay is true of the record's world**, its
renderings as \TeX{}, under the permitted axioms. -/
theorem true_of_replayOk (I : Inputs) (permitted : Array String) (R : Record) (b : FileBundle)
    (h : replayOk I permitted R b = true) :
    b.True (worldTeX (metaOf I permitted b) R I.width) (Verdict.trusted permitted) :=
  true_of_model_true _ R I.width permitted b (bundle_true _ R I.width (replays_of_replayOk I permitted R b h))

/-- **Every item of the files makes its claim.** If the bundle passes the
replay over the record, and `check` reports nothing of the document,
warnings included, then every claim the \TeX{} source of the document makes
is true of the world the record presents. -/
theorem claims_of_replayOk (I : Inputs) (R : Record) {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String} {diff : Bool}
    (hr : replayOk I doc.cfg.allowedAxioms R b = true)
    (hc : checkDoc doc b opts extra diff = #[]) :
    Claims (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width) doc b opts :=
  checkDoc_sound (true_of_replayOk I _ R b hr) hc

/-- **A typeset block reads only as its key's statement.** Under the same
hypotheses, a block or inline item that TeX typesets names a statement
whose rendering in the item's view, `t`, the world gives, and `t` reads, in
the notation's grammar at the view, only as that statement, formula by
formula: the block's Pollack-consistency, of the files. -/
theorem readsAs_of_replayOk (I : Inputs) (R : Record) {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String} {diff : Bool}
    (hr : replayOk I doc.cfg.allowedAxioms R b = true)
    (hc : checkDoc doc b opts extra diff = #[])
    {f : SourceFile} {fi : Nat} (hf : (f, fi) ∈ doc.files.toList.zipIdx)
    {it : Item} {ii : Nat} (hi : (it, ii) ∈ f.scan.items.toList.zipIdx)
    (hk : it.kind = .block ∨ it.kind = .inline) (hl : it.live = true) :
    ∃ t, (∃ S, (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width).stmt it.key = some S ∧
        (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width).render (itemView doc.cfg it) S = some t) ∧
      (Development.ofEnv (metaOf I doc.cfg.allowedAxioms b) R I.width).ReadsAs
        (Notation.ofRules R (Validator.ofRules R)) (itemView doc.cfg it) (gen t) it.key := by
  obtain ⟨e, S, t, new, -, hS, -, hrend, -, -, hreads⟩ :=
    checkDoc_block (true_of_replayOk I _ R b hr) hc hf hi hk
  refine ⟨t, ⟨S, hS, hrend⟩, ?_⟩
  have hrend' : (world (metaOf I doc.cfg.allowedAxioms b) R I.width).render (itemView doc.cfg it) S = some (gen t) := by
    have hrend : ((world (metaOf I doc.cfg.allowedAxioms b) R I.width).render (itemView doc.cfg it) S).bind unGen
        = some t := hrend
    obtain ⟨r, hr', hu⟩ := Option.bind_eq_some_iff.mp hrend
    rw [hr', eq_gen_of_unGen hu]
  exact SpliceModel.Development.readsAs_of_render _ _ hS hrend' (hreads hl)

/-! ## The verifier -/

/-- The document the files give: the configuration's main file and the
files it inputs, each scanned (`Splice.Doc.load`, with the files as a
function of their paths). -/
def docOf (cfg : Config) (files : String → Option String) : Splice.Doc :=
  Doc.load (m := Id) cfg files

/-- **The verifier.** A function of strings, and of what it reads of the
environment (`I`): the configuration's text `c`, the paper's files by path,
the bundle's text `s` and the record's `r` (a bundle's file with its
judgements, which may be `s` itself). It answers `true` exactly when the
three parse, the bundle replays over the record, and `check` reports
nothing, warnings included, of the document the files give. `opts` and
`extra` are `check`'s own: its options, and the macros the paper's packages
define. -/
def verify (I : Inputs) (opts : ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (s r : String) : Bool :=
  match Config.parse c, Bundle.parse s, Bundle.parse r with
  | .ok cfg, .ok b, .ok rb =>
    replayOk I (docOf cfg files).cfg.allowedAxioms (recordOf I rb.terms rb.judgements) b &&
      (checkDoc (docOf cfg files) b opts extra false).isEmpty
  | _, _, _ => false

/-- **Of strings alone.** If the verifier answers `true`, then the strings
parse, as a configuration, a bundle and a record; every item of every file
of the document makes a claim true of the world the record presents, its
renderings as \TeX{}; and every block or inline item that TeX typesets
names a statement whose rendering in its view reads, in the notation's
grammar, only as that statement. Nothing is assumed of where the strings
came from. -/
theorem verify_sound (I : Inputs) (opts : ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (s r : String) (h : verify I opts extra c files s r = true) :
    ∃ cfg b rb, Config.parse c = .ok cfg ∧ Bundle.parse s = .ok b ∧ Bundle.parse r = .ok rb ∧
      Claims (worldTeX (metaOf I (docOf cfg files).cfg.allowedAxioms b) (recordOf I rb.terms rb.judgements) I.width)
        (docOf cfg files) b opts ∧
      ∀ f fi, (f, fi) ∈ (docOf cfg files).files.toList.zipIdx →
        ∀ it ii, (it, ii) ∈ f.scan.items.toList.zipIdx → (it.kind = .block ∨ it.kind = .inline) → it.live = true →
          ∃ t, (∃ S, (worldTeX (metaOf I (docOf cfg files).cfg.allowedAxioms b)
                (recordOf I rb.terms rb.judgements) I.width).stmt it.key = some S ∧
              (worldTeX (metaOf I (docOf cfg files).cfg.allowedAxioms b)
                (recordOf I rb.terms rb.judgements) I.width).render (itemView (docOf cfg files).cfg it) S = some t) ∧
            (Development.ofEnv (metaOf I (docOf cfg files).cfg.allowedAxioms b)
                (recordOf I rb.terms rb.judgements) I.width).ReadsAs
              (Notation.ofRules (recordOf I rb.terms rb.judgements)
                (Validator.ofRules (recordOf I rb.terms rb.judgements)))
              (itemView (docOf cfg files).cfg it) (gen t) it.key := by
  unfold verify at h
  split at h
  · rename_i cfg b rb hc hb hr
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
    obtain ⟨hrep, hchk⟩ := h
    exact ⟨cfg, b, rb, hc, hb, hr, claims_of_replayOk I _ hrep hchk,
      fun f fi hf it ii hi hk hl => readsAs_of_replayOk I _ hrep hchk hf hi hk hl⟩
  · exact absurd h (by simp)

end Imprimatur.Model
