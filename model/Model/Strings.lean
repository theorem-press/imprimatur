/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Inputs
import SpliceModel.Theorem1

/-!
# Of the files: what a clean check shows, against a bundle that replays

`SpliceModel.Theorem1.checkDoc_sound` is of the `check` that runs, on the
files as scanned, and assumes the bundle true of a world whose renderings
are \TeX{}. `Model.bundle_true` gives the bundle true of the world the
transcript presents, whose renderings are the model's bodies. This module joins
them (docs/verified-extraction.md, phase I): the transcript's world with its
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
  by_cases hcl : (Imprimatur.parseViewSpec v).base = "clauses"
  · rw [L.readsAs_clauses N hcl]
    intro S' hS'
    rw [hS] at hS'
    cases hS'
    exact (L.sound N).clausesShow hcl hr hR
  by_cases hgr : (Imprimatur.parseViewSpec v).base = "grammar"
  · rw [L.readsAs_grammar N hgr]
    intro S' hS'
    rw [hS] at hS'
    cases hS'
    exact (L.sound N).grammarShows hgr hr hR
  · exact L.readsAs_other N hv hw hm hcl hgr r k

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

/-- **The world the transcript presents, its renderings as \TeX{}.** The same
statements, kinds, verdicts and hashes; a view's rendering is the text of
the model's, which is generated text; and a text reads back as a statement
when the model's body of it does. -/
def worldTeX (E : Meta) (R : Transcript) (width : Nat) : Imprimatur.World TeX :=
  { Stmt := (world E R width).Stmt, kind := (world E R width).kind, stmt := (world E R width).stmt,
    trusted := (world E R width).trusted, hash := (world E R width).hash, sig := (world E R width).sig,
    render := fun v S => ((world E R width).render v S).bind unGen,
    Reads := fun v t S => (world E R width).Reads v (gen t) S }

/-- A bundle whose model is true of the transcript's world is true of that
world with its renderings as \TeX{}. -/
theorem true_of_model_true (E : Meta) (R : Transcript) (width : Nat) (permitted : Array String) (b : FileBundle)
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

/-- **A bundle that passes the replay is true of the transcript's world**, its
renderings as \TeX{}, under the permitted axioms. -/
theorem true_of_replayOk (I : Inputs) (permitted : Array String) (R : Transcript) (b : FileBundle)
    (h : replayOk I permitted R b = true) :
    b.True (worldTeX (metaOf I permitted b) R I.width) (Verdict.trusted permitted) :=
  true_of_model_true _ R I.width permitted b (bundle_true _ R I.width (replays_of_replayOk I permitted R b h))

/-- **Every item of the files makes its claim.** If the bundle passes the
replay over the transcript, and `check` reports nothing of the document,
warnings included, then every claim the \TeX{} source of the document makes
is true of the world the transcript presents. -/
theorem claims_of_replayOk (I : Inputs) (R : Transcript) {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String} {diff : Bool}
    (hr : replayOk I doc.cfg.allowedAxioms R b = true)
    (hc : checkDoc doc b opts extra diff = #[]) :
    Claims (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width) doc b opts :=
  checkDoc_sound (true_of_replayOk I _ R b hr) hc

/-- **A typeset block reads only as its key's statement.** If the bundle
is true of the world a transcript presents, its renderings as \TeX{}, and
`check` reports nothing of the document, a block or inline item that TeX
typesets names a statement whose rendering in the item's view, `t`, the
world gives, and `t` reads, in the notation's grammar at the view, only as
that statement, formula by formula: the block's Pollack-consistency, of
the files. -/
theorem readsAs_of_true (E : Meta) (R : Transcript) (width : Nat) {doc : Splice.Doc} {b : FileBundle}
    {opts : ApplyOpts} {extra : Array String} {diff : Bool}
    (hb : b.True (worldTeX E R width) (Verdict.trusted doc.cfg.allowedAxioms))
    (hc : checkDoc doc b opts extra diff = #[])
    {f : SourceFile} {fi : Nat} (hf : (f, fi) ∈ doc.files.toList.zipIdx)
    {it : Item} {ii : Nat} (hi : (it, ii) ∈ f.scan.items.toList.zipIdx)
    (hk : it.kind = .block ∨ it.kind = .inline) (hl : it.live = true) :
    ∃ t, (∃ S, (worldTeX E R width).stmt it.key = some S ∧
        (worldTeX E R width).render (itemView doc.cfg it) S = some t) ∧
      (Development.ofEnv E R width).ReadsAs
        (Notation.ofRules R (Validator.ofRules R)) (itemView doc.cfg it) (gen t) it.key := by
  obtain ⟨e, S, t, new, -, hS, -, hrend, -, -, hreads⟩ := checkDoc_block hb hc hf hi hk
  refine ⟨t, ⟨S, hS, hrend⟩, ?_⟩
  have hrend' : (world E R width).render (itemView doc.cfg it) S = some (gen t) := by
    have hrend : ((world E R width).render (itemView doc.cfg it) S).bind unGen = some t := hrend
    obtain ⟨r, hr', hu⟩ := Option.bind_eq_some_iff.mp hrend
    rw [hr', eq_gen_of_unGen hu]
  exact SpliceModel.Development.readsAs_of_render _ _ hS hrend' (hreads hl)

/-- `readsAs_of_true`, of a bundle that passes the replay. -/
theorem readsAs_of_replayOk (I : Inputs) (R : Transcript) {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String} {diff : Bool}
    (hr : replayOk I doc.cfg.allowedAxioms R b = true)
    (hc : checkDoc doc b opts extra diff = #[])
    {f : SourceFile} {fi : Nat} (hf : (f, fi) ∈ doc.files.toList.zipIdx)
    {it : Item} {ii : Nat} (hi : (it, ii) ∈ f.scan.items.toList.zipIdx)
    (hk : it.kind = .block ∨ it.kind = .inline) (hl : it.live = true) :
    ∃ t, (∃ S, (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width).stmt it.key = some S ∧
        (worldTeX (metaOf I doc.cfg.allowedAxioms b) R I.width).render (itemView doc.cfg it) S = some t) ∧
      (Development.ofEnv (metaOf I doc.cfg.allowedAxioms b) R I.width).ReadsAs
        (Notation.ofRules R (Validator.ofRules R)) (itemView doc.cfg it) (gen t) it.key :=
  readsAs_of_true _ R I.width (true_of_replayOk I _ R b hr) hc hf hi hk hl

/-! ## The verifier -/

/-- The document the files give: the configuration's main file and the
files it inputs, each scanned (`Splice.Doc.load`, with the files as a
function of their paths). -/
def docOf (cfg : Config) (files : String → Option String) : Splice.Doc :=
  Doc.load (m := Id) cfg files

/-- The transcript a bundle holds: its judgements over its table of terms, in
the contexts its environment gives the views (`inputsOf`). -/
def transcriptIn (b : FileBundle) : Transcript :=
  transcriptOf (inputsOf b) b.terms b.judgements

/-- The world a bundle presents: its transcript's, with the keys' data read off
its entries under the axioms the document's configuration permits, what
each key states read off its environment, and its renderings as TeX. -/
def worldOf (doc : Splice.Doc) (b : FileBundle) : Imprimatur.World TeX :=
  worldTeX (metaOf (inputsOf b) doc.cfg.allowedAxioms b) (transcriptIn b) (inputsOf b).width

/-- The development a bundle presents, which its world is of. -/
def developmentOf (doc : Splice.Doc) (b : FileBundle) : SpliceModel.Development :=
  Development.ofEnv (metaOf (inputsOf b) doc.cfg.allowedAxioms b) (transcriptIn b) (inputsOf b).width

/-! ## One bundle: the file's, and the splicer's view of it

The model's theorems are of a bundle as the splicer holds it
(`SpliceModel.Bundle`), a transcript and what the exporter says of the keys,
each given apart. A file's bundle holds all three: `modelOf` is the
splicer's view of it, and its transcript and its keys' data are read off it.
So the theorems are restated here of the one bundle a file holds, with
their hypothesis computed. -/

/-- A bundle replays: its entries replay over its own transcript, in the
contexts its own environment gives the views, under the axioms permitted.
A function of the bundle. -/
def replayed (ax : Array String) (b : FileBundle) : Bool :=
  replayOk (inputsOf b) ax (transcriptIn b) b

/-- The world a bundle presents under the axioms permitted, its renderings
as bodies: the model's world, at the transcript the bundle holds. -/
def worldIn (ax : Array String) (b : FileBundle) : SpliceModel.World :=
  world (metaOf (inputsOf b) ax b) (transcriptIn b) (inputsOf b).width

/-- The development a bundle presents under the axioms permitted. -/
def developmentIn (ax : Array String) (b : FileBundle) : SpliceModel.Development :=
  Development.ofEnv (metaOf (inputsOf b) ax b) (transcriptIn b) (inputsOf b).width

/-- The notation a bundle presents: its transcript's, read by the validator
its transcript gives. -/
def notationIn (b : FileBundle) : SpliceModel.Notations Views.Part :=
  Notation.ofRules (transcriptIn b) (Validator.ofRules (transcriptIn b))

/-- **A paper that checks clean against a bundle that replays is true of
the world the bundle presents.** `paper_true_of_replays`, of the one
bundle a file holds: the transcript and the keys' data are the bundle's own,
and the hypothesis is computed. If the bundle replays and `check` reports
nothing of a document against the splicer's view of it, the document is
true of the world the bundle presents, and each formula of each of its
blocks reads only as the part of the statement it was printed from. -/
theorem paper_true_of_bundle (ax : Array String) (b : FileBundle) {d : SpliceModel.Doc}
    (hr : replayed ax b = true) (hc : SpliceModel.check (modelOf ax b) d = []) :
    d.True (worldIn ax b) ∧ (developmentIn ax b).Pollack (notationIn b) d :=
  paper_true_of_replayOk (inputsOf b) ax (transcriptIn b) b hr hc

/-- **What a block of a clean paper shows.** `block_shows`, of the one
bundle a file holds. -/
theorem block_shows_of_bundle (ax : Array String) (b : FileBundle) {d : SpliceModel.Doc}
    (hr : replayed ax b = true) (hc : SpliceModel.check (modelOf ax b) d = [])
    {k : Key} {v : View} {r : SpliceModel.Body} (hp : SpliceModel.Piece.block k v r ∈ d) :
    ∃ (S : (worldIn ax b).Stmt) (r' : SpliceModel.Body), (worldIn ax b).stmt k = some S ∧
      (worldIn ax b).trusted k = true ∧ (worldIn ax b).render v S = some r' ∧
      r = SpliceModel.fill (SpliceModel.slots r) r' ∧ (worldIn ax b).Reads v r' S ∧
      (developmentIn ax b).ReadsAs (notationIn b) v r k :=
  block_shows (metaOf (inputsOf b) ax b) (transcriptIn b) (inputsOf b).width
    (replays_of_replayOk (inputsOf b) ax (transcriptIn b) b hr) hc hp

/-! ### The splicer's laws and the model's soundness, at the splicer's view

The laws of `SpliceModel` and the soundness theorems of an abstract
development are of any bundle the splicer may hold. Here they are at the
splicer's view of the bundle a file holds, `modelOf ax b`, so the bundle
they speak of is the file's. That view gives each rendering as one
generated segment: it has no slot, so it is well formed with nothing
assumed, and the laws here say nothing of the authors' text in slots,
which is the general forms' to say (`build_settles`, `slot_kept`) and the
code's (`Splice.Core`). -/

/-- The splicer's view of a file's bundle is well formed: none of its
renderings has a slot, so none repeats one. -/
theorem wf_modelOf (ax : Array String) (b : FileBundle) : SpliceModel.WF (modelOf ax b) := by
  intro k v r h
  unfold SpliceModel.rendering at h
  rw [modelOf_find?] at h
  cases he : b.find? k with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.map_some, Option.bind_some, Entry.map, genImage, Image.view?,
      Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨x, -, rfl⟩ := Array.mem_map.mp (Array.mem_of_find?_eq_some ha)
    simp [gen, SpliceModel.ids]

/-- **Building settles.** `build_settles`, of the one bundle a file holds:
its splicer's view is well formed, so nothing is assumed. -/
theorem build_settles_of_bundle (ax : Array String) (b : FileBundle) (d : SpliceModel.Doc) :
    (SpliceModel.apply (modelOf ax b) d).map SpliceModel.outline = d.map SpliceModel.outline ∧
      SpliceModel.check (modelOf ax b) (SpliceModel.apply (modelOf ax b) d) =
        SpliceModel.unstale (SpliceModel.check (modelOf ax b) d) ∧
      (SpliceModel.check (modelOf ax b) d = [] → SpliceModel.apply (modelOf ax b) d = d) :=
  SpliceModel.build_settles (wf_modelOf ax b) d

/-- **A bundle that replays is true of its world.** `bundle_true`, of the
one bundle a file holds: if it replays, the splicer's view of it is true
of the world it presents. This is what `extract_true` says of the model's
extraction, with the replay, a computation over the bundle, in the place
of the assumption that the bundle is an extraction. -/
theorem bundle_true_of_bundle (ax : Array String) (b : FileBundle) (hr : replayed ax b = true) :
    (modelOf ax b).True (worldIn ax b) id :=
  bundle_true _ _ _ (replays_of_replayOk (inputsOf b) ax (transcriptIn b) b hr)

/-- **Checking is sound.** `check_sound`, of the one bundle a file holds,
at the development and the notation it presents. -/
theorem check_sound_of_bundle (ax : Array String) (b : FileBundle) {d : SpliceModel.Doc}
    (hb : (modelOf ax b).True (worldIn ax b) id) (hc : SpliceModel.check (modelOf ax b) d = []) :
    d.True (worldIn ax b) ∧ (developmentIn ax b).Pollack (notationIn b) d :=
  (developmentIn ax b).check_sound _ hb hc

/-- An item reads only as its key's statement `S`, by the text `t`: its
key names `S`, the world renders `S` in the item's view as `t`, and `t`
reads, in the notation's grammar at the view, as the key's statement,
formula by formula. -/
def ItemReads (doc : Splice.Doc) (b : FileBundle) (it : Item)
    (S : (worldOf doc b).Stmt) (t : TeX) : Prop :=
  (worldOf doc b).stmt it.key = some S ∧
    (worldOf doc b).render (itemView doc.cfg it) S = some t ∧
    (developmentOf doc b).ReadsAs (notationIn b) (itemView doc.cfg it) (gen t) it.key

/-- Every block and inline item of the files that TeX typesets reads as its
key's statement: Pollack-consistency, of the files. Of an item in a prose,
rules or math view, each formula has exactly one well-typed reading in the
notation's grammar, and that one denotes the part it was printed from; of an
item in a clauses view, each side of each equation it shows has exactly one
well-typed reading, which denotes the part it was printed from; of an
item in a `grammar|display` view, so does each alternative of an inductive
type and each field's type that does not mention the structure's instance; of an
item in any other view (the plain `grammar` view, `lean`, a project's own) it
says that the text is the world's rendering, and nothing of reading
(`ReadsAsBase`). -/
def Reads (doc : Splice.Doc) (b : FileBundle) : Prop :=
  ∀ f ∈ doc.files, ∀ it ∈ f.scan.items, it.kind = .block ∨ it.kind = .inline → it.live = true →
    ∃ S t, ItemReads doc b it S t

/-! ### One document: the files', with the bundle as its file holds it

The theorems above this section's are of a model's document, a list of
pieces. These are of the document the loader scans from the files, and of
the bundle as its file holds it, with no view of either between: they are
the splicer's theorem of the code that runs (`checkDoc_sound`), at the
world the bundle presents. -/

theorem exists_zipIdx {α : Type} {xs : Array α} {x : α} (h : x ∈ xs) : ∃ i, (x, i) ∈ xs.toList.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr h)
  exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr (by simp)⟩

/-- **A bundle that replays is true of its world.** If a bundle replays,
under the axioms the document's configuration permits, it is true of the
world it presents: each entry's key names what the entry says, the hashes
and each rendering are of the statement the world gives the key, a
rendering recorded clean reads back, and the verdict is the world's. -/
theorem true_of_replayed (doc : Splice.Doc) (b : FileBundle)
    (hr : replayed doc.cfg.allowedAxioms b = true) :
    b.True (worldOf doc b) (Verdict.trusted doc.cfg.allowedAxioms) :=
  true_of_replayOk (inputsOf b) _ (transcriptIn b) b hr

/-- **Checking is sound.** If the bundle is true of the world it presents
and `check` reports nothing of the document, warnings included, then every
item of every file makes a claim true of that world, and every block or
inline item that TeX typesets reads only as its key's statement. -/
theorem checkDoc_sound_of_bundle {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String}
    (hb : b.True (worldOf doc b) (Verdict.trusted doc.cfg.allowedAxioms))
    (hc : checkDoc doc b opts extra false = #[]) :
    Claims (worldOf doc b) doc b opts ∧ Reads doc b := by
  refine ⟨checkDoc_sound hb hc, fun f hf it hi hk hl => ?_⟩
  obtain ⟨fi, hfi⟩ := exists_zipIdx hf
  obtain ⟨ii, hii⟩ := exists_zipIdx hi
  obtain ⟨t, ⟨S, hS, ht⟩, hreads⟩ := readsAs_of_true _ _ _ hb hc hfi hii hk hl
  exact ⟨S, t, hS, ht, hreads⟩

/-- **A paper that checks clean against a bundle that replays is true of
the transcript, and reads only as Lean's.** `checkDoc_sound_of_bundle` by
`true_of_replayed`. -/
theorem paper_true_of_files {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts}
    {extra : Array String}
    (hr : replayed doc.cfg.allowedAxioms b = true)
    (hc : checkDoc doc b opts extra false = #[]) :
    Claims (worldOf doc b) doc b opts ∧ Reads doc b :=
  checkDoc_sound_of_bundle (true_of_replayed doc b hr) hc

/-- An item's region is the text `t` as the splicer sets it: the item is
at its place in its file, its key has an entry, the entry and `t` render
for the item (in its alias's template, with its label), and the region the
file holds is, after normalisation, that rendering with the authors' text
in its slots and the file's line endings. -/
def ItemSet (doc : Splice.Doc) (b : FileBundle) (opts : ApplyOpts) (f : SourceFile) (it : Item)
    (t : TeX) : Prop :=
  ∃ fi ii e new, (f, fi) ∈ doc.files.toList.zipIdx ∧ (it, ii) ∈ f.scan.items.toList.zipIdx ∧
    b.find? it.key = some e ∧
    renderItem doc.cfg (blockLabels doc) opts (f.src.locString it.start) fi ii it e t = .ok new ∧
    normalize (f.src.slice it.regionStart it.regionEnd) =
      normalize (regionContent doc.cfg opts (f.src.locString it.start) (dominantEol f.src.chars) it new
        (f.src.slice it.regionStart it.regionEnd)).content

/-- **What a block of a clean paper shows.** Against a bundle that
replays, a block or inline item of a document that checks clean names a
statement of the world the bundle presents, one the world says is trusted;
the world renders the statement in the item's view as a text `t`; the
item's region in its file is `t` as the splicer sets it, the authors' text
in the slots; and, if TeX typesets the item, `t` reads back as the
statement, and reads only as the key's statement, formula by formula. -/
theorem item_shows {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts} {extra : Array String}
    (hr : replayed doc.cfg.allowedAxioms b = true)
    (hc : checkDoc doc b opts extra false = #[])
    {f : SourceFile} (hf : f ∈ doc.files) {it : Item} (hi : it ∈ f.scan.items)
    (hk : it.kind = .block ∨ it.kind = .inline) :
    ∃ (S : (worldOf doc b).Stmt) (t : TeX), (worldOf doc b).stmt it.key = some S ∧
      (worldOf doc b).trusted it.key = true ∧
      (worldOf doc b).render (itemView doc.cfg it) S = some t ∧
      ItemSet doc b opts f it t ∧
      (it.live = true → (worldOf doc b).Reads (itemView doc.cfg it) t S) ∧
      (it.live = true → (developmentOf doc b).ReadsAs (notationIn b) (itemView doc.cfg it) (gen t) it.key) := by
  have hb := true_of_replayed doc b hr
  obtain ⟨fi, hfi⟩ := exists_zipIdx hf
  obtain ⟨ii, hii⟩ := exists_zipIdx hi
  obtain ⟨e, S, t, new, he, hS, htr, hrend, hren, hnorm, hreads⟩ := checkDoc_block hb hc hfi hii hk
  refine ⟨S, t, hS, htr, hrend, ⟨fi, ii, e, new, hfi, hii, he, hren, hnorm⟩, hreads, fun hl => ?_⟩
  have hrend' : (world (metaOf (inputsOf b) doc.cfg.allowedAxioms b) (transcriptIn b) (inputsOf b).width).render
      (itemView doc.cfg it) S = some (gen t) := by
    have hrend : ((world (metaOf (inputsOf b) doc.cfg.allowedAxioms b) (transcriptIn b) (inputsOf b).width).render
        (itemView doc.cfg it) S).bind unGen = some t := hrend
    obtain ⟨r, hr', hu⟩ := Option.bind_eq_some_iff.mp hrend
    rw [hr', eq_gen_of_unGen hu]
  exact SpliceModel.Development.readsAs_of_render _ _ hS hrend' (hreads hl)

/-- **The verifier.** A function of strings and of nothing else: the
configuration's text `c`, the paper's files by path, and the bundle's text
`json`, a bundle exported with its transcript (its table of terms and Lean's
judgements) and its environment (the notation, and the constants its views
read). It answers `true` exactly when the two parse, the bundle's entries
replay over its own transcript, and `check` reports nothing, warnings
included, of the document the files give. `opts` and `extra` are `check`'s
own: its options, and the macros the paper's packages define. It asks Lean
nothing: what it reads of the development is in the bundle (`inputsOf`). -/
def verify (opts : ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (json : String) : Bool :=
  match (Config.parse c, Bundle.parse json) with
  | (.ok cfg, .ok b) =>
    replayOk (inputsOf b) (docOf cfg files).cfg.allowedAxioms (transcriptIn b) b &&
      (checkDoc (docOf cfg files) b opts extra false).isEmpty
  | _ => false

/-- **Of strings alone.** If the verifier answers `true`, then the strings
parse, as a configuration and a bundle; of the document `doc` the files
give under that configuration, every item of every file makes a claim
true of the world the bundle presents; and every block or inline item that
TeX typesets names a statement whose rendering in its view reads, in the
notation's grammar, only as that statement. Nothing
is assumed of where the strings came from, and no argument is anything but
a string, an option of `check` or a macro's name. -/
theorem verify_sound (opts : ApplyOpts) (extra : Array String) (c : String)
    (files : String → Option String) (json : String) (h : verify opts extra c files json = true) :
    ∃ cfg b doc, Config.parse c = .ok cfg ∧ Bundle.parse json = .ok b ∧
      doc = docOf cfg files ∧ Claims (worldOf doc b) doc b opts ∧ Reads doc b := by
  unfold verify at h
  split at h
  · rename_i cfg b heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hc, hb⟩ := heq
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
    obtain ⟨hrep, hchk⟩ := h
    obtain ⟨hcl, hrd⟩ := paper_true_of_files (doc := docOf cfg files) (b := b) hrep hchk
    exact ⟨cfg, b, _, hc, hb, rfl, hcl, hrd⟩
  · exact absurd h (by simp)

/-! ## Of the file system

The verifier's strings are the text of files, and the tools are run on
paths. A file system is the text at each path; a file *holds* an object
when its text parses to it. `verifyAt` is `verify` of what a file system
holds at three paths, and its theorem is `verify_sound` with the strings
named by where they are. -/

/-- A file system: the text at each path that names a file. Reducible, so
that a bundle's environment holds its definition: the views read it. -/
abbrev FileSystem : Type := String → Option String

/-- The file system under a directory: its files, by their paths from the
directory. -/
def FileSystem.under (Φ : FileSystem) (root : String) : FileSystem :=
  fun path => Φ (System.FilePath.mk root / path).toString

/-- The file at a path holds a configuration: there is a file there, and
its text parses to the configuration. -/
def HoldsConfig (Φ : FileSystem) (path : String) (cfg : Config) : Prop :=
  ∃ c, Φ path = some c ∧ Config.parse c = .ok cfg

/-- The file at a path holds a bundle: there is a file there, and its text
parses to the bundle. -/
def HoldsBundle (Φ : FileSystem) (path : String) (b : FileBundle) : Prop :=
  ∃ json, Φ path = some json ∧ Bundle.parse json = .ok b

/-- The files hold a document, under a configuration: it is what the
loader scans of the configuration's main file and the files it inputs. -/
def HoldsDoc (Φ : FileSystem) (cfg : Config) (doc : Splice.Doc) : Prop :=
  doc = docOf cfg Φ

/-- **The verifier, of a file system.** `verify` of the text the file
system holds at three paths: the paper's directory `root`, the
configuration under it, and the bundle. It answers `false` when the
configuration or the bundle is not there. -/
def verifyAt (opts : ApplyOpts) (extra : Array String) (Φ : FileSystem)
    (root config bundle : String) : Bool :=
  match ((Φ.under root) config, Φ bundle) with
  | (some c, some json) => verify opts extra c (Φ.under root) json
  | _ => false

/-- **Of the files.** If the verifier answers `true` of a file system at
three paths, then the files there hold a configuration, a bundle and a
document; every item of the document makes a claim true of the world the
bundle presents; and every block or inline item that TeX typesets reads
only as its key's statement. It is `verify_sound`, with each string named
by the path it is read at. -/
theorem verifyAt_sound (opts : ApplyOpts) (extra : Array String) (Φ : FileSystem)
    (root config bundle : String) (h : verifyAt opts extra Φ root config bundle = true) :
    ∃ cfg b doc, HoldsConfig (Φ.under root) config cfg ∧ HoldsBundle Φ bundle b ∧
      HoldsDoc (Φ.under root) cfg doc ∧ Claims (worldOf doc b) doc b opts ∧ Reads doc b := by
  unfold verifyAt at h
  split at h
  · rename_i c json heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨cfg, b, doc, hc, hb, hd, hcl, hr⟩ := verify_sound opts extra c _ json h
    exact ⟨cfg, b, doc, ⟨c, heq.1, hc⟩, ⟨json, heq.2, hb⟩, hd, hcl, hr⟩
  · exact absurd h (by simp)

end Imprimatur.Model
