/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Strings
import Completion

/-!
# Of the files, without the transcript: the page fixes its statements

`verifyAt` replays the bundle from its transcript of Lean's answers. Here is a verifier that
needs no such answers. It compares the document with the bundle, as `check` does; and by
the document's tables, which `imprimatur-export --completion` writes, it has the completion
check (docs/completion.md) read each rendering. Where it answers `true`, each block of the
paper holds the bundle's text, and that text fixes the statement that the tables have of its
key: one reading of it says anything, and the least that it says is that statement
(`fixesAt_sound`). How the text was printed does not matter, and nothing is said of it.

What is left to trust are the tables: that the statements, the types of the constants, the
instances, and the conversions are the development's.
-/

namespace Imprimatur.Model

open Splice SpliceModel.Theorem1

/-- The views whose text the completion check reads: statements in words and as formulas,
rules, definitions, and grammars as they are displayed. -/
def readable (v : View) : Bool :=
  let spec := parseViewSpec v
  ["prose", "math", "rules", "clauses"].contains spec.base ||
    spec.base == "grammar" && spec.opts.any (·.1 == "display")

/-- The text of a block or an inline rendering, in the bundle. -/
def textOf (doc : Splice.Doc) (b : FileBundle) (it : Item) : Option TeX :=
  (b.find? it.key).bind fun e => e.statement.view? (itemView doc.cfg it)

/-- The tables' name for what an item shows. -/
def sourceOf (doc : Splice.Doc) (it : Item) : String := s!"{it.key}/{itemView doc.cfg it}"

/-- The kind of view that an item shows, such as `prose`. -/
def baseOf (doc : Splice.Doc) (it : Item) : String := (parseViewSpec (itemView doc.cfg it)).base

/-- Whether an item is typeset mathematics of a view that the completion check reads. -/
def shown (doc : Splice.Doc) (it : Item) : Bool :=
  (it.kind == .block || it.kind == .inline) && it.live && readable (itemView doc.cfg it)

/-- **The verifier.** The tables have no fault; the document checks clean against the
bundle; and the completion check accepts each text that is typeset in a view it reads. -/
def fixes (opts : ApplyOpts) (extra : Array String) (doc : Splice.Doc) (b : FileBundle) (D : Completion.File) : Bool :=
  -- made once, for all the items
  let T := D.tables
  let ls := D.lines
  (D.faults D.instances).isEmpty && (checkDoc doc b opts extra false).isEmpty &&
    doc.files.all fun f => f.scan.items.all fun it => !shown doc it ||
      (textOf doc b it).any (D.acceptsBy T ls (sourceOf doc it) (baseOf doc it))

/-- The file at a path holds tables: there is a file there, and its text parses to them. -/
def HoldsTables (Φ : FileSystem) (path : String) (D : Completion.File) : Prop :=
  ∃ text, Φ path = some text ∧ Completion.File.ofText text = .ok D

/-- The configuration in the file at a path, if there is one and it parses. -/
def FileSystem.config (Φ : FileSystem) (path : String) : Option Splice.Config := (Φ path).bind fun c => (Config.parse c).toOption
/-- The bundle in the file at a path, if there is one and it parses. -/
def FileSystem.bundle (Φ : FileSystem) (path : String) : Option FileBundle := (Φ path).bind fun t => (Bundle.parse t).toOption
/-- The tables in the file at a path, if there is one and it parses. -/
def FileSystem.tables (Φ : FileSystem) (path : String) : Option Completion.File := (Φ path).bind fun t => (Completion.File.ofText t).toOption

/-- The verifier, of a file system: of the paper's directory `root`, the configuration
under it, the bundle, and the tables. -/
def fixesAt (opts : ApplyOpts) (extra : Array String) (Φ : FileSystem) (root config bundle tables : String) : Bool :=
  match (Φ.under root).config config, Φ.bundle bundle, Φ.tables tables with
  | some cfg, some b, some D => fixes opts extra (docOf cfg (Φ.under root)) b D
  | _, _, _ => false

/-- **Each block holds the bundle's text.** Each block and inline rendering of the document
has a key whose proof the bundle trusts, by the configuration's axioms; and its region is,
up to line endings and the like, the bundle's text for its view as the splicer sets it. -/
def Copies (doc : Splice.Doc) (b : FileBundle) (opts : ApplyOpts) : Prop :=
  ∀ f fi, (f, fi) ∈ doc.files.toList.zipIdx → ∀ it ii, (it, ii) ∈ f.scan.items.toList.zipIdx →
    it.kind = .block ∨ it.kind = .inline →
    ∃ e t new, b.find? it.key = some e ∧ Verdict.trusted doc.cfg.allowedAxioms e.verdict = true ∧
      textOf doc b it = some t ∧
      renderItem doc.cfg (blockLabels doc) opts (f.src.locString it.start) fi ii it e t = .ok new ∧
      normalize (f.src.slice it.regionStart it.regionEnd) =
        normalize (regionContent doc.cfg opts (f.src.locString it.start) (dominantEol f.src.chars) it new
          (f.src.slice it.regionStart it.regionEnd)).content

/-- **Each text fixes its statement.** The text of each item that is typeset in a view that
the completion check reads fixes its statements: the tables have one for each sentence, rule,
and equation of the text and for each formula of those, and the text fixes each, and whatever
else the tables have of it. -/
def Determined (doc : Splice.Doc) (b : FileBundle) (D : Completion.File) : Prop :=
  ∀ f ∈ doc.files, ∀ it ∈ f.scan.items, shown doc it = true →
    ∃ t, textOf doc b it = some t ∧ D.Fixes (sourceOf doc it) (baseOf doc it) t

/-- A document that checks clean against a bundle holds the bundle's text, whatever the
bundle says. -/
theorem copies_of_check {doc : Splice.Doc} {b : FileBundle} {opts : ApplyOpts} {extra : Array String} {diff : Bool}
    (hc : checkDoc doc b opts extra diff = #[]) : Copies doc b opts := by
  intro f fi hf it ii hi hk
  obtain ⟨hpd, hpc, ha⟩ := checkDoc_parts hc
  obtain ⟨hd, hch⟩ := items_clean hpd hpc hf hi
  obtain ⟨e, t, new, he, hv, hr, hn⟩ := planItem_clean hk hd hch
  have hkey : it.key ∈ it.allKeys := by
    unfold Item.allKeys; rcases hk with hk | hk <;> simp [hk]
  have hclean := (auditKey_clean (keys_clean ha (mem_of_zipIdx hf) (mem_of_zipIdx hi) hkey)).2 e he
  refine ⟨e, t, new, he, trusted_of_trustProblems (hclean.1 ?_), ?_, hr, hn⟩
  · rintro ⟨hc', _⟩; rcases hk with hk | hk <;> rw [hk] at hc' <;> cases hc'
  · unfold textOf; rw [he]; exact hv

private theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- **The page fixes its statements.** If the verifier answers `true` of a file system at
four paths, the files there hold a configuration, a bundle, a document, and tables; each
block of the document holds the bundle's text; and that text, where it is typeset in a view
that the completion check reads, fixes its statements, of which the tables leave out none
(`Determined`). Nothing is assumed of Lean, of the extractor, or of the splicer. -/
theorem fixesAt_sound (opts : ApplyOpts) (extra : Array String) (Φ : FileSystem) (root config bundle tables : String)
    (h : fixesAt opts extra Φ root config bundle tables = true) :
    ∃ cfg b doc D, HoldsConfig (Φ.under root) config cfg ∧ HoldsBundle Φ bundle b ∧ HoldsDoc (Φ.under root) cfg doc ∧
      HoldsTables Φ tables D ∧ Copies doc b opts ∧ Determined doc b D := by
  unfold fixesAt at h
  split at h
  · next cfg b D hc hj ht =>
    obtain ⟨c, hc, hcfg⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨json, hj, hb⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨text, ht, hD⟩ := Option.bind_eq_some_iff.mp ht
    unfold fixes at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, Array.all_eq_true_iff_forall_mem] at h
    obtain ⟨⟨hf, hchk⟩, hall⟩ := h
    refine ⟨cfg, b, _, D, ⟨c, hc, ok_of_toOption hcfg⟩, ⟨json, hj, ok_of_toOption hb⟩, rfl,
      ⟨text, ht, ok_of_toOption hD⟩, copies_of_check hchk, ?_⟩
    intro f hfm it hi hs
    have := hall f hfm it hi
    rw [hs] at this
    simp only [Bool.not_true, Bool.false_or, Option.any_eq_true] at this
    obtain ⟨t, h1, h2⟩ := this
    exact ⟨t, h1, Completion.File.accepts_fixes hf h2⟩
  · cases h

end Imprimatur.Model
