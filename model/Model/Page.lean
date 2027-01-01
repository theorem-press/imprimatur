/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Page
import SpliceModel.ReadBackComplete

/-!
# The completion check reads all that the page says

The completion check (docs/completion.md) reads a formula's TeX itself, with the parser
that reads renderings back. That parser is proved complete in the splicer's model; here
that is said of what the check calls: where it gives an answer, every reading that the
published grammar has is in it. So no other reading of the page is passed over.
-/

namespace Imprimatur.Model

open Imprimatur.Validate SpliceModel

/-- **Every reading that the grammar has of a formula's text is one that the completion
check looks at.** -/
theorem trees_all {N : Completion.Notn} {l : Completion.Lexicon} {ls : Completion.Letters} {tex : String}
    {ts : List Reading} (h : Completion.trees N l ls tex = some ts) {rd : Reading} {σ : String}
    (hr : Exp leanSorts (Completion.grammarOf N l ls (tokenize tex)) (tokenize tex) "*" 0 none
      (Completion.grammarOf N l ls (tokenize tex)).chain0 0 (tokenize tex).size rd σ) : rd ∈ ts := by
  unfold Completion.trees at h
  dsimp only at h
  split at h
  · cases h
  · next hf =>
    cases h
    exact Array.mem_toList_iff.mpr (readBack_complete (A := leanSorts) "*" (by simpa using hf) hr)

end Imprimatur.Model
