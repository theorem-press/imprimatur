/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpliceModel.Validator

/-!
# A formula's grammar reads as the notation's

The validator reads a formula in a grammar of its own
(`Imprimatur.Validate.formulaGrammar`): of the notation's productions, those
whose tokens all occur in the formula, then the formula's atoms, compiled
afresh. Compiling afresh renumbers the productions and their lists, which the
reading relation names by index (`Reads`: the production an operand of a
chain may not be made by, the list a tail continues). Here is the proof that
no reading is lost: every reading of the formula in the notation's grammar with
the atoms (`Grammar.of (ps ++ atoms)`) is a reading in the formula's grammar
(`Exp.prune`), so that a formula the validator accepts reads only as its part
in the notation's grammar too (`Validator.accepts_readsOnly_unpruned`). That
the reading accepted is one in the notation's grammar, the converse, is not
proved here.

The proof is in three parts: what compiling a production's symbols does, as
a function of the grammar so far (`compileSyms_reloc`: the compilation onto
the empty grammar, relocated); a simulation of `Reads` between two grammars
related by a renumbering (`Prunes`, `Reads.prune`); and that the notation's
grammar with the atoms and the formula's are so related
(`prunes_formulaGrammar`), by induction on the productions compiled.
-/

namespace SpliceModel

open Imprimatur Imprimatur.Validate

/-! ## Compiling, relocated

`compileSyms` compiles a production's symbols onto a grammar: its holes
exclude the production's own index when it is a chain, and its lists are
numbered after the grammar's. The result is the compilation onto the empty
grammar, relocated. -/

/-- A compiled symbol relocated: its holes exclude `chain`, its list indices
start `m` later. -/
def relocSym (chain : Option Nat) (m : Nat) : ASym → ASym
  | .hole s p _ => .hole s p chain
  | .tail l r => .tail (l + m) r
  | .tok t => .tok t
  | .var => .var

/-- A list's element and separator relocated. -/
def relocList (chain : Option Nat) (m : Nat) (x : Array ASym × Array ASym) : Array ASym × Array ASym :=
  (x.1.map (relocSym chain m), x.2.map (relocSym chain m))

theorem relocSym_relocSym (chain chain₀ : Option Nat) (m k : Nat) (a : ASym) :
    relocSym chain m (relocSym chain₀ k a) = relocSym chain (k + m) a := by
  cases a <;> simp [relocSym, Nat.add_assoc]

theorem relocList_relocList (chain chain₀ : Option Nat) (m k : Nat) (x : Array ASym × Array ASym) :
    relocList chain m (relocList chain₀ k x) = relocList chain (k + m) x := by
  simp [relocList, Array.map_map, Function.comp_def, relocSym_relocSym]

theorem relocSym_tail (chain : Option Nat) (m l r : Nat) : relocSym chain m (.tail l r) = .tail (l + m) r := rfl

theorem relocList_mk (chain : Option Nat) (m : Nat) (e sp : Array ASym) :
    relocList chain m (e, sp) = (e.map (relocSym chain m), sp.map (relocSym chain m)) := rfl

theorem map_relocSym_tok (chain : Option Nat) (m : Nat) (sep : List String) :
    (sep.map ASym.tok).toArray.map (relocSym chain m) = (sep.map ASym.tok).toArray := by
  simp [List.map_toArray, List.map_map, Function.comp_def, relocSym]

mutual
/-- Compiling onto a grammar is compiling onto the empty one, relocated. -/
theorem compileSyms_reloc : ∀ (chain : Option Nat) (ss : List Sym) (ls : Lists),
    compileSyms chain ss ls =
      ((compileSyms none ss #[]).1.map (relocSym chain ls.size),
        ls ++ (compileSyms none ss #[]).2.map (relocList chain ls.size))
  | chain, [], ls => by simp [compileSyms]
  | chain, s :: ss, ls => by
    rcases hs : compileSym none s #[] with ⟨a₀, La⟩
    rcases hss : compileSyms none ss #[] with ⟨b₀, Lb⟩
    have h₁ : ∀ ls', compileSym chain s ls' =
        (a₀.map (relocSym chain ls'.size), ls' ++ La.map (relocList chain ls'.size)) := by
      intro ls'; rw [compileSym_reloc chain s ls', hs]
    have h₂ : ∀ ch ls', compileSyms ch ss ls' =
        (b₀.map (relocSym ch ls'.size), ls' ++ Lb.map (relocList ch ls'.size)) := by
      intro ch ls'; rw [compileSyms_reloc ch ss ls', hss]
    simp only [compileSyms, h₁, h₂, hs, Array.map_append, Array.map_map, Array.size_append, Array.size_map,
      Array.append_assoc, Function.comp_def, relocSym_relocSym, relocList_relocList, Nat.add_comm]
termination_by _ ss _ => sizeOf ss

theorem compileSym_reloc : ∀ (chain : Option Nat) (s : Sym) (ls : Lists),
    compileSym chain s ls =
      ((compileSym none s #[]).1.map (relocSym chain ls.size),
        ls ++ (compileSym none s #[]).2.map (relocList chain ls.size))
  | chain, .tok t, ls => by simp [compileSym, relocSym]
  | chain, .hole so p, ls => by simp [compileSym, relocSym]
  | chain, .var, ls => by simp [compileSym, relocSym]
  | chain, .list elem sep min, ls => by
    rcases he : compileSyms none elem #[] with ⟨e₀, Le⟩
    have hE : ∀ ch ls', compileSyms ch elem ls' =
        (e₀.map (relocSym ch ls'.size), ls' ++ Le.map (relocList ch ls'.size)) := by
      intro ch ls'; rw [compileSyms_reloc ch elem ls', he]
    simp only [compileSym, hE, Array.map_push, Array.map_map, Array.size_append, Array.size_map, Array.size_empty,
      Array.empty_append, Function.comp_def, relocSym_relocSym, relocList_relocList, relocList_mk, relocSym_tail,
      map_relocSym_tok, Array.append_push, Nat.add_zero, Nat.add_comm]
termination_by _ s _ => sizeOf s
end

/-- The lists a canonical compilation makes, by their count. -/
theorem tail_mem_map_relocSym {chain : Option Nat} {k l r : Nat} {xs : Array ASym}
    (h : ASym.tail l r ∈ xs.map (relocSym chain k)) : ∃ l₀, l = l₀ + k ∧ ASym.tail l₀ r ∈ xs := by
  obtain ⟨a, ha, hr⟩ := Array.mem_map.mp h
  cases a <;> simp [relocSym] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨_, rfl, ha⟩

/-- A compiled body and the lists it made: every tail points into them. -/
def TailsIn (b : Array ASym) (L : Lists) : Prop :=
  (∀ l r, ASym.tail l r ∈ b → l < L.size) ∧
    (∀ e sp, (e, sp) ∈ L → ∀ l r, ASym.tail l r ∈ e ∨ ASym.tail l r ∈ sp → l < L.size)

theorem tailsIn_reloc {chain : Option Nat} {b : Array ASym} {L : Lists} (h : TailsIn b L) (L₀ : Lists) :
    (∀ l r, ASym.tail l r ∈ b.map (relocSym chain L₀.size) → l < L₀.size + L.size) ∧
    (∀ e sp, (e, sp) ∈ L.map (relocList chain L₀.size) → ∀ l r, ASym.tail l r ∈ e ∨ ASym.tail l r ∈ sp →
      l < L₀.size + L.size) := by
  refine ⟨fun l r hm => ?_, fun e sp hm l r hl => ?_⟩
  · obtain ⟨l₀, rfl, hl₀⟩ := tail_mem_map_relocSym hm
    have := h.1 l₀ r hl₀
    omega
  · obtain ⟨⟨e₀, sp₀⟩, h₀, he⟩ := Array.mem_map.mp hm
    simp only [relocList, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases hl with hl | hl
    · obtain ⟨l₀, rfl, hl₀⟩ := tail_mem_map_relocSym hl
      have := h.2 e₀ sp₀ h₀ l₀ r (Or.inl hl₀)
      omega
    · obtain ⟨l₀, rfl, hl₀⟩ := tail_mem_map_relocSym hl
      have := h.2 e₀ sp₀ h₀ l₀ r (Or.inr hl₀)
      omega

mutual
/-- The tails of a compilation point into the lists it made. -/
theorem compileSyms_tailsIn : ∀ (ss : List Sym), TailsIn (compileSyms none ss #[]).1 (compileSyms none ss #[]).2
  | [] => by simp [compileSyms, TailsIn]
  | s :: ss => by
    have h₁ := compileSym_tailsIn s
    have h₂ := compileSyms_tailsIn ss
    rcases hs : compileSym none s #[] with ⟨a₀, La⟩
    rcases hss : compileSyms none ss #[] with ⟨b₀, Lb⟩
    rw [hs] at h₁; rw [hss] at h₂
    simp only at h₁ h₂
    have hE := compileSyms_reloc none ss La
    rw [hss] at hE
    simp only [compileSyms, hs, hE]
    obtain ⟨hb, hL⟩ := tailsIn_reloc (chain := none) h₂ La
    refine ⟨fun l r hm => ?_, fun e sp hm l r hl => ?_⟩
    · simp only [Array.size_append, Array.size_map]
      rcases Array.mem_append.mp hm with hm | hm
      · have := h₁.1 l r hm; omega
      · exact hb l r hm
    · simp only [Array.size_append, Array.size_map]
      rcases Array.mem_append.mp hm with hm | hm
      · have := h₁.2 e sp hm l r hl; omega
      · exact hL e sp hm l r hl
termination_by ss => sizeOf ss

theorem compileSym_tailsIn : ∀ (s : Sym), TailsIn (compileSym none s #[]).1 (compileSym none s #[]).2
  | .tok t => by simp [compileSym, TailsIn]
  | .hole so p => by simp [compileSym, TailsIn]
  | .var => by simp [compileSym, TailsIn]
  | .list elem sep min => by
    have h := compileSyms_tailsIn elem
    rcases he : compileSyms none elem #[] with ⟨e₀, Le⟩
    rw [he] at h
    simp only at h
    simp only [compileSym, he]
    refine ⟨fun l r hm => ?_, fun e sp hm l r hl => ?_⟩
    · simp only [Array.size_push]
      rcases Array.mem_push.mp hm with hm | hm
      · have := h.1 l r hm; omega
      · cases hm; omega
    · simp only [Array.size_push]
      rcases Array.mem_push.mp hm with hm | hm
      · have := h.2 e sp hm l r hl; omega
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        rcases hl with hl | hl
        · have := h.1 l r hl; omega
        · exfalso
          rw [List.mem_toArray, List.mem_map] at hl
          obtain ⟨_, _, h⟩ := hl
          cases h
termination_by s => sizeOf s
end

/-! ## A production's tokens are in its body -/

theorem tok_mem_compileSyms : ∀ (chain : Option Nat) (ss : List Sym) (ls : Lists) (t : String),
    Sym.tok t ∈ ss → ASym.tok t ∈ (compileSyms chain ss ls).1
  | _, [], _, _, h => by simp at h
  | chain, s :: ss, ls, t, h => by
    rcases h₁ : compileSym chain s ls with ⟨a, ls₁⟩
    rcases h₂ : compileSyms chain ss ls₁ with ⟨b, ls₂⟩
    simp only [compileSyms, h₁, h₂]
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · simp [compileSym] at h₁
      rw [Array.mem_append, ← h₁.1]
      simp
    · have := tok_mem_compileSyms chain ss ls₁ t h
      rw [h₂] at this
      exact Array.mem_append.mpr (Or.inr this)

theorem tok_mem_compileSyms_list : ∀ (chain : Option Nat) (ss : List Sym) (ls : Lists) (t : String)
    (elem : List Sym) (sep : List String) (min : Nat),
    Sym.list elem sep min ∈ ss → Sym.tok t ∈ elem → ASym.tok t ∈ (compileSyms chain ss ls).1
  | _, [], _, _, _, _, _, h, _ => by simp at h
  | chain, s :: ss, ls, t, elem, sep, min, h, ht => by
    rcases h₁ : compileSym chain s ls with ⟨a, ls₁⟩
    rcases h₂ : compileSyms chain ss ls₁ with ⟨b, ls₂⟩
    simp only [compileSyms, h₁, h₂]
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · have := tok_mem_compileSyms chain elem ls t ht
      rcases he : compileSyms chain elem ls with ⟨e, ls'⟩
      rw [he] at this
      simp only [compileSym, he, Prod.mk.injEq] at h₁
      rw [Array.mem_append, ← h₁.1]
      exact Or.inl (Array.mem_push.mpr (Or.inl this))
    · have := tok_mem_compileSyms_list chain ss ls₁ t elem sep min h ht
      rw [h₂] at this
      exact Array.mem_append.mpr (Or.inr this)

/-- A production whose compiled body has only tokens of the formula is
present in it. -/
theorem present_of_compile (ts : Array String) (p : Validate.Prod) (chain : Option Nat) (ls : Lists)
    (h : ∀ t, ASym.tok t ∈ (compileSyms chain p.syms ls).1 → ts.contains t = true) : present ts p = true := by
  unfold present
  rw [List.all_eq_true]
  intro s hs
  cases s with
  | tok t => exact h t (tok_mem_compileSyms chain p.syms ls t hs)
  | list elem sep min =>
    show elem.all _ = true
    rw [List.all_eq_true]
    intro x hx
    cases x with
    | tok t => exact h t (tok_mem_compileSyms_list chain p.syms ls t elem sep min hs hx)
    | hole _ _ => rfl
    | var => rfl
    | list _ _ _ => rfl
  | hole _ _ => rfl
  | var => rfl

/-! ## Two grammars related by a renumbering

`Prunes G G' ts φ ψ Kp K`: `G'` holds the productions `Kp` of `G` at `φ k`
with their bodies renumbered, and the lists `K` at `ψ l`; a production
present in `ts` is kept, as is a coercion; a production whose body's tokens
are all in `ts` is present (so that one whose body was read is kept); a
bound variable's name reads the same; the chain rule is the same. The
simulation (`Reads.prune`) needs of a question only that it names kept
productions and lists (`LiveQ`). -/

/-- A compiled symbol with its production and list indices renumbered. -/
def renameSym (φ ψ : Nat → Nat) : ASym → ASym
  | .hole s p x => .hole s p (x.map φ)
  | .tail l r => .tail (ψ l) r
  | .tok t => .tok t
  | .var => .var

/-- A compiled symbol that names kept productions `Kp` and lists `K` only. -/
def LiveSym (Kp K : Nat → Prop) : ASym → Prop
  | .hole _ _ (some k) => Kp k
  | .tail l _ => K l
  | _ => True

/-- `G'` is `G` pruned, renumbered by `φ` (productions) and `ψ` (lists),
with `Kp` the productions kept and `K` the lists. -/
structure Prunes (G G' : Grammar) (ts : Array String) (φ ψ : Nat → Nat) (Kp K : Nat → Prop) : Prop where
  /-- a kept production is in `G'`, renumbered, and names kept indices -/
  prods : ∀ (k : Nat) (pr : Validate.Prod) (body : Array ASym), G.prods[k]? = some (pr, body) → Kp k →
    G'.prods[φ k]? = some (pr, body.map (renameSym φ ψ)) ∧ ∀ s ∈ body, LiveSym Kp K s
  /-- a kept list is in `G'`, renumbered, and names kept indices -/
  lists : ∀ (l : Nat) (elem sep : Array ASym), G.lists[l]? = some (elem, sep) → K l →
    G'.lists[ψ l]? = some (elem.map (renameSym φ ψ), sep.map (renameSym φ ψ)) ∧
      (∀ s ∈ elem, LiveSym Kp K s) ∧ (∀ s ∈ sep, LiveSym Kp K s)
  /-- kept productions are renumbered apart -/
  inj : ∀ k k', Kp k → Kp k' → φ k = φ k' → k = k'
  /-- a production present in `ts` is kept -/
  presentKept : ∀ (k : Nat) (pr : Validate.Prod) (body : Array ASym), G.prods[k]? = some (pr, body) →
    present ts pr = true → Kp k
  /-- a coercion is kept -/
  coeKept : ∀ (k : Nat) (pr : Validate.Prod) (body : Array ASym), G.prods[k]? = some (pr, body) →
    pr.coercion = true → Kp k
  /-- a production whose body's tokens are all in `ts` is present -/
  toks : ∀ (k : Nat) (pr : Validate.Prod) (body : Array ASym), G.prods[k]? = some (pr, body) →
    (∀ t, ASym.tok t ∈ body → ts.contains t = true) → present ts pr = true
  /-- a bound variable's name reads the same -/
  var : ∀ i j, varOf G ts i j G.prods.toList = varOf G' ts i j G'.prods.toList
  /-- the chain rule is the same -/
  count : G'.count = G.count

theorem Prunes.chain0 {G G' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (h : Prunes G G' ts φ ψ Kp K) : G'.chain0 = G.chain0 := by
  simp [Grammar.chain0, h.count]

/-- A question with its indices renumbered. -/
def renameQ (φ ψ : Nat → Nat) : Question → Question
  | .expr s p excl ch i j => .expr s p (excl.map φ) ch i j
  | .body body pos env i j => .body (body.map (renameSym φ ψ)) pos env i j
  | .rest l n env i j => .rest (ψ l) n env i j

/-- A question that names kept productions and lists only. -/
def LiveQ (Kp K : Nat → Prop) : Question → Prop
  | .expr _ _ excl _ _ _ => ∀ k, excl = some k → Kp k
  | .body body _ _ _ _ => ∀ s ∈ body, LiveSym Kp K s
  | .rest l _ _ _ _ => K l

/-- The tokens a body read are tokens of the text. -/
theorem tokens_read {A : SortAlgebra} {G : Grammar} {ts : Array String} {free : Bool} :
    ∀ {q : Question} {a : Answer}, Reads A G ts free q a →
      ∀ body pos env i j cs env', q = .body body pos env i j → a = .many cs env' →
        ∀ p, pos ≤ p → ∀ t, body[p]? = some (ASym.tok t) → ts.contains t = true := by
  intro q a h
  induction h with
  | prod => intros; contradiction
  | coe => intros; contradiction
  | paren => intros; contradiction
  | group => intros; contradiction
  | nil => intros; contradiction
  | more => intros; contradiction
  | @done body pos env i hpos =>
    intro _ _ _ _ _ _ _ hq ha p hp t ht
    cases hq
    rw [Array.getElem?_eq_none (by omega)] at ht
    cases ht
  | @tok body pos env i j t₀ cs env' hb hij hti _ ih =>
    intro _ _ _ _ _ _ _ hq ha p hp t ht
    cases hq; cases ha
    by_cases hpp : p = pos
    · subst hpp
      rw [hb] at ht
      cases ht
      exact Array.contains_iff_mem.mpr (Array.mem_of_getElem? hti)
    · exact ih _ _ _ _ _ _ _ rfl rfl p (by omega) t ht
  | @hole body pos env i j s prec x m r so cs env' hb _ _ _ _ _ ih =>
    intro _ _ _ _ _ _ _ hq ha p hp t ht
    cases hq; cases ha
    by_cases hpp : p = pos
    · subst hpp; rw [hb] at ht; cases ht
    · exact ih _ _ _ _ _ _ _ rfl rfl p (by omega) t ht
  | @var body pos env i j m v cs env' hb _ _ _ _ ih =>
    intro _ _ _ _ _ _ _ hq ha p hp t ht
    cases hq; cases ha
    by_cases hpp : p = pos
    · subst hpp; rw [hb] at ht; cases ht
    · exact ih _ _ _ _ _ _ _ rfl rfl p (by omega) t ht
  | @tail body pos env i j l n m as env₁ cs env' hb _ _ _ _ _ ih =>
    intro _ _ _ _ _ _ _ hq ha p hp t ht
    cases hq; cases ha
    by_cases hpp : p = pos
    · subst hpp; rw [hb] at ht; cases ht
    · exact ih _ _ _ _ _ _ _ rfl rfl p (by omega) t ht

theorem getElem?_map_renameSym {φ ψ : Nat → Nat} {body : Array ASym} {pos : Nat} {s : ASym}
    (h : body[pos]? = some s) : (body.map (renameSym φ ψ))[pos]? = some (renameSym φ ψ s) := by
  rw [Array.getElem?_map, h]; rfl

/-- **Reading survives pruning.** A reading in `G`, by a question naming kept
indices, is a reading in `G'` by the question renumbered. -/
theorem Reads.prune {A : SortAlgebra} {G G' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    {free : Bool} (h : Prunes G G' ts φ ψ Kp K) :
    ∀ {q : Question} {a : Answer}, Reads A G ts free q a → LiveQ Kp K q →
      Reads A G' ts free (renameQ φ ψ q) a := by
  intro q a hr
  induction hr with
  | @prod s prec excl ch i j kp pr body cs env hk hv hc hx hco hp hij hbody hexp ih =>
    intro hlive
    have hpres : present ts pr = true := h.toks _ _ _ hk fun t ht => by
      obtain ⟨p, hp⟩ := Array.mem_iff_getElem?.mp ht
      exact tokens_read hbody _ _ _ _ _ _ _ rfl rfl p (Nat.zero_le _) t hp
    have hkp : Kp kp := h.presentKept _ _ _ hk hpres
    obtain ⟨hk', hlb⟩ := h.prods _ _ _ hk hkp
    have hx' : excl.map φ ≠ some (φ kp) := by
      intro hex
      cases excl with
      | none => simp at hex
      | some k =>
        simp only [Option.map_some, Option.some.injEq] at hex
        exact hx (congrArg some (h.inj k kp (hlive k rfl) hkp hex))
    exact Reads.prod hk' hv hc hx' hco hp hij (ih hlb) hexp
  | coe hk hv hc hco hal hb0 _ hcomp ih =>
    intro hlive
    obtain ⟨hk', -⟩ := h.prods _ _ _ hk (h.coeKept _ _ _ hk hco)
    exact Reads.coe hk' hv hc hco hal (getElem?_map_renameSym hb0) (ih hlive) hcomp
  | paren h3 hi hj _ ih =>
    intro _
    have := ih (fun k hk => by cases hk)
    simp only [renameQ, Option.map_none] at this
    rw [← h.chain0] at this
    exact Reads.paren h3 hi hj this
  | group h3 hi hj _ ih =>
    intro _
    have := ih (fun k hk => by cases hk)
    simp only [renameQ, Option.map_none] at this
    rw [← h.chain0] at this
    exact Reads.group h3 hi hj this
  | done hpos =>
    intro _
    exact Reads.done (by simp [hpos])
  | tok hb hij hti _ ih =>
    intro hlive
    exact Reads.tok (getElem?_map_renameSym hb) hij hti (ih hlive)
  | @hole body pos env i j s prec x m r so cs env' hb him hmj _ _ ih_sub ih_cont =>
    intro hlive
    have hls : LiveSym Kp K (ASym.hole s prec x) := hlive _ (Array.mem_of_getElem? hb)
    have hsub := ih_sub (fun k hk => by subst hk; exact hls)
    simp only [renameQ] at hsub
    rw [← h.chain0] at hsub
    exact Reads.hole (getElem?_map_renameSym hb) him hmj hsub (ih_cont hlive)
  | var hb him hmj hvar _ ih =>
    intro hlive
    refine Reads.var (getElem?_map_renameSym hb) him hmj ?_ (ih hlive)
    unfold VarReads at hvar ⊢
    rw [← h.var]
    exact hvar
  | @tail body pos env i j l n m as env₁ cs env' hb him hmj _ _ ih_rest ih_cont =>
    intro hlive
    have hK : K l := hlive _ (Array.mem_of_getElem? hb)
    exact Reads.tail (getElem?_map_renameSym hb) him hmj (ih_rest hK) (ih_cont hlive)
  | nil =>
    intro _
    exact Reads.nil
  | @more l n env i j elem sep cs env' hl hij _ ih =>
    intro hK
    obtain ⟨hl', hle, hls⟩ := h.lists _ _ _ hl hK
    have hb := ih (by
      intro s hs
      simp only [Array.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · exact hls s hs
      · exact hle s hs
      · rw [List.mem_toArray, List.mem_singleton] at hs
        subst hs
        exact hK)
    simp only [renameQ, Array.map_append, List.map_toArray, List.map_cons, List.map_nil, renameSym] at hb
    exact Reads.more hl' hij hb

/-- A reading at the top survives pruning. -/
theorem Exp.prune {A : SortAlgebra} {G G' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (h : Prunes G G' ts φ ψ Kp K) {s : String} {prec i j : Nat} {r : Reading} {σ : String}
    (hr : Exp A G ts s prec none G.chain0 i j r σ) : Exp A G' ts s prec none G'.chain0 i j r σ := by
  have := Reads.prune h hr (fun k hk => by cases hk)
  simp only [renameQ, Option.map_none] at this
  rw [← h.chain0] at this
  exact this

/-! ## The formula's grammar prunes the notation's with the atoms

`Grammar.of (ps ++ atoms)` and `formulaGrammar ps atoms ts = Grammar.of
(ps.filter (present ts) ++ atoms)` are built by the same step
(`addProd`) over the two lists; `BuildInv` is the relation between the two
grammars so far, `Prunes` with what the step needs of it, and `inv_keep`
and `inv_drop` are the step on a production kept and one dropped. -/

/-- One production compiled onto a grammar: `Grammar.extend`'s step. -/
def addProd (g : Grammar) (p : Validate.Prod) : Grammar :=
  let (b, lists) := compileSyms (if p.chain then some g.prods.size else none) p.syms g.lists
  { g with prods := g.prods.push (p, b), lists }

theorem extend_eq_foldl (g : Grammar) (ps : Array Validate.Prod) :
    Grammar.extend g ps = (ps.toList.foldl addProd g).withPairs := by
  show (Array.foldl addProd g ps).withPairs = _
  rw [← Array.foldl_toList]

theorem varOf_withPairs (g : Grammar) (ts : Array String) (i j : Nat) :
    ∀ l, varOf g.withPairs ts i j l = varOf g ts i j l
  | [] => rfl
  | (pr, body) :: l => by simp only [varOf, varOf_withPairs g ts i j l]

/-- Productions added find the brackets again, whatever they were before. -/
theorem withPairs_foldl : ∀ (l : List Validate.Prod) (g : Grammar) (ps : List (String × String)),
    (l.foldl addProd { g with pairs := ps }).withPairs = (l.foldl addProd g).withPairs
  | [], _, _ => rfl
  | p :: l, g, ps => withPairs_foldl l (addProd g p) ps

/-- The brackets a grammar balances make no difference to what reads. -/
theorem Prunes.withPairs {G G' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (h : Prunes G G' ts φ ψ Kp K) : Prunes G.withPairs G'.withPairs ts φ ψ Kp K :=
  ⟨h.prods, h.lists, h.inj, h.presentKept, h.coeKept, h.toks,
    fun i j => by rw [varOf_withPairs, varOf_withPairs]; exact h.var i j, h.count⟩

/-- What a production's holes exclude once compiled onto `g`. -/
def chainOf (g : Grammar) (p : Validate.Prod) : Option Nat := if p.chain then some g.prods.size else none

/-- A production's body, compiled onto the empty grammar. -/
def bodyOf (p : Validate.Prod) : Array ASym := (compileSyms none p.syms #[]).1

/-- The lists a production makes, compiled onto the empty grammar. -/
def listsOf (p : Validate.Prod) : Lists := (compileSyms none p.syms #[]).2

theorem addProd_eq (g : Grammar) (p : Validate.Prod) :
    addProd g p = { g with
      prods := g.prods.push (p, (bodyOf p).map (relocSym (chainOf g p) g.lists.size)),
      lists := g.lists ++ (listsOf p).map (relocList (chainOf g p) g.lists.size) } := by
  unfold addProd
  rw [compileSyms_reloc]
  rfl

theorem addProd_prods (g : Grammar) (p : Validate.Prod) :
    (addProd g p).prods = g.prods.push (p, (bodyOf p).map (relocSym (chainOf g p) g.lists.size)) := by
  rw [addProd_eq]

theorem addProd_lists (g : Grammar) (p : Validate.Prod) :
    (addProd g p).lists = g.lists ++ (listsOf p).map (relocList (chainOf g p) g.lists.size) := by
  rw [addProd_eq]

theorem addProd_count (g : Grammar) (p : Validate.Prod) : (addProd g p).count = g.count := by
  rw [addProd_eq]

theorem lt_of_getElem?_eq_some {α : Type} {xs : Array α} {i : Nat} {a : α} (h : xs[i]? = some a) : i < xs.size := by
  obtain ⟨h, -⟩ := Array.getElem?_eq_some_iff.mp h
  exact h

/-- A compiled symbol's indices below a grammar's sizes. -/
def BoundedSym (g : Grammar) : ASym → Prop
  | .hole _ _ (some k) => k < g.prods.size
  | .tail l _ => l < g.lists.size
  | _ => True

/-- The relation between the two grammars built so far: `Prunes`, with the
indices in each body and list of the first below its sizes, and the kept
productions and lists below them. -/
structure BuildInv (g g' : Grammar) (ts : Array String) (φ ψ : Nat → Nat) (Kp K : Nat → Prop) : Prop
    extends Prunes g g' ts φ ψ Kp K where
  /-- a body's indices are the grammar's -/
  wfProds : ∀ (k : Nat) (pr : Validate.Prod) (body : Array ASym), g.prods[k]? = some (pr, body) →
    ∀ s ∈ body, BoundedSym g s
  /-- a list's indices are the grammar's -/
  wfLists : ∀ (l : Nat) (elem sep : Array ASym), g.lists[l]? = some (elem, sep) →
    (∀ s ∈ elem, BoundedSym g s) ∧ (∀ s ∈ sep, BoundedSym g s)
  /-- the kept productions are the grammar's -/
  kpBound : ∀ k, Kp k → k < g.prods.size
  /-- the kept lists are the grammar's -/
  kBound : ∀ l, K l → l < g.lists.size

theorem renameSym_relocSym {φ ψ : Nat → Nat} {ch ch' : Option Nat} {m m' : Nat}
    (hch : ch.map φ = ch') (hψ : ∀ l, ψ (l + m) = l + m') (a : ASym) :
    renameSym φ ψ (relocSym ch m a) = relocSym ch' m' a := by
  cases a <;> simp [renameSym, relocSym, hch, hψ]

theorem renameSym_eq_of_bounded {φ φ' ψ ψ' : Nat → Nat} {g : Grammar}
    (hφ : ∀ k, k < g.prods.size → φ' k = φ k) (hψ : ∀ l, l < g.lists.size → ψ' l = ψ l) {a : ASym}
    (h : BoundedSym g a) : renameSym φ' ψ' a = renameSym φ ψ a := by
  cases a with
  | hole s p x =>
    cases x with
    | none => rfl
    | some k => simp [renameSym, hφ k h]
  | tail l r => simp [renameSym, hψ l h]
  | tok t => rfl
  | var => rfl

theorem liveSym_mono {Kp Kp' K K' : Nat → Prop} (hKp : ∀ k, Kp k → Kp' k) (hK : ∀ l, K l → K' l) {s : ASym}
    (h : LiveSym Kp K s) : LiveSym Kp' K' s := by
  cases s with
  | hole _ _ x =>
    cases x with
    | none => trivial
    | some k => exact hKp k h
  | tail l _ => exact hK l h
  | tok _ => trivial
  | var => trivial

theorem boundedSym_addProd {g : Grammar} {p : Validate.Prod} {s : ASym} (h : BoundedSym g s) :
    BoundedSym (addProd g p) s := by
  cases s with
  | hole _ _ x =>
    cases x with
    | none => trivial
    | some k =>
      show k < _
      rw [addProd_prods, Array.size_push]
      exact Nat.lt_succ_of_lt h
  | tail l _ =>
    show l < _
    rw [addProd_lists, Array.size_append]
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  | tok _ => trivial
  | var => trivial

/-- The kept productions after one is added and kept: those before, and it. -/
def keptProd (g : Grammar) (Kp : Nat → Prop) (k : Nat) : Prop := Kp k ∨ k = g.prods.size

/-- The kept lists after a production is added and kept: those before, and
its own. -/
def keptAfter (g : Grammar) (K : Nat → Prop) (p : Validate.Prod) (l : Nat) : Prop :=
  K l ∨ (g.lists.size ≤ l ∧ l < g.lists.size + (listsOf p).size)

theorem liveSym_new {g : Grammar} {Kp K : Nat → Prop} {p : Validate.Prod} (a : ASym)
    (hb : ∀ l r, a = .tail l r → l < (listsOf p).size) :
    LiveSym (keptProd g Kp) (keptAfter g K p) (relocSym (chainOf g p) g.lists.size a) := by
  cases a with
  | hole s' p' x =>
    show LiveSym _ _ (.hole s' p' (chainOf g p))
    unfold chainOf
    split
    · exact Or.inr rfl
    · trivial
  | tail l r =>
    have := hb l r rfl
    exact Or.inr ⟨Nat.le_add_left _ _, by omega⟩
  | tok _ => trivial
  | var => trivial

theorem boundedSym_new {g : Grammar} {p : Validate.Prod} (a : ASym)
    (hb : ∀ l r, a = .tail l r → l < (listsOf p).size) :
    BoundedSym (addProd g p) (relocSym (chainOf g p) g.lists.size a) := by
  cases a with
  | hole s' p' x =>
    show BoundedSym _ (.hole s' p' (chainOf g p))
    unfold chainOf
    split
    · show _ < _
      rw [addProd_prods, Array.size_push]
      exact Nat.lt_succ_self _
    · trivial
  | tail l r =>
    have := hb l r rfl
    show _ < _
    rw [addProd_lists, Array.size_append, Array.size_map]
    omega
  | tok _ => trivial
  | var => trivial

theorem varOf_congr_g (g g' : Grammar) (ts : Array String) (i j : Nat) :
    ∀ l, varOf g ts i j l = varOf g' ts i j l
  | [] => rfl
  | (pr, body) :: rest => by
    simp only [varOf]
    split
    · rfl
    · exact varOf_congr_g g g' ts i j rest

theorem varOf_append (g : Grammar) (ts : Array String) (i j : Nat) :
    ∀ l₁ l₂, varOf g ts i j (l₁ ++ l₂) = (varOf g ts i j l₁).or (varOf g ts i j l₂)
  | [], l₂ => by simp [varOf]
  | (pr, body) :: l₁, l₂ => by
    simp only [List.cons_append, varOf]
    split
    · rfl
    · exact varOf_append g ts i j l₁ l₂

theorem varOf_single_map (g : Grammar) (ts : Array String) (i j : Nat) (p : Validate.Prod) (b : Array ASym)
    (f : ASym → ASym) (hf : ∀ a t, f a = .tok t ↔ a = .tok t) :
    varOf g ts i j [(p, b.map f)] = varOf g ts i j [(p, b)] := by
  have hd : ∀ d, ((b.map f)[d]? == some (ASym.tok (ts.getD (i + d) ""))) =
      (b[d]? == some (ASym.tok (ts.getD (i + d) ""))) := by
    intro d
    rw [Array.getElem?_map]
    cases b[d]? with
    | none => rfl
    | some a =>
      apply Bool.eq_iff_iff.mpr
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq]
      exact hf a _
  simp only [varOf, Array.size_map]
  simp only [hd]

theorem relocSym_eq_tok_iff (ch : Option Nat) (m : Nat) (a : ASym) (t : String) :
    relocSym ch m a = .tok t ↔ a = .tok t := by
  cases a <;> simp [relocSym]

theorem varOf_single_not_var (g : Grammar) (ts : Array String) (i j : Nat) (p : Validate.Prod) (b : Array ASym)
    (hv : p.isVar = false) : varOf g ts i j [(p, b)] = none := by
  simp [varOf, hv]

theorem phi_lt {g g' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (hI : BuildInv g g' ts φ ψ Kp K) {k : Nat} (h : Kp k) : φ k < g'.prods.size := by
  have hlt := hI.kpBound k h
  rcases hx : g.prods[k] with ⟨pr, body⟩
  have hk : g.prods[k]? = some (pr, body) := by rw [Array.getElem?_eq_getElem hlt, hx]
  exact lt_of_getElem?_eq_some (hI.prods k pr body hk h).1

/-- The step on a production kept in both grammars. -/
theorem inv_keep {g g' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (hI : BuildInv g g' ts φ ψ Kp K) (p : Validate.Prod) :
    BuildInv (addProd g p) (addProd g' p) ts
      (fun k => if k = g.prods.size then g'.prods.size else φ k)
      (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size)
      (keptProd g Kp) (keptAfter g K p) := by
  have hφ' : ∀ k, k < g.prods.size → (fun k => if k = g.prods.size then g'.prods.size else φ k) k = φ k :=
    fun k hk => ite_eq_right (Nat.ne_of_lt hk)
  have hψ' : ∀ l, l < g.lists.size →
      (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size) l = ψ l :=
    fun l hl => ite_eq_left hl
  have hψ'' : ∀ l, (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size) (l + g.lists.size) =
      l + g'.lists.size := by
    intro l
    show (if l + g.lists.size < g.lists.size then _ else _) = _
    rw [ite_eq_right (by omega)]
    omega
  have hch : (chainOf g p).map (fun k => if k = g.prods.size then g'.prods.size else φ k) = chainOf g' p := by
    unfold chainOf
    split <;> simp
  have hT := compileSyms_tailsIn p.syms
  have hbody : ((bodyOf p).map (relocSym (chainOf g p) g.lists.size)).map
      (renameSym (fun k => if k = g.prods.size then g'.prods.size else φ k)
        (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size)) =
      (bodyOf p).map (relocSym (chainOf g' p) g'.lists.size) := by
    rw [Array.map_map]
    exact Array.map_congr_left fun a _ => renameSym_relocSym hch hψ'' a
  have hlist : ∀ x : Array ASym × Array ASym,
      (relocList (chainOf g' p) g'.lists.size x) =
        ((relocList (chainOf g p) g.lists.size x).1.map
          (renameSym (fun k => if k = g.prods.size then g'.prods.size else φ k)
            (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size)),
         (relocList (chainOf g p) g.lists.size x).2.map
          (renameSym (fun k => if k = g.prods.size then g'.prods.size else φ k)
            (fun l => if l < g.lists.size then ψ l else l - g.lists.size + g'.lists.size))) := by
    rintro ⟨e, sp⟩
    simp only [relocList_mk, Array.map_map, Function.comp_def]
    rw [Array.map_congr_left fun a _ => renameSym_relocSym hch hψ'' a,
      Array.map_congr_left fun a _ => renameSym_relocSym hch hψ'' a]
  have hmono : ∀ {s : ASym}, LiveSym Kp K s → LiveSym (keptProd g Kp) (keptAfter g K p) s :=
    fun h => liveSym_mono (fun _ hk => Or.inl hk) (fun _ hl => Or.inl hl) h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- prods
    intro k pr body hk hkp
    rw [addProd_prods, Array.getElem?_push] at hk
    rw [addProd_prods, Array.getElem?_push]
    split at hk
    · rename_i hkn
      cases hk
      rw [ite_eq_left (by rw [hkn]; exact ite_eq_left rfl), hbody]
      refine ⟨rfl, fun s hs => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
      exact liveSym_new a fun l r hl => hT.1 l r (hl ▸ ha)
    · rename_i hkn
      have hkp' : Kp k := by
        rcases hkp with hkp | hkp
        · exact hkp
        · exact absurd hkp hkn
      obtain ⟨hk', hlive⟩ := hI.prods k pr body hk hkp'
      have hlt : φ k < g'.prods.size := lt_of_getElem?_eq_some hk'
      rw [ite_eq_right (by rw [ite_eq_right hkn]; exact Nat.ne_of_lt hlt), ite_eq_right hkn, hk']
      refine ⟨?_, fun s hs => hmono (hlive s hs)⟩
      rw [Array.map_congr_left fun a ha => renameSym_eq_of_bounded hφ' hψ' (hI.wfProds k pr body hk a ha)]
  · -- lists
    intro l elem sep hl hK
    rw [addProd_lists] at hl
    rw [addProd_lists]
    by_cases hlm : l < g.lists.size
    · rw [Array.getElem?_append_left hlm] at hl
      have hK' : K l := by
        rcases hK with hK | ⟨h, _⟩
        · exact hK
        · omega
      obtain ⟨hl', hle, hls⟩ := hI.lists l elem sep hl hK'
      have hlt : ψ l < g'.lists.size := lt_of_getElem?_eq_some hl'
      obtain ⟨hbe, hbs⟩ := hI.wfLists l elem sep hl
      rw [ite_eq_left hlm, Array.getElem?_append_left hlt, hl',
        Array.map_congr_left fun a ha => renameSym_eq_of_bounded hφ' hψ' (hbe a ha),
        Array.map_congr_left fun a ha => renameSym_eq_of_bounded hφ' hψ' (hbs a ha)]
      exact ⟨rfl, fun s hs => hmono (hle s hs), fun s hs => hmono (hls s hs)⟩
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt hlm), Array.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨⟨e₀, sp₀⟩, h₀, he⟩ := hl
      simp only [relocList_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hmem := Array.mem_of_getElem? h₀
      rw [ite_eq_right hlm, Array.getElem?_append_right (by omega), Array.getElem?_map]
      have : l - g.lists.size + g'.lists.size - g'.lists.size = l - g.lists.size := by omega
      rw [this, h₀, Option.map_some, hlist]
      simp only [relocList_mk]
      refine ⟨trivial, fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact liveSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inl (hl ▸ ha))
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact liveSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inr (hl ▸ ha))
  · -- inj
    intro k k' hk hk' he
    rcases hk with hk | rfl <;> rcases hk' with hk' | rfl
    · rw [ite_eq_right (Nat.ne_of_lt (hI.kpBound k hk)), ite_eq_right (Nat.ne_of_lt (hI.kpBound k' hk'))] at he
      exact hI.inj k k' hk hk' he
    · rw [ite_eq_right (Nat.ne_of_lt (hI.kpBound k hk)), ite_eq_left (Eq.refl g.prods.size)] at he
      have := phi_lt hI hk
      omega
    · rw [ite_eq_left (Eq.refl g.prods.size), ite_eq_right (Nat.ne_of_lt (hI.kpBound k' hk'))] at he
      have := phi_lt hI hk'
      omega
    · rfl
  · -- presentKept
    intro k pr body hk hpres
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · exact Or.inr ‹_›
    · exact Or.inl (hI.presentKept k pr body hk hpres)
  · -- coeKept
    intro k pr body hk hc
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · exact Or.inr ‹_›
    · exact Or.inl (hI.coeKept k pr body hk hc)
  · -- toks
    intro k pr body hk ht
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      apply present_of_compile ts p (chainOf g p) g.lists
      intro t htt
      rw [compileSyms_reloc] at htt
      exact ht t htt
    · exact hI.toks k pr body hk ht
  · -- var
    intro i j
    rw [addProd_prods, addProd_prods, Array.toList_push, Array.toList_push, varOf_append, varOf_append]
    simp only [varOf_congr_g (addProd g p) g, varOf_congr_g (addProd g' p) g']
    rw [hI.var i j, varOf_single_map g ts i j p _ _ (relocSym_eq_tok_iff _ _),
      varOf_single_map g' ts i j p _ _ (relocSym_eq_tok_iff _ _), varOf_congr_g g g' ts i j [(p, bodyOf p)]]
  · -- count
    rw [addProd_count, addProd_count, hI.count]
  · -- wfProds
    intro k pr body hk s hs
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
      exact boundedSym_new a fun l r hl => hT.1 l r (hl ▸ ha)
    · exact boundedSym_addProd (hI.wfProds k pr body hk s hs)
  · -- wfLists
    intro l elem sep hl
    rw [addProd_lists] at hl
    by_cases hlm : l < g.lists.size
    · rw [Array.getElem?_append_left hlm] at hl
      obtain ⟨he, hs⟩ := hI.wfLists l elem sep hl
      exact ⟨fun s h => boundedSym_addProd (he s h), fun s h => boundedSym_addProd (hs s h)⟩
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt hlm), Array.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨⟨e₀, sp₀⟩, h₀, he⟩ := hl
      simp only [relocList_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hmem := Array.mem_of_getElem? h₀
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact boundedSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inl (hl ▸ ha))
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact boundedSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inr (hl ▸ ha))
  · -- kpBound
    intro k hk
    rw [addProd_prods, Array.size_push]
    rcases hk with hk | rfl
    · exact Nat.lt_succ_of_lt (hI.kpBound k hk)
    · exact Nat.lt_succ_self _
  · -- kBound
    intro l hl
    rw [addProd_lists, Array.size_append, Array.size_map]
    rcases hl with hl | ⟨_, h⟩
    · have := hI.kBound l hl
      omega
    · exact h

/-- The step on a production dropped from the second grammar: one not
present, not a variable's name, and (as a coercion would be present) not
a coercion. -/
theorem inv_drop {g g' : Grammar} {ts : Array String} {φ ψ : Nat → Nat} {Kp K : Nat → Prop}
    (hI : BuildInv g g' ts φ ψ Kp K) (p : Validate.Prod) (hp : present ts p = false) (hv : p.isVar = false)
    (hco : p.coercion = true → present ts p = true) : BuildInv (addProd g p) g' ts φ ψ Kp K := by
  have hT := compileSyms_tailsIn p.syms
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k pr body hk hkp
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · exact absurd (hI.kpBound k hkp) (by omega)
    · exact hI.prods k pr body hk hkp
  · intro l elem sep hl hK
    have hlm := hI.kBound l hK
    rw [addProd_lists, Array.getElem?_append_left hlm] at hl
    exact hI.lists l elem sep hl hK
  · exact hI.inj
  · intro k pr body hk hpres
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      rw [hp] at hpres
      cases hpres
    · exact hI.presentKept k pr body hk hpres
  · intro k pr body hk hc
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      have := hco hc
      rw [hp] at this
      cases this
    · exact hI.coeKept k pr body hk hc
  · intro k pr body hk ht
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      apply present_of_compile ts p (chainOf g p) g.lists
      intro t htt
      rw [compileSyms_reloc] at htt
      exact ht t htt
    · exact hI.toks k pr body hk ht
  · intro i j
    rw [addProd_prods, Array.toList_push, varOf_append]
    simp only [varOf_congr_g (addProd g p) g]
    rw [hI.var i j, varOf_single_not_var g ts i j p _ hv, Option.or_none]
  · rw [addProd_count, hI.count]
  · intro k pr body hk s hs
    rw [addProd_prods, Array.getElem?_push] at hk
    split at hk
    · cases hk
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
      exact boundedSym_new a fun l r hl => hT.1 l r (hl ▸ ha)
    · exact boundedSym_addProd (hI.wfProds k pr body hk s hs)
  · intro l elem sep hl
    rw [addProd_lists] at hl
    by_cases hlm : l < g.lists.size
    · rw [Array.getElem?_append_left hlm] at hl
      obtain ⟨he, hs⟩ := hI.wfLists l elem sep hl
      exact ⟨fun s h => boundedSym_addProd (he s h), fun s h => boundedSym_addProd (hs s h)⟩
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt hlm), Array.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨⟨e₀, sp₀⟩, h₀, he⟩ := hl
      simp only [relocList_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hmem := Array.mem_of_getElem? h₀
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact boundedSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inl (hl ▸ ha))
      · obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hs
        exact boundedSym_new a fun l r hl => hT.2 e₀ sp₀ hmem l r (Or.inr (hl ▸ ha))
  · intro k hk
    have := hI.kpBound k hk
    rw [addProd_prods, Array.size_push]
    omega
  · intro l hl
    have := hI.kBound l hl
    rw [addProd_lists, Array.size_append]
    omega

/-- The empty grammars are related. -/
theorem inv_empty (ts : Array String) :
    BuildInv { prods := #[], lists := #[] } { prods := #[], lists := #[] } ts id id (fun _ => False)
      (fun _ => False) where
  prods := by intro k pr body h; simp at h
  lists := by intro l e s h; simp at h
  inj := fun _ _ h => h.elim
  presentKept := by intro k pr body h; simp at h
  coeKept := by intro k pr body h; simp at h
  toks := by intro k pr body h; simp at h
  var := fun _ _ => rfl
  count := rfl
  wfProds := by intro k pr body h; simp at h
  wfLists := by intro l e s h; simp at h
  kpBound := fun _ h => h.elim
  kBound := fun _ h => h.elim

/-- Building over a list, keeping in the second grammar what `keep` says:
a production dropped is not present and not a variable's name, and a
coercion is present. -/
theorem inv_foldl (ts : Array String) (keep : Validate.Prod → Bool) :
    ∀ (l : List Validate.Prod), (∀ p ∈ l, keep p = false → present ts p = false ∧ p.isVar = false) →
      (∀ p ∈ l, p.coercion = true → present ts p = true) →
      ∀ (g g' : Grammar) (φ ψ : Nat → Nat) (Kp K : Nat → Prop), BuildInv g g' ts φ ψ Kp K →
        ∃ φ' ψ' Kp' K', BuildInv (l.foldl addProd g) ((l.filter keep).foldl addProd g') ts φ' ψ' Kp' K'
  | [], _, _, g, g', φ, ψ, Kp, K, hI => ⟨φ, ψ, Kp, K, hI⟩
  | p :: l, hk, hco, g, g', φ, ψ, Kp, K, hI => by
    have hk' : ∀ q ∈ l, keep q = false → present ts q = false ∧ q.isVar = false :=
      fun q hq => hk q (List.mem_cons_of_mem p hq)
    have hco' : ∀ q ∈ l, q.coercion = true → present ts q = true :=
      fun q hq => hco q (List.mem_cons_of_mem p hq)
    rw [List.foldl_cons, List.filter_cons]
    by_cases hp : keep p = true
    · rw [ite_eq_left hp, List.foldl_cons]
      exact inv_foldl ts keep l hk' hco' _ _ _ _ _ _ (inv_keep hI p)
    · rw [ite_eq_right hp]
      obtain ⟨h1, h2⟩ := hk p List.mem_cons_self (Bool.eq_false_iff.mpr hp)
      exact inv_foldl ts keep l hk' hco' _ _ _ _ _ _ (inv_drop hI p h1 h2 (hco p List.mem_cons_self))

/-- Building over a list kept whole in both grammars. -/
theorem inv_foldl_all (ts : Array String) :
    ∀ (l : List Validate.Prod) (g g' : Grammar) (φ ψ : Nat → Nat) (Kp K : Nat → Prop), BuildInv g g' ts φ ψ Kp K →
      ∃ φ' ψ' Kp' K', BuildInv (l.foldl addProd g) (l.foldl addProd g') ts φ' ψ' Kp' K'
  | [], g, g', φ, ψ, Kp, K, hI => ⟨φ, ψ, Kp, K, hI⟩
  | p :: l, g, g', φ, ψ, Kp, K, hI => by
    rw [List.foldl_cons, List.foldl_cons]
    exact inv_foldl_all ts l _ _ _ _ _ _ (inv_keep hI p)

/-- **The formula's grammar prunes the notation's with the atoms.** For a
notation whose productions name no variable (the atoms do) and whose
coercions are present (one hole, as `Validate.ofRule` makes them). -/
theorem prunes_formulaGrammar (ps as : Array Validate.Prod) (ts : Array String)
    (hvar : ∀ p ∈ ps, p.isVar = false) (hco : ∀ p ∈ ps, p.coercion = true → present ts p = true) :
    ∃ φ ψ Kp K, Prunes (Grammar.of (ps ++ as)) (formulaGrammar ps as ts) ts φ ψ Kp K := by
  obtain ⟨φ₁, ψ₁, Kp₁, K₁, h1⟩ := inv_foldl ts (present ts) ps.toList
    (fun p hp hf => ⟨hf, hvar p (Array.mem_toList_iff.mp hp)⟩)
    (fun p hp => hco p (Array.mem_toList_iff.mp hp))
    _ _ id id (fun _ => False) (fun _ => False) (inv_empty ts)
  obtain ⟨φ, ψ, Kp, K, h2⟩ := inv_foldl_all ts as.toList _ _ _ _ _ _ h1
  refine ⟨φ, ψ, Kp, K, ?_⟩
  unfold formulaGrammar Grammar.of
  rw [extend_eq_foldl, extend_eq_foldl, Array.toList_append, Array.toList_append, Array.toList_filter,
    List.foldl_append, List.foldl_append]
  exact h2.toPrunes.withPairs

/-- A reading in the notation's grammar with the atoms is one in the
formula's grammar. -/
theorem Exp.prune_formulaGrammar {A : SortAlgebra} (ps as : Array Validate.Prod) (ts : Array String)
    (hvar : ∀ p ∈ ps, p.isVar = false) (hco : ∀ p ∈ ps, p.coercion = true → present ts p = true)
    {s : String} {prec i j : Nat} {r : Reading} {σ : String}
    (h : Exp A (Grammar.of (ps ++ as)) ts s prec none (Grammar.of (ps ++ as)).chain0 i j r σ) :
    Exp A (formulaGrammar ps as ts) ts s prec none (formulaGrammar ps as ts).chain0 i j r σ := by
  obtain ⟨φ, ψ, Kp, K, hP⟩ := prunes_formulaGrammar ps as ts hvar hco
  exact Exp.prune hP h

/-- **A formula the validator accepts reads only as its part in the
notation's grammar.** The validator reads in the formula's grammar, of the
notation's productions `ps` and the formula's atoms; every reading in
`Grammar.of (ps ++ atoms)`, well typed as the part, denotes it. -/
theorem Validator.accepts_readsOnly_unpruned {Part : Type} (V : Validator Part) {t : List Char} {q : Part}
    (ps as : Array Validate.Prod) (hg : V.grammar q = formulaGrammar ps as (Validator.tokens t))
    (hvar : ∀ p ∈ ps, p.isVar = false)
    (hco : ∀ p ∈ ps, p.coercion = true → present (Validator.tokens t) p = true)
    (h : V.Accepts t q) :
    ∀ rd σ, Exp V.A (Grammar.of (ps ++ as)) (Validator.tokens t) (V.sort q) 0 none (Grammar.of (ps ++ as)).chain0 0
        (Validator.tokens t).size rd σ →
      V.typed q rd = true → V.denotes q rd = true := by
  intro rd σ hexp hty
  have := Exp.prune_formulaGrammar ps as (Validator.tokens t) hvar hco hexp
  rw [← hg] at this
  exact (V.accepts_readsPart h).only rd ⟨σ, this⟩ hty

/-! ## The notation's grammar with the atoms

`Grammar.of (ps ++ atoms)` is the notation's grammar extended with the
atoms, as the renderer's documentation says (`Grammar.extend`), when `ps`
are the notation's productions. -/

theorem extend_prods_fst (g : Grammar) : ∀ (l : List Validate.Prod),
    (l.foldl addProd g).prods.toList.map (·.1) = g.prods.toList.map (·.1) ++ l
  | [] => by simp
  | p :: l => by
    rw [List.foldl_cons, extend_prods_fst (addProd g p) l, addProd_prods, Array.toList_push]
    simp [List.append_assoc]

/-- The productions of a grammar built from productions are those. -/
theorem of_prods_fst (ps : Array Validate.Prod) : (Grammar.of ps).prods.map (·.1) = ps := by
  apply Array.ext'
  unfold Grammar.of
  rw [Array.toList_map, extend_eq_foldl]
  show (List.foldl addProd _ _).prods.toList.map (·.1) = _
  rw [extend_prods_fst]
  simp

/-- A grammar extended is the grammar of its productions and the new ones. -/
theorem of_append (ps as : Array Validate.Prod) : Grammar.of (ps ++ as) = (Grammar.of ps).extend as := by
  unfold Grammar.of
  rw [extend_eq_foldl, extend_eq_foldl, extend_eq_foldl, Array.toList_append, List.foldl_append]
  exact (withPairs_foldl _ _ _).symm

end SpliceModel
