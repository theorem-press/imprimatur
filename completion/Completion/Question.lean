/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.Valid

/-!
# What a text may say, and what it says

A text, a formula or a whole block, has some readings. The check passes when exactly one
of them says anything, and the least that this one says is the statement. Then the text
*fixes* the statement (`Fixes`), and `passes_fixes` proves it: whoever reads the text by the
published grammar and the rules of `Rules.lean`, and supposes no more than they must, has
the statement and nothing else.
-/

namespace Completion

variable {T : Table}

/-- A reading, and the statement that it is compared with: for a block, the statement with
its variables in the order that the reading has them, if they can be put so. -/
structure Ask where
  /-- the reading -/
  says : Reading
  /-- the statement -/
  stmt : Option Term
deriving Inhabited

/-- What is asked of a text. -/
structure Question where
  /-- the variables in scope, with their types; a block has none -/
  scope : Scope := []
  /-- its type; of a block, that of propositions -/
  type : Option Term := some .sort
  /-- its readings, each with the statement -/
  asks : List Ask
  /-- for a row of a definition, whether the statement is without its assumption that no row
  above applies, which the page says by the order of the rows -/
  below : Bool := false
deriving Inhabited

/-- Whether anything completes a reading, as far as the search can tell. -/
def Question.live (T : Table) (q : Question) (a : Ask) : Bool :=
  match completions T q.scope a.says q.type with | some [] => false | _ => true

/-- The one reading that says anything, if there is one and no other. -/
def Question.alone (T : Table) (q : Question) : Option Ask :=
  match q.asks.filter (q.live T) with
  | [a] => some a
  | _ => none

/-- Whether the types in scope, and the text's own, are closed and have no hole. -/
def Question.plain (q : Question) : Bool :=
  (q.type.all fun τ => τ.top == 0) && q.scope.all fun (_, t) => t.top == 0 && t.closed

/-- **The check**: one reading says something, and that is the statement. -/
def Question.passes (T : Table) (q : Question) : Bool :=
  q.plain && match q.alone T with
    | some ⟨r, some s⟩ => Completion.passes T q.scope r s q.type
    | _ => false

/-! ## What that shows -/

/-- The rules at the equality of a table: conversion, which the table has if it is sane. -/
def ReadsBy (T : Table) (σ : Nat → Term) (Γ : Scope) (r : Reading) (B : Option Term) (t : Term) (C : List Site) : Prop :=
  ∃ hS : T.Sane, Reads (conversion hS) σ Γ r B t C

/-- The term `t` completes the reading `r`, with the conversions `C`: the rules allow it, for
some filling of the holes. -/
def Question.Says (T : Table) (q : Question) (r : Reading) (t : Term) (C : List Site) : Prop :=
  ∃ σ, Closed σ ∧ ReadsBy T σ q.scope r q.type t C

/-- The term `t` is the statement `s`: what the page shows is the same, and what it hides is
the same once abbreviations are unfolded (`same`). -/
def Is (T : Table) (t s : Term) : Prop := ∃ asg u, t = fill asg depth u ∧ same T asg 10000 false u s = true

/-- Two completions are equal: they are convertible, for some filling of what is left open. -/
def Alike (T : Table) (t' t : Term) : Prop := ∃ σ, Closed σ ∧ Conv' T t' (t.sub σ)

/-- The term `t` is the least that the reading `r` says: it completes it; any other completion
has every conversion of it; and one that has no more is the same. -/
def Question.Least (T : Table) (q : Question) (r : Reading) (t : Term) (C : List Site) : Prop :=
  q.Says T r t C ∧ ∀ t' C', q.Says T r t' C' → Among C C' ∧ (Among C' C → Alike T t' t)

/-- A reading says nothing: no term completes it. -/
def Question.Silent (T : Table) (q : Question) (r : Reading) : Prop := ∀ t C, ¬ q.Says T r t C

/-- **The text fixes the statement.** One of its readings says something, and the least that
it says is the statement. Its other readings say nothing. -/
def Question.Fixes (T : Table) (q : Question) : Prop :=
  ∃ a ∈ q.asks, ∃ s t C, a.stmt = some s ∧ q.Least T a.says t C ∧ Is T t s ∧
    ∀ a' ∈ q.asks, a' ≠ a → q.Silent T a'.says

/-- The question of a formula: the types of its variables, its own type, its readings, and
the statement. -/
def Question.of (Γ : Scope) (B : Option Term) (qs : List Reading) (s : Term) : Question :=
  { scope := Γ, type := B, asks := qs.map fun q => ⟨q, some s⟩ }

theorem Question.plain_ok {q : Question} (h : q.plain = true) : Plain q.scope q.type := by
  unfold Question.plain at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨fun x t hm => h.2 (x, t) hm, fun t ht => ?_⟩
  have := h.1
  rw [ht] at this
  simpa using this

theorem Among.trans {A B C : List Site} (h : Among A B) (h' : Among B C) : Among A C :=
  fun s => Nat.le_trans (h s) (h' s)

/-- **Where the check passes, the text fixes the statement.** -/
theorem Question.passes_fixes (hS : T.Sane) (hT : T.Clean) {q : Question} (h : q.passes T = true) : q.Fixes T := by
  unfold Question.passes at h
  rw [Bool.and_eq_true] at h
  have hp := q.plain_ok h.1
  have h := h.2
  split at h
  · next r s ha =>
    unfold Question.alone at ha
    split at ha
    · next a hf =>
      cases ha
      have mem : ∀ a', a' ∈ q.asks.filter (q.live T) ↔ a' = ⟨r, some s⟩ := fun a' => by rw [hf]; simp
      obtain ⟨w, _, his, ⟨σ, C, hσ, hr, hC, hC'⟩, _, hl⟩ := page_determines hS hT hp h
      refine ⟨⟨r, some s⟩, (List.mem_filter.mp ((mem _).mpr rfl)).1, s, _, C, rfl, ⟨⟨σ, hσ, hS, hr⟩, ?_⟩, ⟨w.asg, w.term, rfl, his⟩, ?_⟩
      · rintro t' C₁ ⟨σ₁, hσ₁, _, hr₁⟩
        obtain ⟨h1, h2⟩ := hl σ₁ t' C₁ hσ₁ hr₁
        exact ⟨hC.trans h1, fun h3 => h2 (h3.trans hC)⟩
      · rintro a' ha' hne t' C₁ ⟨σ₁, hσ₁, _, hr₁⟩
        refine refused hT hp ?_ ⟨σ₁, t', C₁, hσ₁, hr₁⟩
        have hd : q.live T a' = false := by
          cases hv : q.live T a' with
          | false => rfl
          | true => exact absurd ((mem a').mp (List.mem_filter.mpr ⟨ha', hv⟩)) hne
        unfold Question.live at hd
        split at hd
        · next hc => exact hc
        · cases hd
    · cases ha
  · cases h

/-- **One text, one statement:** what Pollack asks of a printer. If the same readings, in the
same scope and at the same type, fix `s`, and fix `s'`, then the two are alike: each is the
least that the text says. -/
theorem Question.one_statement {Γ : Scope} {B : Option Term} {qs : List Reading} {s s' : Term}
    (h : (Question.of Γ B qs s).Fixes T) (h' : (Question.of Γ B qs s').Fixes T) :
    ∃ t t', Is T t s ∧ Is T t' s' ∧ Alike T t' t := by
  obtain ⟨a, ha, s₁, t, C, hs, ⟨hsay, hl⟩, his, hno⟩ := h
  obtain ⟨a', ha', s₂, t', C', hs', ⟨hsay', hl'⟩, his', _⟩ := h'
  unfold Question.of at ha ha'
  simp only [List.mem_map] at ha ha'
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨r', hr', rfl⟩ := ha'
  cases hs
  cases hs'
  by_cases e : r' = r
  · subst e
    exact ⟨t, t', his, his', (hl t' C' hsay').2 (hl' t C hsay).1⟩
  · exact absurd hsay' (hno ⟨r', some s⟩ (List.mem_map.mpr ⟨r', hr', rfl⟩) (fun h => e (by cases h; rfl)) t' C')

end Completion
