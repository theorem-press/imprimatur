/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpliceModel.ReadBack

/-!
# What a hole reads closes the brackets it opens

The parser looks for the end of what a hole reads only where every bracket
the grammar balances is closed again (`Imprimatur.Validate.balancedEnds`).
No reading is lost by that: where every body closes a bracket as it opens
it, so does every span that reads (`Reads.balanced`), and `balancedEnds`
finds the end of every such span (`mem_balancedEnds`).
-/

namespace SpliceModel

open Imprimatur.Validate

/-- The depth of a bracket after `n` tokens of the text from `i`. -/
def spanDepth (o c : String) (ts : Array String) : Nat → Nat → Nat → Option Nat
  | 0, _, d => some d
  | n + 1, i, d => (depthStep o c (ts.getD i "") d).bind (spanDepth o c ts n (i + 1))

/-- `ts[i:j]` closes every bracket `o` it opens, and no other, from any depth. -/
def Balanced (o c : String) (ts : Array String) (i j : Nat) : Prop :=
  ∀ d, spanDepth o c ts (j - i) i d = some d

/-- Every span balances every bracket the grammar does. -/
def BalancedIn (g : Grammar) (ts : Array String) (i j : Nat) : Prop :=
  ∀ oc ∈ g.pairs, Balanced oc.1 oc.2 ts i j

/-- The brackets a grammar says it balances, it does. -/
abbrev PairsWF (g : Grammar) : Prop := ∀ oc ∈ g.pairs, g.balances oc = true

theorem pairsWF_spec {g : Grammar} (h : pairsWF g = true) : PairsWF g :=
  fun oc hoc => List.all_eq_true.mp h oc hoc

theorem depthStep_add {o c t : String} {d d' : Nat} (k : Nat) (h : depthStep o c t d = some d') :
    depthStep o c t (d + k) = some (d' + k) := by
  unfold depthStep at h ⊢
  split at h
  · rename_i ho
    simp only [Option.some.injEq] at h
    simp only [ho, ↓reduceIte, Option.some.injEq]; omega
  · rename_i ho
    simp only [ho]
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i hd
        simp only [beq_iff_eq] at hd
        simp only [Option.some.injEq] at h
        have : ¬ (d + k = 0) := by omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, this, Option.some.injEq]; omega
    · rename_i hc
      simp only [Option.some.injEq] at h
      simp only [hc, Bool.false_eq_true, ↓reduceIte, h]

theorem bodyDepth_add {o c : String} (k : Nat) : ∀ (l : List ASym) {d d' : Nat},
    bodyDepth o c l d = some d' → bodyDepth o c l (d + k) = some (d' + k)
  | [], d, d', h => by simp only [bodyDepth, Option.some.injEq] at h ⊢; omega
  | .tok t :: l, d, d', h => by
    simp only [bodyDepth, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨e, he, h⟩ := h
    exact ⟨e + k, depthStep_add k he, bodyDepth_add k l h⟩
  | .hole .. :: l, d, d', h => by simp only [bodyDepth] at h ⊢; exact bodyDepth_add k l h
  | .var :: l, d, d', h => by simp only [bodyDepth] at h ⊢; exact bodyDepth_add k l h
  | .tail .. :: l, d, d', h => by simp only [bodyDepth] at h ⊢; exact bodyDepth_add k l h

/-- A body balanced from no depth is balanced from any. -/
theorem bodyDepth_any {o c : String} {l : List ASym} (h : bodyDepth o c l 0 = some 0) (d : Nat) :
    bodyDepth o c l d = some d := by
  have := bodyDepth_add d l h
  simpa using this

theorem bodyDepth_append {o c : String} : ∀ (l l' : List ASym) (d : Nat),
    bodyDepth o c (l ++ l') d = (bodyDepth o c l d).bind (bodyDepth o c l')
  | [], l', d => rfl
  | .tok t :: l, l', d => by
    simp only [List.cons_append, bodyDepth, Option.bind_assoc]
    congr 1; funext e; exact bodyDepth_append l l' e
  | .hole .. :: l, l', d => by simp only [List.cons_append, bodyDepth]; exact bodyDepth_append l l' d
  | .var :: l, l', d => by simp only [List.cons_append, bodyDepth]; exact bodyDepth_append l l' d
  | .tail .. :: l, l', d => by simp only [List.cons_append, bodyDepth]; exact bodyDepth_append l l' d

section
variable {o c : String} {ts : Array String}

theorem spanDepth_add : ∀ (a b i d : Nat),
    spanDepth o c ts (a + b) i d = (spanDepth o c ts a i d).bind (spanDepth o c ts b (i + a))
  | 0, b, i, d => by simp [spanDepth]
  | a + 1, b, i, d => by
    rw [Nat.add_right_comm]
    simp only [spanDepth, Option.bind_assoc]
    congr 1; funext e
    rw [spanDepth_add a b (i + 1) e, Nat.add_right_comm i 1 a, Nat.add_assoc i a 1]

/-- A balanced span, then more. -/
theorem Balanced.then {i m j : Nat} (h : Balanced o c ts i m) (him : i ≤ m) (hmj : m ≤ j) (d : Nat) :
    spanDepth o c ts (j - i) i d = spanDepth o c ts (j - m) m d := by
  have : j - i = (m - i) + (j - m) := by omega
  rw [this, spanDepth_add, h d, Option.bind_some]
  congr 1; omega

theorem spanDepth_cons {i j : Nat} {t : String} (hij : i < j) (ht : ts[i]? = some t) (d : Nat) :
    spanDepth o c ts (j - i) i d = (depthStep o c t d).bind (spanDepth o c ts (j - (i + 1)) (i + 1)) := by
  have : j - i = (j - (i + 1)) + 1 := by omega
  rw [this]
  simp only [spanDepth, Array.getD_eq_getD_getElem?, ht, Option.getD_some]

/-- A balanced span inside a bracket and what closes it. -/
theorem Balanced.enclose {i j : Nat} {t t' : String} (h3 : 3 ≤ j - i) (ht : ts[i]? = some t)
    (ht' : ts[j - 1]? = some t') (h : Balanced o c ts (i + 1) (j - 1))
    (hs : ∀ d, (depthStep o c t d).bind (depthStep o c t') = some d) : Balanced o c ts i j := by
  intro d
  rw [spanDepth_cons (by omega) ht]
  have : ∀ e, spanDepth o c ts (j - (i + 1)) (i + 1) e = depthStep o c t' e := by
    intro e
    rw [h.then (by omega) (by omega), spanDepth_cons (by omega) ht']
    have : j - (j - 1 + 1) = 0 := by omega
    rw [this]
    cases depthStep o c t' e <;> rfl
  rw [← hs d]
  congr 1; funext e; exact this e

end

/-- The parentheses and the group that do not print balance each bracket. -/
theorem brackets_step {oc : String × String} (h : brackets.contains oc = true) (d : Nat) :
    (depthStep oc.1 oc.2 "(" d).bind (depthStep oc.1 oc.2 ")") = some d ∧
    (depthStep oc.1 oc.2 "{" d).bind (depthStep oc.1 oc.2 "}") = some d := by
  simp only [brackets, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl <;> simp [depthStep]

section
variable {A : SortAlgebra} {g : Grammar} {ts : Array String}

theorem balances_prod {oc : String × String} (h : g.balances oc = true) {k : Nat} {pr body}
    (hk : g.prods[k]? = some (pr, body)) (d : Nat) : bodyDepth oc.1 oc.2 body.toList d = some d := by
  simp only [Grammar.balances, Bool.and_eq_true] at h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hk
  have := Array.all_eq_true_iff_forall_mem.mp h.1.2 _ (hget ▸ Array.getElem_mem hlt)
  exact bodyDepth_any (by simpa using this) d

theorem balances_list {oc : String × String} (h : g.balances oc = true) {l : Nat} {elem sep}
    (hl : g.lists[l]? = some (elem, sep)) (d : Nat) : bodyDepth oc.1 oc.2 (sep ++ elem).toList d = some d := by
  simp only [Grammar.balances, Bool.and_eq_true] at h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hl
  have := Array.all_eq_true_iff_forall_mem.mp h.2 _ (hget ▸ Array.getElem_mem hlt)
  exact bodyDepth_any (by simpa using this) d

/-- A span whose tokens are a body's has the body's depth. -/
theorem spanDepth_toks {o c : String} : ∀ (l : List ASym) (i d : Nat),
    (∀ n (_ : n < l.length), l[n]? = some (ASym.tok (ts.getD (i + n) ""))) →
      spanDepth o c ts l.length i d = bodyDepth o c l d
  | [], i, d, _ => rfl
  | s :: l, i, d, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
    subst h0
    simp only [List.length_cons, spanDepth, bodyDepth]
    congr 1; funext e
    refine spanDepth_toks l (i + 1) e fun n hn => ?_
    have := h (n + 1) (by simp; omega)
    rw [List.getElem?_cons_succ] at this
    rw [this]
    congr 3; omega

/-- A bound variable's name is balanced: it is a production's. -/
theorem varOf_balanced {o c : String} {i j : Nat} {v : Reading} :
    ∀ (l : List (Imprimatur.Validate.Prod × Array ASym)),
      (∀ x ∈ l, ∀ d, bodyDepth o c x.2.toList d = some d) → varOf g ts i j l = some v → Balanced o c ts i j
  | [], _, h => by simp [varOf] at h
  | (pr, body) :: rest, hl, h => by
    simp only [varOf] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
      intro d
      have := spanDepth_toks (o := o) (c := c) (ts := ts) body.toList i d fun n hn => by
        rw [Array.getElem?_toList]; exact hc.2 n (by simpa using hn)
      rw [hl _ List.mem_cons_self d, Array.length_toList, hc.1.2] at this
      exact this
    · exact varOf_balanced rest (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h

theorem VarReads.balanced {oc : String × String} (hb : g.balances oc = true) {i j : Nat} {v : Reading}
    (h : VarReads g ts i j v) : Balanced oc.1 oc.2 ts i j :=
  varOf_balanced (o := oc.1) (c := oc.2) g.prods.toList (fun x hx d => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    rw [Array.getElem?_toList] at hk
    exact balances_prod hb hk d) h

/-- What a question's span is, of one bracket: an expression and a list's
rest are balanced, and a body's rest is as deep as its own tokens. -/
def BalancedQ (o c : String) (ts : Array String) : Question → Prop
  | .expr _ _ _ _ i j => Balanced o c ts i j
  | .body body pos _ i j => ∀ d, spanDepth o c ts (j - i) i d = bodyDepth o c (body.toList.drop pos) d
  | .rest _ _ _ i j => Balanced o c ts i j

theorem drop_of_getElem? {body : Array ASym} {pos : Nat} {s : ASym} (h : body[pos]? = some s) :
    body.toList.drop pos = s :: body.toList.drop (pos + 1) := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons (by simpa using hlt)]
  simp

/-- **What reads is balanced**, in each bracket the grammar balances. -/
theorem Reads.balancedQ {free : Bool} {oc : String × String} (hb : g.balances oc = true)
    {q : Question} {a : Answer} (h : Reads A g ts free q a) : BalancedQ oc.1 oc.2 ts q := by
  have hin : brackets.contains oc = true := by
    simp only [Grammar.balances, Bool.and_eq_true] at hb; exact hb.1.1
  induction h with
  | prod hk _ _ _ _ _ _ _ _ ih =>
    intro d
    rw [ih d, List.drop_zero, balances_prod hb hk]
  | coe _ _ _ _ _ _ _ _ ih => exact ih
  | paren h3 h1 h2 _ ih => exact Balanced.enclose h3 h1 h2 ih fun d => (brackets_step hin d).1
  | group h3 h1 h2 _ ih => exact Balanced.enclose h3 h1 h2 ih fun d => (brackets_step hin d).2
  | done hend =>
    intro d
    rw [Nat.sub_self, hend, List.drop_of_length_le (by simp)]
    rfl
  | tok hb' hij hts _ ih =>
    intro d
    rw [spanDepth_cons hij hts, drop_of_getElem? hb']
    simp only [bodyDepth]
    congr 1; funext e; exact ih e
  | hole hb' hlt hle _ _ ih₁ ih₂ =>
    intro d
    rw [ih₁.then (Nat.le_of_lt hlt) hle, drop_of_getElem? hb']
    exact ih₂ d
  | var hb' hlt hle hv _ ih =>
    intro d
    rw [(hv.balanced hb).then (Nat.le_of_lt hlt) hle, drop_of_getElem? hb']
    exact ih d
  | tail hb' hle hle' _ _ ih₁ ih₂ =>
    intro d
    rw [ih₁.then hle hle', drop_of_getElem? hb']
    exact ih₂ d
  | nil => intro d; rw [Nat.sub_self]; rfl
  | more hl _ _ ih =>
    intro d
    rw [ih d, List.drop_zero, Array.toList_append, bodyDepth_append, balances_list hb hl]
    rfl

end

/-! ## Finding the ends -/

theorem mem_depthsStep {t : String} : ∀ {ps ps' : List (String × String × Nat)}, depthsStep t ps = some ps' →
    ∀ x' ∈ ps', ∃ d, (x'.1, x'.2.1, d) ∈ ps ∧ depthStep x'.1 x'.2.1 t d = some x'.2.2
  | [], ps', h => by simp only [depthsStep, Option.some.injEq] at h; subst h; simp
  | (o, c, d) :: ps, ps', h => by
    simp only [depthsStep] at h
    split at h
    · rename_i d' ps'' hd hps
      simp only [Option.some.injEq] at h; subst h
      intro x' hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨d, List.mem_cons_self, hd⟩
      · obtain ⟨e, he, hs⟩ := mem_depthsStep hps x' hx'
        exact ⟨e, List.mem_cons_of_mem _ he, hs⟩
    · cases h

theorem depthsStep_isSome {t : String} : ∀ {ps : List (String × String × Nat)},
    (∀ x ∈ ps, (depthStep x.1 x.2.1 t x.2.2).isSome) → ∃ ps', depthsStep t ps = some ps'
  | [], _ => ⟨[], rfl⟩
  | (o, c, d) :: ps, h => by
    obtain ⟨d', hd⟩ := Option.isSome_iff_exists.mp (h _ List.mem_cons_self)
    obtain ⟨ps', hps⟩ := depthsStep_isSome fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨(o, c, d') :: ps', by simp only at hd; simp only [depthsStep, hd, hps]⟩

/-- An end where every bracket is closed again is found. -/
theorem mem_balancedEnds {ts : Array String} : ∀ (n : Nat) (ps : List (String × String × Nat)) (i m : Nat),
    i ≤ m → m ≤ i + n → (∀ x ∈ ps, spanDepth x.1 x.2.1 ts (m - i) i x.2.2 = some 0) → m ∈ balancedEnds ts n ps i
  | n, ps, i, m, him, hmn, h => by
    rcases Nat.eq_or_lt_of_le him with rfl | hlt
    · have hall : ps.all (·.2.2 == 0) = true := List.all_eq_true.mpr fun x hx => by
        have := h x hx
        rw [Nat.sub_self] at this
        simpa [spanDepth] using this
      cases n <;> simp [balancedEnds, hall]
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hstep : ∀ x ∈ ps, (depthStep x.1 x.2.1 (ts.getD i "") x.2.2).bind
          (spanDepth x.1 x.2.1 ts (m - (i + 1)) (i + 1)) = some 0 := fun x hx => by
        have := h x hx
        rw [show m - i = (m - (i + 1)) + 1 by omega] at this
        exact this
      obtain ⟨ps', hps⟩ := depthsStep_isSome (t := ts.getD i "") (ps := ps) fun x hx => by
        obtain ⟨e, he, _⟩ := Option.bind_eq_some_iff.mp (hstep x hx)
        rw [he]; rfl
      have hrec := mem_balancedEnds (ts := ts) n ps' (i + 1) m (by omega) (by omega) fun x' hx' => by
        obtain ⟨d, hd, hs⟩ := mem_depthsStep hps x' hx'
        have := hstep _ hd
        simp only [hs, Option.bind_some] at this
        exact this
      simp only [balancedEnds, hps]
      split
      · exact List.mem_cons_of_mem _ hrec
      · exact hrec

end SpliceModel
