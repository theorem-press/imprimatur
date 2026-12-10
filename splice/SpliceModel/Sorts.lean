/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ImprimaturBundle.ReadBack

/-!
# The laws of Lean's algebra of sorts

docs/notation-types.md, property 3, and docs/coercion-chains.md, phase B3:
the laws `extract/test/ExtractTest/SortLaws.lean` tests of `STerm`, the
algebra of sorts the extractor reads formulas back with (DESIGN §18.3),
proved of the structural functions in `Imprimatur.ReadBack`.

A sort cut at a depth has every part at that depth replaced by the unknown
sort `*` (`trunc`); a sort is *below* another when it is that sort with
some parts replaced by `*` (`Below`). The cut is below the sort, no deeper
than asked, and the sort itself within its depth; and compatibility is
monotone under the order: a sort compatible with another stays so when
either is cut, since `*` is compatible with every sort. What the tests
cover and these theorems do not: that a sort parses back from its text,
and the laws of `bind` and `expected`, which pass through text.
-/

namespace SpliceModel.Sorts

open Imprimatur.Validate

/-- A sort's depth: atoms at zero, parts one deeper. -/
def depth : STerm → Nat
  | .atom _ => 0
  | .arrow a b => 1 + max (depth a) (depth b)
  | .app _ as => 1 + depthList as
where
  /-- The greatest depth of sorts. -/
  depthList : List STerm → Nat
    | [] => 0
    | t :: ts => max (depth t) (depthList ts)

/-- A sort cut at depth `d`: every part at that depth is `*`. -/
def trunc (d : Nat) : STerm → STerm
  | .atom a => .atom a
  | .arrow a b => match d with
    | 0 => .atom "*"
    | d + 1 => .arrow (trunc d a) (trunc d b)
  | .app h as => match d with
    | 0 => .atom "*"
    | d + 1 => .app h (truncList d as)
where
  /-- Sorts cut at a depth. -/
  truncList (d : Nat) : List STerm → List STerm
    | [] => []
    | t :: ts => trunc d t :: truncList d ts

mutual
/-- `Below s' s`: `s'` is `s` with some parts replaced by `*`. -/
inductive Below : STerm → STerm → Prop
  /-- The unknown sort is below every sort. -/
  | star (t : STerm) : Below (.atom "*") t
  /-- An atom is below itself. -/
  | atom (a : String) : Below (.atom a) (.atom a)
  /-- A function sort is below one whose parts it is below. -/
  | arrow {a b c d : STerm} : Below a c → Below b d → Below (.arrow a b) (.arrow c d)
  /-- An applied type is below one of the same head whose arguments it is below. -/
  | app (h : String) {as bs : List STerm} : BelowList as bs → Below (.app h as) (.app h bs)
/-- Sorts below sorts, pairwise. -/
inductive BelowList : List STerm → List STerm → Prop
  /-- No sorts are below none. -/
  | nil : BelowList [] []
  /-- A sort below a sort, then sorts below sorts. -/
  | cons {a b : STerm} {as bs : List STerm} : Below a b → BelowList as bs → BelowList (a :: as) (b :: bs)
end

/-! ## The two truncation laws -/

mutual
/-- The cut is no deeper than asked. -/
theorem depth_trunc_le : ∀ (d : Nat) (t : STerm), depth (trunc d t) ≤ d
  | _, .atom _ => by simp [trunc, depth]
  | 0, .arrow _ _ => by simp [trunc, depth]
  | d + 1, .arrow a b => by
    have := depth_trunc_le d a
    have := depth_trunc_le d b
    simp only [trunc, depth]
    omega
  | 0, .app _ _ => by simp [trunc, depth]
  | d + 1, .app h as => by
    have := depthList_truncList_le d as
    simp only [trunc, depth]
    omega
/-- The cuts are no deeper than asked. -/
theorem depthList_truncList_le : ∀ (d : Nat) (ts : List STerm), depth.depthList (trunc.truncList d ts) ≤ d
  | _, [] => by simp [trunc.truncList, depth.depthList]
  | d, t :: ts => by
    have := depth_trunc_le d t
    have := depthList_truncList_le d ts
    simp only [trunc.truncList, depth.depthList]
    omega
end

mutual
/-- A sort within its depth is its own cut. -/
theorem trunc_of_depth_le : ∀ (d : Nat) (t : STerm), depth t ≤ d → trunc d t = t
  | _, .atom _, _ => by simp [trunc]
  | 0, .arrow _ _, h => by simp [depth] at h
  | d + 1, .arrow a b, h => by
    simp only [depth] at h
    simp only [trunc]
    rw [trunc_of_depth_le d a (by omega), trunc_of_depth_le d b (by omega)]
  | 0, .app _ _, h => by simp [depth] at h
  | d + 1, .app _ as, h => by
    simp only [depth] at h
    simp only [trunc]
    rw [truncList_of_depthList_le d as (by omega)]
/-- Sorts within their depth are their own cuts. -/
theorem truncList_of_depthList_le : ∀ (d : Nat) (ts : List STerm),
    depth.depthList ts ≤ d → trunc.truncList d ts = ts
  | _, [], _ => by simp [trunc.truncList]
  | d, t :: ts, h => by
    simp only [depth.depthList] at h
    simp only [trunc.truncList]
    rw [trunc_of_depth_le d t (by omega), truncList_of_depthList_le d ts (by omega)]
end

/-! ## The cut is below the sort -/

mutual
/-- The cut is below the sort. -/
theorem below_trunc : ∀ (d : Nat) (t : STerm), Below (trunc d t) t
  | _, .atom a => by simp only [trunc]; exact .atom a
  | 0, .arrow _ _ => by simp only [trunc]; exact .star _
  | d + 1, .arrow a b => by simp only [trunc]; exact .arrow (below_trunc d a) (below_trunc d b)
  | 0, .app _ _ => by simp only [trunc]; exact .star _
  | d + 1, .app h as => by simp only [trunc]; exact .app h (belowList_truncList d as)
/-- The cuts are below the sorts. -/
theorem belowList_truncList : ∀ (d : Nat) (ts : List STerm), BelowList (trunc.truncList d ts) ts
  | _, [] => by simp only [trunc.truncList]; exact .nil
  | d, t :: ts => by simp only [trunc.truncList]; exact .cons (below_trunc d t) (belowList_truncList d ts)
end

/-! ## Compatibility is monotone under the order -/

/-- Sorts below sorts are as many. -/
theorem BelowList.length_eq : ∀ {as bs : List STerm}, BelowList as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [BelowList.length_eq h]

/-! `compat` by clause, with the datum sort `!` settled: what `simp` cannot
unfold while an atom is a variable. -/

/-- A function sort against an atom: the atom is unknown, and not the datum sort. -/
theorem compat_arrow_atom (a b : STerm) (c : String) :
    STerm.compat (.arrow a b) (.atom c) = (c != "!" && STerm.unknown c) := by
  by_cases hc : c = "!"
  · subst hc; simp [STerm.compat, STerm.datum]
  · have hne : (c != "!") = true := bne_iff_ne.mpr hc
    simp [STerm.compat, hne]

/-- An atom against a function sort: the atom is unknown, and not the datum sort. -/
theorem compat_atom_arrow (a : String) (c d : STerm) :
    STerm.compat (.atom a) (.arrow c d) = (a != "!" && STerm.unknown a) := by
  by_cases ha : a = "!"
  · subst ha; simp [STerm.compat, STerm.datum]
  · have hne : (a != "!") = true := bne_iff_ne.mpr ha
    simp [STerm.compat, hne]

/-- An applied type against an atom: the datum sort, an unknown, or the head. -/
theorem compat_app_atom (h : String) (as : List STerm) (c : String) :
    STerm.compat (.app h as) (.atom c) = (c == "!" || STerm.unknown c || h == c) := by
  by_cases hc : c = "!"
  · subst hc; simp [STerm.compat, STerm.datum]
  · have hne : (c == "!") = false := beq_eq_false_iff_ne.mpr hc
    simp [STerm.compat, hne]

/-- An atom against an applied type: the datum sort, an unknown, or the head. -/
theorem compat_atom_app (a h : String) (as : List STerm) :
    STerm.compat (.atom a) (.app h as) = (a == "!" || STerm.unknown a || a == h) := by
  by_cases ha : a = "!"
  · subst ha; simp [STerm.compat, STerm.datum]
  · have hne : (a == "!") = false := beq_eq_false_iff_ne.mpr ha
    simp [STerm.compat, hne]

/-- Function sorts, part by part. -/
theorem compat_arrow_arrow (a b c d : STerm) :
    STerm.compat (.arrow a b) (.arrow c d) = (STerm.compat a c && STerm.compat b d) := by
  simp [STerm.compat]

/-- Applied types: the same head, and the arguments. -/
theorem compat_app_app (h : String) (as : List STerm) (h' : String) (bs : List STerm) :
    STerm.compat (.app h as) (.app h' bs) = (h == h' && STerm.compatList as bs) := by
  simp [STerm.compat]

/-- A function sort is never an applied type. -/
theorem compat_arrow_app (a b : STerm) (h : String) (bs : List STerm) :
    STerm.compat (.arrow a b) (.app h bs) = false := by
  simp [STerm.compat]

/-- An applied type is never a function sort. -/
theorem compat_app_arrow (h : String) (as : List STerm) (c d : STerm) :
    STerm.compat (.app h as) (.arrow c d) = false := by
  simp [STerm.compat]

/-- The unknown sort is compatible with every sort. -/
theorem compat_star_left (e : STerm) : STerm.compat (.atom "*") e = true := by
  cases e with
  | atom b =>
    by_cases hb : b = "!"
    · subst hb; simp [STerm.compat, STerm.datum, STerm.univ]
    · simp [STerm.compat, STerm.unknown]
  | arrow a b => simp [compat_atom_arrow, STerm.unknown]
  | app h as => simp [compat_atom_app, STerm.unknown]

/-- Every sort is compatible with the unknown sort. -/
theorem compat_star_right (s : STerm) : STerm.compat s (.atom "*") = true := by
  cases s with
  | atom a =>
    by_cases ha : a = "!"
    · subst ha; simp [STerm.compat, STerm.datum, STerm.univ]
    · simp [STerm.compat, STerm.unknown]
  | arrow a b => simp [compat_arrow_atom, STerm.unknown]
  | app h as => simp [compat_app_atom, STerm.unknown]

mutual
/-- A sort compatible with another stays so when it is cut. -/
theorem compat_of_below_left : ∀ {s' s e : STerm}, Below s' s → STerm.compat s e = true → STerm.compat s' e = true
  | _, _, e, .star _, _ => compat_star_left e
  | _, _, _, .atom _, h => h
  | _, _, e, .arrow ha hb, h => by
    cases e with
    | atom c => rw [compat_arrow_atom] at h ⊢; exact h
    | arrow c d =>
      rw [compat_arrow_arrow, Bool.and_eq_true] at h ⊢
      exact ⟨compat_of_below_left ha h.1, compat_of_below_left hb h.2⟩
    | app _ _ => rw [compat_arrow_app] at h; exact absurd h (by decide)
  | _, _, e, .app hd hl, h => by
    cases e with
    | atom c => rw [compat_app_atom] at h ⊢; exact h
    | arrow _ _ => rw [compat_app_arrow] at h; exact absurd h (by decide)
    | app h' bs =>
      rw [compat_app_app, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, compatList_of_belowList_left hl h.2⟩
/-- Sorts compatible with sorts stay so when they are cut. -/
theorem compatList_of_belowList_left : ∀ {as' as bs : List STerm}, BelowList as' as →
    STerm.compatList as bs = true → STerm.compatList as' bs = true
  | _, _, _, .nil, _ => by simp [STerm.compatList]
  | _, _, [], .cons _ _, _ => by simp [STerm.compatList]
  | _, _, b :: bs, .cons ha hl, h => by
    simp only [STerm.compatList, hl.length_eq, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨compat_of_below_left ha h1, compatList_of_belowList_left hl h2⟩
end

mutual
/-- A sort compatible with another stays so when the other is cut. -/
theorem compat_of_below_right : ∀ {s e' e : STerm}, Below e' e → STerm.compat s e = true → STerm.compat s e' = true
  | s, _, _, .star _, _ => compat_star_right s
  | _, _, _, .atom _, h => h
  | s, _, _, .arrow hc hd, h => by
    cases s with
    | atom a => rw [compat_atom_arrow] at h ⊢; exact h
    | arrow a b =>
      rw [compat_arrow_arrow, Bool.and_eq_true] at h ⊢
      exact ⟨compat_of_below_right hc h.1, compat_of_below_right hd h.2⟩
    | app _ _ => rw [compat_app_arrow] at h; exact absurd h (by decide)
  | s, _, _, .app hd hl, h => by
    cases s with
    | atom a => rw [compat_atom_app] at h ⊢; exact h
    | arrow _ _ => rw [compat_arrow_app] at h; exact absurd h (by decide)
    | app h' as =>
      rw [compat_app_app, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, compatList_of_belowList_right hl h.2⟩
/-- Sorts compatible with sorts stay so when the others are cut. -/
theorem compatList_of_belowList_right : ∀ {as bs' bs : List STerm}, BelowList bs' bs →
    STerm.compatList as bs = true → STerm.compatList as bs' = true
  | _, _, _, .nil, _ => by simp [STerm.compatList]
  | [], _, _, .cons _ _, _ => by simp [STerm.compatList]
  | a :: as, _, _, .cons hb hl, h => by
    simp only [STerm.compatList, hl.length_eq, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨compat_of_below_right hb h1, compatList_of_belowList_right hl h2⟩
end

/-- The laws as the tests state them: a sort compatible with another is so
when either, or both, are cut at any depth. -/
theorem compat_trunc {s e : STerm} (d d' : Nat) (h : STerm.compat s e = true) :
    STerm.compat (trunc d s) e = true ∧ STerm.compat s (trunc d' e) = true ∧
      STerm.compat (trunc d s) (trunc d' e) = true :=
  ⟨compat_of_below_left (below_trunc d s) h, compat_of_below_right (below_trunc d' e) h,
    compat_of_below_right (below_trunc d' e) (compat_of_below_left (below_trunc d s) h)⟩

end SpliceModel.Sorts
