/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Two kinds of program, and a statement about each. -/

namespace Cats

/-- Programs. -/
inductive Prog where
  | mk (n : Nat)

/-- Programs, as represented. -/
inductive Rep where
  | mk (n : Nat)

/-- Programs bundled: two lists of a category in one constructor, and a
binder `n` that takes the first index letter. -/
inductive Bundle where
  | mk (n : String) (progs : List Prog) (reps : List Rep)

/-- A program, as represented. -/
def lower : Prog → Rep
  | .mk n => .mk n

/-- Variables named for neither type: written with their types' letters. -/
theorem lower_eq (q : Prog) (r : Rep) (h : lower q = r) : lower q = r := h

/-- Two programs named `a` and `b`: both written `P`. -/
theorem symm (a b : Prog) (h : a = b) : b = a := h.symm

/-- Two programs, as a list the notation writes in braces. -/
def two : List Prog := [.mk 1, .mk 2]

/-- A sentence whose variables, hypotheses and conjuncts are three or more
each: where the series comma shows. -/
theorem three (a b c : Prog) (r : Rep) (n : Nat) (h₁ : a = b) (h₂ : b = c) (h₃ : lower c = r) :
    b = a ∧ c = b ∧ (n = n → lower c = r) := ⟨h₁.symm, h₂.symm, fun _ => h₃⟩

/-- One program, as a list the notation writes as its element. -/
def one : List Prog := [.mk 1]

end Cats
