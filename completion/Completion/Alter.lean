/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Completion.File

/-!
# What the check refuses

An experiment on a file of tables: alter each statement and leave the page, or cut each
formula's text and leave the statement, and count those that still pass. No theorem rests on
this file. The tests do both on their fixture; `imprimatur-complete --alter` does the first on
any file.
-/

namespace Completion

/-- An item without the links and tooltips of its TeX. -/
def plain (s : String) : String :=
  go s.length s.toList ""
where
  /-- what is left, after as many steps at most -/
  go : Nat → List Char → String → String
    | _, [], out | 0, _, out => out
    | n + 1, cs@(c :: rest), out =>
      match ["\\LeanRef{", "\\LeanVar{"].find? fun p => p.toList.isPrefixOf cs with
      | some p => go n ((cs.drop p.length).dropWhile (· != '}') |>.drop 1) out
      | none => go n rest (out.push c)

/-- A term with the constant `a` replaced by `b`; but in a rule or a definition, whose
variables have the statement's own types, not in those. -/
def replace (a b : Nat) (types : Bool) : Term → Term
  | .const n => .const (if n = a then b else n)
  | .app f x => .app (replace a b true f) (replace a b true x)
  | .lam t e => .lam (replace a b true t) (replace a b true e)
  | .pi k t e => .pi k (if types || k != .plain then replace a b true t else t) (replace a b types e)
  | .proj s i e => .proj s i (replace a b true e)
  | .asc t e => .asc (replace a b true t) (replace a b true e)
  | t => t

/-- The constants of a term. -/
def constsOf : Term → List Nat → List Nat
  | .const n, acc => if acc.contains n then acc else acc ++ [n]
  | .app f x, acc | .lam f x, acc | .pi _ f x, acc | .asc f x, acc => constsOf x (constsOf f acc)
  | .proj _ _ e, acc => constsOf e acc
  | _, acc => acc

/-- Alter each statement that passes, one constant at a time, and leave the page: those
that still pass. The first number is of all that were altered. What the page says does not
depend on the statement (`decode`), so it is found once. What is altered is what the check
compares: a row of a definition without its assumption that no row above it applies
(`Question.below`). -/
def altered (d : File) (T : Table) : Nat × List String := Id.run do
  let mut n := 0
  let mut out := []
  let all := (d.consts.toList.map (·.1)).mergeSort
  for (l, i) in d.lines.zipIdx do
    let some (.ok q, _) := d.ask T l | continue
    unless q.passes T do continue
    let some ⟨r, some s⟩ := q.alone T | continue
    let .ok w := decode T q.scope r q.type | continue
    for (a, k) in (constsOf s []).zipIdx do
      -- a universe level is not altered: no page shows one, and the check does not compare them
      if (d.names.getD a "").startsWith "_level" then continue
      let some b := (all.filter (· ≠ a))[(7 * k + 3 * i) % (all.length - 1)]? | continue
      let s' := replace a b (!l.block || l.words[1]? == some "prose") s
      if s' == s then continue
      n := n + 1
      if same T w.asg 10000 false w.term s' then out := s!"{plain l.said}: {d.names.getD a ""} altered" :: out
  return (n, out.reverse)

/-- Leave out of each formula's text that passes one sign at a time, and leave the
statement: those that still pass. The first number is of all that were altered. -/
def shortened (d : File) (T : Table) : Nat × List String := Id.run do
  let mut n := 0
  let mut out := []
  for l in d.lines do
    if l.block then continue
    let some (r, _) := d.says T l | continue
    unless r.ok do continue
    let [src, tex] := l.said.splitOn " | " | continue
    let signs := (Imprimatur.Validate.tokenize tex).toList
    for i in List.range signs.length do
      let tex' := " ".intercalate (signs.eraseIdx i)
      n := n + 1
      if let some (r, _) := d.says T { l with said := s!"{src} | {tex'}" } then
        if r.ok then out := s!"{src}: {tex'}: {r.verdict}" :: out
  return (n, out.reverse)

end Completion
