/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The layouts of the prose and rules views, and the formula emitter

A view of a statement is made in two steps (docs/verified-extractor.md).
The extractor *gathers*, inside Lean, what the view says: which formulas
play which part, each formula already rendered in the paper's notation.
Then a pure *layout* sets the parts out as TeX. This module is the layouts,
with the parsers that take their TeX apart again; the `Doc` tree a formula
is rendered as, with its emitter, which is the one place parentheses are
decided; and the precedence policy of a notation rule's holes, which the
renderer and the validator's grammar share. The source is
`bundle/Layout.lean`, copied into both packages (`extract/Imprimatur/
Layout.lean`, `splice/Imprimatur/Layout.lean`); the lint keeps the copies
equal. It depends on Lean core only, holds definitions only, and every
definition is total, so that the theorems about it, proved in the splice
package, are about the functions the extractor runs.

Text is a list of characters throughout, which is what the proofs reason
about; the extractor converts at the boundary.

## Prose

The `prose` view of a theorem is a sentence: *Let* its variables, grouped
by type; *Assume* its hypotheses, each labelled when the paper refers to
it; *Then* its conclusion, which may be numbered conjuncts (in the
sentence, or listed one under another), *if and only if*, or *there is v
such that …*. Of a definition it is *We define f*. The
layout is a list of tokens (keywords, formulas in dollars, labels, item
numbers) printed in order; the parser lexes the text back into tokens and
reads the sentence off them.
-/

namespace Imprimatur.Layout

/-! ## Formulas: the `Doc` tree and its emitter

Rendered mathematics is built as a `Doc` (DESIGN §7.1), and turned into TeX
in one place, which handles:

- **parentheses,** from precedences;
- **display widths,** estimated from the TeX or given by a rule (`width :=`);
- **line breaks,** at break points, preferring the outermost ones;
- **n-ary chains,** made by flattening (built by the renderer).

Escaping happens where text enters a `Doc` (`Imprimatur.TeX.escape`); the
emitter only assembles. -/

/-- A rendered formula. -/
inductive Doc where
  /-- Indivisible TeX with its display width. -/
  | text (tex : String) (width : Nat)
  /-- A sequence at precedence `prec`. Children carry the precedence they
  need, and are parenthesised when theirs is lower. -/
  | node (prec : Nat) (parts : Array Doc)
  /-- A child within a node: `minPrec` is the precedence it needs. -/
  | child (minPrec : Nat) (d : Doc)
  /-- A point where a line may break. -/
  | brk
  deriving Inhabited, Repr

/-- Atomic precedence: never parenthesised. -/
def Doc.maxPrec : Nat := 1024

/-- The precedence a hole of a notation rule needs, which the renderer
gives the child there and the validator's grammar demands of it: inside
braces nothing is needed, nor in an atomic template between its own tokens
(`(#a, #b)`, `\max(#a, #b)`); at its edge (`#e(#c)`, `#n!`) the template
does not delimit the argument, which must be atomic; otherwise the rule's
own precedence on the side its associativity allows, and one more
elsewhere. -/
def Doc.holeNeeds (prec : Nat) (assoc : String) (depth : Nat) (edge first last : Bool) : Nat :=
  if depth > 0 then 0
  else if prec ≥ Doc.maxPrec then (if edge then Doc.maxPrec else 0)
  else if assoc = "left" then (if first then prec else prec + 1)
  else if assoc = "right" then (if last then prec else prec + 1)
  else prec + 1

/-- Commands that wrap their argument without taking space of their own. -/
def wrapperCommands : List String :=
  ["mathrm", "mathsf", "mathit", "mathbf", "mathcal", "mathbb", "mathtt", "text", "textrm",
   "textit", "textsf", "operatorname", "left", "right", "LeanMathConst", "LeanMathVar",
   "ensuremath", "mathfrak", "boldsymbol"]

/-- The width of a command: a symbol counts one, a wrapper nothing, a quad
two. -/
def commandWidth (name : List Char) : Nat :=
  let s := String.ofList name
  (if wrapperCommands.contains s || (s.startsWith "q" && s.endsWith "quad") then 0 else 1) +
    (if s == "quad" || s == "qquad" then 2 else 0)

/-- The display width of TeX, in characters: a command for a symbol counts
one, wrappers, spacing commands, braces and `^`/`_` count nothing, and every
other character counts one. -/
def texWidthGo : List Char → Nat
  | [] => 0
  | ['\\'] => 0
  | '\\' :: d :: rest =>
    if d.isAlpha then
      let name := (d :: rest).takeWhile Char.isAlpha
      commandWidth name + texWidthGo ((d :: rest).drop name.length)
    else
      -- A control symbol: \, \; \! \  take no width; \{ \} \# … take one.
      (if d = ',' ∨ d = ';' ∨ d = '!' ∨ d = ' ' ∨ d = ':' then 0 else 1) + texWidthGo rest
  | c :: cs => (if c = '{' ∨ c = '}' ∨ c = '^' ∨ c = '_' ∨ c = ' ' then 0 else 1) + texWidthGo cs
termination_by cs => cs.length
decreasing_by all_goals simp_wf; all_goals (try simp only [List.length_drop, List.length_cons]); all_goals omega

/-- The display width of a piece of TeX. -/
def texWidth (s : String) : Nat := texWidthGo s.toList

/-- Literal TeX, with its estimated width. -/
def Doc.tex (s : String) : Doc := .text s (texWidth s)

/-- The precedence of a document. -/
def Doc.prec : Doc → Nat
  | .node p _ => p
  | .child _ d => d.prec
  | _ => Doc.maxPrec

/-- The display width of a document, including parentheses it will get. -/
def Doc.width : Doc → Nat
  | .text _ w => w
  | .node _ ps => ps.foldl (fun acc p => acc + p.width) 0
  | .child m d => d.width + (if d.prec < m then 2 else 0)
  | .brk => 0
termination_by d => sizeOf d

/-- A piece of the flattened output: text, or a break at a nesting depth. -/
inductive Doc.Piece where
  /-- Text and its width. -/
  | text (tex : String) (width : Nat)
  /-- A break point, `depth` nodes deep. -/
  | brk (depth : Nat)
  deriving Inhabited, Repr

/-- Flatten a document into pieces, inserting parentheses: a child is
wrapped exactly when its precedence is below what its place needs. -/
def Doc.pieces (d : Doc) (depth : Nat := 0) : Array Doc.Piece :=
  match d with
  | .text t w => #[.text t w]
  | .brk => #[.brk depth]
  | .node _ ps => ps.foldl (fun acc p => acc ++ p.pieces (depth + 1)) #[]
  | .child m c =>
    if c.prec < m then
      #[.text "(" 1] ++ c.pieces depth ++ #[.text ")" 1]
    else c.pieces depth
termination_by sizeOf d

/-- Lines from pieces, breaking greedily at breaks no deeper than `maxDepth`:
a line is ended at the last usable break before it would exceed `limit`. -/
def breakLines (ps : Array Doc.Piece) (limit maxDepth : Nat) : Array String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := ""
  let mut curW := 0
  -- Text since the last usable break, held back until the next break.
  let mut pend := ""
  let mut pendW := 0
  for p in ps do
    match p with
    | .text t w =>
      pend := pend ++ t
      pendW := pendW + w
    | .brk depth =>
      if depth ≤ maxDepth then
        if curW > 0 && curW + pendW > limit then
          lines := lines.push cur
          cur := pend
          curW := pendW
        else
          cur := cur ++ pend
          curW := curW + pendW
        pend := ""
        pendW := 0
  if curW > 0 && curW + pendW > limit then
    lines := lines.push cur
    cur := pend
  else
    cur := cur ++ pend
  return lines.push cur

mutual
/-- The end of a line, held reversed, less a lone `\` and the space before
it: a control space at the end of a line (`,\ ` before a break) is dropped
with it, not left to escape what follows. -/
def trimEndGo : List Char → List Char
  | '\\' :: '\\' :: rest => '\\' :: '\\' :: rest
  | '\\' :: rest => trimSpaces rest
  | l => l
termination_by l => (l.length, 0)

/-- The space before a dropped `\`, then the end of the line again. -/
def trimSpaces : List Char → List Char
  | [] => []
  | c :: rest => if c.isWhitespace then trimSpaces rest else trimEndGo (c :: rest)
termination_by l => (l.length, 1)
end

/-- A line trimmed, and a control space at its end dropped. -/
def trimLine (l : String) : String :=
  String.ofList (trimEndGo l.trimAscii.toString.toList.reverse).reverse

/-- Render a document as TeX. If it is wider than `limit`, lines are broken
with `\LeanBreak`, using the outermost breaks that suffice. -/
def Doc.render (d : Doc) (limit : Nat := 80) : String := Id.run do
  let ps := d.pieces
  let all := String.join (ps.toList.map fun | .text t _ => t | .brk _ => "")
  if d.width ≤ limit then return all
  let maxDepth := ps.foldl (fun m p => match p with | .brk k => max m k | _ => m) 0
  let mut best := breakLines ps limit 0
  for k in [1:maxDepth + 1] do
    if best.all (texWidth · ≤ limit) then break
    best := breakLines ps limit k
  return " \\LeanBreak ".intercalate (best.map trimLine).toList

/-! ## What the prose view says -/

/-- What a group of variables ranges over, as the sentence says it. The
formulas are `α`: TeX in the extractor, and statement parts in the paper's
model. -/
inductive VarKind (α : Type) where
  /-- `x, y ∈ T`: a type. -/
  | ofType (ty : α)
  /-- *be a type*, *be types*. -/
  | type
  /-- *be a proposition*, *be propositions*. -/
  | prop
  deriving Repr, BEq, Inhabited, DecidableEq

/-- A group of consecutive variables of one type: their names, rendered. -/
structure VarGroup (α : Type) where
  /-- The names, as variables. -/
  names : List α
  /-- What they range over. -/
  kind : VarKind α
  deriving Repr, BEq, Inhabited, DecidableEq

/-- A hypothesis: its label, when the paper refers to it (the name, escaped
for TeX), and its formula. -/
structure Hyp (α : Type) where
  /-- The label, if any. -/
  label : Option (List Char)
  /-- The formula. -/
  formula : α
  deriving Repr, BEq, Inhabited, DecidableEq

/-- The conclusion, in words. -/
inductive Concl (α : Type) where
  /-- A formula. -/
  | formula (f : α)
  /-- Conjuncts, numbered `(1)`, `(2)`, …: in the sentence, or, `listed`,
  one under another in a `LeanItems` list (docs/prose-items.md). -/
  | conjuncts (fs : List α) (listed : Bool)
  /-- *lhs if and only if rhs*. -/
  | iff (lhs rhs : α)
  /-- *there is v such that …*; several, one in another, are said together,
  *there are v, v' such that …*. -/
  | exists_ (w : α) (body : Concl α)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What a theorem's sentence says. -/
structure Statement (α : Type) where
  /-- The variables, in groups. -/
  vars : List (VarGroup α)
  /-- The hypotheses. -/
  hyps : List (Hyp α)
  /-- The conclusion. -/
  concl : Concl α
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What the prose view says: of a definition, *We define f*, where `f` is
what the math view says of it (`β`: a `Math` of parts in the model, its one
line of text once printed); of a theorem, a sentence over its parts
(`α`). -/
inductive Prose (α : Type) (β : Type) where
  /-- *We define f*. -/
  | define (formula : β)
  /-- A theorem's sentence. -/
  | statement (s : Statement α)
  deriving Repr, BEq, Inhabited, DecidableEq

/-! ### Mapping the formulas -/

/-- Apply `f` to the type of a group. -/
def VarKind.map {α β : Type} (f : α → β) : VarKind α → VarKind β
  | .ofType ty => .ofType (f ty)
  | .type => .type
  | .prop => .prop

/-- Apply `f` to the formulas of a group. -/
def VarGroup.map {α β : Type} (f : α → β) (g : VarGroup α) : VarGroup β :=
  { names := g.names.map f, kind := g.kind.map f }

/-- Apply `f` to the formula of a hypothesis. -/
def Hyp.map {α β : Type} (f : α → β) (hy : Hyp α) : Hyp β :=
  { label := hy.label, formula := f hy.formula }

/-- Apply `f` to the formulas of a conclusion. -/
def Concl.map {α β : Type} (f : α → β) : Concl α → Concl β
  | .formula x => .formula (f x)
  | .conjuncts xs l => .conjuncts (xs.map f) l
  | .iff lhs rhs => .iff (f lhs) (f rhs)
  | .exists_ w body => .exists_ (f w) (body.map f)

/-- Apply `f` to the formulas of a sentence. -/
def Statement.map {α β : Type} (f : α → β) (s : Statement α) : Statement β :=
  { vars := s.vars.map (VarGroup.map f), hyps := s.hyps.map (Hyp.map f), concl := s.concl.map f }

/-- Apply `f` to the formulas of the prose view, and `g` to a definition. -/
def Prose.map {α β γ δ : Type} (f : α → β) (g : γ → δ) : Prose α γ → Prose β δ
  | .define x => .define (g x)
  | .statement s => .statement (s.map f)

/-! ### Mapping the formulas, in a monad: the extractor prints each part in
its own order, which the records keep. -/

/-- `VarKind.map`, in a monad. -/
def VarKind.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : VarKind α → m (VarKind β)
  | .ofType ty => .ofType <$> f ty
  | .type => pure .type
  | .prop => pure .prop

/-- `VarGroup.map`, in a monad: the names, then the type. -/
def VarGroup.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (g : VarGroup α) : m (VarGroup β) := do
  return { names := ← g.names.mapM f, kind := ← g.kind.mapM f }

/-- `Hyp.map`, in a monad. -/
def Hyp.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (hy : Hyp α) : m (Hyp β) := do
  return { label := hy.label, formula := ← f hy.formula }

/-- `Concl.map`, in a monad: a witness before its body. -/
def Concl.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : Concl α → m (Concl β)
  | .formula x => .formula <$> f x
  | .conjuncts xs l => do return .conjuncts (← xs.mapM f) l
  | .iff lhs rhs => do return .iff (← f lhs) (← f rhs)
  | .exists_ w body => do return .exists_ (← f w) (← body.mapM f)

/-- `Statement.map`, in a monad: the variables, the hypotheses, the conclusion. -/
def Statement.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (s : Statement α) : m (Statement β) := do
  return { vars := ← s.vars.mapM (VarGroup.mapM f), hyps := ← s.hyps.mapM (Hyp.mapM f), concl := ← s.concl.mapM f }

/-- `Prose.map`, in a monad. -/
def Prose.mapM {m : Type → Type} [Monad m] {α β γ δ : Type} (f : α → m β) (g : γ → m δ) : Prose α γ → m (Prose β δ)
  | .define x => .define <$> g x
  | .statement s => .statement <$> s.mapM f

/-! ## What the math view says -/

/-- What the `math` view says of a declaration, over its parts (`α`:
documents in the extractor, statement parts in the paper's model). -/
inductive Math (α : Type) where
  /-- A theorem: its hypotheses, if any, imply its conclusion. -/
  | implication (hyps : List α) (concl : α)
  /-- A definition: the constant, named as the paper names it, applied to
  its arguments, is its body. -/
  | definition (name : String) (args : List α) (body : α)
  /-- A declaration as `name : type`. -/
  | typed (name : String) (type : α)
  /-- A statement as one formula (`forall`). -/
  | formula (f : α)
  /-- An inference rule (`rule`): the premises over the conclusion. -/
  | rule (premises : List α) (concl : α)
  /-- A definition's equations (`def`): each a left-hand side with its
  right-hand side, or a formula that is no equation. -/
  | equations (rows : List (α × Option α))
  deriving Repr, BEq, Inhabited

/-- Apply `f` to the formulas of the math view. -/
def Math.map {α β : Type} (f : α → β) : Math α → Math β
  | .implication hs c => .implication (hs.map f) (f c)
  | .definition n as b => .definition n (as.map f) (f b)
  | .typed n t => .typed n (f t)
  | .formula x => .formula (f x)
  | .rule ps c => .rule (ps.map f) (f c)
  | .equations rows => .equations (rows.map fun (l, r) => (f l, r.map f))

/-- The formulas the math view shows, in order. -/
def Math.parts {α : Type} : Math α → List α
  | .implication hs c => hs ++ [c]
  | .definition _ as b => as ++ [b]
  | .typed _ t => [t]
  | .formula x => [x]
  | .rule ps c => ps ++ [c]
  | .equations rows => rows.flatMap fun (l, r) => l :: r.toList

/-- `Math.map`, in a monad: the parts in the order `Math.parts` lists them. -/
def Math.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : Math α → m (Math β)
  | .implication hs c => do return .implication (← hs.mapM f) (← f c)
  | .definition n as b => do return .definition n (← as.mapM f) (← f b)
  | .typed n t => .typed n <$> f t
  | .formula x => .formula <$> f x
  | .rule ps c => do return .rule (← ps.mapM f) (← f c)
  | .equations rows => do return .equations (← rows.mapM fun (l, r) => do return (← f l, ← r.mapM f))

/-- A function applied to arguments, as the renderer writes it: `f\,a\,b`,
each at the highest precedence; `f` alone when there are none. -/
def applyDoc (f : Doc) (args : List Doc) : Doc :=
  if args.isEmpty then f
  else .node (Doc.maxPrec - 1) (#[.child Doc.maxPrec f] ++ (args.flatMap fun a => [.tex "\\,", .child Doc.maxPrec a]).toArray)

/-- The document of what the math view says, for the forms the renderer
sets as one formula: hypotheses conjoined over the conclusion, the
definition's left-hand side and body, `name : type`, or the formula. The
other two forms (`rule`, `equations`) are set by `mathLayout` directly. -/
def mathDoc : Math Doc → Doc
  | .implication [] c => c
  | .implication hs c =>
    let conj : Array Doc := (hs.zipIdx.flatMap fun (h, i) =>
      (if i > 0 then [Doc.brk, .tex " \\wedge "] else []) ++ [Doc.child 36 h]).toArray
    .node 25 #[.child 26 (.node 35 conj), .brk, .tex " \\implies ", .child 25 c]
  | .definition n as b => .node 0 #[.child 0 (applyDoc (.tex n) as), .brk, .tex " \\mathrel{:=} ", .child 0 b]
  | .typed n t => .node 0 #[.tex n, .tex " : ", .child 0 t]
  | .formula x => x
  | .rule _ c => c
  | .equations rows => (rows.head?.map (·.1)).getD (.tex "")

/-- A row of a definition's equations, `lhs &= rhs` with the right-hand side
broken at `width` and its lines aligned after the `=`; a formula that is no
equation on one line. -/
def mathRow (width : Nat) : Doc × Option Doc → String
  | (lhs, some rhs) =>
    let rhs := (rhs.render width).replace " \\LeanBreak " " \\\\ &\\qquad "
    s!"{lhs.render 100000} &= {rhs}"
  | (f, none) => f.render 100000

/-- What the math view says, as one line of text: what the prose view's *We
define* shows of a definition. -/
def mathText (d : Math Doc) : List Char := ((mathDoc d).render 100000).toList

/-- What the math view prints, in `\LeanMath{…}`. Typeset mathematics is
wider than the `\footnotesize` monospace that `width` is measured in, so a
formula breaks at three quarters of it (60 characters by default); a rule's
premises and conclusion are each one line, as are the equations' left-hand
sides. -/
def mathLayout (d : Math Doc) (width : Nat) : String :=
  let body := match d with
    | .rule ps c => "\\inferrule{" ++ " \\\\ ".intercalate (ps.map (·.render 100000)) ++ "}{" ++ c.render 100000 ++ "}"
    | .equations rows => "\\begin{aligned}" ++ " \\\\ ".intercalate (rows.map (mathRow (width * 3 / 4))) ++ "\\end{aligned}"
    | d => (mathDoc d).render (width * 3 / 4)
  "\\LeanMath{" ++ body ++ "}"

/-! ## What the clauses view says -/

/-- What the `clauses` view says of one definition, over its parts: its
equations, each a left-hand side with its right-hand side, or a formula that
is no equation, as `Math.equations` has them. The rest is text the view
sets as it is: the name the description's slot has, the description, the
signature row a view with `types=` asks for, and, for the definition of a
type, the metavariable that ranges over it. -/
structure Clause (α : Type) where
  /-- the name of the description's slot: the definition's -/
  name : String
  /-- the description: the docstring's first sentence -/
  desc : String
  /-- the signature row (`clauses|types=`), as it is set -/
  signature : Option String := none
  /-- the metavariable that ranges over a type the definition defines -/
  category : Option String := none
  /-- the equations shown -/
  rows : List (α × Option α)
  deriving Repr, BEq, Inhabited

/-- Apply `f` to the formulas of a definition's rows. -/
def Clause.map {α β : Type} (f : α → β) (c : Clause α) : Clause β :=
  { c with rows := c.rows.map fun (l, r) => (f l, r.map f) }

/-- The formulas a definition's rows show, in order. -/
def Clause.parts {α : Type} (c : Clause α) : List α := c.rows.flatMap fun (l, r) => l :: r.toList

/-- `Clause.map`, in a monad: the parts in the order `Clause.parts` lists them. -/
def Clause.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (c : Clause α) : m (Clause β) := do
  return { c with rows := ← c.rows.mapM fun (l, r) => do return (← f l, ← r.mapM f) }

/-- A row of the clauses view, `lhs ≜ rhs`, on one line; a formula that is
no equation as it is. -/
def clauseRow : Doc × Option Doc → String
  | (lhs, some rhs) =>
    let rhs := (rhs.render 100000).replace " \\LeanBreak " " \\\\ &\\qquad "
    s!"{lhs.render 100000} \\;\\deq\\; {rhs}"
  | (f, none) => f.render 100000

/-- The rows of one definition, as `\LeanClause{row}{description}`: the
signature row first, if there is one; the first equation has the type's
metavariable before it, and the description, a slot, beside it. -/
def clauseRows (c : Clause Doc) : List String :=
  c.signature.toList ++ c.rows.zipIdx.map fun (row, n) =>
    let r := clauseRow row
    let r := match c.category, n with
      | some m, 0 => s!"{m} \\in {r}"
      | _, _ => r
    let desc := if n == 0 then s!"\\leanslot\{{c.name}}\{{c.desc}}" else ""
    s!"\\LeanClause\{{r}}\{{desc}}"

/-- What the clauses view prints: the rows of its definitions, in the
`LeanDisplay` environment. -/
def clausesLayout (cs : List (Clause Doc)) : String :=
  "\\begin{LeanDisplay}\n" ++ "\\\\\n".intercalate (cs.flatMap clauseRows) ++ "\n\\end{LeanDisplay}"

/-- A row of the `grammar|display` view. A row with a formula: an
alternative of an inductive type, which is its constructor applied to its
arguments, or a field of a structure, which is the field's type after its
name (`pre`) and before the comma or the brace that ends it (`post`); beside it
its description, a slot, as text. Any other row is
text the view sets as it is: a field whose type is stated over the fields
before it, and the fields of a structure that documents none. -/
inductive ProdRow (α : Type) where
  /-- `\LeanEntry{pre formula post}{slot}` -/
  | formula (pre : String) (a : α) (post slot : String)
  /-- a row as it is set -/
  | text (s : String)
  deriving Repr, BEq, Inhabited

/-- What the `grammar|display` view says of one type, over its parts: the
head, as text (the type, with its metavariable when it has one, and its
description), and its rows. -/
structure Production (α : Type) where
  /-- the head, as it is set: `\LeanCategory{…}{…}`, or a structure's `\LeanRecord{…}{…}` -/
  head : String
  /-- the alternatives or the fields shown -/
  rows : List (ProdRow α)
  deriving Repr, BEq, Inhabited

/-- Apply `f` to a row's formula. -/
def ProdRow.map {α β : Type} (f : α → β) : ProdRow α → ProdRow β
  | .formula pre a post slot => .formula pre (f a) post slot
  | .text s => .text s

/-- The formula a row shows, if it shows one. -/
def ProdRow.parts {α : Type} : ProdRow α → List α
  | .formula _ a _ _ => [a]
  | .text _ => []

/-- `ProdRow.map`, in a monad. -/
def ProdRow.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : ProdRow α → m (ProdRow β)
  | .formula pre a post slot => do return .formula pre (← f a) post slot
  | .text s => pure (.text s)

/-- Apply `f` to the formulas of a type's rows. -/
def Production.map {α β : Type} (f : α → β) (g : Production α) : Production β :=
  { g with rows := g.rows.map (ProdRow.map f) }

/-- The formulas a type's rows show, in order. -/
def Production.parts {α : Type} (g : Production α) : List α := g.rows.flatMap ProdRow.parts

/-- `Production.map`, in a monad: the parts in the order `Production.parts` lists them. -/
def Production.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (g : Production α) :
    m (Production β) := do
  return { g with rows := ← g.rows.mapM (ProdRow.mapM f) }

/-- A row of the `grammar|display` view, as it is set: a formula on one
line, after what precedes it, with its description beside it. -/
def prodRow : ProdRow Doc → String
  | .formula pre d post slot => s!"\\LeanEntry\{{pre}{d.render 100000}{post}}\{{slot}}"
  | .text s => s

/-- One type's rows, under its head. -/
def productionRows (g : Production Doc) : String :=
  g.head ++ "\\\\\n" ++ "\\\\\n".intercalate (g.rows.map prodRow)

/-- What the `grammar|display` view prints: the rows of its types, in the
`LeanDisplay` environment. -/
def displayGrammarLayout (gs : List (Production Doc)) : String :=
  "\\begin{LeanDisplay}\n" ++ "\\\\[.5ex]\n".intercalate (gs.map productionRows) ++ "\n\\end{LeanDisplay}"

/-! ## Tokens -/

/-- The fixed words of a sentence. -/
inductive Kw where
  /-- `\LeanProse{` -/
  | prose
  /-- `We define ` -/
  | weDefine
  /-- `Let ` -/
  | letK
  /-- `Assume ` -/
  | assumeK
  /-- `Then ` -/
  | thenK
  /-- `, ` -/
  | comma
  /-- ` and ` -/
  | andK
  /-- `and `, after a comma: the series comma's *and* -/
  | andWord
  /-- ` be a type` -/
  | beAType
  /-- ` be types` -/
  | beTypes
  /-- ` be a proposition` -/
  | beAProp
  /-- ` be propositions` -/
  | beProps
  /-- `. `, between sentences -/
  | dotSpace
  /-- `.}`, the end -/
  | endK
  /-- `there is ` -/
  | thereIs
  /-- `there are `, before several witnesses -/
  | thereAre
  /-- ` such that ` -/
  | suchThat
  /-- ` if and only if ` -/
  | iffK
  /-- `\begin{LeanItems}`, before listed conjuncts -/
  | itemsOpen
  /-- `\end{LeanItems}`, after them -/
  | itemsClose
  deriving Repr, BEq, Inhabited, DecidableEq

/-- The text of a keyword. -/
def kwText : Kw → List Char
  | .prose => "\\LeanProse{".toList
  | .weDefine => "We define ".toList
  | .letK => "Let ".toList
  | .assumeK => "Assume ".toList
  | .thenK => "Then ".toList
  | .comma => ", ".toList
  | .andK => " and ".toList
  | .andWord => "and ".toList
  | .beAType => " be a type".toList
  | .beTypes => " be types".toList
  | .beAProp => " be a proposition".toList
  | .beProps => " be propositions".toList
  | .dotSpace => ". ".toList
  | .endK => ".}".toList
  | .thereIs => "there is ".toList
  | .thereAre => "there are ".toList
  | .suchThat => " such that ".toList
  | .iffK => " if and only if ".toList
  | .itemsOpen => "\\begin{LeanItems}".toList
  | .itemsClose => "\\end{LeanItems}".toList

/-- The keywords, in the order the lexer tries them. No keyword is a prefix
of another, so the order does not matter. -/
def kws : List Kw :=
  [.prose, .weDefine, .letK, .assumeK, .thenK, .comma, .andK, .andWord, .beAType, .beTypes,
   .beAProp, .beProps, .dotSpace, .endK, .thereIs, .thereAre, .suchThat, .iffK, .itemsOpen, .itemsClose]

/-- A token of a sentence. -/
inductive Tok where
  /-- A keyword. -/
  | kw (word : Kw)
  /-- A formula, in dollars. -/
  | formula (f : List Char)
  /-- A hypothesis label, `\LeanHyp{name} `. -/
  | label (name : List Char)
  /-- An item number, `(digits)~`. -/
  | item (digits : List Char)
  /-- An item of a list, `\item[(digits)] `. -/
  | listItem (digits : List Char)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `\LeanHyp{` -/
def labelOpen : List Char := "\\LeanHyp{".toList

/-- `\item[(` -/
def listItemOpen : List Char := "\\item[(".toList

/-- The text of a token. -/
def tokChars : Tok → List Char
  | .kw word => kwText word
  | .formula f => '$' :: f ++ ['$']
  | .label n => labelOpen ++ n ++ ['}', ' ']
  | .item ds => '(' :: ds ++ [')', '~']
  | .listItem ds => listItemOpen ++ ds ++ [')', ']', ' ']

/-- The text of tokens, in order. -/
def printToks (ts : List Tok) : List Char := (ts.map tokChars).flatten

/-! ## The layout -/

/-- The decimal digits of a number, most significant first: `fuel` bounds
the recursion. -/
def decimalGo : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let dg := Nat.digitChar (n % 10)
    if n < 10 then dg :: acc else decimalGo fuel (n / 10) (dg :: acc)

/-- The decimal digits of a number. -/
def decimal (n : Nat) : List Char := decimalGo (n + 1) n []

/-- What stands before the last item, given the items after the first:
` and `, or, `series`, when there are two or more of them (three items in
all), `, and `, with the series comma. -/
def lastSep (series : Bool) : List (List Tok) → List Tok
  | _ :: _ :: _ => if series then [.kw .comma, .kw .andWord] else [.kw .andK]
  | _ => [.kw .andK]

/-- The items after the first, each with its separator before it: a comma,
and `last` before the last. -/
def andRestToks (last : List Tok) : List (List Tok) → List Tok
  | [] => []
  | [y] => last ++ y
  | y :: z :: zs => .kw .comma :: y ++ andRestToks last (z :: zs)

/-- `x`, `x and y`, `x, y and z`, or, `series`, `x, y, and z`
(`latex_style series_comma`). -/
def andToks (series : Bool) : List (List Tok) → List Tok
  | [] => []
  | y :: ys => y ++ andRestToks (lastSep series ys) ys

/-- `, ` -/
def commaSep : List Char := ", ".toList

/-- The names of a group, `x, y`. -/
def joinComma : List (List Char) → List Char
  | [] => []
  | [n] => n
  | n :: ns => n ++ commaSep ++ joinComma ns

/-- ` \in ` -/
def inSep : List Char := " \\in ".toList

/-- A group of variables: `$x, y \in T$`, `$x$ be a type`, `$x, y$ be
types`, …. -/
def groupToks : VarGroup (List Char) → List Tok
  | ⟨names, .ofType ty⟩ => [.formula (joinComma names ++ inSep ++ ty)]
  | ⟨[], .type⟩ => [.formula [], .kw .beTypes]
  | ⟨[n], .type⟩ => [.formula n, .kw .beAType]
  | ⟨n :: n' :: ns, .type⟩ => [.formula (joinComma (n :: n' :: ns)), .kw .beTypes]
  | ⟨[], .prop⟩ => [.formula [], .kw .beProps]
  | ⟨[n], .prop⟩ => [.formula n, .kw .beAProp]
  | ⟨n :: n' :: ns, .prop⟩ => [.formula (joinComma (n :: n' :: ns)), .kw .beProps]

/-- A hypothesis: its label, if any, and its formula. -/
def hypToks : Hyp (List Char) → List Tok
  | ⟨some n, f⟩ => [.label n, .formula f]
  | ⟨none, f⟩ => [.formula f]

/-- An item's number: in the sentence, or, `listed`, as an item of a list. -/
def itemTok (listed : Bool) (ds : List Char) : Tok := if listed then .listItem ds else .item ds

/-- Conjuncts numbered from `i`: `(i)~$f$`, …, or `\item[(i)] $f$`, … when
`listed`. -/
def numbered (listed : Bool) (i : Nat) : List (List Char) → List (List Tok)
  | [] => []
  | f :: fs => [itemTok listed (decimal i), .formula f] :: numbered listed (i + 1) fs

/-- A conclusion with no witness, in words. Listed conjuncts are in a
`LeanItems` list, with the separators of the sentence, so the list reads as
the sentence does, one part to a line. -/
def plainToks (series : Bool) : Concl (List Char) → List Tok
  | .formula f => [.formula f]
  | .conjuncts fs false => andToks series (numbered false 1 fs)
  | .conjuncts fs true => .kw .itemsOpen :: (andToks series (numbered true 1 fs) ++ [.kw .itemsClose])
  | .iff lhs rhs => [.formula lhs, .kw .iffK, .formula rhs]
  | .exists_ _ _ => []

/-- What follows the witnesses already said: the further witnesses, each
after a comma, then *such that* and the rest. -/
def moreToks (series : Bool) : Concl (List Char) → List Tok
  | .exists_ w body => .kw .comma :: .formula w :: moreToks series body
  | c => .kw .suchThat :: plainToks series c

/-- A conclusion, in words: *there is w such that …* for one witness,
*there are w, w', … such that …* for several, said together. -/
def conclToks (series : Bool) : Concl (List Char) → List Tok
  | .exists_ w (.exists_ w' body) =>
    .kw .thereAre :: .formula w :: .kw .comma :: .formula w' :: moreToks series body
  | .exists_ w body => .kw .thereIs :: .formula w :: .kw .suchThat :: plainToks series body
  | c => plainToks series c

/-- Sentences, each ending with a full stop, separated by a space. -/
def sentencesToks : List (List Tok) → List Tok
  | [] => []
  | [s] => s
  | s :: t :: ts => s ++ .kw .dotSpace :: sentencesToks (t :: ts)

/-- The *Let* sentence, if there are variables. -/
def letToks (series : Bool) : List (VarGroup (List Char)) → List (List Tok)
  | [] => []
  | g :: gs => [.kw .letK :: andToks series ((g :: gs).map groupToks)]

/-- The *Assume* sentence, if there are hypotheses. -/
def assumeToks (series : Bool) : List (Hyp (List Char)) → List (List Tok)
  | [] => []
  | hy :: hs => [.kw .assumeK :: andToks series ((hy :: hs).map hypToks)]

/-- *Then*, after another sentence. -/
def thenKw : List (List Tok) → List Tok
  | [] => []
  | _ :: _ => [.kw .thenK]

/-- The *Then* sentence. -/
def thenToks (series : Bool) (before : List (List Tok)) (c : Concl (List Char)) : List Tok :=
  thenKw before ++ conclToks series c

/-- The tokens of a theorem's sentence, after `\LeanProse{`: its sentences,
and the end. -/
def statementToks (series : Bool) (s : Statement (List Char)) : List Tok :=
  sentencesToks (letToks series s.vars ++ assumeToks series s.hyps ++
    [thenToks series (letToks series s.vars ++ assumeToks series s.hyps) s.concl]) ++ [.kw .endK]

/-- The tokens of the prose view. -/
def proseToks (series : Bool) : Prose (List Char) (List Char) → List Tok
  | .define f => [.kw .prose, .kw .weDefine, .formula f, .kw .endK]
  | .statement s => .kw .prose :: statementToks series s

/-- **The prose layout:** the text of the prose view, with the series comma
or without it. -/
def proseChars (series : Bool) (pr : Prose (List Char) (List Char)) : List Char :=
  printToks (proseToks series pr)

/-- The prose layout, as a string. -/
def proseLayout (series : Bool) (pr : Prose (List Char) (List Char)) : String :=
  String.ofList (proseChars series pr)

/-! ## The lexer -/

/-- The keyword at the front of the text, if any. -/
def kwAt (cs : List Char) : Option Kw := kws.find? fun word => (kwText word).isPrefixOf cs

/-- Lex the text into tokens, onto `acc` (held reversed): a formula at a
dollar, an item at a parenthesis, a label at `\LeanHyp{`, a list's item
at `\item[(`, else a keyword. -/
def lexGo : List Char → List Tok → Option (List Tok)
  | [], acc => some acc.reverse
  | c :: cs, acc =>
    if c = '$' then
      let f := cs.takeWhile (· ≠ '$')
      match _h : cs.drop f.length with
      | ch :: rest => if ch = '$' then lexGo rest (.formula f :: acc) else none
      | [] => none
    else if c = '(' then
      let ds := cs.takeWhile (· ≠ ')')
      match _h : cs.drop ds.length with
      | ch :: ch' :: rest => if ch = ')' ∧ ch' = '~' ∧ !ds.isEmpty then lexGo rest (.item ds :: acc) else none
      | _ => none
    else if labelOpen.isPrefixOf (c :: cs) then
      -- `labelOpen` is nine characters, the first of which is `c`.
      let n := (cs.drop 8).takeWhile (· ≠ '}')
      match _h : (cs.drop 8).drop n.length with
      | ch :: ch' :: rest => if ch = '}' ∧ ch' = ' ' then lexGo rest (.label n :: acc) else none
      | _ => none
    else if listItemOpen.isPrefixOf (c :: cs) then
      -- `listItemOpen` is seven characters, the first of which is `c`.
      let ds := (cs.drop 6).takeWhile (· ≠ ')')
      match _h : (cs.drop 6).drop ds.length with
      | ch :: ch' :: ch'' :: rest =>
        if ch = ')' ∧ ch' = ']' ∧ ch'' = ' ' ∧ !ds.isEmpty then lexGo rest (.listItem ds :: acc) else none
      | _ => none
    else match kwAt (c :: cs) with
      | some word => lexGo (cs.drop ((kwText word).length - 1)) (.kw word :: acc)
      | none => none
termination_by cs _ => cs.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.length_drop] at *)
  all_goals (try (have := congrArg List.length _h; simp only [List.length_drop, List.length_cons] at this))
  all_goals omega

/-- Lex the text into tokens. -/
def lex (cs : List Char) : Option (List Tok) := lexGo cs []

/-! ## The parser -/

/-- Whether `sub` occurs in the text. -/
def hasSub (sub : List Char) : List Char → Bool
  | [] => false
  | c :: cs => sub.isPrefixOf (c :: cs) || hasSub sub cs

/-- Split at the first occurrence of `sep`: the text before, and after. -/
def splitFirst (sep : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if sep.isPrefixOf (c :: cs) then some ([], (c :: cs).drop sep.length)
    else (splitFirst sep cs).map fun (a, b) => (c :: a, b)

/-- Split at every occurrence of `sep`, the current piece and the pieces
done held reversed. -/
def splitAllGo (sep : List Char) : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if sep.isPrefixOf (c :: cs) then splitAllGo sep ((c :: cs).drop (max 1 sep.length)) [] (cur.reverse :: acc)
    else splitAllGo sep cs (c :: cur) acc
termination_by cs => cs.length
decreasing_by all_goals simp_wf; all_goals (try simp only [List.length_drop, List.length_cons]); all_goals omega

/-- Split at every occurrence of `sep`. -/
def splitAll (sep : List Char) (cs : List Char) : List (List Char) := splitAllGo sep cs [] []

mutual
/-- The groups of a *Let* sentence, onto `acc` (held reversed): a formula,
then its kind, then what follows it. -/
def parseGroups (acc : List (VarGroup (List Char))) : List Tok →
    Option (List (VarGroup (List Char)) × List Tok)
  | .formula f :: .kw .beAType :: ts => afterGroup ⟨splitAll commaSep f, .type⟩ acc ts
  | .formula f :: .kw .beTypes :: ts => afterGroup ⟨splitAll commaSep f, .type⟩ acc ts
  | .formula f :: .kw .beAProp :: ts => afterGroup ⟨splitAll commaSep f, .prop⟩ acc ts
  | .formula f :: .kw .beProps :: ts => afterGroup ⟨splitAll commaSep f, .prop⟩ acc ts
  | .formula f :: ts => ofTypeGroup acc ts (splitFirst inSep f)
  | _ => none
/-- A group of a type: its names and its type, if they come apart. -/
def ofTypeGroup (acc : List (VarGroup (List Char))) (ts : List Tok) :
    Option (List Char × List Char) → Option (List (VarGroup (List Char)) × List Tok)
  | some (ns, ty) => afterGroup ⟨splitAll commaSep ns, .ofType ty⟩ acc ts
  | none => none
/-- After a group: another, or the end of the sentence. -/
def afterGroup (g : VarGroup (List Char)) (acc : List (VarGroup (List Char))) : List Tok →
    Option (List (VarGroup (List Char)) × List Tok)
  | .kw .comma :: .kw .andWord :: ts => parseGroups (g :: acc) ts
  | .kw .comma :: ts => parseGroups (g :: acc) ts
  | .kw .andK :: ts => parseGroups (g :: acc) ts
  | .kw .dotSpace :: ts => some ((g :: acc).reverse, ts)
  | _ => none
end

/-- The hypotheses of an *Assume* sentence, onto `acc` (held reversed):
each labelled or not, then what follows it; the sentence ends before
*Then*. -/
def parseHyps (acc : List (Hyp (List Char))) : List Tok → Option (List (Hyp (List Char)) × List Tok)
  | .label n :: .formula f :: .kw .comma :: .kw .andWord :: ts => parseHyps (⟨some n, f⟩ :: acc) ts
  | .label n :: .formula f :: .kw .comma :: ts => parseHyps (⟨some n, f⟩ :: acc) ts
  | .label n :: .formula f :: .kw .andK :: ts => parseHyps (⟨some n, f⟩ :: acc) ts
  | .label n :: .formula f :: .kw .dotSpace :: .kw .thenK :: ts =>
    some ((⟨some n, f⟩ :: acc).reverse, ts)
  | .formula f :: .kw .comma :: .kw .andWord :: ts => parseHyps (⟨none, f⟩ :: acc) ts
  | .formula f :: .kw .comma :: ts => parseHyps (⟨none, f⟩ :: acc) ts
  | .formula f :: .kw .andK :: ts => parseHyps (⟨none, f⟩ :: acc) ts
  | .formula f :: .kw .dotSpace :: .kw .thenK :: ts => some ((⟨none, f⟩ :: acc).reverse, ts)
  | _ => none

/-- The conjuncts after the first, onto `acc` (held reversed): each after
its separator and its number, in the sentence or in a list. -/
def parseItems (acc : List (List Char)) : List Tok → List (List Char) × List Tok
  | .kw .comma :: .item _ :: .formula f :: ts => parseItems (f :: acc) ts
  | .kw .comma :: .kw .andWord :: .item _ :: .formula f :: ts => parseItems (f :: acc) ts
  | .kw .andK :: .item _ :: .formula f :: ts => parseItems (f :: acc) ts
  | .kw .comma :: .listItem _ :: .formula f :: ts => parseItems (f :: acc) ts
  | .kw .comma :: .kw .andWord :: .listItem _ :: .formula f :: ts => parseItems (f :: acc) ts
  | .kw .andK :: .listItem _ :: .formula f :: ts => parseItems (f :: acc) ts
  | ts => (acc.reverse, ts)

/-- The conjuncts of the sentence, once read. -/
def itemsInline : List (List Char) × List Tok → Option (Concl (List Char) × List Tok)
  | (fs, ts) => some (.conjuncts fs false, ts)

/-- The conjuncts of a list, once read: the list must close. -/
def itemsListed : List (List Char) × List Tok → Option (Concl (List Char) × List Tok)
  | (fs, .kw .itemsClose :: ts) => some (.conjuncts fs true, ts)
  | _ => none

/-- The conclusion after *there is w such that*, once the rest is read. -/
def afterSuch (w : List Char) :
    Option (Concl (List Char) × List Tok) → Option (Concl (List Char) × List Tok)
  | some (c, rest) => some (.exists_ w c, rest)
  | none => none

/-- A conclusion with no witness. -/
def parsePlain : List Tok → Option (Concl (List Char) × List Tok)
  | .item _ :: .formula f :: ts => itemsInline (parseItems [f] ts)
  | .kw .itemsOpen :: .listItem _ :: .formula f :: ts => itemsListed (parseItems [f] ts)
  | .formula lhs :: .kw .iffK :: .formula rhs :: ts => some (.iff lhs rhs, ts)
  | .formula f :: ts => some (.formula f, ts)
  | _ => none

/-- After the witnesses already read: further witnesses, each after a
comma, then *such that* and the rest. -/
def parseMore : List Tok → Option (Concl (List Char) × List Tok)
  | .kw .comma :: .formula w :: ts => afterSuch w (parseMore ts)
  | .kw .suchThat :: ts => parsePlain ts
  | _ => none

/-- A conclusion. -/
def parseConcl : List Tok → Option (Concl (List Char) × List Tok)
  | .kw .thereIs :: .formula w :: .kw .suchThat :: ts => afterSuch w (parsePlain ts)
  | .kw .thereAre :: .formula w :: .kw .comma :: .formula w' :: ts =>
    afterSuch w (afterSuch w' (parseMore ts))
  | ts => parsePlain ts

/-- The sentence, once its conclusion ends the text. -/
def finishWith (gs : List (VarGroup (List Char))) (hs : List (Hyp (List Char))) :
    Option (Concl (List Char) × List Tok) → Option (Statement (List Char))
  | some (c, [.kw .endK]) => some ⟨gs, hs, c⟩
  | _ => none

/-- The conclusion, which ends the sentence. -/
def finish (gs : List (VarGroup (List Char))) (hs : List (Hyp (List Char))) (ts : List Tok) :
    Option (Statement (List Char)) :=
  finishWith gs hs (parseConcl ts)

/-- After the hypotheses: the conclusion. -/
def afterAssume (gs : List (VarGroup (List Char))) :
    Option (List (Hyp (List Char)) × List Tok) → Option (Statement (List Char))
  | some (hs, ts) => finish gs hs ts
  | none => none

/-- After the groups: the hypotheses, or the conclusion. -/
def afterLet : Option (List (VarGroup (List Char)) × List Tok) → Option (Statement (List Char))
  | some (gs, .kw .assumeK :: ts) => afterAssume gs (parseHyps [] ts)
  | some (gs, .kw .thenK :: ts) => finish gs [] ts
  | _ => none

/-- A theorem's sentence, after `\LeanProse{`. -/
def parseStatement : List Tok → Option (Statement (List Char))
  | .kw .letK :: ts => afterLet (parseGroups [] ts)
  | .kw .assumeK :: ts => afterAssume [] (parseHyps [] ts)
  | ts => finish [] [] ts

/-- The prose view, from its tokens. -/
def parseProse : List Tok → Option (Prose (List Char) (List Char))
  | [.kw .prose, .kw .weDefine, .formula f, .kw .endK] => some (.define f)
  | .kw .prose :: ts => (parseStatement ts).map .statement
  | _ => none

/-- **The prose parser:** the prose view, taken apart. -/
def proseSentence (cs : List Char) : Option (Prose (List Char) (List Char)) := (lex cs).bind parseProse

/-! ## Plain formulas

The parser undoes the layout when the formulas are plain: no formula has a
dollar in it; no variable's name has a comma-space in it, and a group's
names, joined, have no `\in`, so the names and the type of a group come
apart; a group has a name and a conjunction a conjunct; and no label has a
closing brace. -/

/-- A formula with no dollar in it. -/
def Plain (f : List Char) : Prop := '$' ∉ f

/-- A name that comes apart from the others. -/
def PlainName (n : List Char) : Prop := Plain n ∧ hasSub commaSep n = false

/-- `\in` -/
def inWord : List Char := "\\in".toList

/-- A conclusion whose formulas are plain. -/
def Concl.Plain : Concl (List Char) → Prop
  | .formula f => Layout.Plain f
  | .conjuncts fs _ => fs ≠ [] ∧ ∀ f ∈ fs, Layout.Plain f
  | .iff lhs rhs => Layout.Plain lhs ∧ Layout.Plain rhs
  | .exists_ w body => Layout.Plain w ∧ body.Plain

/-- A group whose names are plain, and whose type is, if it has one. -/
def VarGroup.Plain (g : VarGroup (List Char)) : Prop :=
  g.names ≠ [] ∧ (∀ n ∈ g.names, PlainName n) ∧
    match g.kind with
    | .ofType ty => Layout.Plain ty ∧ hasSub inWord (joinComma g.names) = false
    | _ => True

/-- A hypothesis whose formula is plain, and whose label has no closing
brace. -/
def Hyp.Plain (hy : Hyp (List Char)) : Prop :=
  Layout.Plain hy.formula ∧ match hy.label with
    | some n => '}' ∉ n
    | none => True

/-- A sentence whose parts are plain. -/
def Prose.Plain : Prose (List Char) (List Char) → Prop
  | .define f => Layout.Plain f
  | .statement s => (∀ g ∈ s.vars, g.Plain) ∧ (∀ hy ∈ s.hyps, hy.Plain) ∧ s.concl.Plain

/-! ### Deciding it

The extractor decides plainness of each sentence it lays out, before it
writes the sentence, and reports one that is not plain as not validated
(DESIGN §18.4): the model then has it that a rendering the validator
accepts is plain, and the parser undoes its layout. -/

/-- Whether a formula is plain. -/
def plain (f : List Char) : Bool := !f.contains '$'

theorem plain_iff {f : List Char} : plain f = true ↔ Plain f := by
  simp [plain, Plain]

/-- Whether a name comes apart from the others. -/
def plainName (n : List Char) : Bool := plain n && !hasSub commaSep n

theorem plainName_iff {n : List Char} : plainName n = true ↔ PlainName n := by
  simp [plainName, PlainName, Layout.plain_iff]

/-- Whether a conclusion's formulas are plain. -/
def Concl.plain : Concl (List Char) → Bool
  | .formula f => Layout.plain f
  | .conjuncts fs _ => !fs.isEmpty && fs.all Layout.plain
  | .iff lhs rhs => Layout.plain lhs && Layout.plain rhs
  | .exists_ w body => Layout.plain w && body.plain

theorem Concl.plain_iff {c : Concl (List Char)} : c.plain = true ↔ c.Plain := by
  induction c with
  | formula f => exact Layout.plain_iff
  | conjuncts fs _ => simp [Concl.plain, Concl.Plain, Layout.plain_iff, List.all_eq_true]
  | iff lhs rhs => simp [Concl.plain, Concl.Plain, Layout.plain_iff]
  | exists_ w body ih => simp [Concl.plain, Concl.Plain, Layout.plain_iff, ih]

/-- Whether a group's names are plain, and its type is, if it has one. -/
def VarGroup.plain (g : VarGroup (List Char)) : Bool :=
  !g.names.isEmpty && g.names.all plainName &&
    match g.kind with
    | .ofType ty => Layout.plain ty && !hasSub inWord (joinComma g.names)
    | _ => true

theorem VarGroup.plain_iff {g : VarGroup (List Char)} : g.plain = true ↔ g.Plain := by
  unfold VarGroup.plain VarGroup.Plain
  cases g.kind <;> simp [plainName_iff, Layout.plain_iff, List.all_eq_true, and_assoc]

/-- Whether a hypothesis's formula is plain, and its label has no closing
brace. -/
def Hyp.plain (hy : Hyp (List Char)) : Bool :=
  Layout.plain hy.formula && match hy.label with
    | some n => !n.contains '}'
    | none => true

theorem Hyp.plain_iff {hy : Hyp (List Char)} : hy.plain = true ↔ hy.Plain := by
  unfold Hyp.plain Hyp.Plain
  cases hy.label <;> simp [Layout.plain_iff]

/-- Whether a sentence's parts are plain. -/
def Prose.plain : Prose (List Char) (List Char) → Bool
  | .define f => Layout.plain f
  | .statement s => s.vars.all VarGroup.plain && s.hyps.all Hyp.plain && s.concl.plain

theorem Prose.plain_iff : ∀ {pr : Prose (List Char) (List Char)}, pr.plain = true ↔ pr.Plain
  | .define _ => Layout.plain_iff
  | .statement _ => by
    simp [Prose.plain, Prose.Plain, List.all_eq_true, VarGroup.plain_iff, Hyp.plain_iff, Concl.plain_iff, and_assoc]

/-! ## The rules figure

The `rules` view of an inductive predicate is a mathpartir figure: one
`\inferrule` per constructor, its premises above the line and its
conclusion below, labelled, and the rules separated by `\and`. A
`latex_rules` style with `label_macro` writes `\macro{Key}{label}%` before
each rule, so that prose can refer to it. The layout prints the figure line
by line; the parser reads the lines back and the rules off them. -/

/-! ### What the rules view says -/

/-- The `\macro{Key}{label}%` written before a rule, when the style asks for
it. -/
structure Mark where
  /-- the macro's name -/
  name : List Char
  /-- the rule's key: its name, without spaces -/
  key : List Char

/-- A rule, as the rules view shows it. The formulas are `α`, as for prose. -/
structure Rule (α : Type) where
  /-- its label macro, if the style writes one -/
  mark : Option Mark
  /-- its label -/
  label : List Char
  /-- its premises -/
  premises : List α
  /-- its conclusion -/
  concl : α
  deriving Inhabited

/-- Apply `f` to the formulas of a rule. -/
def Rule.map {α β : Type} (f : α → β) (ru : Rule α) : Rule β :=
  { mark := ru.mark, label := ru.label, premises := ru.premises.map f, concl := f ru.concl }

/-- `Rule.map`, in a monad: the premises, then the conclusion. -/
def Rule.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (ru : Rule α) : m (Rule β) := do
  return { mark := ru.mark, label := ru.label, premises := ← ru.premises.mapM f, concl := ← f ru.concl }

/-- An item of a figure: a rule, or a name that is no constructor. -/
inductive Item (α : Type)
  /-- a rule -/
  | rule (ru : Rule α)
  /-- a name that is no constructor, left as a comment -/
  | missing (name : List Char)

/-- `Item.map`: a rule's formulas mapped; a missing name kept. -/
def Item.map {α β : Type} (f : α → β) : Item α → Item β
  | .rule ru => .rule (ru.map f)
  | .missing n => .missing n

/-- `Item.map`, in a monad. -/
def Item.mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) : Item α → m (Item β)
  | .rule ru => .rule <$> ru.mapM f
  | .missing n => pure (.missing n)

/-- Rules, as the items of a figure. -/
def ruleItems {α : Type} (rs : List (Rule α)) : List (Item α) := rs.map .rule

/-! ### Lines -/

/-- A line of the figure. -/
inductive Line
  /-- an empty line -/
  | blank
  /-- `\begin{mathpar}` -/
  | beginK
  /-- `\end{mathpar}` -/
  | endK
  /-- `\and`, between rules -/
  | andK
  /-- `  {`, opening the premises -/
  | openK
  /-- `  { }`, no premises -/
  | openEmpty
  /-- `  }`, closing the premises -/
  | closeK
  /-- `\inferrule[label]` -/
  | header (label : List Char)
  /-- `\macro{Key}{label}%`, before the header -/
  | mark (m : Mark) (label : List Char)
  /-- a premise, indented -/
  | line (text : List Char)
  /-- `  { f }`, the conclusion -/
  | concl (f : List Char)
  /-- `% name is not a constructor` -/
  | comment (name : List Char)

/-- `\inferrule[` -/
def inferOpen : List Char := "\\inferrule[".toList
/-- The indentation of a premise. -/
def indent : List Char := "    ".toList
/-- `  { `, before the conclusion. -/
def conclOpen : List Char := "  { ".toList
/-- ` }`, after the conclusion. -/
def conclClose : List Char := " }".toList
/-- ` \\`, after a premise that another follows. -/
def lineBreak : List Char := " \\\\".toList

/-- The text of a line. -/
def lineText : Line → List Char
  | .blank => []
  | .beginK => "\\begin{mathpar}".toList
  | .endK => "\\end{mathpar}".toList
  | .andK => "\\and".toList
  | .openK => "  {".toList
  | .openEmpty => "  { }".toList
  | .closeK => "  }".toList
  | .header label => inferOpen ++ (label ++ [']'])
  | .mark m label => '\\' :: (m.name ++ '{' :: (m.key ++ '}' :: '{' :: (label ++ ['}', '%'])))
  | .line text => indent ++ text
  | .concl f => conclOpen ++ (f ++ conclClose)
  | .comment name => "% ".toList ++ name ++ " is not a constructor".toList

/-- Lines, each ended by a newline but the last. -/
def joinLines : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: l' :: ls => l ++ '\n' :: joinLines (l' :: ls)

/-! ### The layout -/

/-- The premises, one per line, each but the last ended by ` \\`. -/
def premiseLines : List (List Char) → List Line
  | [] => []
  | [pm] => [.line pm]
  | pm :: pm' :: ps => .line (pm ++ lineBreak) :: premiseLines (pm' :: ps)

/-- A rule's body: its premises between braces, if any, then its conclusion. -/
def bodyLines : List (List Char) → List Char → List Line
  | [], c => [.openEmpty, .concl c]
  | pm :: ps, c => .openK :: (premiseLines (pm :: ps) ++ [.closeK, .concl c])

/-- A rule's mark, if it has one. -/
def markLines : Option Mark → List Char → List Line
  | some m, label => [.mark m label]
  | none, _ => []

/-- A rule's lines: its mark, its header, its body. -/
def ruleLines (ru : Rule (List Char)) : List Line :=
  markLines ru.mark ru.label ++ .header ru.label :: bodyLines ru.premises ru.concl

/-- An item's lines: a rule between blank lines, then `\and`; or a comment. -/
def itemLines : Item (List Char) → List Line
  | .rule ru => .blank :: (ruleLines ru ++ [.blank, .andK])
  | .missing name => [.comment name]

/-- The lines less a final `\and`. -/
def trimAnd : List Line → List Line
  | [] => []
  | [.andK] => []
  | l :: ls => l :: trimAnd ls

/-- The figure's lines: `\begin{mathpar}`, the items' lines less the `\and`
after the last, `\end{mathpar}`. -/
def figureLines (items : List (Item (List Char))) : List Line :=
  .beginK :: trimAnd (items.map itemLines).flatten ++ [.endK]

/-- The text of the figure. -/
def figureChars (items : List (Item (List Char))) : List Char :=
  joinLines ((figureLines items).map lineText)

/-- The rules layout, as a string. -/
def figureLayout (items : List (Item (List Char))) : String :=
  String.ofList (figureChars items)

/-! ### The lexer -/

/-- The lines of the text, split at newlines, the current one held
reversed. -/
def linesGo : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: cs, cur => if c = '\n' then cur.reverse :: linesGo cs [] else linesGo cs (c :: cur)

/-- The lines of the text. -/
def lines (cs : List Char) : List (List Char) := linesGo cs []

/-- The text after a prefix, if it has it. -/
def dropPrefix (pre l : List Char) : Option (List Char) :=
  if pre.isPrefixOf l then some (l.drop pre.length) else none

/-- The text before a suffix, if it has it. -/
def dropSuffix (suf l : List Char) : Option (List Char) :=
  (dropPrefix suf.reverse l.reverse).map List.reverse

/-- The label of a mark, before its `}%`. -/
def markLabel (m k : List Char) : Option (List Char) → Option Line
  | some tail => (dropSuffix ['}', '%'] tail).map (.mark ⟨m, k⟩)
  | none => none

/-- A mark's key, between its braces, then its label. -/
def markKey (m rest : List Char) : Option Line :=
  let k := rest.takeWhile (· ≠ '}')
  markLabel m k (dropPrefix "}{".toList (rest.drop k.length))

/-- A mark's macro, up to its first brace, then its key. -/
def markAfter : Option (List Char) → Option Line
  | some rest =>
    let m := rest.takeWhile (· ≠ '{')
    markKey m (rest.drop (m.length + 1))
  | none => none

/-- A header's label, before its `]`. -/
def headerOf : Option (List Char) → Option Line
  | some rest => (dropSuffix [']'] rest).map .header
  | none => none

/-- A line after a backslash: a keyword, a mark (which ends in `%`), or a
header. -/
def backslashLine (l : List Char) : Option Line :=
  if l = "begin{mathpar}".toList then some .beginK
  else if l = "end{mathpar}".toList then some .endK
  else if l = "and".toList then some .andK
  else if l.getLast? = some '%' then markAfter (some l)
  else headerOf (dropPrefix "inferrule[".toList l)

/-- A line after `  {`: the opening of the premises, `  { }`, or the
conclusion. -/
def braceLine : List Char → Option Line
  | [] => some .openK
  | [' ', '}'] => some .openEmpty
  | ' ' :: rest => (dropSuffix conclClose rest).map .concl
  | _ => none

/-- A line after two spaces: a premise, a brace, or the closing brace. -/
def spaceLine : List Char → Option Line
  | ' ' :: ' ' :: text => some (.line text)
  | '{' :: rest => braceLine rest
  | ['}'] => some .closeK
  | _ => none

/-- A line read back. -/
def lineOf : List Char → Option Line
  | [] => some .blank
  | ' ' :: ' ' :: l => spaceLine l
  | '\\' :: l => backslashLine l
  | _ => none

/-- A line, onto lines. -/
def lexCons : Option Line → Option (List Line) → Option (List Line)
  | some t, some ts => some (t :: ts)
  | _, _ => none

/-- The lines read back. -/
def lexLines : List (List Char) → Option (List Line)
  | [] => some []
  | l :: ls => lexCons (lineOf l) (lexLines ls)

/-! ### The parser -/

mutual
/-- The premises up to the closing brace, onto `ps` (held reversed). -/
def parsePremises (ps : List (List Char)) : List Line → Option (List (List Char) × List Line)
  | .line pm :: ls => premiseNext ps pm ls
  | _ => none
termination_by ls => (ls.length, 0)

/-- After a premise: the closing brace, so it was the last; or another, so it
ends in ` \\`. -/
def premiseNext (ps : List (List Char)) (pm : List Char) : List Line →
    Option (List (List Char) × List Line)
  | .closeK :: ls => some ((pm :: ps).reverse, ls)
  | .line pm' :: ls => unbreak ps (dropSuffix lineBreak pm) (.line pm' :: ls)
  | _ => none
termination_by ls => (ls.length, 2)

/-- A premise less its ` \\`, then the rest. -/
def unbreak (ps : List (List Char)) : Option (List Char) → List Line →
    Option (List (List Char) × List Line)
  | some pm, ls => parsePremises (pm :: ps) ls
  | none, _ => none
termination_by _ ls => (ls.length, 1)
end

/-- The rule, once its premises are read: its conclusion follows them. -/
def withPremises (mark : Option Mark) (label : List Char) :
    Option (List (List Char) × List Line) → Option (Rule (List Char) × List Line)
  | some (ps, .concl c :: ls) => some (⟨mark, label, ps, c⟩, ls)
  | _ => none

/-- A rule's body: no premises and its conclusion, or its premises. -/
def parseBody (mark : Option Mark) (label : List Char) : List Line →
    Option (Rule (List Char) × List Line)
  | .openEmpty :: .concl c :: ls => some (⟨mark, label, [], c⟩, ls)
  | .openK :: ls => withPremises mark label (parsePremises [] ls)
  | _ => none

/-- A rule: its mark, if any, then its header, then its body. -/
def parseRule : List Line → Option (Rule (List Char) × List Line)
  | .mark m label :: .header label' :: ls =>
    if label = label' then parseBody (some m) label ls else none
  | .header label :: ls => parseBody none label ls
  | _ => none

/-- A rule, which must end its chunk. -/
def ruleOf : Option (Rule (List Char) × List Line) → Option (Rule (List Char))
  | some (ru, [.blank]) => some ru
  | _ => none

/-- A chunk between `\and`s: a blank line, then a rule. -/
def parseChunk : List Line → Option (Rule (List Char))
  | .blank :: ls => ruleOf (parseRule ls)
  | _ => none

/-- A rule, onto rules. -/
def consRule : Option (Rule (List Char)) → Option (List (Rule (List Char))) →
    Option (List (Rule (List Char)))
  | some ru, some rs => some (ru :: rs)
  | none, _ => none
  | some _, none => none

/-- The rules of the chunks. -/
def parseChunks : List (List Line) → Option (List (Rule (List Char)))
  | [] => some []
  | ch :: chs => consRule (parseChunk ch) (parseChunks chs)

/-- The chunks between `\and` lines, the current one held reversed. -/
def chunks (cur : List Line) : List Line → List (List Line)
  | [] => [cur.reverse]
  | .andK :: ls => cur.reverse :: chunks [] ls
  | l :: ls => chunks (l :: cur) ls

/-- The lines before the final `\end{mathpar}`. -/
def bodyOf : List Line → Option (List Line)
  | [] => none
  | [.endK] => some []
  | l :: ls => (bodyOf ls).map (List.cons l)

/-- The rules of a body. -/
def rulesOf : Option (List Line) → Option (List (Rule (List Char)))
  | some ls => parseChunks (chunks [] ls)
  | none => none

/-- The figure's rules: none between `\begin{mathpar}` and `\end{mathpar}`,
or those of its body. -/
def figureOf : List Line → Option (List (Rule (List Char)))
  | [.beginK, .endK] => some []
  | .beginK :: ls => rulesOf (bodyOf ls)
  | _ => none

/-- The figure of the lines, if they lex. -/
def ofLines : Option (List Line) → Option (List (Rule (List Char)))
  | some ls => figureOf ls
  | none => none

/-- The rules of a figure, read back from its text. -/
def figure (cs : List Char) : Option (List (Rule (List Char))) :=
  ofLines (lexLines (lines cs))

/-! ### Plain rules

The parser undoes the layout when no formula, label, macro or key holds a
newline, a macro's name holds no `{` and a key no `}`. -/

/-- A mark the lexer takes apart. -/
def Mark.Plain (m : Mark) : Prop :=
  '\n' ∉ m.name ∧ '{' ∉ m.name ∧ '\n' ∉ m.key ∧ '}' ∉ m.key

/-- A rule whose lines each hold one line. -/
def Rule.Plain (ru : Rule (List Char)) : Prop :=
  '\n' ∉ ru.label ∧ (∀ pm ∈ ru.premises, '\n' ∉ pm) ∧ '\n' ∉ ru.concl ∧
    match ru.mark with
    | some m => m.Plain
    | none => True

/-! #### Deciding it

As for prose: the extractor decides plainness of each rule before it writes
the figure, and reports a rule that is not plain as not validated. -/

/-- Whether a mark is one the lexer takes apart. -/
def Mark.plain (m : Mark) : Bool :=
  !m.name.contains '\n' && !m.name.contains '{' && !m.key.contains '\n' && !m.key.contains '}'

theorem Mark.plain_iff {m : Mark} : m.plain = true ↔ m.Plain := by
  simp [Mark.plain, Mark.Plain, and_assoc]

/-- Whether a rule's lines each hold one line. -/
def Rule.plain (ru : Rule (List Char)) : Bool :=
  !ru.label.contains '\n' && ru.premises.all (fun pm => !pm.contains '\n') && !ru.concl.contains '\n' &&
    match ru.mark with
    | some m => m.plain
    | none => true

theorem Rule.plain_iff {ru : Rule (List Char)} : ru.plain = true ↔ ru.Plain := by
  unfold Rule.plain Rule.Plain
  cases ru.mark <;> simp [Mark.plain_iff, List.all_eq_true, and_assoc]

end Imprimatur.Layout
