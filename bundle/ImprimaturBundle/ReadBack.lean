/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap

/-!
# Reading renderings back

Translation validation (DESIGN §18.4, docs/verified-validator.md): the
notation in scope is a grammar over TeX tokens, and a rendered formula must
have exactly one reading in it, the reading the renderer expected. This
module is the reading back: tokens, readings as trees, the grammar's
symbols and their compilation, the parser that counts readings, and the
matching of a reading against the expected one. The source is
`bundle/ReadBack.lean`, copied into both packages (`extract/Imprimatur/
ReadBack.lean`, `splice/Imprimatur/ReadBack.lean`); the lint keeps the
copies equal. It holds definitions only, every one total, and depends on
Lean's core and `Std.HashMap` only, so that the theorems about it, proved in
the splice package, are about the functions the extractor runs.

**Sorts** are a parameter, `SortAlgebra`: how sorts are compared, how a
hole's sort is specialised by the type variables bound so far, and how a
hole's filling binds them. The extractor instantiates it with Lean's types;
the theorems hold for every algebra.

**The parser** is a memoised chart parser. It is total by a fuel that bounds
its depth, and reports when it gave up: `over` (the work budget, or the
fuel), `pruned` (a reading of a question past `readingCap`, or a variant of a reading
past the cap, dropped), `cut` (a question asked again while being asked,
which only a production whose body is a hole and nothing else brings
about). A formula with a flag set is not validated.

**Coercions** are invisible, and chain: a reading through one may be a
reading through another. A chain applies each coercion's argument sort
once, and casts no cast (`Chain`), so chains are finite. The rule is
decided by the coercions on the chain alone, never by the sort asked for,
so that the renderer can obey it: it hides only the chains the parser
reads (docs/coercion-chains.md, route A).
-/

namespace Imprimatur.Validate

/-! ## Tokens -/

/-- `\LeanMathCode{` -/
def codeOpen : List Char := "\\LeanMathCode{".toList

/-- How many characters reach the brace that closes `depth` open ones, a
`\`-escaped character skipped with its escape. -/
def toClose : List Char → Nat → Nat
  | [], _ => 0
  | '\\' :: _ :: cs, depth => 2 + toClose cs depth
  | ['\\'], _ => 1
  | '{' :: cs, depth => 1 + toClose cs (depth + 1)
  | '}' :: cs, depth => if depth ≤ 1 then 1 else 1 + toClose cs (depth - 1)
  | _ :: cs, depth => 1 + toClose cs depth

/-- `\LeanRef{` -/
def refOpen : List Char := "\\LeanRef{".toList

theorem refOpen_length : refOpen.length = 9 := by decide

/-- The wrapper around a variable's name, `\LeanVar{type}{name}`
(docs/variable-types.md): dropped like `\LeanRef`, its first argument the
type, balanced, as a key is. As long as `\LeanRef{`. -/
def varOpen : List Char := "\\LeanVar{".toList

theorem varOpen_length : varOpen.length = 9 := by decide

-- The lengths' lemmas serve some of the recursive calls each.
set_option linter.unusedSimpArgs false in
/-- The text without its `\LeanRef{constant}{…}` wrappers, which link a
notation's own symbols to the constant's row in the index of notation
(docs/constant-types.md): the macro and its first argument go, with the
braces of the second, whose content is kept and stripped in turn. The
symbols read as they are written without the links. -/
def stripRefs : List Char → List Char
  | [] => []
  | c :: cs =>
    if refOpen.isPrefixOf (c :: cs) || varOpen.isPrefixOf (c :: cs) then
      -- Past `\LeanRef{` or `\LeanVar{`, then past the `}` that closes the
      -- constant, or the type.
      let rest := (c :: cs).drop refOpen.length
      let rest := rest.drop (toClose rest 1)
      if rest.head? = some '{' then
        let body := rest.tail
        let m := toClose body 1
        -- A wrapper left open runs to the end.
        if body[m - 1]? = some '}' then stripRefs (body.take (m - 1)) ++ stripRefs (body.drop m)
        else stripRefs body
      else stripRefs rest
    else c :: stripRefs cs
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.length_take, List.length_drop, List.length_tail, List.length_cons, refOpen_length])
  all_goals omega

/-- The commands that only make space, by name: how wide a gap is, or that
there is one, is not something a reader can be relied on to see, so none is
a token (#43). -/
def spacingWords : List String :=
  ["quad", "qquad", "enspace", "thinspace", "medspace", "thickspace",
   "negthinspace", "negmedspace", "negthickspace", "space", "nobreakspace"]

/-- The control symbols that only make space, by their character: `\,`,
`\:`, `\>`, `\;`, `\!`, and `\ `, at the end of a line too. -/
def spacingSymbols : List Char := [',', ':', '>', ';', '!', ' ', '\n', '\t']

/-- A character, onto the tokens before it (held reversed). A digit joins the
number it continues, whatever space is between, since `1\,1` prints as `11`
does but for the gap. The one digit that `_` or `^` takes without braces is
the whole of its script, and is not continued: `x_12` prints as `x_{1}2`. -/
def pushChar (c : Char) (acc : List String) : List String :=
  match acc with
  | t :: before =>
    if c.isDigit ∧ t.toList.all Char.isDigit ∧ before.head? ≠ some "_" ∧ before.head? ≠ some "^" then
      String.ofList (t.toList ++ [c]) :: before
    else c.toString :: acc
  | [] => [c.toString]

/-- Tokens, onto `acc` (held reversed): control words (`\vdash`), control
symbols (`\{`), numbers, and other characters one by one. Space is dropped,
typed (` `, `~`) or commanded (`spacingWords`, `spacingSymbols`): two texts
that differ in nothing else are read alike. `\LeanMathCode{…}`, Lean's own rendering of what has no
notation, is one opaque token, and `\LeanBreak` (a line break) is dropped. -/
def tokenizeGo : List Char → List String → List String
  | [], acc => acc.reverse
  | ['\\'], acc => acc.reverse
  | '\\' :: d :: rest, acc =>
    if d.isAlpha then
      let name := (d :: rest).takeWhile Char.isAlpha
      let after := (d :: rest).drop name.length
      if name = "LeanMathCode".toList ∧ after.head? = some '{' then
        -- One opaque token, to the matching brace.
        let n := toClose after.tail 1
        tokenizeGo (after.tail.drop n) (String.ofList (codeOpen ++ after.tail.take n) :: acc)
      else if name = "LeanBreak".toList ∨ String.ofList name ∈ spacingWords then tokenizeGo after acc
      else tokenizeGo after (String.ofList ('\\' :: name) :: acc)
    else
      -- A control symbol: one character after the backslash.
      tokenizeGo rest (if d ∈ spacingSymbols then acc else String.ofList ['\\', d] :: acc)
  | c :: cs, acc =>
    if c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '~' then tokenizeGo cs acc else tokenizeGo cs (pushChar c acc)
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.length_cons, List.length_drop, List.length_tail])
  all_goals omega

/-- TeX tokens, of the text without its `\LeanRef` wrappers (`stripRefs`). -/
def tokenize (s : String) : Array String := (tokenizeGo (stripRefs s.toList) []).toArray

/-! ## Readings -/

/-- A reading: a tree named by what it reads as (a production's name, an
atom's TeX, a bound variable's name), with its children in the order of the
rule's pattern. -/
inductive Reading where
  /-- A reading named `name`, with its children. -/
  | node (name : String) (kids : List Reading)
  deriving Inhabited

mutual
/-- A reading printed as `deriving Repr` prints it, written out so that it
is total (the derived instance is `partial`); the transcript keys its judgements
by this text, so the format is the derived one to the character. -/
def Reading.fmt : Reading → Nat → Std.Format
  | .node n ks, prec => Repr.addAppParen (.group (.nest (if prec >= max_prec then 1 else 2)
      (.text "Imprimatur.Validate.Reading.node" ++ .line ++ reprArg n ++ .line ++
        .bracket "[" (.joinSep (Reading.fmtList ks) ("," ++ .line)) "]"))) prec
termination_by r _ => sizeOf r
/-- Readings printed, for a list. -/
def Reading.fmtList : List Reading → List Std.Format
  | [] => []
  | r :: rs => Reading.fmt r 0 :: Reading.fmtList rs
termination_by rs => sizeOf rs
end

instance : Repr Reading := ⟨Reading.fmt⟩

mutual
/-- A reading as the bundle writes it: `name`, or `name[kid; kid]`. -/
def Reading.text : Reading → String
  | .node n [] => n
  | .node n (k :: ks) => n ++ "[" ++ Reading.textList (k :: ks) ++ "]"
termination_by r => sizeOf r

/-- Readings, separated by `; `. -/
def Reading.textList : List Reading → String
  | [] => ""
  | [k] => k.text
  | k :: k' :: ks => k.text ++ "; " ++ Reading.textList (k' :: ks)
termination_by ks => sizeOf ks
end

mutual
/-- Readings equal. -/
def Reading.beq : Reading → Reading → Bool
  | .node n ks, .node n' ks' => n == n' && Reading.beqList ks ks'
termination_by r _ => sizeOf r

/-- Lists of readings equal. -/
def Reading.beqList : List Reading → List Reading → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => Reading.beq k k' && Reading.beqList ks ks'
  | _, _ => false
termination_by ks _ => sizeOf ks
end

instance : BEq Reading := ⟨Reading.beq⟩

/-- The productions that are application. -/
def appNames : List String :=
  ["application", "application f(a)", "application f_{a}", "DFunLike.coe", "CoeFun.coe"]

/-- An application, of `fs` (the function, or the parts of an application
in function position, which is the same application) to `rest`: a constant
applied is the constant's own reading (`\mathsf{inr}\,y` by a rule for
`Sum.inr` alone and by one for `Sum.inr j` is one term), so a constant's name
in function position names the node. -/
def appOf (fs rest : List Reading) : Reading :=
  match fs with
  | [.node n []] =>
    if n.contains '.' && !n.contains '\\' && !n.contains '[' then .node n rest
    else .node "app" (fs ++ rest)
  | _ => .node "app" (fs ++ rest)

/-- Children in the order of the rule's pattern, from the order the template
shows them, when the rule gives one for this many. A variable the template
shows twice (`#s \ne -2(#n + 1) \text{ for every } #n`) has two children
for one variable: they are one child when they read alike, and a child that
reads as nothing, `?`, when they do not, so that the text names the same
variable at both places or denotes nothing. -/
def reorder (order : Option (Array Nat)) (kids : Array Reading) : List Reading :=
  match order with
  | some o =>
    if o.size == kids.size then
      let sorted := (o.zip kids).toList.mergeSort (fun a b => a.1 ≤ b.1)
      sorted.foldl (init := ([] : List (Nat × Reading))) (fun acc (i, k) =>
        match acc with
        | (j, k') :: rest =>
          if i == j then (j, if k.text == k'.text then k' else .node "?" []) :: rest
          else (i, k) :: acc
        | [] => [(i, k)]) |>.reverse.map (·.2)
    else kids.toList
  | none => kids.toList

/-- The reading of a production named `name` with these children.
Application, however written, is one reading: `f\,a`, `f(a)`, `f_{a}`, and
`⇑f a` through the coercion to a function, which is invisible; and
`f(a)(b)` is `f` applied to `a` and `b`. -/
def mkReading (name : String) (order : Option (Array Nat)) (kids : Array Reading) : Reading :=
  let kids := reorder order kids
  if appNames.contains name then
    match kids with
    | .node "app" inner :: rest => appOf inner rest
    | f :: rest => appOf [f] rest
    | [] => .node "app" []
  else .node name kids

/-! ## The grammar -/

/-- A symbol of a production. -/
inductive Sym where
  /-- A terminal. -/
  | tok (t : String)
  /-- An expression of a sort, at a minimum precedence. -/
  | hole (sort : String) (prec : Nat)
  /-- A bound variable's name. -/
  | var
  /-- One or more repetitions of `elem`, separated by `sep`, at least `min`. -/
  | list (elem : List Sym) (sep : List String) (min : Nat)
  deriving Inhabited, Repr

mutual
/-- Symbols are decidably equal, by structural recursion through a list's
elements, so that `decide` evaluates it (a paper proves facts about the
grammar of a formula this way). -/
def Sym.decEq : (a b : Sym) → Decidable (a = b)
  | .tok t, .tok t' =>
    if h : t = t' then .isTrue (by rw [h]) else .isFalse fun e => h (Sym.tok.inj e)
  | .hole s p, .hole s' p' =>
    if h : s = s' ∧ p = p' then .isTrue (by rw [h.1, h.2])
    else .isFalse fun e => h (Sym.hole.inj e)
  | .var, .var => .isTrue rfl
  | .list es ss m, .list es' ss' m' =>
    match Sym.decEqList es es' with
    | .isTrue h =>
      if h' : ss = ss' ∧ m = m' then .isTrue (by rw [h, h'.1, h'.2])
      else .isFalse fun e => h' ⟨(Sym.list.inj e).2.1, (Sym.list.inj e).2.2⟩
    | .isFalse h => .isFalse fun e => h (Sym.list.inj e).1
  | .tok _, .hole .. => .isFalse nofun
  | .tok _, .var => .isFalse nofun
  | .tok _, .list .. => .isFalse nofun
  | .hole .., .tok _ => .isFalse nofun
  | .hole .., .var => .isFalse nofun
  | .hole .., .list .. => .isFalse nofun
  | .var, .tok _ => .isFalse nofun
  | .var, .hole .. => .isFalse nofun
  | .var, .list .. => .isFalse nofun
  | .list .., .tok _ => .isFalse nofun
  | .list .., .hole .. => .isFalse nofun
  | .list .., .var => .isFalse nofun

/-- Lists of symbols are decidably equal. -/
def Sym.decEqList : (as bs : List Sym) → Decidable (as = bs)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs =>
    match Sym.decEq a b, Sym.decEqList as bs with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse fun e => h (List.cons.inj e).1
    | _, .isFalse h' => .isFalse fun e => h' (List.cons.inj e).2
  | [], _ :: _ => .isFalse nofun
  | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq Sym := Sym.decEq

/-- A production: what it reads as, its sort and precedence, its symbols. -/
structure Prod where
  /-- What it reads as (a constant, a built-in form), for messages. -/
  name : String
  /-- The sort of what it produces. -/
  sort : String
  /-- Its precedence. -/
  prec : Nat
  /-- Its symbols. -/
  syms : List Sym
  /-- A coercion: one hole, and the result has that hole's precedence. -/
  coercion : Bool := false
  /-- An atom that is a variable's name. -/
  isVar : Bool := false
  /-- A flattened chain (`flatten`), which the notation declares
  associative: its operands are never the same chain. -/
  chain : Bool := false
  /-- For a rule's production without lists, the position in the pattern
  of each child, in the order the template shows them. -/
  order : Option (Array Nat) := none
  deriving Inhabited, Repr, DecidableEq

/-- A symbol after compilation: lists become their first element followed
by a *tail*, a nonterminal for the rest. -/
inductive ASym where
  /-- A terminal. -/
  | tok (t : String)
  /-- An expression of a sort, at a minimum precedence, other than one
  made by production `excl` (an operand of a chain). -/
  | hole (sort : String) (prec : Nat) (excl : Option Nat := none)
  /-- A bound variable's name. -/
  | var
  /-- The rest of list `l`, with `r` more elements required. -/
  | tail (l : Nat) (r : Nat)
  deriving Inhabited, Repr, DecidableEq, Hashable

/-- The lists of a grammar: each element and separator, compiled. -/
abbrev Lists := Array (Array ASym × Array ASym)

mutual
/-- Compile symbols, collecting lists. The holes of a chain (production
`chain`) exclude it. -/
def compileSyms (chain : Option Nat) : List Sym → Lists → Array ASym × Lists
  | [], lists => (#[], lists)
  | s :: ss, lists =>
    let (a, lists) := compileSym chain s lists
    let (b, lists) := compileSyms chain ss lists
    (a ++ b, lists)

/-- Compile one symbol. -/
def compileSym (chain : Option Nat) : Sym → Lists → Array ASym × Lists
  | .tok t, lists => (#[.tok t], lists)
  | .hole so p, lists => (#[.hole so p chain], lists)
  | .var, lists => (#[.var], lists)
  | .list elem sep min, lists =>
    let (e, lists) := compileSyms chain elem lists
    let idx := lists.size
    (e.push (.tail idx (min - 1)), lists.push (e, (sep.map ASym.tok).toArray))
end

/-- A compiled grammar. -/
structure Grammar where
  /-- The productions, with their compiled bodies. -/
  prods : Array (Prod × Array ASym)
  /-- The lists: element and separator, compiled. -/
  lists : Lists
  /-- For the tests of the chain rule only: bound chains by this plain count
  of coercions instead of the rule (`Chain.count`). -/
  count : Option Nat := none
  /-- The brackets, opening and closing, that every body closes as it opens
  them (`Grammar.balances`): what a hole reads is then balanced in them too,
  so the parser looks for its end only where they are (`balancedEnds`). -/
  pairs : List (String × String) := []
  deriving Repr, DecidableEq

/-- The depth of a bracket after a token, from the depth before it: none
where it closes what is not open. -/
def depthStep (o c t : String) (d : Nat) : Option Nat :=
  if t == o then some (d + 1) else if t == c then (if d == 0 then none else some (d - 1)) else some d

/-- The depth of a bracket after a body's own tokens. -/
def bodyDepth (o c : String) : List ASym → Nat → Option Nat
  | [], d => some d
  | .tok t :: rest, d => (depthStep o c t d).bind (bodyDepth o c rest)
  | _ :: rest, d => bodyDepth o c rest d

/-- The brackets a grammar may balance. -/
def brackets : List (String × String) := [("(", ")"), ("[", "]"), ("{", "}")]

/-- Whether every body of the grammar, and every list's separator and
element, closes a bracket as it opens it. One with `[a, b)` does not. -/
def Grammar.balances (g : Grammar) (oc : String × String) : Bool :=
  brackets.contains oc &&
  g.prods.all (fun (_, body) => bodyDepth oc.1 oc.2 body.toList 0 == some 0) &&
  g.lists.all (fun (elem, sep) => bodyDepth oc.1 oc.2 (sep ++ elem).toList 0 == some 0)

/-- A grammar with the brackets it balances. -/
def Grammar.withPairs (g : Grammar) : Grammar := { g with pairs := brackets.filter g.balances }

/-- Add productions to a grammar. -/
def Grammar.extend (g : Grammar) (ps : Array Prod) : Grammar :=
  (ps.foldl (fun g p =>
    let (b, lists) := compileSyms (if p.chain then some g.prods.size else none) p.syms g.lists
    { g with prods := g.prods.push (p, b), lists }) g).withPairs

/-- Compile productions into a grammar. -/
def Grammar.of (ps : Array Prod) : Grammar := Grammar.extend { prods := #[], lists := #[] } ps

/-- The leaf production of an atom the renderer wrote (a variable's name,
a literal, a constant without notation): its TeX as its symbols, at its
sort, atomic. -/
def atomProd (tex sort : String) (isVar : Bool := false) : Prod :=
  { name := tex, sort, prec := 1024, isVar, syms := (tokenize tex).toList.map .tok }

/-- Whether a production could read some of a formula: every token of it
occurs among the formula's tokens (a list's element tokens too). A
production with a token the formula lacks reads none of it, so a
formula's grammar need not hold it. -/
def present (ts : Array String) (p : Prod) : Bool := p.syms.all fun
  | .tok t => ts.contains t
  | .list elem _ _ => elem.all fun | .tok t => ts.contains t | _ => true
  | _ => true

/-- A formula's grammar, as the validator builds it: the productions of
the notation whose tokens all occur in the formula, then its atoms',
compiled. -/
def formulaGrammar (prods atoms : Array Prod) (ts : Array String) : Grammar :=
  Grammar.of (prods.filter (present ts) ++ atoms)

/-! ## Sorts -/

/-- A sort that is a rule's type variable (`?α`): its holes of that sort
must agree (DESIGN §18.3). -/
def isTyVar (s : String) : Bool := s.startsWith "?"

/-- A binding of a production's type variables to sorts. -/
abbrev Env := Array (String × String)

/-- How sorts behave: the parser's parameter. -/
structure SortAlgebra where
  /-- Sorts compatible: the first found where the second is expected. -/
  compat : String → String → Bool
  /-- The sort a hole expects, under the type variables bound so far. -/
  expected : Env → String → String
  /-- Bind a hole's type variables to the parts of the sort of what fills it. -/
  bind : Env → String → String → Env
  /-- A sort that stands for any sort: the unknown sort, or a type variable
  alone. A coercion of such a sort is a cast, and a cast of a cast is a
  cast, so the parser does not chain them. -/
  anySort : String → Bool

/-- The sorts on a chain of coercions with `k` added, kept sorted and
without repeats: a question is the same whatever order its chain was made
in. -/
def chainWith (k : String) : List String → List String
  | [] => [k]
  | k' :: ks => if k < k' then k :: k' :: ks else if k == k' then k' :: ks else k' :: chainWith k ks

/-- What a question knows of the chain of invisible coercions it is the
argument of: the argument sorts of the coercions above it, and whether a
cast (`forgetful`) is above. A chain applies a coercion only if no coercion
above it has the same argument sort, and casts no cast, so chains are
finite. The rule mentions the coercions on the chain alone, never the sort
asked for at its top, so that the renderer, which cannot know that sort,
can obey it (docs/coercion-chains.md, route A). -/
structure Chain where
  /-- the argument sorts of the coercions above, as a set -/
  visited : List String
  /-- whether a cast is above -/
  cast : Bool
  /-- for the tests of the rule only: how many coercions of any kind may
  still be applied, a plain count in place of the rule -/
  count : Option Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A coercion forgets its argument's sort (a cast): its sort stands for any
sort and its hole's sort does not mention it, so what it yields does not
depend on what it is given (`Nat.cast : Nat → *`). A cast of a cast is a
cast, so chains apply one at most. -/
def forgetful (A : SortAlgebra) (pr : Prod) (s' : String) : Bool :=
  A.anySort pr.sort && (s'.splitOn pr.sort).length == 1

/-- Whether the chain lets coercion `pr`, of hole sort `s'`, be applied. -/
def Chain.allows (A : SortAlgebra) (ch : Chain) (pr : Prod) (s' : String) : Bool :=
  match ch.count with
  | some n => 0 < n
  | none => !ch.visited.contains (A.expected #[] s') && !(forgetful A pr s' && ch.cast)

/-- The chain below coercion `pr`, of hole sort `s'`. -/
def Chain.push (A : SortAlgebra) (ch : Chain) (pr : Prod) (s' : String) : Chain :=
  match ch.count with
  | some n => { ch with count := some (n - 1) }
  | none => { ch with visited := chainWith (A.expected #[] s') ch.visited, cast := ch.cast || forgetful A pr s' }

/-- The chain at a hole, in parentheses, in a group, or at the top: nothing
above; or, for the tests of the rule (`Grammar.count` set), a plain count
of coercions. -/
def Grammar.chain0 (g : Grammar) : Chain := { visited := [], cast := false, count := g.count }

/-- The first symbol of production `k`. -/
def headSym (g : Grammar) (k : Nat) : Option ASym := (g.prods[k]?.map (·.2)).bind (·[0]?)

/-- Whether production `k` is a coercion. -/
def isCoe (g : Grammar) (k : Nat) : Bool :=
  match g.prods[k]? with
  | some (pr, _) => pr.coercion
  | none => false

/-- `reachable`, split into the productions that start with a token, by the
token, and the others; and the coercions among them, which the parser
tries at each chain. -/
abbrev Reach := Std.HashMap String (Array Nat) × Array Nat × Array Nat

/-- `reachSplit`'s step: production `k` sorted in. -/
def reachStep (g : Grammar) (acc : Reach) (k : Nat) : Reach :=
  let cks := if isCoe g k then acc.2.2.push k else acc.2.2
  match headSym g k with
  | some (ASym.tok t) => (acc.1.insert t ((acc.1.getD t #[]).push k), acc.2.1, cks)
  | _ => (acc.1, acc.2.1.push k, cks)

/-! ## Counting readings -/

/-- A question of an expression: its sort, precedence, the production it is
not made by, what it knows of the chain of coercions it is the argument of
(`Chain`), and its span. -/
abbrev ExprKey := String × Nat × Option Nat × Chain × Nat × Nat

/-- What the reader remembers. -/
structure CState where
  /-- Readings of a nonterminal, with their sorts, by question. -/
  memo : Std.HashMap ExprKey (Array (Reading × String)) := {}
  /-- Readings of a nonterminal not through a coercion of its own (by the
  productions, in parentheses, in a group), by the question less its chain
  of coercions, which they do not depend on. -/
  memoD : Std.HashMap (String × Nat × Option Nat × Nat × Nat) (Array (Reading × String)) := {}
  /-- Readings of a suffix of a body: its children's readings, and the
  type variables bound, by body, position, bindings and span. -/
  memoSeq : Std.HashMap (Array ASym × Nat × Env × Nat × Nat) (Array (Array Reading × Env)) := {}
  /-- Questions being asked. -/
  active : Std.HashMap ExprKey Unit := {}
  /-- Work done, against a budget. -/
  steps : Nat := 0
  /-- The budget, or the fuel, ran out. -/
  over : Bool := false
  /-- A reading was dropped: one past `readingCap`, or a variant past its cap. -/
  pruned : Bool := false
  /-- A question was cut, being already asked: a production whose body is a
  hole and nothing else brings it about, and what it reads is then not
  validated. -/
  cut : Bool := false
  /-- Whether to log what is read (`IMPRIMATUR_VALIDATE_DEBUG`). -/
  trace : Bool := false
  /-- The log. -/
  log : Array String := #[]
  /-- `reachable`, by sort: those that start with a token, by the token,
  and the others. -/
  reach : Std.HashMap String Reach := {}

/-- The reader's monad. -/
abbrev CountM := StateM CState

/-- The variants of a reading kept: past them, the reading is not validated. -/
def variantCap : Nat := 256

/-- The different readings of a question kept: past them, the reading is not
validated. Two would show an ambiguity, but a text can have several readings
that Lean's types then refuse, more of them since space is no token (`p(x)`
is also `p` beside `(x)`), and those must not crowd out the rest: they
multiply with the length of a formula. -/
def readingCap : Nat := 64

/-- `keep`, onto `out`, with the readings' keys seen so far. -/
def keepGo {α : Type} [BEq α] (key : α → String) :
    List α → Array α → Array String → Bool → Array α × Bool
  | [], out, _, pruned => (out, pruned)
  | x :: xs, out, keys, pruned =>
    let k := key x
    if !keys.contains k && keys.size ≥ readingCap then keepGo key xs out keys true
    else
      let keys := if keys.contains k then keys else keys.push k
      if out.contains x then keepGo key xs out keys pruned
      else if (out.filter (key · == k)).size ≥ variantCap then keepGo key xs out keys true
      else keepGo key xs (out.push x) keys pruned

/-- The readings to keep of a list: at most `readingCap` different readings (by
`key`; two readings that are written the same are the same reading), each
with up to `variantCap` different sorts or bindings, since a reading can be
of several sorts (an atom, or the same atom through a coercion), kept once
each. A reading or a variant past its cap is dropped and noted:
what remains may then be short of what a question above needs. -/
def keep {α : Type} [BEq α] (key : α → String) (xs : Array α) : Array α × Bool :=
  keepGo key xs.toList #[] #[] false

/-- `keep`, noting a dropped reading in the state (and, when tracing, in the
log). -/
def keepM {α : Type} [BEq α] (key : α → String) (xs : Array α) : CountM (Array α) := do
  let (out, pruned) := keep key xs
  if pruned then
    modify fun st =>
      let line := s!"pruned: {xs.size} answers, {(xs.map key).toList.eraseDups.length} readings, kept {out.size}"
      { st with pruned := true, log := if st.trace then st.log.push line else st.log }
  return out

/-- The work budget: past it, a formula is not validated. -/
def budget : Nat := 3000000

/-- The least number of tokens a symbol reads: one, or, for the rest of a
list, one per element still required. -/
def minLen : ASym → Nat
  | .tail _ r => r
  | _ => 1

/-- The least number of tokens `body[pos:]` reads. -/
def minLenFrom (body : Array ASym) (pos : Nat) : Nat :=
  (body.toList.drop pos).foldl (fun n s => n + minLen s) 0

/-- Whether each list of the grammar takes at least a token per element, as
every notation's do (an element is a hole): the parser looks for a list's
rest only where its elements fit, which is complete only then. -/
def listsWF (g : Grammar) : Bool := g.lists.all fun (elem, sep) => 1 ≤ minLenFrom (sep ++ elem) 0

/-- The depths of brackets after a token, if it closes none that is not
open. -/
def depthsStep (t : String) : List (String × String × Nat) → Option (List (String × String × Nat))
  | [] => some []
  | (o, c, d) :: ps =>
    match depthStep o c t d, depthsStep t ps with
    | some d', some ps' => some ((o, c, d') :: ps')
    | _, _ => none

/-- The positions from `i` to `i + n` where every bracket is closed again,
from the depths at `i`, up to the first that closes one opened before. -/
def balancedEnds (ts : Array String) : Nat → List (String × String × Nat) → Nat → List Nat
  | 0, ps, i => if ps.all (·.2.2 == 0) then [i] else []
  | n + 1, ps, i =>
    let rest := match depthsStep (ts.getD i "") ps with
      | some ps' => balancedEnds ts n ps' (i + 1)
      | none => []
    if ps.all (·.2.2 == 0) then i :: rest else rest

/-- Whether the grammar balances the brackets it says it does, as every
grammar that `Grammar.extend` built does. -/
def pairsWF (g : Grammar) : Bool := g.pairs.all g.balances

/-- The productions that can make an expression of sort `s`: those of a
compatible sort, coercions included. A bound variable's name is not an
expression, so is not among them. -/
def reachable (A : SortAlgebra) (g : Grammar) (s : String) : Array Nat :=
  (List.range g.prods.size).foldl (fun out i =>
    match g.prods[i]? with
    | some (p, _) => if !p.isVar && A.compat p.sort s then out.push i else out
    | none => out) #[]

/-- `reachable`, split: see `Reach`. -/
def reachSplit (A : SortAlgebra) (g : Grammar) (s : String) : Reach :=
  (reachable A g s).foldl (reachStep g) (({} : Std.HashMap String (Array Nat)), (#[] : Array Nat), (#[] : Array Nat))

/-- The text of readings, as a key. -/
def readingsKey (cs : Array Reading) : String := Reading.text (.node "" cs.toList)

/-- Whether production `k` is tried for sort `s` at precedence `p` on
`ts[i:j]`: not the excluded one, not a coercion, at or above `p`, and, if
its body starts or ends with a token, that token where it stands. -/
def tried (g : Grammar) (ts : Array String) (p : Nat) (excl : Option Nat) (i j k : Nat) : Bool :=
  match g.prods[k]? with
  | none => false
  | some (pr, body) =>
    excl != some k && !pr.coercion && p ≤ pr.prec &&
      (match body[0]? with | some (ASym.tok t) => ts[i]? == some t | _ => true) &&
      (match body.back? with | some (ASym.tok t) => ts[j - 1]? == some t | _ => true)

/-- The readings of production `pr`, from the readings of its body, onto
`out`: each at the production's sort under its bindings, when that is
compatible with the sort asked for. -/
def addProds (A : SortAlgebra) (s : String) (pr : Prod) :
    List (Array Reading × Env) → Array (Reading × String) → CountM (Array (Reading × String))
  | [], out => pure out
  | (cs, env) :: rest, out => do
    let so := A.expected env pr.sort
    if !A.compat so s then addProds A s pr rest out
    else addProds A s pr rest (← keepM (·.1.text) (out.push (mkReading pr.name pr.order cs, so)))

/-- The readings through coercion `pr` of hole sort `s'`, from its
argument's readings, onto `out`: each at the coercion's sort with the
argument's bound, when that is compatible with the sort asked for. -/
def addCoes (A : SortAlgebra) (s : String) (pr : Prod) (s' : String) :
    List (Reading × String) → Array (Reading × String) → CountM (Array (Reading × String))
  | [], out => pure out
  | (r, so) :: rest, out => do
    let sort := A.expected (A.bind #[] s' so) pr.sort
    if !A.compat sort s then addCoes A s pr s' rest out
    else addCoes A s pr s' rest (← keepM (·.1.text) (out.push (r, sort)))

/-- The readings of a nonterminal, each followed by the readings of the rest
of the body, onto `out`. -/
def joinRests (as : Array Reading × Env) : List (Array Reading × Env) →
    Array (Array Reading × Env) → CountM (Array (Array Reading × Env))
  | [], out => pure out
  | (rest, env₂) :: more, out => do
    joinRests as more (← keepM (fun (cs, _) => readingsKey cs)
      (out.push (as.1 ++ rest, env₂)))

/-- The name of a bound variable that `ts[i:j]` is, if it is one: the first
atom production of a variable whose tokens they are. -/
def varOf (g : Grammar) (ts : Array String) (i j : Nat) : List (Prod × Array ASym) → Option Reading
  | [] => none
  | (pr, body) :: rest =>
    if pr.isVar && 0 < body.size && body.size == j - i &&
        (List.range body.size).all (fun d => body[d]? == some (ASym.tok (ts.getD (i + d) ""))) then
      some (.node pr.name [])
    else varOf g ts i j rest

mutual
  /-- Readings of `ts[i:j]` as an expression of sort `s` at precedence `p`,
  not made by production `excl`, through the invisible coercions the chain
  `ch` allows, with their sorts: at most `readingCap`. -/
  def expr (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Chain → Nat → Nat → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, p, excl, ch, i, j => do
      if i ≥ j then return #[]
      let key : ExprKey := (s, p, excl, ch, i, j)
      if let some n := (← get).memo[key]? then return n
      exprFresh A g ts fuel s p excl ch i j

  /-- `expr`, when the question is not remembered: cut if it is being
  asked, else asked, and remembered. -/
  def exprFresh (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Chain → Nat → Nat → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, p, excl, ch, i, j => do
      let key : ExprKey := (s, p, excl, ch, i, j)
      if (← get).active.contains key then
        modify fun st => { st with cut := true }
        return #[]
      modify fun st => { st with active := st.active.insert key (), steps := st.steps + 1 }
      let r ← match (← get).reach[s]? with
        | some r => pure r
        | none =>
          let r := reachSplit A g s
          modify fun st => { st with reach := st.reach.insert s r }
          pure r
      exprRead A g ts fuel s p excl ch i j r

  /-- `expr`, asked: the readings not through a coercion of its own, and
  through each coercion (`r`: the candidate productions, those that start
  with a token by the token, the others, and the coercions); then
  remembered. -/
  def exprRead (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Chain → Nat → Nat →
      Reach → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, p, excl, ch, i, j, (byTok, others, cks) => do
      let key : ExprKey := (s, p, excl, ch, i, j)
      let direct ← exprDirect A g ts fuel s p excl i j (byTok, others, cks)
      let out ← coes A g ts fuel s p excl ch i j cks.toList direct
      modify fun st => { st with active := st.active.erase key, memo := st.memo.insert key out }
      if (← get).trace then
        let line := s!"{s} @{p} [{i},{j}) {ts.extract i j}: {out.map fun (r, so) => (r.text, so)}"
        modify fun st => { st with log := st.log.push line }
      return out

  /-- The readings not through a coercion of the question's own: by each
  candidate production (every one is tried, even after several readings, since
  a reading found again can be of another sort, which a hole's binding may
  need), in the emitter's parentheses and in a TeX group. They do not
  depend on the chain of coercions, so are remembered by the question less
  it. -/
  def exprDirect (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Nat → Nat →
      Reach → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, p, excl, i, j, (byTok, others, _) => do
      let key := (s, p, excl, i, j)
      if let some n := (← get).memoD[key]? then return n
      let cands := (byTok.getD (ts.getD i "") #[] ++ others).toList
      let out ← prods A g ts fuel s p excl i j cands #[]
      let out ← parens A g ts fuel s p excl i j out
      let out ← groups A g ts fuel s p excl i j out
      modify fun st => { st with memoD := st.memoD.insert key out }
      return out

  /-- The readings in the emitter's parentheses, which do not print, onto
  `out`. -/
  def parens (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Nat → Nat → Array (Reading × String) → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, _, _, i, j, out => do
      if j - i ≥ 3 && ts[i]? == some "(" && ts[j - 1]? == some ")" then
        keepM (·.1.text) (out ++ (← expr A g ts fuel s 0 none g.chain0 (i + 1) (j - 1)))
      else pure out

  /-- The readings in a TeX group (`{k_{1}}_{x}`), which does not print,
  onto `out`. -/
  def groups (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Nat → Nat → Array (Reading × String) → CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, s, p, _, i, j, out => do
      if j - i ≥ 3 && ts[i]? == some "{" && ts[j - 1]? == some "}" then
        keepM (·.1.text) (out ++ (← expr A g ts fuel s p none g.chain0 (i + 1) (j - 1)))
      else pure out

  /-- The readings by each production tried, onto `out`. A production's
  body is read under no bindings, whatever the sort asked for, so that a
  span's readings are shared by every question of it; the sort asked for
  filters the result. -/
  def prods (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Nat → Nat → List Nat → Array (Reading × String) →
      CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | _, _, _, _, _, _, [], out => pure out
    | fuel + 1, s, p, excl, i, j, k :: ks, out => do
      if !tried g ts p excl i j k then prods A g ts fuel s p excl i j ks out
      else
        let some (pr, body) := g.prods[k]? | prods A g ts fuel s p excl i j ks out
        let rs ← seq A g ts fuel body 0 #[] i j
        let out ← addProds A s pr rs.toList out
        prods A g ts fuel s p excl i j ks out

  /-- The readings through each coercion the chain allows, onto `out`: the
  argument read at the sort of the coercion's hole, at the precedence
  asked for, under the same exclusion, below the coercion on the chain.
  Coercions are invisible: a reading through one is its argument's, and
  its sort is the coercion's, with the argument's sort bound
  (`Option.some` of a label is an `Option(Label)`). -/
  def coes (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → String → Nat → Option Nat → Chain → Nat → Nat → List Nat → Array (Reading × String) →
      CountM (Array (Reading × String))
    | 0, _, _, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | _, _, _, _, _, _, _, [], out => pure out
    | fuel + 1, s, p, excl, ch, i, j, kk :: ks, out => do
      let some (pr, body) := g.prods[kk]? | coes A g ts fuel s p excl ch i j ks out
      if !pr.coercion then coes A g ts fuel s p excl ch i j ks out
      else
        let some (ASym.hole s' _ _) := body[0]? | coes A g ts fuel s p excl ch i j ks out
        if !ch.allows A pr s' then coes A g ts fuel s p excl ch i j ks out
        else
          let args ← expr A g ts fuel (A.expected #[] s') p excl (ch.push A pr s') i j
          let out ← addCoes A s pr s' args.toList out
          coes A g ts fuel s p excl ch i j ks out

  /-- Readings of `ts[i:j]` as `body[pos:]` under bindings `env`: the readings of its holes, variables and lists, and
  the bindings after them. -/
  def seq (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → Array ASym → Nat → Env → Nat → Nat → CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, body, pos, env, i, j => do
      if (← get).steps > budget then
        modify fun st => { st with over := true }
        return #[]
      if pos == body.size then return if i == j then #[(#[], env)] else #[]
      let key := (body, pos, env, i, j)
      if let some n := (← get).memoSeq[key]? then return n
      seqFresh A g ts fuel body pos env i j

  /-- `seq`, when the question is not remembered: asked, and remembered. -/
  def seqFresh (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → Array ASym → Nat → Env → Nat → Nat → CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, body, pos, env, i, j => do
      let key := (body, pos, env, i, j)
      modify fun st => { st with steps := st.steps + 1 }
      let n ← match body[pos]? with
        | some (.tok t) =>
          if i < j && ts[i]? == some t then seq A g ts fuel body (pos + 1) env (i + 1) j else pure #[]
        | some (.hole s p x) =>
          split A g ts fuel (fun env a b => do
              return (← expr A g ts fuel (A.expected env s) p x g.chain0 a b).map fun (r, so) => (#[r], A.bind env s so))
            body pos env i j
        | some .var =>
          split A g ts fuel (fun env a b => pure ((varOf g ts a b g.prods.toList).toArray.map (#[·], env)))
            body pos env i j
        | some (.tail l r) => split A g ts fuel (fun env a b => tail A g ts fuel l r env a b) body pos env i j
        | none => pure #[]
      modify fun st => { st with memoSeq := st.memoSeq.insert key n }
      return n

  /-- Readings of `ts[i:j]` as a nonterminal then `body[pos+1:]`. The
  nonterminal ends where what follows can still fit, where the brackets it
  opens are closed, and, if what follows is a token, where it stands. -/
  def split (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → (Env → Nat → Nat → CountM (Array (Array Reading × Env))) →
      Array ASym → Nat → Env → Nat → Nat → CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, nt, body, pos, env, i, j => do
      if pos + 1 == body.size then return ← nt env i j
      let next : Option String := match body[pos + 1]? with
        | some (.tok t) => some t
        | _ => none
      -- Only the rest of a list can be empty.
      let start := match body[pos]? with
        | some (.tail ..) => i
        | _ => i + 1
      let last := j - minLenFrom body (pos + 1)
      let ends := balancedEnds ts (last - i) (g.pairs.map fun (o, c) => (o, c, 0)) i
      splitAt A g ts fuel nt body pos env i j next (ends.filter fun m => start ≤ m && m ≤ last) #[]

  /-- The readings with the nonterminal ending at each of `ms`, onto `out`. -/
  def splitAt (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → (Env → Nat → Nat → CountM (Array (Array Reading × Env))) →
      Array ASym → Nat → Env → Nat → Nat → Option String → List Nat → Array (Array Reading × Env) →
      CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | _, _, _, _, _, _, _, _, [], out => pure out
    | fuel + 1, nt, body, pos, env, i, j, next, m :: ms, out => do
      if (match next with | some t => ts[m]? != some t | none => false) then
        splitAt A g ts fuel nt body pos env i j next ms out
      else
        let as ← nt env i m
        let out ← splitRests A g ts fuel body pos m j as.toList out
        splitAt A g ts fuel nt body pos env i j next ms out

  /-- The readings with each reading of the nonterminal, then the rest of
  the body from `m`, onto `out`. -/
  def splitRests (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → Array ASym → Nat → Nat → Nat → List (Array Reading × Env) → Array (Array Reading × Env) →
      CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | _, _, _, _, _, [], out => pure out
    | fuel + 1, body, pos, m, j, a :: more, out => do
      let rests ← seq A g ts fuel body (pos + 1) a.2 m j
      let out ← joinRests a rests.toList out
      splitRests A g ts fuel body pos m j more out

  /-- Readings of `ts[i:j]` as the rest of list `l`, `r` more required. -/
  def tail (A : SortAlgebra) (g : Grammar) (ts : Array String) :
      Nat → Nat → Nat → Env → Nat → Nat → CountM (Array (Array Reading × Env))
    | 0, _, _, _, _, _ => do modify fun st => { st with over := true }; return #[]
    | fuel + 1, l, r, env, i, j => do
      let out : Array (Array Reading × Env) := if r == 0 && i == j then #[(#[], env)] else #[]
      let some (elem, sep) := g.lists[l]? | return out
      if i < j then
        let more := sep ++ elem ++ #[ASym.tail l (r - 1)]
        keepM (fun (cs, _) => readingsKey cs) (out ++ (← seq A g ts fuel more 0 env i j))
      else pure out
end

/-- The fuel: more than any reading of `ts` consumes, each call and each
step of a loop taking one. -/
def fuelFor (g : Grammar) (ts : Array String) : Nat :=
  (3 * ts.size + 16) * (g.prods.size + 2 * variantCap * ts.size + 600)

/-- The readings of a whole formula as sort `s`: at most `readingCap`. -/
def readings (A : SortAlgebra) (g : Grammar) (ts : Array String) (s : String) : CountM (Array Reading) := do
  let rs := (← expr A g ts (fuelFor g ts) s 0 none g.chain0 0 ts.size).map (·.1)
  return rs.foldl (fun acc r => if acc.any (· == r) then acc else acc.push r) #[]

/-- Where the reader gave up, if it did. -/
structure Flags where
  /-- The work budget, or the fuel, ran out. -/
  over : Bool
  /-- A reading was dropped: one past `readingCap`, or a variant past its cap. -/
  pruned : Bool
  /-- A question was cut, being already asked. -/
  cut : Bool
  /-- A list of the grammar takes no token per element (`listsWF`), or a
  body does not balance a bracket the grammar says it does (`pairsWF`). -/
  lists : Bool
  deriving Inhabited, Repr

/-- The flags of a state after reading in grammar `g`. -/
def CState.flags (st : CState) (g : Grammar) : Flags :=
  { over := st.over || st.steps > budget, pruned := st.pruned, cut := st.cut, lists := !listsWF g || !pairsWF g }

/-- Whether the reading is not to be trusted: it gave up, dropped a
reading, cut a question, or the grammar has a list that takes no token. -/
def Flags.any (f : Flags) : Bool := f.over || f.pruned || f.cut || f.lists

/-! ## Lean's sorts

The algebra of sorts the extractor instantiates the parser with: Lean's
types as the extractor writes them. A sort is an atom (`Nat`, `Prop`, the
unknown sort `*`, a type variable `?α`, a type parameter `'x`), a function
sort `(A → B)`, or a type applied to types (`Option(Label)`). The functions
are total, so that theorems can be about them (docs/coercion-chains.md,
phase B1). -/

/-- A sort as a term: a function sort `(A → B)`, and a type applied to type
arguments `Option(Label)`, have parts. -/
inductive STerm where
  /-- A sort without parts. -/
  | atom (s : String)
  /-- A function sort. Its binders carry subscripts so that a grammar view
  of sorts, under a category letter, tells them apart. -/
  | arrow (a₁ a₂ : STerm)
  /-- A type constant applied to types. -/
  | app (head : String) (args : List STerm)
  deriving Inhabited, BEq, Repr

/-- Split at the commas that are not nested in parentheses. -/
def splitTop (s : String) : List String :=
  let step (acc : List String × String × Nat) (c : Char) : List String × String × Nat :=
    let (out, cur, depth) := acc
    if c == '(' then (out, cur.push c, depth + 1)
    else if c == ')' then (out, cur.push c, depth - 1)
    else if c == ',' && depth == 0 then (out ++ [cur.trimAscii.toString], "", depth)
    else (out, cur.push c, depth)
  let (out, cur, _) := s.toList.foldl step ([], "", 0)
  out ++ [cur.trimAscii.toString]

/-- The index of the first `→` at depth 0 in the characters of a sort's
inside, after at least one character, if there is one. -/
def arrowAt (cs : List Char) : Option Nat :=
  let step (acc : Nat × Nat × Option Nat) (c : Char) : Nat × Nat × Option Nat :=
    let (i, depth, found) := acc
    if found.isSome then (i + 1, depth, found)
    else if c == '(' then (i + 1, depth + 1, none)
    else if c == ')' then (i + 1, depth - 1, none)
    else if c == '→' && depth == 0 && i ≥ 1 then (i + 1, depth, some i)
    else (i + 1, depth, none)
  (cs.foldl step (0, 0, none)).2.2

/-- Read a sort, with fuel for the nesting (`STerm.parse` gives enough). -/
def STerm.parseFuel : Nat → String → STerm
  | 0, s => .atom s
  | fuel + 1, s =>
    let appOf (s : String) : STerm :=
      if s.endsWith ")" then
        match s.toList.findIdx? (· == '(') with
        | some k =>
          if k > 0 then
            .app (String.ofList (s.toList.take k))
              ((splitTop (String.ofList ((s.toList.drop (k + 1)).dropLast))).map fun t => STerm.parseFuel fuel t)
          else .atom s
        | none => .atom s
      else .atom s
    if s.startsWith "(" && s.endsWith ")" then
      let cs := ((s.drop 1).dropEnd 1).toString.toList
      match arrowAt cs with
      | some i =>
        .arrow (STerm.parseFuel fuel (String.ofList (cs.take (i - 1))))
          (STerm.parseFuel fuel (String.ofList (cs.drop (i + 2))))
      | none => appOf s
    else appOf s

/-- Read a sort (the extractor's format): each part is read from a shorter
text, so the text's length is fuel enough. -/
def STerm.parse (s : String) : STerm := STerm.parseFuel (s.length + 1) s

mutual
/-- Write a sort back. -/
def STerm.render : STerm → String
  | .atom s => s
  | .arrow a b => "(" ++ a.render ++ " → " ++ b.render ++ ")"
  | .app h as => h ++ "(" ++ STerm.renderList as ++ ")"
termination_by t => sizeOf t

/-- Write sorts back, separated by commas. -/
def STerm.renderList : List STerm → String
  | [] => ""
  | [t] => t.render
  | t :: t' :: ts => t.render ++ ", " ++ STerm.renderList (t' :: ts)
termination_by ts => sizeOf ts
end

mutual
/-- The type variables of a sort. -/
def STerm.tyvars : STerm → List String
  | .atom a => if isTyVar a then [a] else []
  | .arrow a b => a.tyvars ++ b.tyvars
  | .app _ as => STerm.tyvarsList as
termination_by t => sizeOf t

/-- The type variables of sorts. -/
def STerm.tyvarsList : List STerm → List String
  | [] => []
  | t :: ts => t.tyvars ++ STerm.tyvarsList ts
termination_by ts => sizeOf ts
end

mutual
/-- A sort with its type variables renamed. -/
def STerm.mapVars (f : String → String) : STerm → STerm
  | .atom a => .atom (if isTyVar a then f a else a)
  | .arrow a b => .arrow (a.mapVars f) (b.mapVars f)
  | .app h as => .app h (STerm.mapVarsList f as)
termination_by t => sizeOf t

/-- Sorts with their type variables renamed. -/
def STerm.mapVarsList (f : String → String) : List STerm → List STerm
  | [] => []
  | t :: ts => t.mapVars f :: STerm.mapVarsList f ts
termination_by ts => sizeOf ts
end

/-- The unknown sort, or a type variable: unknown until bound. -/
def STerm.unknown (s : String) : Bool := s == "*" || isTyVar s

/-- A universe: `Prop`, `Sort`, or `Sort*`, one that may be `Prop`. -/
def STerm.univ (s : String) : Bool := s == "Prop" || s == "Sort" || s == "Sort*"

/-- A proposition is read where a type is expected, and `Sort*` (either) is
read where either is; but a type is not a proposition. -/
def STerm.univFits (a b : String) : Bool :=
  (a == "Prop" && (b == "Sort" || b == "Sort*")) || (a == "Sort" && b == "Sort*") ||
  (a == "Sort*" && (b == "Prop" || b == "Sort"))

/-- A datum: a sort that is neither a universe nor a function type, so a
value of a named or applied type, or one not known. The sort `!` stands for
any datum, where a pack rule names what a coercion takes or yields
(`Packs.mathlib`): a bundled function coerces to a function from a datum
into data (`! → (?α → !)`), not from a type or a set, which is a function
type, and not to a set. -/
def STerm.datum : STerm → Bool
  | .atom a => !STerm.univ a
  | .app .. => true
  | .arrow .. => false

mutual
/-- Sorts compatible, the first found where the second is expected: equal up
to unknowns (`*`, and type variables, which are unknown until bound), part
by part; `!` is any datum. A type written without its arguments (as the
packs write `Option`) stands for it with any. A function type is written as
one wherever it is one by definition (the extractor unfolds `Matrix R C α`
to `R → C → α`), so a named or applied type is not a function, and a
function is not of one. -/
def STerm.compat : STerm → STerm → Bool
  | .atom "!", b => STerm.datum b
  | a, .atom "!" => STerm.datum a
  | .atom a, .atom b => a == b || STerm.unknown a || STerm.unknown b || STerm.univFits a b
  | .app h as, .app h' bs => h == h' && STerm.compatList as bs
  | .app h _, .atom b => STerm.unknown b || h == b
  | .atom a, .app h _ => STerm.unknown a || a == h
  | .atom a, .arrow .. => STerm.unknown a
  | .app .., .arrow .. => false
  | .arrow .., .atom b => STerm.unknown b
  | .arrow .., .app .. => false
  | .arrow a b, .arrow c d => a.compat c && b.compat d
termination_by a _ => sizeOf a

/-- Type arguments compatible, pairwise; lists of different lengths are,
since a type written with fewer arguments stands for it with any. -/
def STerm.compatList : List STerm → List STerm → Bool
  | a :: as, b :: bs => (as.length != bs.length) || (a.compat b && STerm.compatList as bs)
  | _, _ => true
termination_by as _ => sizeOf as
end

/-- Sorts compatible (see `STerm.compat`). -/
def compat (a b : String) : Bool :=
  a == b || a == "*" || b == "*" || isTyVar a || isTyVar b || (STerm.parse a).compat (STerm.parse b)

mutual
/-- A sort under bindings: each type variable replaced by what it is bound
to, or the unknown sort. -/
def STerm.subst (env : Env) : STerm → STerm
  | .atom a => if isTyVar a then STerm.parse (((env.find? (·.1 == a)).map (·.2)).getD "*") else .atom a
  | .arrow a b => .arrow (STerm.subst env a) (STerm.subst env b)
  | .app h as => .app h (STerm.substList env as)
termination_by t => sizeOf t

/-- Sorts under bindings. -/
def STerm.substList (env : Env) : List STerm → List STerm
  | [] => []
  | t :: ts => STerm.subst env t :: STerm.substList env ts
termination_by ts => sizeOf ts
end

/-- The sort a hole expects, under the type variables bound so far. The test
for a type variable is on the characters, so that `decide` evaluates the
algebra (a paper proves facts about it that way). -/
def expected (env : Env) (s : String) : String :=
  if !s.toList.contains '?' then s
  else if isTyVar s then ((env.find? (·.1 == s)).map (·.2)).getD "*"
  else (STerm.subst env (STerm.parse s)).render

mutual
/-- Bind the type variables of a hole's sort to the parts of a filler's sort
at the same places: a variable not yet bound, to a part that is known. -/
def STerm.bind (env : Env) : STerm → STerm → Env
  | .atom a, f =>
    let fr := f.render
    if isTyVar a && fr != "*" && !isTyVar fr && !env.any (·.1 == a) then env.push (a, fr) else env
  | .arrow a b, .arrow c d => STerm.bind (STerm.bind env a c) b d
  | .app h as, .app h' bs => if h == h' && as.length == bs.length then STerm.bindList env as bs else env
  | _, _ => env
termination_by a _ => sizeOf a

/-- Bind pairwise. -/
def STerm.bindList (env : Env) : List STerm → List STerm → Env
  | a :: as, b :: bs => STerm.bindList (STerm.bind env a b) as bs
  | _, _ => env
termination_by as _ => sizeOf as
end

/-- Bind a hole's type variables to the parts of the sort of what fills it. -/
def bind (env : Env) (s found : String) : Env :=
  if !s.toList.contains '?' then env else STerm.bind env (STerm.parse s) (STerm.parse found)

/-- Lean's types, as the parser's sorts. -/
def leanSorts : SortAlgebra := { compat, expected, bind, anySort := STerm.unknown }

/-- The readings (at most `readingCap`) of a token sequence as an expression of sort
`s`, and where the reader gave up. -/
def readBackWith (A : SortAlgebra) (g : Grammar) (ts : Array String) (s : String) :
    Array Reading × Flags :=
  let p := (readings A g ts s).run {}
  (p.1, p.2.flags g)

/-- `readBackWith`, with a log of what was read where. -/
def readBackLogWith (A : SortAlgebra) (g : Grammar) (ts : Array String) (s : String) :
    Array Reading × Array String :=
  let p := (readings A g ts s).run { trace := true }
  (p.1, p.2.log)

end Imprimatur.Validate
