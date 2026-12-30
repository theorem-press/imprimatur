/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json

/-!
# The bundle

imprimatur is two programs. The extractor runs inside Lean and reads the
development's environment; the splicer edits TeX and never sees Lean. All
that passes between them is the bundle, a JSON file, and this module is its
type: the file is the JSON of a `Bundle (Image TeX) Verdict`, and nothing else.
The source is `bundle/Bundle.lean`, copied into both packages
(`extract/Imprimatur/Bundle.lean`, `splice/Imprimatur/Bundle.lean`), under
one module name, so that the extractor and the splicer's model are one
module when the paper is built; the shipped packages have no dependencies,
and the lint checks that the copies agree.

An entry is what the bundle says of a key: what the key names, its
statement, and its proof. The statement and the proof are not in the file,
and could not be: the splicer cannot read Lean. The file holds their images.
Of the statement, the hash that names it and the TeX that shows it
(`Image`); of the proof, the verdict on it: no `sorry`, which axioms, which
untrusted constants (`Verdict`). So an entry is parametrised by how the two
are represented, `Entry σ π`. The file is `Entry (Image TeX) Verdict`. The model of
the splicer in `splice/SpliceModel`, which proves what `check` guarantees, is `Entry`
at a simpler image, and a bit.

The TeX in an image is a parameter, `Image τ`: in the file `τ` is TeX; in
the model it is TeX with the slots already parsed, which is what the
splicer makes of it. The slot parser is the step between the two, and it
is property-tested rather than proved.

The section *Meaning* says when an entry is true of an environment, which is
what the splicer's guarantees rest on: every claim an image makes is true of
the statement, so the splicer can take the file for the environment. An
image may say less than the environment knows (a hash it could not compute),
never something false; where it is silent, the splicer reports the silence
rather than trusting it.
-/

namespace Imprimatur

/-- A key: what a document cites, the name of a constant or the title of a
group. -/
abbrev Key := String

/-- The name of a view: `math`, `prose`, `rules`, `math|def=`, … -/
abbrev View := String

/-- A view, parsed: its base (`rules`, `math`, …), notation variant and
options. -/
structure ViewSpec where
  /-- The view (`rules`, `math`, …). -/
  base : String
  /-- The notation variant. -/
  variant : Option String := none
  /-- Options, such as `include=App,Lam`. -/
  opts : Array (String × String) := #[]

/-- The comma-separated values of an option. -/
def ViewSpec.opt (v : ViewSpec) (k : String) : Array String :=
  match v.opts.find? (·.1 == k) with
  | some (_, x) => (x.splitOn ",").toArray.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  | none => #[]

/-- The `types` option of the `clauses` view: `types=` asks for every
definition's signature row, `types=f,g` for those named. -/
def ViewSpec.types (v : ViewSpec) : Option (Array String) :=
  if v.opts.any (·.1 == "types") then some (v.opt "types") else none

/-- Parse `view[:variant][|key=value]*`. -/
def parseViewSpec (s : View) : ViewSpec :=
  match s.splitOn "|" with
  | [] => { base := s }
  | head :: opts =>
    let (base, variant) := match head.splitOn ":" with
      | [b, v] => (b, some v)
      | _ => (head, none)
    { base, variant, opts := opts.toArray.filterMap fun o => match o.splitOn "=" with
        | [k, v] => some (k, v)
        -- A flag: `grammar|display`.
        | [k] => if k.isEmpty then none else some (k, "")
        | _ => none }

/-- The views imprimatur itself renders, by their base. Any other is a
project's own (`@[latex_view]`), which prints what its author's code says and
no theorem covers; a project may not take one of these names for its own. -/
def builtinViews : List String :=
  ["lean", "meta", "math", "prose", "rules", "grammar", "clauses", "conventions", "vocabulary", "provenance"]

/-- TeX source. -/
abbrev TeX := String

/-- A SHA-256, as 64 hexadecimal digits. -/
abbrev Hash := String

/-! ## What a key names -/

/-- What a key names. -/
inductive Kind where
  /-- a proposition, with a proof -/
  | «theorem»
  /-- a proposition, assumed -/
  | «axiom»
  /-- a constant with a body, which its equations state -/
  | definition
  /-- a definition registered as an instance -/
  | «instance»
  /-- a constant whose body is hidden -/
  | «opaque»
  /-- a type or predicate, given by its constructors -/
  | «inductive»
  /-- an inductive type with one constructor, given by its fields -/
  | «structure»
  /-- a constructor of an inductive type -/
  | constructor
  /-- the recursor of an inductive type -/
  | recursor
  /-- a quotient primitive -/
  | quotient
  /-- a title, named in the notation module: a group of rules or a display -/
  | group
  /-- a definition in a challenge module, which a solution must match -/
  | challenge
  deriving DecidableEq, Repr

/-- The kinds, with their names in the file. -/
def Kind.all : List (Kind × String) :=
  [(.theorem, "theorem"), (.axiom, "axiom"), (.definition, "definition"),
   (.instance, "instance"), (.opaque, "opaque"), (.inductive, "inductive"),
   (.structure, "structure"), (.constructor, "constructor"), (.recursor, "recursor"),
   (.quotient, "quotient"), (.group, "group"), (.challenge, "challenge")]

/-- A kind's name in the file. -/
def Kind.toString (k : Kind) : String :=
  ((Kind.all.find? (·.1 == k)).map (·.2)).getD "definition"

instance : ToString Kind := ⟨Kind.toString⟩

/-- The kind with this name. -/
def Kind.ofString? (s : String) : Option Kind :=
  (Kind.all.find? (·.2 == s)).map (·.1)

/-- Where a declaration is. -/
structure Source where
  /-- the file, relative to the Lean project root, or to the package's root
  when `package` is set -/
  path : String
  /-- the line, from 1 -/
  line : Nat
  /-- the Lake package the file belongs to, as `.lake/packages/NAME` names
  it, when the declaration is a dependency's (DESIGN §11) -/
  package : Option String := none
  deriving DecidableEq, Repr

/-- A declaration, as a key names it. -/
structure Decl where
  /-- what it is -/
  kind : Kind
  /-- its name, or a group's title -/
  name : String
  /-- where it is -/
  source : Option Source := none
  /-- its docstring -/
  doc : Option String := none
  deriving DecidableEq, Repr

/-! ## Terms

What the file records of Lean's own judgements, so that a program with
the environment can recompute them (`imprimatur audit`,
docs/verified-extraction.md, phase B): each entry's statement as a term,
and for each formula read back, the term it was rendered from, that term
as the notation reads it, the one well-typed reading's denotation, and
Lean's verdict on the two. A term is a node of the bundle's table
(`Bundle.terms`), whose children are indices into the table, so a subterm
several terms share is written once. The table is Lean's `Expr` as data,
with nothing of the environment or the metavariable context: a term's
free variables are the formula's scope (`Formula.scope`), by index; a
hole the denotation leaves open is a named metavariable
(`Formula.holes`). -/

/-- A node of the table of terms: a universe level or a term, with its
children by index into the table. -/
inductive Node where
  /-- universe `0` -/
  | lzero
  /-- universe `l + 1` -/
  | lsucc (l : Nat)
  /-- `max l₁ l₂` -/
  | lmax (l₁ l₂ : Nat)
  /-- `imax l₁ l₂` -/
  | limax (l₁ l₂ : Nat)
  /-- a universe parameter of the entry's statement (`Image.levels`) -/
  | lparam (name : String)
  /-- a universe metavariable the denotation leaves open (`Formula.levelHoles`) -/
  | lhole (name : String)
  /-- a bound variable, by de Bruijn index -/
  | bvar (i : Nat)
  /-- the `i`-th variable of the formula's scope -/
  | fvar (i : Nat)
  /-- a metavariable left open, named in `Formula.holes`; a skeleton's
  hole, which stands for anything, is named in no list -/
  | hole (name : String)
  /-- `Sort l` -/
  | sort (l : Nat)
  /-- a constant at universe levels -/
  | const (name : String) (levels : Array Nat)
  /-- an application -/
  | app (f a : Nat)
  /-- `fun (x : t) => b`, the binder's info as `Binder.bi` writes it -/
  | lam (x : String) (bi : String) (t b : Nat)
  /-- `(x : t) → b` -/
  | pi (x : String) (bi : String) (t b : Nat)
  /-- `let x : t := v; b`, or `have` when `nonDep` -/
  | letE (x : String) (t v b : Nat) (nonDep : Bool)
  /-- a natural-number literal -/
  | natLit (n : Nat)
  /-- a string literal -/
  | strLit (s : String)
  /-- the `i`-th field of a structure -/
  | proj (struct : String) (i : Nat) (e : Nat)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A variable of a formula's scope: its name, its type, a term over the
variables before it, its binder info (`d` default, `i` implicit, `s` strict
implicit, `c` instance implicit) and, for a `let`, its value. -/
structure Binder where
  /-- the name -/
  name : String
  /-- the type -/
  type : Nat
  /-- the binder info -/
  bi : String := "d"
  /-- the value, for a `let` -/
  value : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- What was recorded of one formula read back (DESIGN §18.4). -/
structure Formula where
  /-- the formula's TeX, as read back -/
  tex : String
  /-- how much of what the notation hides the text shows (`validation`'s `explicit`) -/
  explicit : Nat := 0
  /-- the verdict: `validated`, `misread`, `ambiguous`, `not validated` or `skipped` -/
  verdict : String
  /-- the variables in scope, outermost first -/
  scope : Array Binder := #[]
  /-- the universe metavariables the denotation leaves open -/
  levelHoles : Array String := #[]
  /-- the metavariables the denotation leaves open, each with its type, in
  an order where a type mentions only the holes before it -/
  holes : Array (String × Nat) := #[]
  /-- the term the formula was rendered from -/
  part : Nat
  /-- the term as the notation reads it: what the denotation must equal -/
  normalised : Nat
  /-- the one well-typed reading's denotation, when there is exactly one -/
  denotation : Option Nat := none
  /-- the skeleton of that reading the denotation refines: the term before
  elaboration, its holes unnamed (`Imprimatur.Skeleton`) -/
  skeleton : Option Nat := none
  /-- Lean's verdict: the denotation is definitionally equal to `normalised`,
  with reducible definitions and instances unfolded -/
  agrees : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A judgement the extractor asked of Lean while it rendered, recorded for
the replay (docs/verified-extraction.md, phase F): its kind (`prop`,
`type`, `defeq`, `sortkey`, `proof`, `instantiate`, `denote`, `typed`,
`agrees`, `holes`, `mvartype`, `print`, `matcher`, and the metadata kinds),
the variables in scope when it was asked, its arguments (terms over that
scope, and strings), and Lean's answer, with any term in it as an index.
A pure host answers the same question from this record. -/
structure Judgement where
  /-- the kind -/
  kind : String
  /-- the variables in scope, outermost first -/
  scope : Array Binder := #[]
  /-- the term arguments -/
  args : Array Nat := #[]
  /-- the string arguments -/
  texts : Array String := #[]
  /-- the holes the arguments and the answer leave open, each with its type -/
  holes : Array (String × Nat) := #[]
  /-- the universe holes left open -/
  levelHoles : Array String := #[]
  /-- the answer -/
  answer : Lean.Json
  deriving Inhabited

instance : Repr Judgement where
  reprPrec g _ := s!"\{ kind := {repr g.kind}, args := {repr g.args}, texts := {repr g.texts}, answer := {g.answer.compress} }"

/-- A name as the file writes it: its components joined by `.`, a numeric
component as its digits, and a string component wrapped in `«»` when it
is empty, all digits, or has a `.` or a `«` in it, so that `nameOfString`
reads it back. -/
def nameToString (n : Lean.Name) : String :=
  let esc (s : String) : String :=
    if s.isEmpty || s.all Char.isDigit || s.any (fun c => c == '.' || c == '«' || c == '»') then
      "«" ++ s ++ "»"
    else s
  let rec go : Lean.Name → String
    | .anonymous => ""
    | .str .anonymous s => esc s
    | .str p s => go p ++ "." ++ esc s
    | .num .anonymous k => toString k
    | .num p k => go p ++ "." ++ toString k
  go n

/-- The name `nameToString` wrote. -/
def nameOfString (s : String) : Lean.Name := Id.run do
  let mut n : Lean.Name := .anonymous
  let mut cur : String := ""
  let mut escaped := false
  let mut inEsc := false
  let push (n : Lean.Name) (cur : String) (escaped : Bool) : Lean.Name :=
    if !escaped && !cur.isEmpty && cur.all Char.isDigit then .num n cur.toNat!
    else .str n cur
  let mut any := false
  for c in s.toList do
    if inEsc then
      if c == '»' then inEsc := false else cur := cur.push c
    else if c == '«' then inEsc := true; escaped := true
    else if c == '.' then
      n := push n cur escaped; cur := ""; escaped := false; any := true
    else cur := cur.push c
  if any || !cur.isEmpty || escaped then n := push n cur escaped
  return n

/-! ## Entries and bundles -/

/-- An entry: what a bundle says of a key. What the key names, its statement,
as `σ`, and the verdict on its proof, as `π`. -/
structure Entry (σ π : Type) where
  /-- what the key names -/
  decl : Decl
  /-- its statement -/
  statement : σ
  /-- the verdict on its proof -/
  verdict : π
  deriving DecidableEq, Repr

/-- An entry with its statement and verdict mapped. -/
def Entry.map {σ σ' π π' : Type} (f : σ → σ') (g : π → π') (e : Entry σ π) : Entry σ' π' :=
  { e with statement := f e.statement, verdict := g e.verdict }

theorem Entry.map_id {σ π : Type} (e : Entry σ π) : e.map id id = e := rfl

theorem Entry.map_map {σ σ' σ'' π π' π'' : Type} (f : σ → σ') (f' : σ' → σ'')
    (g : π → π') (g' : π' → π'') (e : Entry σ π) :
    (e.map f g).map f' g' = e.map (f' ∘ f) (g' ∘ g) := rfl

/-- Who made a bundle. -/
structure Producer where
  /-- the tool -/
  tool : String
  /-- its version -/
  version : String
  /-- the Lean toolchain -/
  lean : Option String := none
  /-- the project -/
  project : Option String := none
  deriving DecidableEq, Repr

/-- A checker's verdict on a stream of declarations, as the Lean kernel
arena's exit codes name it. -/
inductive Checker.Verdict where
  /-- every declaration checked (exit 0) -/
  | accepted
  /-- a declaration is invalid (exit 1) -/
  | rejected
  /-- the stream uses something the checker does not support, so nothing is
  claimed of it (exit 2) -/
  | declined
  deriving DecidableEq, Repr

/-- The verdict's name. -/
def Checker.Verdict.toString : Checker.Verdict → String
  | .accepted => "accepted"
  | .rejected => "rejected"
  | .declined => "declined"

instance : ToString Checker.Verdict := ⟨Checker.Verdict.toString⟩

/-- A verdict from its name. -/
def Checker.Verdict.ofString? : String → Option Checker.Verdict
  | "accepted" => some .accepted
  | "rejected" => some .rejected
  | "declined" => some .declined
  | _ => none

/-- What a verified checker said of the development (DESIGN §7.8): one
verdict on the stream of every declaration the modules import, so on every
entry at once. -/
structure Checker where
  /-- the checker: `con-leche` -/
  tool : String
  /-- its verdict -/
  verdict : Checker.Verdict
  /-- the modules whose import closure was checked -/
  modules : Array String := #[]
  /-- the checker's own verdict line -/
  report : String := ""
  deriving DecidableEq, Repr

/-- What a bundle holds of the development and its notation, for a verifier
that asks Lean nothing (docs/verified-extraction.md, phase J): the
settings, the notation's rules, the constants the views read and what each
key states, as the extractor encodes them (`Imprimatur.Environment`), over
the bundle's table of terms. The splicer carries it and does not read it. -/
structure EnvironmentData where
  /-- the encoding -/
  json : Lean.Json

instance : Repr EnvironmentData where
  reprPrec _ _ := "(environment)"

/-- A bundle: an entry for each key a document cites. -/
structure Bundle (σ π : Type) where
  /-- who made it -/
  producer : Producer
  /-- the entries, sorted by key -/
  entries : Array (Key × Entry σ π)
  /-- a verified checker's verdict on the development, when one was asked -/
  checker : Option Checker := none
  /-- the table of terms the entries' statements and formulas refer to -/
  terms : Array Node := #[]
  /-- the judgements Lean answered while the entries were rendered, when
  the export recorded them (`--judgements`), for the replay -/
  judgements : Array Judgement := #[]
  /-- the development and its notation as the views read them, when the
  export recorded them (`--judgements`), for the verifier -/
  environment : Option EnvironmentData := none
  deriving Repr

/-- Whether `tool` accepted the development the bundle is about. -/
def Bundle.acceptedBy {σ π : Type} (b : Bundle σ π) (tool : String) : Bool :=
  match b.checker with
  | some c => c.tool == tool && c.verdict == .accepted
  | none => false

/-- The entry of a key. -/
def Bundle.find? {σ π : Type} (b : Bundle σ π) (k : Key) : Option (Entry σ π) :=
  (b.entries.find? (·.1 == k)).map (·.2)

/-- A bundle with every entry's statement and verdict mapped. -/
def Bundle.map {σ σ' π π' : Type} (f : σ → σ') (g : π → π') (b : Bundle σ π) : Bundle σ' π' :=
  { b with entries := b.entries.map fun (k, e) => (k, e.map f g) }

/-! ## The images

A statement is a term of Lean: a theorem's proposition, a definition's
signature with the equations that define it, an inductive type's
constructors. The file carries two images of it. The hash *names* it: two
statements with one hash are one statement, as far as a document can tell.
The views *show* it: each is the statement rendered by the paper's notation.
Of the proof the file carries only a verdict. -/

/-- A statement as a document may carry it: the hash that names it, and the
renderings that show it, as `τ`. -/
structure Image (τ : Type) where
  /-- the hash of the statement's meaning: the statement, with every
  definition it depends on; none when the dependencies could not be
  followed -/
  stmtHash : Option Hash := none
  /-- the hash of the statement as written, the `lean` view; none for a
  title -/
  sigHash : Option Hash := none
  /-- the renderings, by view -/
  views : Array (View × τ) := #[]
  /-- the views that could not be rendered, and why -/
  errors : Array (View × String) := #[]
  /-- for each view, the formulas in it that do not read back as the
  statement -/
  validation : Array (View × Array String) := #[]
  /-- the TeX macros the renderings use -/
  macros : Array String := #[]
  /-- the statement as a term of the bundle's table, when the key names one
  declaration -/
  stmt : Option Nat := none
  /-- the statement's universe parameters -/
  levels : Array String := #[]
  /-- for each view read back, what was recorded of each of its formulas -/
  formulas : Array (View × Array Formula) := #[]
  deriving DecidableEq, Repr

/-- The rendering in a view. -/
def Image.view? {τ : Type} (i : Image τ) (v : View) : Option τ :=
  (i.views.find? (·.1 == v)).map (·.2)

/-- Why a view could not be rendered. -/
def Image.error? {τ : Type} (i : Image τ) (v : View) : Option String :=
  (i.errors.find? (·.1 == v)).map (·.2)

/-- A rendering found is one of the image's. -/
theorem Image.view?_mem {τ : Type} {i : Image τ} {v : View} {t : τ} (h : i.view? v = some t) :
    (v, t) ∈ i.views := by
  unfold Image.view? at h
  match hf : i.views.find? (·.1 == v) with
  | none => simp [hf] at h
  | some p =>
    have hm := Array.mem_of_find?_eq_some hf
    have hp := Array.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq] at h
    simp only [beq_iff_eq] at hp
    have : p = (v, t) := Prod.ext hp h
    exact this ▸ hm

/-- The formulas of a view that do not read back; none when every one does. -/
def Image.problems {τ : Type} (i : Image τ) (v : View) : Array String :=
  ((i.validation.find? (·.1 == v)).map (·.2)).getD #[]

/-- What a statement depends on, beyond the trusted modules. -/
structure Cone where
  /-- how many constants -/
  size : Nat
  /-- the untrusted ones -/
  untrusted : Array String := #[]
  /-- why each is untrusted: `sorry`, `axiom`, `partial`, `unsafe` -/
  reasons : Array (String × Array String) := #[]
  deriving DecidableEq, Repr

/-- The untrusted constants that are a problem under the permitted axioms:
an axiom among them is no problem. A cone without reasons is from an older
extractor, and every untrusted constant of it is a problem. -/
def Cone.problems (permitted : Array String) (c : Cone) : Array String :=
  c.untrusted.filter fun n =>
    let why := ((c.reasons.find? (·.1 == n)).map (·.2)).getD #[]
    let why := why.filter fun w => !(w == "axiom" && permitted.contains n)
    !why.isEmpty || c.reasons.isEmpty

/-- The verdict on a proof: whether Lean accepted it, and on what. -/
structure Verdict where
  /-- the axioms the proof uses -/
  axioms : Array String := #[]
  /-- whether it depends on `sorry` -/
  usesSorry : Bool := false
  /-- what the statement depends on -/
  cone : Option Cone := none
  deriving DecidableEq, Repr

/-- Trusted under the permitted axioms: no `sorry`, no other axiom, and no
problem in the cone. -/
def Verdict.trusted (permitted : Array String) (v : Verdict) : Bool :=
  !v.usesSorry && v.axioms.all (fun a => a == "sorryAx" || permitted.contains a) &&
    (v.cone.map fun c => (c.problems permitted).isEmpty).getD true

/-! ## Meaning

A bundle is about an environment, which the splicer never sees. A *world* is
the environment as the extractor presents it: what each key states and
whether its proof is trusted; how a statement is hashed and rendered; and
when TeX reads back as a statement, up to what the notation makes invisible
(DESIGN §18.3). A world has statements and verdicts but no proofs: an image
is a function of the statement alone, so nothing in a bundle depends on how
a theorem was proved, only on whether it was. Whether a key's proof is
trusted is a Bool here, whoever decided it: Lean's kernel with the
extractor's cone walk, or, when the bundle carries a verified checker's
acceptance of the development (`Checker`, DESIGN §7.8), that checker's
model of it as well. -/

/-- A world: an environment, as the extractor presents it, rendered as `τ`. -/
structure World (τ : Type) where
  /-- statements -/
  Stmt : Type
  /-- what a key names -/
  kind : Key → Kind
  /-- what a key states, if it is declared -/
  stmt : Key → Option Stmt
  /-- whether a key's proof is trusted -/
  trusted : Key → Bool
  /-- the hash of a statement's meaning -/
  hash : Stmt → Hash
  /-- the hash of a statement as written -/
  sig : Stmt → Hash
  /-- a statement rendered in a view, when the view applies -/
  render : View → Stmt → Option τ
  /-- when a rendering, in a view, reads back as a statement -/
  Reads : View → τ → Stmt → Prop

/-- `i` is an image of `S`: each hash it has is `S`'s, each view it has is a
rendering of `S`, and a view it validates reads back as `S`. -/
structure Image.Of {τ : Type} (W : World τ) (S : W.Stmt) (i : Image τ) : Prop where
  /-- the statement hash is of `S`'s meaning -/
  stmtHash : ∀ h, i.stmtHash = some h → h = W.hash S
  /-- the signature hash is of `S` as written -/
  sigHash : ∀ h, i.sigHash = some h → h = W.sig S
  /-- each view is `S` rendered -/
  views : ∀ v t, (v, t) ∈ i.views → W.render v S = some t
  /-- a view with no problems reads back as `S` -/
  faithful : ∀ v t, (v, t) ∈ i.views → i.problems v = #[] → W.Reads v t S

/-- An entry is true of a key when the key names what it says, its image is
of the key's statement, and its verdict, read by `trusted`, is the world's. -/
structure Entry.True {τ π : Type} (W : World τ) (trusted : π → Bool) (k : Key)
    (e : Entry (Image τ) π) : Prop where
  /-- the kind is the key's -/
  kind : e.decl.kind = W.kind k
  /-- the key states something, and the image is of it -/
  statement : ∃ S, W.stmt k = some S ∧ Image.Of W S e.statement
  /-- the verdict is the world's -/
  verdict : trusted e.verdict = W.trusted k

/-- A bundle is true of a world when the entry it gives for each key is. -/
def Bundle.True {τ π : Type} (W : World τ) (trusted : π → Bool) (b : Bundle (Image τ) π) : Prop :=
  ∀ k e, b.find? k = some e → Entry.True W trusted k e

/-- **The hash names the statement.** When hashes do not collide, images with
one statement hash are of one statement: prose checked against a statement,
and carrying its hash, faces that statement while the hash is the entry's. -/
theorem Image.Of.stmt_eq {τ : Type} {W : World τ} (hinj : ∀ S S', W.hash S = W.hash S' → S = S')
    {S S' : W.Stmt} {i i' : Image τ} (hi : Image.Of W S i) (hi' : Image.Of W S' i')
    {h : Hash} (h₁ : i.stmtHash = some h) (h₂ : i'.stmtHash = some h) : S = S' :=
  hinj S S' ((hi.stmtHash h h₁).symm.trans (hi'.stmtHash h h₂))

/-- **A view shows the statement.** In a true bundle, the rendering an entry
has for a view is the key's statement rendered, and reads back as it when
the view has no problems. -/
theorem Bundle.True.view {τ π : Type} {W : World τ} {trusted : π → Bool} {b : Bundle (Image τ) π}
    (hb : b.True W trusted) {k : Key} {e : Entry (Image τ) π} (he : b.find? k = some e)
    {v : View} {t : τ} (hv : e.statement.view? v = some t) :
    ∃ S, W.stmt k = some S ∧ W.render v S = some t ∧
      (e.statement.problems v = #[] → W.Reads v t S) :=
  let ⟨S, hS, hi⟩ := (hb k e he).statement
  let hm := Image.view?_mem hv
  ⟨S, hS, hi.views v t hm, hi.faithful v t hm⟩

/-! ## The file

The JSON of a bundle, written so that it is byte-identical across runs and
toolchains (DESIGN §8): keys sorted, two-space indentation, empty arrays and
objects on one line, arrays of scalars on one line, and a final newline.
Reading checks the rules of `schema/bundle.schema.json`. -/

/-- The schema this module writes and reads. -/
def bundleSchema : String := "imprimatur-bundle/1"

open Lean (Json)

private def strs (xs : Array String) : Json := .arr (xs.map .str)

private def strMap (kvs : Array (String × String)) : Json :=
  Json.mkObj (kvs.toList.map fun (k, v) => (k, .str v))

private def opt (k : String) : Option Json → List (String × Json)
  | some j => [(k, j)]
  | none => []

/-- The JSON of a node: an array of scalars, its tag first. -/
def Node.toJson : Node → Json
  | .lzero => .arr #[.str "0"]
  | .lsucc l => .arr #[.str "S", Lean.toJson l]
  | .lmax a b => .arr #[.str "M", Lean.toJson a, Lean.toJson b]
  | .limax a b => .arr #[.str "I", Lean.toJson a, Lean.toJson b]
  | .lparam n => .arr #[.str "u", .str n]
  | .lhole n => .arr #[.str "?u", .str n]
  | .bvar i => .arr #[.str "b", Lean.toJson i]
  | .fvar i => .arr #[.str "v", Lean.toJson i]
  | .hole n => .arr #[.str "?", .str n]
  | .sort l => .arr #[.str "sort", Lean.toJson l]
  | .const n ls => .arr (#[.str "c", .str n] ++ ls.map Lean.toJson)
  | .app f a => .arr #[.str "a", Lean.toJson f, Lean.toJson a]
  | .lam x bi t b => .arr #[.str "fun", .str x, .str bi, Lean.toJson t, Lean.toJson b]
  | .pi x bi t b => .arr #[.str "pi", .str x, .str bi, Lean.toJson t, Lean.toJson b]
  | .letE x t v b nonDep =>
    .arr #[.str (if nonDep then "have" else "let"), .str x, Lean.toJson t, Lean.toJson v, Lean.toJson b]
  | .natLit n => .arr #[.str "n", Lean.toJson n]
  | .strLit s => .arr #[.str "s", .str s]
  | .proj s i e => .arr #[.str "p", .str s, Lean.toJson i, Lean.toJson e]

/-- The JSON of a formula's record. -/
def Formula.toJson (f : Formula) : Json :=
  Json.mkObj <|
    [("tex", .str f.tex)] ++
    (if f.explicit == 0 then [] else [("explicit", Lean.toJson f.explicit)]) ++
    [("verdict", .str f.verdict)] ++
    (if f.scope.isEmpty then [] else [("scope", .arr (f.scope.map fun b =>
      .arr (#[.str b.name, Lean.toJson b.type, .str b.bi] ++
        (match b.value with | some v => #[Lean.toJson v] | none => #[]))))]) ++
    (if f.levelHoles.isEmpty then [] else [("level_holes", strs f.levelHoles)]) ++
    (if f.holes.isEmpty then [] else [("holes", .arr (f.holes.map fun (n, t) =>
      .arr #[.str n, Lean.toJson t]))]) ++
    [("part", Lean.toJson f.part), ("normalised", Lean.toJson f.normalised)] ++
    opt "denotation" (f.denotation.map Lean.toJson) ++
    opt "skeleton" (f.skeleton.map Lean.toJson) ++
    [("agrees", .bool f.agrees)]

/-- The JSON of a judgement's record. -/
def Judgement.toJson (g : Judgement) : Json :=
  Json.mkObj <|
    [("kind", .str g.kind)] ++
    (if g.scope.isEmpty then [] else [("scope", .arr (g.scope.map fun b =>
      .arr (#[.str b.name, Lean.toJson b.type, .str b.bi] ++
        (match b.value with | some v => #[Lean.toJson v] | none => #[]))))]) ++
    (if g.args.isEmpty then [] else [("args", .arr (g.args.map Lean.toJson))]) ++
    (if g.texts.isEmpty then [] else [("texts", strs g.texts)]) ++
    (if g.levelHoles.isEmpty then [] else [("level_holes", strs g.levelHoles)]) ++
    (if g.holes.isEmpty then [] else [("holes", .arr (g.holes.map fun (n, t) =>
      .arr #[.str n, Lean.toJson t]))]) ++
    [("answer", g.answer)]

/-- The JSON of an entry. -/
def Entry.toJson (e : Entry (Image TeX) Verdict) : Json :=
  let i := e.statement
  let v := e.verdict
  -- Every view that was read back is recorded, an empty list when nothing
  -- was wrong: a reader of the file can then tell a view that was validated
  -- and found clean from one that was not read back (`lean`, `meta`, or
  -- any view under `validate = false`), which has no entry here.
  let validation := i.validation
  Json.mkObj <|
    [("kind", .str e.decl.kind.toString), ("decl", .str e.decl.name)] ++
    opt "source" (e.decl.source.map fun s =>
      Json.mkObj ([("path", .str s.path), ("line", Lean.toJson s.line)] ++
        (match s.package with | some p => [("package", Json.str p)] | none => []))) ++
    opt "doc" (e.decl.doc.map .str) ++
    [("axioms", strs v.axioms), ("sorry", .bool v.usesSorry)] ++
    opt "cone" (v.cone.map fun c => Json.mkObj [
      ("size", Lean.toJson c.size), ("untrusted", strs c.untrusted),
      ("reasons", Json.mkObj (c.reasons.toList.map fun (n, ws) => (n, strs ws)))]) ++
    opt "stmtHash" (i.stmtHash.map .str) ++
    opt "sigHash" (i.sigHash.map .str) ++
    [("macros", strs i.macros), ("views", strMap i.views)] ++
    (if i.errors.isEmpty then [] else [("errors", strMap i.errors)]) ++
    (if validation.isEmpty then [] else
      [("validation", Json.mkObj (validation.toList.map fun (v, ps) => (v, strs ps)))]) ++
    opt "stmt" (i.stmt.map Lean.toJson) ++
    (if i.levels.isEmpty then [] else [("levels", strs i.levels)]) ++
    (if i.formulas.isEmpty then [] else
      [("formulas", Json.mkObj (i.formulas.toList.map fun (v, fs) => (v, .arr (fs.map Formula.toJson))))])

/-- The JSON of a checker's verdict. -/
def Checker.toJson (c : Checker) : Json :=
  Json.mkObj [("tool", .str c.tool), ("verdict", .str c.verdict.toString),
    ("modules", strs c.modules), ("report", .str c.report)]

/-- The JSON of a bundle. -/
def Bundle.toJson (b : Bundle (Image TeX) Verdict) : Json :=
  Json.mkObj <| [
    ("schema", .str bundleSchema),
    ("producer", Json.mkObj <|
      [("tool", .str b.producer.tool), ("version", .str b.producer.version)] ++
      opt "lean" (b.producer.lean.map .str) ++ opt "project" (b.producer.project.map .str))] ++
    opt "checker" (b.checker.map Checker.toJson) ++
    [("entries", Json.mkObj (b.entries.toList.map fun (k, e) => (k, e.toJson)))] ++
    (if b.terms.isEmpty then [] else [("terms", .arr (b.terms.map Node.toJson))]) ++
    (if b.judgements.isEmpty then [] else [("judgements", .arr (b.judgements.map Judgement.toJson))]) ++
    opt "environment" (b.environment.map (·.json))

/-- JSON as the file holds it: deterministic, and the same on every
toolchain. -/
partial def renderJson (j : Json) (indent : Nat := 0) : String :=
  let pad (n : Nat) := String.ofList (List.replicate n ' ')
  let scalar : Json → Bool
    | .arr _ | .obj _ => false
    | _ => true
  match j with
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => if n.exponent == 0 then toString n.mantissa else n.toString
  | .str s => (Json.str s).compress
  | .arr xs =>
    if xs.isEmpty then "[]"
    else if xs.all scalar then
      "[" ++ ", ".intercalate (xs.map (renderJson ·)).toList ++ "]"
    else
      "[\n" ++ ",\n".intercalate (xs.map fun x => pad (indent + 2) ++ renderJson x (indent + 2)).toList ++
        "\n" ++ pad indent ++ "]"
  | .obj kvs =>
    let kvs := kvs.toArray
    if kvs.isEmpty then "{}"
    else
      "{\n" ++ ",\n".intercalate (kvs.map fun (k, v) =>
        pad (indent + 2) ++ (Json.str k).compress ++ ": " ++ renderJson v (indent + 2)).toList ++
        "\n" ++ pad indent ++ "}"

/-- The text of a bundle's file. -/
def Bundle.render (b : Bundle (Image TeX) Verdict) : String :=
  renderJson b.toJson ++ "\n"

private def field (where_ : String) (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"{where_}: missing field '{k}'"

private def str (where_ : String) (j : Json) : Except String String :=
  match j.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{where_} must be a string"

private def strsOf (where_ : String) (j : Json) : Except String (Array String) :=
  match j.getArr? with
  | .ok xs => xs.mapM (str s!"each element of {where_}")
  | .error _ => .error s!"{where_} must be an array"

private def strMapOf (where_ : String) (j : Json) : Except String (Array (String × String)) :=
  match j.getObj? with
  | .ok kvs => kvs.toArray.mapM fun (k, v) => do return (k, ← str s!"{where_}.{k}" v)
  | .error _ => .error s!"{where_} must be an object"

private def isRelative (p : String) : Bool :=
  !(p.startsWith "/" || p.startsWith "~" || p.startsWith "\\" ||
    (p.length ≥ 2 && (p.toList.getD 1 ' ') == ':'))

private def optional (j : Json) (k : String) {α : Type} (read : Json → Except String α) :
    Except String (Option α) :=
  match j.getObjVal? k with
  | .ok v => read v |>.map some
  | .error _ => .ok none

private def natOf (where_ : String) (j : Json) : Except String Nat :=
  match j.getNat? with
  | .ok n => .ok n
  | .error _ => .error s!"{where_} must be a natural number"

/-- A node read from its JSON. -/
def Node.ofJson (where_ : String) (j : Json) : Except String Node := do
  let .ok xs := j.getArr? | throw s!"{where_} must be an array"
  let some tag := xs[0]? | throw s!"{where_} must start with a tag"
  let tag ← str s!"{where_}[0]" tag
  let nat (i : Nat) : Except String Nat := do
    let some x := xs[i]? | throw s!"{where_} ({tag}) lacks element {i}"
    natOf s!"{where_}[{i}]" x
  let text (i : Nat) : Except String String := do
    let some x := xs[i]? | throw s!"{where_} ({tag}) lacks element {i}"
    str s!"{where_}[{i}]" x
  let arity (n : Nat) : Except String Unit :=
    if xs.size == n then pure () else throw s!"{where_} ({tag}) must have {n} elements"
  match tag with
  | "0" => arity 1; return .lzero
  | "S" => arity 2; return .lsucc (← nat 1)
  | "M" => arity 3; return .lmax (← nat 1) (← nat 2)
  | "I" => arity 3; return .limax (← nat 1) (← nat 2)
  | "u" => arity 2; return .lparam (← text 1)
  | "?u" => arity 2; return .lhole (← text 1)
  | "b" => arity 2; return .bvar (← nat 1)
  | "v" => arity 2; return .fvar (← nat 1)
  | "?" => arity 2; return .hole (← text 1)
  | "sort" => arity 2; return .sort (← nat 1)
  | "c" =>
    let n ← text 1
    let ls ← (xs.extract 2 xs.size).mapIdxM fun i x => natOf s!"{where_}[{i + 2}]" x
    return .const n ls
  | "a" => arity 3; return .app (← nat 1) (← nat 2)
  | "fun" => arity 5; return .lam (← text 1) (← text 2) (← nat 3) (← nat 4)
  | "pi" => arity 5; return .pi (← text 1) (← text 2) (← nat 3) (← nat 4)
  | "let" => arity 5; return .letE (← text 1) (← nat 2) (← nat 3) (← nat 4) false
  | "have" => arity 5; return .letE (← text 1) (← nat 2) (← nat 3) (← nat 4) true
  | "n" => arity 2; return .natLit (← nat 1)
  | "s" => arity 2; return .strLit (← text 1)
  | "p" => arity 4; return .proj (← text 1) (← nat 2) (← nat 3)
  | _ => throw s!"{where_}: unknown tag {repr tag}"

/-- A record's scope read from its JSON. -/
private def scopeOf (where_ : String) (j : Json) : Except String (Array Binder) :=
  (optional j "scope" fun v => do
    let .ok bs := v.getArr? | throw s!"{where_}.scope must be an array"
    bs.mapIdxM fun i b => do
      let w := s!"{where_}.scope[{i}]"
      let .ok xs := b.getArr? | throw s!"{w} must be an array"
      unless xs.size == 3 || xs.size == 4 do throw s!"{w} must have 3 or 4 elements"
      let name ← str s!"{w}[0]" xs[0]!
      let type ← natOf s!"{w}[1]" xs[1]!
      let bi ← str s!"{w}[2]" xs[2]!
      let value ← match xs[3]? with
        | some x => some <$> natOf s!"{w}[3]" x
        | none => pure none
      pure { name, type, bi, value : Binder }).map (·.getD #[])

/-- A record's holes read from its JSON. -/
private def holesOf (where_ : String) (j : Json) : Except String (Array (String × Nat)) :=
  (optional j "holes" fun v => do
    let .ok hs := v.getArr? | throw s!"{where_}.holes must be an array"
    hs.mapIdxM fun i h => do
      let w := s!"{where_}.holes[{i}]"
      let .ok xs := h.getArr? | throw s!"{w} must be an array"
      unless xs.size == 2 do throw s!"{w} must have 2 elements"
      pure (← str s!"{w}[0]" xs[0]!, ← natOf s!"{w}[1]" xs[1]!)).map (·.getD #[])

/-- A formula's record read from its JSON. -/
def Formula.ofJson (where_ : String) (j : Json) : Except String Formula := do
  let tex ← str s!"{where_}.tex" (← field where_ j "tex")
  let explicit ← (optional j "explicit" (natOf s!"{where_}.explicit")).map (·.getD 0)
  let verdict ← str s!"{where_}.verdict" (← field where_ j "verdict")
  let scope ← scopeOf where_ j
  let levelHoles ← (optional j "level_holes" (strsOf s!"{where_}.level_holes")).map (·.getD #[])
  let holes ← holesOf where_ j
  let part ← natOf s!"{where_}.part" (← field where_ j "part")
  let normalised ← natOf s!"{where_}.normalised" (← field where_ j "normalised")
  let denotation ← optional j "denotation" (natOf s!"{where_}.denotation")
  let skeleton ← optional j "skeleton" (natOf s!"{where_}.skeleton")
  let agrees ← (optional j "agrees" fun s => match s.getBool? with
    | .ok b => pure b
    | .error _ => throw s!"{where_}.agrees must be a boolean").map (·.getD false)
  return { tex, explicit, verdict, scope, levelHoles, holes, part, normalised, denotation, skeleton, agrees }

/-- A judgement's record read from its JSON. -/
def Judgement.ofJson (where_ : String) (j : Json) : Except String Judgement := do
  let kind ← str s!"{where_}.kind" (← field where_ j "kind")
  let scope ← scopeOf where_ j
  let args ← (optional j "args" fun v => do
    let .ok xs := v.getArr? | throw s!"{where_}.args must be an array"
    xs.mapIdxM fun i x => natOf s!"{where_}.args[{i}]" x).map (·.getD #[])
  let texts ← (optional j "texts" (strsOf s!"{where_}.texts")).map (·.getD #[])
  let levelHoles ← (optional j "level_holes" (strsOf s!"{where_}.level_holes")).map (·.getD #[])
  let holes ← holesOf where_ j
  let answer ← field where_ j "answer"
  return { kind, scope, args, texts, holes, levelHoles, answer }

private def hashOf (where_ : String) (j : Json) : Except String Hash :=
  match j.getStr? with
  | .ok h =>
    if h.length == 64 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then .ok h
    else .error s!"{where_} must be 64 hexadecimal digits"
  | .error _ => .error s!"{where_} must be a string"

private def entryOfJson (key : String) (j : Json) : Except String (Entry (Image TeX) Verdict) := do
  let w := s!"entries.{key}"
  let kindName ← str s!"{w}.kind" (← field w j "kind")
  let some kind := Kind.ofString? kindName
    | throw s!"{w}.kind must be one of {", ".intercalate (Kind.all.map (·.2))}, not {repr kindName}"
  let name ← str s!"{w}.decl" (← field w j "decl")
  let views ← strMapOf s!"{w}.views" (← field w j "views")
  let source ← optional j "source" fun s => do
    let path ← str s!"{w}.source.path" (← field s!"{w}.source" s "path")
    unless isRelative path do throw s!"{w}.source.path must be relative, not {repr path}"
    let line ← match (← field s!"{w}.source" s "line").getNat? with
      | .ok n => if n ≥ 1 then pure n else throw s!"{w}.source.line must be at least 1"
      | .error _ => throw s!"{w}.source.line must be a natural number"
    let package ← optional s "package" (str s!"{w}.source.package")
    pure { path, line, package : Source }
  let doc ← optional j "doc" (str s!"{w}.doc")
  let axioms ← (optional j "axioms" (strsOf s!"{w}.axioms")).map (·.getD #[])
  let usesSorry ← (optional j "sorry" fun s => match s.getBool? with
    | .ok b => pure b
    | .error _ => throw s!"{w}.sorry must be a boolean").map (·.getD false)
  let cone ← optional j "cone" fun c => do
    let size ← match (← field s!"{w}.cone" c "size").getNat? with
      | .ok n => pure n
      | .error _ => throw s!"{w}.cone.size must be a natural number"
    let untrusted ← strsOf s!"{w}.cone.untrusted" (← field s!"{w}.cone" c "untrusted")
    let reasons ← (optional c "reasons" fun r => match r.getObj? with
      | .ok kvs => kvs.toArray.mapM fun (k, v) => do return (k, ← strsOf s!"{w}.cone.reasons.{k}" v)
      | .error _ => throw s!"{w}.cone.reasons must be an object").map (·.getD #[])
    pure { size, untrusted, reasons : Cone }
  let stmtHash ← optional j "stmtHash" (hashOf s!"{w}.stmtHash")
  let sigHash ← optional j "sigHash" (hashOf s!"{w}.sigHash")
  let errors ← (optional j "errors" (strMapOf s!"{w}.errors")).map (·.getD #[])
  let validation ← (optional j "validation" fun v => match v.getObj? with
    | .ok kvs => kvs.toArray.mapM fun (k, ps) => do return (k, ← strsOf s!"{w}.validation.{k}" ps)
    | .error _ => throw s!"{w}.validation must be an object").map (·.getD #[])
  let macros ← (optional j "macros" (strsOf s!"{w}.macros")).map (·.getD #[])
  let stmt ← optional j "stmt" (natOf s!"{w}.stmt")
  let levels ← (optional j "levels" (strsOf s!"{w}.levels")).map (·.getD #[])
  let formulas ← (optional j "formulas" fun v => match v.getObj? with
    | .ok kvs => kvs.toArray.mapM fun (k, fs) => do
      let .ok arr := fs.getArr? | throw s!"{w}.formulas.{k} must be an array"
      return (k, ← arr.mapIdxM fun i f => Formula.ofJson s!"{w}.formulas.{k}[{i}]" f)
    | .error _ => throw s!"{w}.formulas must be an object").map (·.getD #[])
  return {
    decl := { kind, name, source, doc },
    statement := { stmtHash, sigHash, views, errors, validation, macros, stmt, levels, formulas },
    verdict := { axioms, usesSorry, cone } }

/-- A checker's verdict read from its JSON. -/
def Checker.ofJson (j : Json) : Except String Checker := do
  let w := "checker"
  let tool ← str s!"{w}.tool" (← field w j "tool")
  let verdictName ← str s!"{w}.verdict" (← field w j "verdict")
  let some verdict := Checker.Verdict.ofString? verdictName
    | throw s!"{w}.verdict must be accepted, rejected or declined, not {repr verdictName}"
  let modules ← (optional j "modules" (strsOf s!"{w}.modules")).map (·.getD #[])
  let report ← (optional j "report" (str s!"{w}.report")).map (·.getD "")
  return { tool, verdict, modules, report }

/-- A bundle read from the text of its file, checked against the schema's
rules. The producer's fields are taken as they come, so a bundle from a
tool that says less about itself still reads. -/
def Bundle.parse (text : String) : Except String (Bundle (Image TeX) Verdict) := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw s!"not valid JSON: {e}"
  let schema ← str "schema" (← field "the bundle" j "schema")
  unless schema == bundleSchema do
    throw s!"schema {repr schema} is not one this splicer reads ({bundleSchema})"
  let p ← field "the bundle" j "producer"
  let producer : Producer := {
    tool := ((optional p "tool" (str "producer.tool")).toOption.bind id).getD ""
    version := ((optional p "version" (str "producer.version")).toOption.bind id).getD ""
    lean := (optional p "lean" (str "producer.lean")).toOption.bind id
    project := (optional p "project" (str "producer.project")).toOption.bind id }
  let checker ← optional j "checker" Checker.ofJson
  let entries ← match (← field "the bundle" j "entries").getObj? with
    | .ok kvs => kvs.toArray.mapM fun (k, v) => do return (k, ← entryOfJson k v)
    | .error _ => throw "entries must be an object"
  let terms ← (optional j "terms" fun v => do
    let .ok ns := v.getArr? | throw "terms must be an array"
    ns.mapIdxM fun i n => Node.ofJson s!"terms[{i}]" n).map (·.getD #[])
  let judgements ← (optional j "judgements" fun v => do
    let .ok gs := v.getArr? | throw "judgements must be an array"
    gs.mapIdxM fun i g => Judgement.ofJson s!"judgements[{i}]" g).map (·.getD #[])
  let environment := match j.getObjVal? "environment" with
    | .ok v => some { json := v }
    | .error _ => none
  return { producer, entries := entries.qsort (·.1 < ·.1), checker, terms, judgements, environment }

end Imprimatur
