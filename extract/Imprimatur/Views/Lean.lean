/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Imprimatur.TeX
import Imprimatur.Names

/-!
# The `lean` view

The declaration's signature as Lean prints it (DESIGN §7.3), with every token
wrapped in a semantic macro defined in `imprimatur.sty`, in the manner of
`agda.sty`:

| Macro | Token |
|---|---|
| `\LeanKeyword` | `theorem`, `def`, `fun`, … |
| `\LeanSort` | `Type`, `Prop`, `Sort` |
| `\LeanConst` | a name that resolves to a constant |
| `\LeanBound` | a bound variable or universe parameter |
| `\LeanNumber`, `\LeanString` | literals |

The whole is `\LeanCode{…}`, with lines separated by `\LeanNewline` and
indented with `\LeanIndent{n}`. There is no verbatim environment, so the
output works inside macro arguments.

The `lean|source` view (`leanSourceView`) is the declaration as its file
has it, body and all, with the same macros.

The signature comes from `ppSignature`, so it reads exactly as Lean prints
it. Tokens are then classified by looking at the text and the environment
rather than the delaborator's internal structures, which keeps this stable
across toolchains.
-/

namespace Imprimatur.Views

open Lean Meta

/-- A token of printed Lean. -/
inductive Tok where
  /-- An identifier, possibly dotted. -/
  | ident (s : String)
  /-- A numeric literal. -/
  | num (s : String)
  /-- A string or character literal, with its quotes. -/
  | str (s : String)
  /-- Anything else, one character at a time. -/
  | sym (s : String)
  /-- A run of spaces. -/
  | space (n : Nat)
  deriving Repr, BEq, Inhabited

/-- Split one line of printed Lean into tokens. -/
def tokenize (line : String) : Array Tok := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut out : Array Tok := #[]
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == ' ' then
      let mut j := i
      while j < n && cs[j]! == ' ' do j := j + 1
      out := out.push (.space (j - i))
      i := j
    else if c == '«' then
      let mut j := i
      while j < n && cs[j]! != '»' do j := j + 1
      j := min n (j + 1)
      out := out.push (.ident (String.ofList (cs.extract i j).toList))
      i := j
    else if isIdFirst c then
      let mut j := i + 1
      let mut more := true
      while more do
        while j < n && isIdRest cs[j]! do j := j + 1
        -- A dot followed by the start of another component continues the name.
        if j + 1 < n && cs[j]! == '.' && isIdFirst cs[j + 1]! then j := j + 1
        else more := false
      out := out.push (.ident (String.ofList (cs.extract i j).toList))
      i := j
    else if c.isDigit then
      let mut j := i + 1
      while j < n && (cs[j]!.isAlphanum || cs[j]! == '_') do j := j + 1
      out := out.push (.num (String.ofList (cs.extract i j).toList))
      i := j
    else if c == '"' then
      let mut j := i + 1
      while j < n && cs[j]! != '"' do
        j := j + (if cs[j]! == '\\' then 2 else 1)
      j := min n (j + 1)
      out := out.push (.str (String.ofList (cs.extract i j).toList))
      i := j
    else
      out := out.push (.sym c.toString)
      i := i + 1
  return out

/-- Words printed as keywords. -/
def keywords : List String :=
  ["fun", "let", "have", "show", "from", "if", "then", "else", "match", "with", "do", "by",
   "at", "in", "where", "theorem", "def", "instance", "axiom", "opaque", "inductive",
   "structure", "class", "abbrev", "return", "unsafe", "partial", "private", "noncomputable"]

/-- Words printed as sorts. -/
def sorts : List String := ["Type", "Prop", "Sort"]

/-- The names bound anywhere in an expression, and its universe parameters. -/
def boundNames (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .forallE n t b _ | .lam n t b _ =>
    boundNames b (boundNames t (acc.push n.eraseMacroScopes.toString))
  | .letE n t v b _ => boundNames b (boundNames v (boundNames t (acc.push n.eraseMacroScopes.toString)))
  | .app f a => boundNames a (boundNames f acc)
  | .mdata _ b => boundNames b acc
  | .proj _ _ b => boundNames b acc
  | _ => acc

/-- What the `lean` view of a declaration needs to know about its context. -/
structure LeanCtx where
  /-- The environment. -/
  env : Environment
  /-- Namespaces treated as open when resolving names. -/
  openDecls : List OpenDecl
  /-- Names bound in the signature. -/
  bound : Array String
  /-- The constants the declaration uses, for the `lean|source` view: a
  name its text writes is a constant when it is one of these, written in
  full or by its last components (the file's `open`s are not known). -/
  used : Array Name := #[]

/-- Whether a printed identifier names a constant. -/
def LeanCtx.isConst (ctx : LeanCtx) (s : String) : Bool :=
  let n := Imprimatur.toName s
  (ResolveName.resolveGlobalName ctx.env {} .anonymous ctx.openDecls n).any (·.2.isEmpty)

/-- Whether a written name is a constant the declaration uses, in full or
by its last components. -/
def LeanCtx.isUsed (ctx : LeanCtx) (s : String) : Bool :=
  let cs := (Imprimatur.toName s).components
  !cs.isEmpty && ctx.used.any fun u =>
    let us := u.components
    cs.length ≤ us.length && us.drop (us.length - cs.length) == cs

/-- Render the fields of a projection chain, `a.b` after a dot: each is a
constant when a constant the declaration uses ends with it. -/
def renderFields (ctx : LeanCtx) (fields : List String) : String :=
  ".".intercalate (fields.map fun f =>
    if ctx.isUsed f then s!"\\LeanConst\{{TeX.escape f}}" else TeX.escape f)

/-- Render one identifier. `afterDot` says the text has a dot just before
it, so that it is a field or a constructor and not a variable. -/
def renderIdent (ctx : LeanCtx) (s : String) (afterDot : Bool := false) : String :=
  if afterDot && !ctx.used.isEmpty then renderFields ctx (s.splitOn ".")
  else if sorts.contains s then s!"\\LeanSort\{{TeX.escape s}}"
  else if keywords.contains s then s!"\\LeanKeyword\{{TeX.escape s}}"
  else if ctx.bound.contains s then s!"\\LeanBound\{{TeX.escape s}}"
  else if ctx.isConst s || ctx.isUsed s then s!"\\LeanConst\{{TeX.escape s}}"
  else if !ctx.used.isEmpty then
    -- The source view: `p.fst.snd`, a chain of fields out of a variable.
    match s.splitOn "." with
    | first :: rest@(_ :: _) =>
      if ctx.bound.contains first then
        s!"\\LeanBound\{{TeX.escape first}}." ++ renderFields ctx rest
      else TeX.escape s
    | _ => TeX.escape s
  else
    -- `p.fst` where `p` is bound: a projection out of a bound variable.
    match s.splitOn "." with
    | first :: rest@(_ :: _) =>
      if ctx.bound.contains first then
        s!"\\LeanBound\{{TeX.escape first}}" ++ TeX.escape ("." ++ ".".intercalate rest)
      else TeX.escape s
    | _ => TeX.escape s

/-- A line of source, cut at its line comment: the code before `--`, and
the comment's text after it, if the line has one. A `--` inside a string
literal is not a comment's: it has an odd number of quotes before it. -/
def splitComment (line : String) : String × Option String :=
  let rec go (pre : List String) : List String → String × Option String
    | [] => ("--".intercalate pre.reverse, none)
    | piece :: rest =>
      let code := "--".intercalate (piece :: pre).reverse
      if rest.isEmpty then (code, none)
      else if (code.toList.filter (· == '"')).length % 2 == 0 then
        (code, some ("--".intercalate rest).trimAscii.toString)
      else go (piece :: pre) rest
  go [] (line.splitOn "--")

/-- Render printed Lean as TeX. `declName` is the text the printer used for
the declaration's own name, which is replaced by `displayName`. With
`comments`, the text is source: a line comment is kept, as a
`\LeanComment`, and is not read as code. -/
def renderLines (ctx : LeanCtx) (text declName displayName : String) (comments : Bool := false) :
    String := Id.run do
  let mut lines : Array String := #[]
  let mut first := true
  for line in text.splitOn "\n" do
    let (line, comment) := if comments then splitComment line else (line, none)
    let toks := tokenize line
    let mut out := ""
    let mut leading := true
    let mut afterDot := false
    for t in toks do
      match t with
      | .space k =>
        if leading then out := out ++ s!"\\LeanIndent\{{k}}"
        else if k == 1 then out := out ++ " "
        else out := out ++ s!"\\LeanSpace\{{k}}"
      | .ident s =>
        if first && s == declName then
          out := out ++ s!"\\LeanConst\{{TeX.escape displayName}}"
        else out := out ++ renderIdent ctx s afterDot
        first := false
      | .num s => out := out ++ s!"\\LeanNumber\{{TeX.escape s}}"
      | .str s => out := out ++ s!"\\LeanString\{{TeX.escape s}}"
      | .sym s => out := out ++ TeX.escape s
      leading := leading && (match t with | .space _ => true | _ => false)
      afterDot := (match t with | .sym "." => true | _ => false)
    if let some text := comment then out := out ++ s!"\\LeanComment\{{TeX.escape text}}"
    lines := lines.push out
  return "\\LeanCode{%\n" ++ "\\LeanNewline\n".intercalate lines.toList ++ "}"

/-- The keyword for a declaration. -/
def declKeyword (env : Environment) (c : ConstantInfo) : Option String :=
  match c with
  | .thmInfo _ => some "theorem"
  | .axiomInfo _ => some "axiom"
  | .opaqueInfo _ => some "opaque"
  | .defnInfo _ => some (if isInstanceCore env c.name then "instance" else "def")
  | .inductInfo _ =>
    let kw := if isStructure env c.name then "structure" else "inductive"
    some (if isClass env c.name then (if kw == "structure" then "class" else "class inductive") else kw)
  | _ => none

/-- Drop the longest of `namespaces` that prefixes `n`. -/
def stripName (namespaces : Array Name) (n : Name) : Name :=
  let best := namespaces.foldl (fun (b : Option Name) ns =>
    if ns.isPrefixOf n && ns != n then
      match b with
      | some b' => if b'.getNumParts < ns.getNumParts then some ns else some b'
      | none => some ns
    else b) none
  match best with
  | some ns => n.replacePrefix ns .anonymous
  | none => n

/-- The `lean` view of a constant. -/
def leanView (c : ConstantInfo) (strip : Array Name) (width : Nat) : MetaM String := do
  let env ← getEnv
  let openDecls := strip.toList.map (OpenDecl.simple · [])
  let fmt ← withTheReader Core.Context (fun ctx => { ctx with openDecls }) do
    PrettyPrinter.ppSignature c.name
  let text := fmt.fmt.pretty width
  if (← (IO.getEnv "IMPRIMATUR_TRACE" : IO _)) == some "1" then
    IO.eprintln s!"imprimatur-export: {c.name}: printed {text.length} characters"
  let bound := boundNames c.type (c.levelParams.toArray.map (·.toString))
  let ctx : LeanCtx := { env, openDecls, bound }
  -- The printer writes the declaration's own name first; find how.
  let declText := match (tokenize text).find? (fun t => match t with | .ident _ => true | _ => false) with
    | some (.ident s) => s
    | _ => c.name.toString
  let body := renderLines ctx text declText (stripName strip c.name).toString
  return match declKeyword env c with
    | some kw => body.replace "\\LeanCode{%\n" s!"\\LeanCode\{%\n\\LeanKeyword\{{kw}} "
    | none => body

/-- A declaration's source text without the documentation comment it opens
with, if any. -/
def dropDocComment (text : String) : String :=
  if text.startsWith "/--" then
    match text.splitOn "-/" with
    | _ :: rest@(_ :: _) => ("-/".intercalate rest).trimAsciiStart.toString
    | _ => text
  else text

/-- The part of a file between two positions: lines from 1, columns in
characters from 0, the end exclusive. -/
def sliceSource (src : String) (line col endLine endCol : Nat) : String :=
  let lines := (src.splitOn "\n").toArray
  let picked := (lines.extract (line - 1) endLine).toList
  let picked := match picked.reverse with
    | last :: before =>
      (String.ofList (last.toList.take endCol) :: before).reverse
    | [] => []
  let picked := match picked with
    | first :: after => String.ofList (first.toList.drop col) :: after
    | [] => []
  "\n".intercalate picked

/-- The `lean|source` view of a constant: its declaration as its file has
it, body and all, without its documentation comment, each token wrapped as
in the `lean` view and each line comment kept, as a `\LeanComment`. The text is the author's, read from the source file by
the range Lean recorded when the module was compiled, so the file must be
the one that was compiled. `root` is the Lean project's directory. -/
def leanSourceView (c : ConstantInfo) (strip : Array Name) (root : System.FilePath) : MetaM String := do
  let env ← getEnv
  let some ranges ← findDeclarationRanges? c.name
    | throwError "Lean recorded no source range for {c.name}"
  let some idx := env.getModuleIdxFor? c.name
    | throwError "{c.name} is not defined in an imported module, so its source is not read"
  let some mod := env.header.modules[idx.toNat]?.map (·.module)
    | throwError "the module of {c.name} is not known"
  -- The module's file: on Lean's source path (`lake env` sets it), or under
  -- the project's root.
  let underRoot := mod.components.foldl (fun (p : System.FilePath) n => p / n.toString) root |>.withExtension "lean"
  let path ← match ← (← getSrcSearchPath).findModuleWithExt "lean" mod with
    | some p => pure p
    | none =>
      if ← underRoot.pathExists then pure underRoot
      else throwError "the source file of module {mod} was not found"
  let src ← IO.FS.readFile path
  let r := ranges.range
  let text := dropDocComment (sliceSource src r.pos.line r.pos.column r.endPos.line r.endPos.column)
  if text.trimAscii.isEmpty then throwError "the source of {c.name} in {path} is empty"
  -- Names resolve as in the declaration's own namespaces, and in those the
  -- views strip.
  let rec prefixes : Name → List Name
    | .str p _ => p :: prefixes p
    | .num p _ => p :: prefixes p
    | .anonymous => []
  let opened := (prefixes c.name).filter (· != .anonymous) ++ strip.toList
  let openDecls := opened.map (OpenDecl.simple · [])
  let bound := boundNames c.type (c.levelParams.toArray.map (·.toString))
  let bound := match c.value? with
    | some v => boundNames v bound
    | none => bound
  -- The constants it uses: its type's and its value's, and those of the
  -- auxiliary definitions Lean made for it (a `match`'s patterns are in its
  -- matcher's type).
  let direct := c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]
  let aux := direct.filter fun n => c.name.isPrefixOf n && n != c.name
  let used := aux.foldl (init := direct.push c.name) fun acc n =>
    match env.find? n with
    | some ci => acc ++ ci.type.getUsedConstants
    | none => acc
  let ctx : LeanCtx := { env, openDecls, bound, used }
  return renderLines ctx text "" "" (comments := true)

end Imprimatur.Views
