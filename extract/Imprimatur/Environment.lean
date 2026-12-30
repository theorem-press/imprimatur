/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Imprimatur.Entry
import Imprimatur.Looked
import Imprimatur.Replay

/-!
# The bundle's environment: what the views read of the development, as data

A view's rendering is a function of the statement, the renderer's context
and Lean's answers (`Imprimatur.Replay`). The answers are the bundle's
record. This module writes the rest into the bundle
(`Bundle.environment`, docs/verified-extraction.md, phase J), so that a
verifier makes the statement and the context from the bundle's text alone
and loads no development:

- the *settings* a context is made with: the width, the namespaces left
  out of names, the styles;
- the *notation*: the rules, the metavariable names, the categories, the
  conventions, the styles and labels of the `rules` views;
- the *constants* the views looked up (`Imprimatur.Looked`): for each name,
  its kind, universe parameters and type, a definition's value where a view
  reads it, an inductive type's constructors, and what the context's other
  lookups answer of it (a structure's fields, reducibility, a coercion's
  shape); a name looked up that names nothing is written as such;
- the *statements*: what each key names, a declaration with its entry's
  options, a group of rules or a display.

Terms are indices into the bundle's table (`Imprimatur.Record`). `encode`
writes the environment in Lean; `read` reads it back with no Lean at hand.
`imprimatur audit` encodes it again from the development and compares
(`Imprimatur.Audit`). No proof term is written: a theorem's value is not
read by any view.
-/

namespace Imprimatur.Environment

open Lean Meta

/-- What a key states, by name: a declaration with the options its entry
adds to every view of it, a group of rules, or a display. -/
inductive Stated where
  /-- a declaration, with its entry's options -/
  | decl (name : Name) (extra : Array (String × String))
  /-- a group of rules, under a title -/
  | group (g : RuleGroup)
  /-- a display of declarations -/
  | display (ds : Array Name)
  deriving Inhabited

/-- What a key states, as the export finds it (`Imprimatur.exportEntries`):
an entry's or a name's declaration, else a group, else a display. A key of
custom or index views only names no declaration: it states nothing, which
is written as a group of no rules under its title. -/
def statedOf (env : Environment) (key : String) : Stated :=
  let entry := (projectEntries env).find? (·.1 == key)
  let extra := (entry.map (·.2.2)).getD #[]
  let disp := ((projectDisplays env).find? (·.1 == key)).map (·.2)
  let decl? : Option Name := match entry, disp with
    | some (_, d, _), _ => if env.contains d then some d else none
    | none, some _ => none
    | none, none => if env.contains (toName key) then some (toName key) else none
  match decl? with
  | some n => .decl n extra
  | none =>
    match (projectGroups env).find? (·.title == key), disp with
    | some g, _ => .group g
    | none, some ds => .display ds
    | none, none => .group { title := key, ctors := #[] }

/-! ## Writing -/

/-- A name, as the bundle writes names. -/
def jname (n : Name) : Json := .str (nameToString n)

/-- Names. -/
def jnames (ns : Array Name) : Json := .arr (ns.map jname)

/-- Pairs of strings. -/
def jpairs (kvs : Array (String × String)) : Json := .arr (kvs.map fun (k, v) => .arr #[.str k, .str v])

/-- A closed term's index in the table. -/
def closed (e : Expr) : MetaM Nat := (Record.term e).run' {}

/-- A pattern. -/
partial def encPat : Pat → MetaM Json
  | .var n => pure (Json.mkObj [("var", jname n)])
  | .wild => pure (.str "_")
  | .app h args => do return Json.mkObj [("app", jname h), ("args", .arr (← args.mapM encPat))]
  | .lit e => do return Json.mkObj [("lit", toJson (← closed e))]
  | .constrained p cs => do
    return Json.mkObj [("constrained", ← encPat p),
      ("at", .arr (← cs.mapM fun (i, q) => do return .arr #[toJson i, ← encPat q]))]
  | .lam x b => do return Json.mkObj [("lam", jname x), ("body", ← encPat b)]
  | .pi x d b => do return Json.mkObj [("pi", jname x), ("dom", ← encPat d), ("body", ← encPat b)]
  | .arrow d c => do return Json.mkObj [("arrow", .arr #[← encPat d, ← encPat c])]

/-- Named patterns. -/
def encNamedPats (ps : Array (Name × Pat)) : MetaM Json := do
  return .arr (← ps.mapM fun (n, p) => do return .arr #[jname n, ← encPat p])

/-- A field written only when it is not its default. -/
def unless_ (c : Bool) (k : String) (j : Json) : List (String × Json) := if c then [] else [(k, j)]

/-- A notation rule: its fields, those at their defaults left out. -/
def encRule (r : NotationRule) : MetaM Json := do
  return Json.mkObj <|
    [("pat", ← encPat r.pat), ("template", .str r.template), ("origin", .str r.origin)] ++
    unless_ (r.prec == 1024) "prec" (toJson r.prec) ++
    (match r.width with | some w => [("width", toJson w)] | none => []) ++
    unless_ r.hides.isEmpty "hides" (← encNamedPats r.hides) ++
    unless_ r.guards.isEmpty "guards" (← encNamedPats r.guards) ++
    (match r.variant with | some v => [("variant", .str v)] | none => []) ++
    unless_ (!r.flatten) "flatten" (.bool true) ++
    unless_ (r.assoc == "left") "assoc" (.str r.assoc) ++
    unless_ (!r.breakBefore) "breakBefore" (.bool true) ++
    unless_ (r.sep == ", ") "sep" (.str r.sep) ++
    unless_ (r.sort == "*") "sort" (.str r.sort) ++
    unless_ r.holeSorts.isEmpty "holeSorts" (.arr (r.holeSorts.map fun (n, s) => .arr #[jname n, .str s])) ++
    unless_ (!r.synonym) "synonym" (.bool true)

/-- The notation and the settings of a context. -/
def encNotation {m : Type → Type} (ctx : Render.Ctx m) (width : Nat) : MetaM (List (String × Json)) := do
  return [
    ("width", toJson width),
    ("strip", jnames ctx.strip),
    ("imports", jnames ctx.imports),
    -- `seriesComma` is written only when it is on, so that a bundle whose
    -- notation does not set it is as it was before the setting.
    ("styles", Json.mkObj <| [
      ("rawVars", .bool ctx.rawVars), ("callVars", .bool ctx.callVars), ("subscriptVars", .bool ctx.subscriptVars),
      ("casesMatch", .bool ctx.casesMatch), ("listLiterals", .bool ctx.listLiterals),
      ("grammarLists", .str ctx.grammarLists), ("links", .bool ctx.links),
      ("variableTypes", .bool ctx.variableTypes), ("packLinks", .bool ctx.packLinks),
      ("checkSignatures", .bool ctx.checkSignatures), ("categories", .str ctx.categoriesStyle)] ++
      unless_ (!ctx.seriesComma) "seriesComma" (.bool true)),
    ("rules", .arr (← ctx.rules.mapM encRule)),
    ("metavars", .arr (ctx.metavars.map fun r =>
      Json.mkObj ([("name", jname r.name), ("tex", .str r.tex)] ++ unless_ (!r.decorated) "decorated" (.bool true)))),
    ("categories", .arr (ctx.categories.map fun (n, s) => .arr #[jname n, .str s])),
    ("categoryArgs", .arr (ctx.categoryArgs.map fun (n, as) => .arr #[jname n, jnames as])),
    ("conventions", .arr (← ctx.conventions.mapM fun c => do
      return Json.mkObj ([("pat", ← encPat c.pat)] ++
        (match c.metavar with | some (n, s) => [("metavar", .arr #[jname n, .str s])] | none => [])))),
    ("rulesStyles", .arr (ctx.rulesStyles.map fun s =>
      Json.mkObj ([("induct", jname s.induct), ("label", .str s.label), ("sep", .str s.sep),
        ("docLabels", .bool s.docLabels)] ++
        (match s.labelMacro with | some l => [("labelMacro", .str l)] | none => [])))),
    ("ruleLabels", .arr (ctx.ruleLabels.map fun (n, s) => .arr #[jname n, .str s]))]

/-- What a key states. -/
def encStated : Stated → Json
  | .decl n extra => Json.mkObj ([("decl", jname n)] ++ unless_ extra.isEmpty "with" (jpairs extra))
  | .group g => Json.mkObj [("group", .str g.title), ("ctors", jnames g.ctors)]
  | .display ds => Json.mkObj [("display", jnames ds)]

/-- The names whose definitions a view may read the value of, beside the
reducible ones: the declarations the keys name and the displays' members
(the math view of a definition shows its body; a clause's binders are
named after the definition's own), and their matchers. -/
def valued (stated : Array Stated) : NameSet :=
  stated.foldl (init := {}) fun s st => match st with
    | .decl n _ => s.insert n
    | .display ds => ds.foldl (·.insert ·) s
    | .group _ => s

/-- Whether a definition's value is written. -/
def writesValue (valued : NameSet) (reducible : Bool) (n : Name) : Bool :=
  reducible || valued.contains n ||
    (match n with
     | .str p s => s.startsWith "match_" && valued.contains p
     | _ => false)

/-- A constant the views looked up: its declaration as the views read it,
and what the context's other lookups answer of its name. -/
def encConstant (genv : Gather.Env) (coe : Name → Option (Nat × Nat)) (valued : NameSet) (n : Name) : MetaM Json := do
  let decl ← match genv.find? n with
    | none => pure [("kind", Json.str "none")]
    | some ci =>
      let base := [("levels", jnames ci.levelParams.toArray), ("type", toJson (← closed ci.type))]
      match ci with
      | .thmInfo _ => pure (("kind", Json.str "theorem") :: base)
      | .axiomInfo _ => pure (("kind", Json.str "axiom") :: base)
      | .opaqueInfo _ => pure (("kind", Json.str "opaque") :: base)
      | .quotInfo _ => pure (("kind", Json.str "quot") :: base)
      | .recInfo _ => pure (("kind", Json.str "recursor") :: base)
      | .defnInfo d =>
        if writesValue valued (genv.reducible n) n then
          pure (("kind", Json.str "definition") :: ("value", toJson (← closed d.value)) :: base)
        else pure (("kind", Json.str "definition") :: base)
      | .inductInfo i =>
        pure (("kind", Json.str "inductive") :: ("ctors", jnames i.ctors.toArray) ::
          ("numParams", toJson i.numParams) :: base)
      | .ctorInfo c =>
        pure (("kind", Json.str "constructor") :: ("induct", jname c.induct) ::
          ("numParams", toJson c.numParams) :: base)
  return Json.mkObj <| [("name", jname n)] ++ decl ++
    unless_ (genv.fields n).isEmpty "fields" (jnames (genv.fields n)) ++
    unless_ (!genv.isStructure n) "structure" (.bool true) ++
    unless_ (!genv.reducible n) "reducible" (.bool true) ++
    (match coe n with | some (a, b) => [("coe", .arr #[toJson a, toJson b])] | none => [])

/-- The constants of an environment, for the names given, and what the
keys state: the parts of a bundle's environment that are the
development's. `genv` and `coe` are the context's lookups, not noted. -/
def encDevelopment (env : Environment) (genv : Gather.Env) (coe : Name → Option (Nat × Nat))
    (keys : Array String) (names : Array Name) : MetaM (List (String × Json)) := do
  let stated := keys.map fun k => (k, statedOf env k)
  let valued := valued (stated.map (·.2))
  return [("statements", Json.mkObj (stated.toList.map fun (k, st) => (k, encStated st))),
          ("constants", .arr (← names.mapM (encConstant genv coe valued)))]

/-- **The bundle's environment.** The settings and the notation of the
context the export renders in, what each key states, and the constants the
views looked up while the entries were rendered (`Looked.names`), the
declarations the keys name among them. Run after the entries, before the
table is written: the terms are interned in the export's table. -/
def encode (s : Settings) (keys : Array String) : MetaM Json := do
  let env ← getEnv
  let ctx ← renderCtx s none (← IO.mkRef #[])
  -- The lookups as they are, not noted: what is written is not looked up.
  let genv ← Render.gatherEnv
  let coe := Skeleton.coercions (Skeleton.coercionTable env ctx.rules)
  let «notation» ← encNotation ctx s.width
  for k in keys do
    if let .decl n _ := statedOf env k then Looked.note n
  let names ← Looked.names
  return Json.mkObj («notation» ++
    [("packs", .arr (s.notationPacks.map .str)), ("notationFiles", .arr (s.notationFiles.map .str)),
     ("openScoped", .arr (s.openScoped.map fun n => .str n.toString)), ("maxHeartbeats", toJson s.maxHeartbeats),
     ("trustedPrefixes", .arr (s.trustedPrefixes.map fun n => .str n.toString))] ++
    (← encDevelopment env genv coe keys names))

/-! ## Reading -/

/-- The table of terms, decoded: each node's closed level or term, by its
index. A node that mentions a variable of a scope or a universe hole
decodes to nothing here: a statement and a rule are closed. A node's
children come before it in the table, so one pass decodes it, and a
subterm shared in the table is shared in memory. The decoding of a node is
the replay's (`Replay.term` in the empty scope). -/
structure Terms where
  /-- The levels, by index. -/
  levels : Array (Option Level)
  /-- The terms, by index. -/
  exprs : Array (Option Expr)

/-- The table, decoded. -/
def Terms.ofNodes (nodes : Array Node) : Terms := Id.run do
  let mut ls : Array (Option Level) := Array.mkEmpty nodes.size
  let mut es : Array (Option Expr) := Array.mkEmpty nodes.size
  for n in nodes do
    let l (i : Nat) : Option Level := (ls[i]?).join
    let e (i : Nat) : Option Expr := (es[i]?).join
    let (lv, ex) : Option Level × Option Expr := match n with
      | .lzero => (some .zero, none)
      | .lsucc a => ((l a).map .succ, none)
      | .lmax a b => ((l a).bind fun a => (l b).map fun b => .max a b, none)
      | .limax a b => ((l a).bind fun a => (l b).map fun b => .imax a b, none)
      | .lparam s => (some (.param (nameOfString s)), none)
      | .lhole _ => (none, none)
      | .bvar k => (none, some (.bvar k))
      | .fvar _ => (none, none)
      | .hole s => (none, some (.mvar ⟨nameOfString s⟩))
      | .sort a => (none, (l a).map .sort)
      | .const s as => (none, (as.toList.mapM l).map (.const (nameOfString s)))
      | .app f a => (none, (e f).bind fun f => (e a).map fun a => .app f a)
      | .lam x bi t b =>
        (none, (e t).bind fun t => (e b).map fun b => .lam (Record.binderOfString x) t b (Record.binderInfoOf bi))
      | .pi x bi t b =>
        (none, (e t).bind fun t => (e b).map fun b => .forallE (Record.binderOfString x) t b (Record.binderInfoOf bi))
      | .letE x t v b nonDep =>
        (none, (e t).bind fun t => (e v).bind fun v => (e b).map fun b => .letE (Record.binderOfString x) t v b nonDep)
      | .natLit k => (none, some (.lit (.natVal k)))
      | .strLit s => (none, some (.lit (.strVal s)))
      | .proj s k x => (none, (e x).map (.proj (nameOfString s) k))
    ls := ls.push lv
    es := es.push ex
  return ⟨ls, es⟩

/-- The closed term at an index. -/
def Terms.term (t : Terms) (where_ : String) (i : Nat) : Except String Expr :=
  match (t.exprs[i]?).join with
  | some e => .ok e
  | none => .error s!"{where_}: term {i} is not a closed term of the bundle's table"

/-- A field. -/
def field (where_ : String) (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"{where_}: missing field '{k}'"

/-- A field, when there. -/
def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A string. -/
def str (where_ : String) (j : Json) : Except String String :=
  match j.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"{where_} must be a string"

/-- A number. -/
def nat (where_ : String) (j : Json) : Except String Nat :=
  match j.getNat? with
  | .ok n => .ok n
  | .error _ => .error s!"{where_} must be a natural number"

/-- A truth value. -/
def bool (where_ : String) (j : Json) : Except String Bool :=
  match j.getBool? with
  | .ok b => .ok b
  | .error _ => .error s!"{where_} must be true or false"

/-- An array. -/
def arr (where_ : String) (j : Json) : Except String (Array Json) :=
  match j.getArr? with
  | .ok xs => .ok xs
  | .error _ => .error s!"{where_} must be an array"

/-- A name. -/
def name (where_ : String) (j : Json) : Except String Name := nameOfString <$> str where_ j

/-- Names. -/
def names (where_ : String) (j : Json) : Except String (Array Name) := do (← arr where_ j).mapM (name where_)

/-- A pair. -/
def pair {α β : Type} (where_ : String) (f : Json → Except String α) (g : Json → Except String β) (j : Json) :
    Except String (α × β) := do
  match (← arr where_ j).toList with
  | [a, b] => return (← f a, ← g b)
  | _ => throw s!"{where_} must be a pair"

/-- An optional field, read. -/
def opt {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) :=
  match field? j k with
  | some v => some <$> f v
  | none => pure none

/-- A field with a default, read. -/
def optD {α : Type} (j : Json) (k : String) (f : Json → Except String α) (d : α) : Except String α :=
  (·.getD d) <$> opt j k f

/-- A pattern, read. By fuel, as the readings of terms are, so that the
verifier, which reads the notation's rules by it, is made of total
functions only; a pattern is never as deep as the fuel. -/
def readPat (t : Terms) (w : String) (j : Json) (fuel : Nat := Gather.maxFuel) : Except String Pat :=
  match fuel with
  | 0 => throw s!"{w}: a pattern too deep to read"
  | fuel + 1 => do
    let sub (j : Json) : Except String Pat := readPat t w j fuel
    if j == .str "_" then return .wild
    if let some n := field? j "var" then return .var (← name w n)
    if let some h := field? j "app" then
      return .app (← name w h) (← (← arr w (← field w j "args")).mapM sub)
    if let some i := field? j "lit" then return .lit (← t.term w (← nat w i))
    if let some p := field? j "constrained" then
      return .constrained (← sub p) (← (← arr w (← field w j "at")).mapM (pair w (nat w) sub))
    if let some x := field? j "lam" then return .lam (← name w x) (← sub (← field w j "body"))
    if let some x := field? j "pi" then
      return .pi (← name w x) (← sub (← field w j "dom")) (← sub (← field w j "body"))
    if let some a := field? j "arrow" then
      let (d, c) ← pair w sub sub a
      return .arrow d c
    throw s!"{w}: not a pattern"

/-- A notation rule, read. -/
def readRule (t : Terms) (w : String) (j : Json) : Except String NotationRule := do
  let namedPats (k : String) : Except String (Array (Name × Pat)) :=
    optD j k (fun v => do (← arr w v).mapM (pair w (name w) (readPat t w))) #[]
  return {
    pat := ← readPat t w (← field w j "pat"), template := ← str w (← field w j "template"),
    origin := ← str w (← field w j "origin"), prec := ← optD j "prec" (nat w) 1024,
    width := ← opt j "width" (nat w), hides := ← namedPats "hides", guards := ← namedPats "guards",
    variant := ← opt j "variant" (str w), flatten := ← optD j "flatten" (bool w) false,
    assoc := ← optD j "assoc" (str w) "left", breakBefore := ← optD j "breakBefore" (bool w) false,
    sep := ← optD j "sep" (str w) ", ", sort := ← optD j "sort" (str w) "*",
    holeSorts := ← optD j "holeSorts" (fun v => do (← arr w v).mapM (pair w (name w) (str w))) #[],
    synonym := ← optD j "synonym" (bool w) false }

/-- What a key states, read. -/
def readStated (w : String) (j : Json) : Except String Stated := do
  if let some n := field? j "decl" then
    return .decl (← name w n) (← optD j "with" (fun v => do (← arr w v).mapM (pair w (str w) (str w))) #[])
  if let some g := field? j "group" then
    return .group { title := ← str w g, ctors := ← names w (← field w j "ctors") }
  if let some ds := field? j "display" then return .display (← names w ds)
  throw s!"{w}: not a statement"

/-- A constant the views looked up, read. -/
structure Constant where
  /-- Its declaration, as far as the views read one; none for a name that
  names nothing. A field no view reads is at a default. -/
  info : Option ConstantInfo
  /-- A structure's fields. -/
  fields : Array Name := #[]
  /-- Whether the name is a structure's. -/
  isStructure : Bool := false
  /-- Whether the constant is reducible. -/
  reducible : Bool := false
  /-- A coercion's number of arguments and the position of what it coerces. -/
  coe : Option (Nat × Nat) := none

/-- A constant, read. -/
def readConstant (t : Terms) (j : Json) : Except String (Name × Constant) := do
  let n ← name "a constant's name" (← field "a constant" j "name")
  let w := s!"the constant {n}"
  let kind ← str w (← field w j "kind")
  let info ← if kind == "none" then pure none else do
    let cv : ConstantVal := { name := n, levelParams := (← names w (← field w j "levels")).toList,
                              type := ← t.term w (← nat w (← field w j "type")) }
    -- A value no view reads is not written: `Sort 0` stands for it.
    let value ← optD j "value" (fun v => do t.term w (← nat w v)) (.sort .zero)
    match kind with
    | "theorem" => pure (some (.thmInfo { cv with value, all := [n] }))
    | "axiom" => pure (some (.axiomInfo { cv with isUnsafe := false }))
    | "opaque" => pure (some (.opaqueInfo { cv with value, isUnsafe := false, all := [n] }))
    | "quot" => pure (some (.quotInfo { cv with kind := .type }))
    | "recursor" =>
      pure (some (.recInfo { cv with all := [n], numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,
                                     rules := [], k := false, isUnsafe := false }))
    | "definition" => pure (some (.defnInfo { cv with value, hints := .opaque, safety := .safe, all := [n] }))
    | "inductive" =>
      pure (some (.inductInfo { cv with numParams := ← nat w (← field w j "numParams"), numIndices := 0, all := [n],
                                        ctors := (← names w (← field w j "ctors")).toList, numNested := 0,
                                        isRec := false, isUnsafe := false, isReflexive := false }))
    | "constructor" =>
      pure (some (.ctorInfo { cv with induct := ← name w (← field w j "induct"), cidx := 0,
                                      numParams := ← nat w (← field w j "numParams"), numFields := 0,
                                      isUnsafe := false }))
    | k => throw s!"{w}: unknown kind {k}"
  return (n, { info, fields := ← optD j "fields" (names w) #[], isStructure := ← optD j "structure" (bool w) false,
               reducible := ← optD j "reducible" (bool w) false,
               coe := ← opt j "coe" (pair w (nat w) (nat w)) })

/-- A bundle's environment, read: the settings and the notation as a
context of the renderer over syntax, what each key states, and the
constants. -/
structure Read where
  /-- Where the math view breaks a line. -/
  width : Nat
  /-- The renderer's context, at no notation variant: the data, with the
  syntax's own cell for the rules used, and the constants as its
  environment. -/
  ctx : Render.Ctx Prog
  /-- What each key states. -/
  stated : Std.HashMap String Stated
  /-- The constants, by name. -/
  constants : Std.HashMap Name Constant

/-- **A bundle's environment, read**, over the bundle's table of terms: a
function of the bundle's text, with no Lean at hand. A name that is not
among the constants is, to the context read, a name that names nothing. -/
def read (nodes : Array Node) (j : Json) : Except String Read := do
  let t := Terms.ofNodes nodes
  let w := "the environment"
  let constants ← (← arr w (← field w j "constants")).foldlM (init := ({} : Std.HashMap Name Constant))
    fun m c => do
      let (n, c) ← readConstant t c
      return m.insert n c
  let stated ← match (← field w j "statements").getObj? with
    | .ok kvs => kvs.toArray.foldlM (init := ({} : Std.HashMap String Stated)) fun m (k, v) => do
        return m.insert k (← readStated s!"the statement of {k}" v)
    | .error _ => throw "the environment's statements must be an object"
  let st ← field w j "styles"
  let flag (k : String) : Except String Bool := do bool s!"styles.{k}" (← field "styles" st k)
  let named (k : String) : Except String (Array (Name × String)) := do
    (← arr k (← field w j k)).mapM (pair k (name k) (str k))
  let genv : Gather.Env :=
    { find? := fun n => constants[n]?.bind (·.info),
      fields := fun n => (constants[n]?.map (·.fields)).getD #[],
      isStructure := fun n => (constants[n]?.map (·.isStructure)).getD false,
      reducible := fun n => (constants[n]?.map (·.reducible)).getD false }
  let ctx : Render.Ctx Prog := {
    rules := ← (← arr "rules" (← field w j "rules")).mapM (readRule t "a rule"),
    metavars := ← (← arr "metavars" (← field w j "metavars")).mapM fun m => do
      return { name := ← name "a metavariable" (← field "a metavariable" m "name"),
               tex := ← str "a metavariable" (← field "a metavariable" m "tex"),
               decorated := ← optD m "decorated" (bool "a metavariable") false },
    strip := ← names "strip" (← field w j "strip"),
    imports := ← names "imports" (← field w j "imports"),
    used := Prog.usedCell,
    rawVars := ← flag "rawVars", callVars := ← flag "callVars", subscriptVars := ← flag "subscriptVars",
    casesMatch := ← flag "casesMatch", listLiterals := ← flag "listLiterals",
    grammarLists := ← str "styles.grammarLists" (← field "styles" st "grammarLists"),
    seriesComma := ← optD st "seriesComma" (bool "styles.seriesComma") false,
    links := ← flag "links", variableTypes := ← flag "variableTypes", packLinks := ← flag "packLinks",
    checkSignatures := ← flag "checkSignatures",
    categoriesStyle := ← str "styles.categories" (← field "styles" st "categories"),
    env := genv,
    coe := fun n => constants[n]?.bind (·.coe),
    categories := ← named "categories",
    categoryArgs := ← (← arr "categoryArgs" (← field w j "categoryArgs")).mapM
      (pair "categoryArgs" (name "categoryArgs") (names "categoryArgs")),
    conventions := ← (← arr "conventions" (← field w j "conventions")).mapM fun c => do
      return { pat := ← readPat t "a convention" (← field "a convention" c "pat"),
               metavar := ← opt c "metavar" (pair "a convention" (name "a convention") (str "a convention")) },
    rulesStyles := ← (← arr "rulesStyles" (← field w j "rulesStyles")).mapM fun s => do
      let w := "a rules style"
      return { induct := ← name w (← field w s "induct"), label := ← str w (← field w s "label"),
               labelMacro := ← opt s "labelMacro" (str w), sep := ← str w (← field w s "sep"),
               docLabels := ← bool w (← field w s "docLabels") },
    ruleLabels := ← named "ruleLabels" }
  return { width := ← nat "width" (← field w j "width"), ctx, stated, constants }

/-- The settings a bundle's environment was exported under: the modules
imported, the notation files and packs, the namespaces left out of names,
and the width. `imprimatur audit` loads the development and makes the
context again from them. -/
def readSettings (j : Json) : Except String Settings := do
  let w := "the environment"
  let strs (k : String) : Except String (Array String) := do (← arr k (← field w j k)).mapM (str k)
  return { imports := ← names "imports" (← field w j "imports"),
           stripNamespaces := ← names "strip" (← field w j "strip"),
           width := ← nat "width" (← field w j "width"),
           notationPacks := ← strs "packs", notationFiles := ← strs "notationFiles",
           openScoped := ← optD j "openScoped" (names w) #[],
           maxHeartbeats := ← optD j "maxHeartbeats" (nat w) 1000000,
           trustedPrefixes := ← optD j "trustedPrefixes" (names w) ({} : Settings).trustedPrefixes }

end Imprimatur.Environment
