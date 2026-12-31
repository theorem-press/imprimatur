/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# A TOML subset

Enough TOML for `imprimatur.toml` (DESIGN §6.1), written here because the
splicer has no dependencies. Supported: comments; bare, quoted and dotted
keys; `[table]` headers; basic and literal strings; integers; booleans;
arrays, which may span lines; and inline tables. Not supported, and reported
as errors: arrays of tables, multi-line strings, floats and dates.
-/

namespace Splice

/-- A TOML value. Tables keep their keys in order of definition. -/
inductive Toml where
  /-- A string. -/
  | str (s : String)
  /-- An integer. -/
  | int (n : Int)
  /-- A boolean. -/
  | bool (b : Bool)
  /-- An array. -/
  | arr (xs : Array Toml)
  /-- A table. -/
  | tbl (kvs : Array (String × Toml))
  deriving Inhabited, Repr, BEq

namespace Toml

/-- Look up a key in a table. -/
def find? (t : Toml) (k : String) : Option Toml :=
  match t with
  | .tbl kvs => (kvs.find? (·.1 == k)).map (·.2)
  | _ => none

/-- The keys of a table, or none. -/
def keys (t : Toml) : Array String :=
  match t with
  | .tbl kvs => kvs.map (·.1)
  | _ => #[]

/-- A short description of a value's type, for messages. -/
def typeName : Toml → String
  | .str _ => "a string" | .int _ => "an integer" | .bool _ => "a boolean"
  | .arr _ => "an array" | .tbl _ => "a table"

/-- Set `path` to `v` inside table `t`, creating intermediate tables.
Redefining a key is an error. -/
def insert (t : Toml) (path : List String) (v : Toml) : Except String Toml :=
  match path with
  | [] => .error "'' is inside a value that is not a table"
  | [k] =>
    match t with
    | .tbl kvs =>
      if kvs.any (·.1 == k) then .error s!"key '{k}' is defined twice" else .ok (.tbl (kvs.push (k, v)))
    | _ => .error s!"'{k}' is inside a value that is not a table"
  | k :: rest =>
    match t with
    | .tbl kvs =>
      match kvs.findIdx? (·.1 == k) with
      | some i => do
        let sub ← insert (kvs[i]!).2 rest v
        .ok (.tbl (kvs.set! i (k, sub)))
      | none => do
        let sub ← insert (.tbl #[]) rest v
        .ok (.tbl (kvs.push (k, sub)))
    | _ => .error s!"'{".".intercalate path}' is inside a value that is not a table"

/-- Make sure the table at `path` exists (for a `[header]`). -/
def ensureTable (t : Toml) (path : List String) : Except String Toml :=
  match path with
  | [] =>
    match t with
    | .tbl _ => .ok t
    | _ => .error "'' is not a table"
  | k :: rest =>
    match t with
    | .tbl kvs =>
      match kvs.findIdx? (·.1 == k) with
      | some i => do
        let sub ← ensureTable (kvs[i]!).2 rest
        .ok (.tbl (kvs.set! i (k, sub)))
      | none => do
        let sub ← ensureTable (.tbl #[]) rest
        .ok (.tbl (kvs.push (k, sub)))
    | _ => .error s!"'{".".intercalate path}' is not a table"

end Toml

namespace TomlParser

/-- Parser state: the characters and the current index. -/
structure St where
  /-- The input. -/
  cs : Array Char
  /-- The current index. -/
  i : Nat := 0

/-- The parser monad. -/
abbrev P := StateT St (Except String)

private def peek : P Char := do
  let s ← get
  return s.cs.getD s.i '\x00'

private def peekAt (n : Nat) : P Char := do
  let s ← get
  return s.cs.getD (s.i + n) '\x00'

private def atEnd : P Bool := do
  let s ← get
  return s.i ≥ s.cs.size

private def advance : P Unit :=
  modify fun s => { s with i := s.i + 1 }

private def lineNo : P Nat := do
  let s ← get
  return ((s.cs.extract 0 s.i).filter (· == '\n')).size + 1

private def fail {α : Type} (msg : String) : P α := do
  throw s!"line {← lineNo}: {msg}"

/-! Each loop of the parser is a recursion on a number, its *fuel*, so that
each is a total function, with a definition Lean's kernel holds. A loop
consumes a character before it goes round again, so the fuel a caller gives
it, from the input's length (`fuel`), is never spent on any input; were it
spent, the document would be refused (`spent`). -/

/-- The fuel of a loop: more than the characters there are, and than the
depth to which values nest, with each array's or table's items a loop. -/
private def fuel : P Nat := do
  return 2 * (← get).cs.size + 8

private def spent {α : Type} : P α := fail "internal error: the parser ran out of fuel"

/-- Skip spaces and tabs. -/
private def skipWsF : Nat → P Unit
  | 0 => spent
  | n + 1 => do
    let c ← peek
    if c == ' ' || c == '\t' then advance; skipWsF n

private def skipWs : P Unit := do skipWsF (← fuel)

/-- Skip the rest of a line. -/
private def skipCommentF : Nat → P Unit
  | 0 => spent
  | n + 1 => do
    let c ← peek
    if !(← atEnd) && c != '\n' then advance; skipCommentF n

/-- Skip spaces, tabs, newlines and comments. -/
private def skipWsNlF : Nat → P Unit
  | 0 => spent
  | n + 1 => do
    let c ← peek
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then advance; skipWsNlF n
    else if c == '#' then skipCommentF (← fuel); skipWsNlF n

private def skipWsNl : P Unit := do skipWsNlF (← fuel)

private def isBare (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-'

private def hexVal : Nat → Nat → P Nat
  | 0, acc => return acc
  | n + 1, acc => do
    let c ← peek
    let d ← if c.isDigit then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else fail "bad \\u escape"
    advance
    hexVal n (acc * 16 + d)

private def basicStringF : Nat → String → P String
  | 0, _ => spent
  | n + 1, acc => do
    let c ← peek
    if ← atEnd then fail "unterminated string"
    else if c == '\n' then fail "newline in string (multi-line strings are not supported)"
    else if c == '"' then advance; return acc
    else if c == '\\' then
      advance
      let e ← peek
      advance
      match e with
      | '"' => basicStringF n (acc.push '"')
      | '\\' => basicStringF n (acc.push '\\')
      | 'n' => basicStringF n (acc.push '\n')
      | 't' => basicStringF n (acc.push '\t')
      | 'r' => basicStringF n (acc.push '\r')
      | 'u' => basicStringF n (acc.push (Char.ofNat (← hexVal 4 0)))
      | 'U' => basicStringF n (acc.push (Char.ofNat (← hexVal 8 0)))
      | _ => fail s!"unknown escape \\{e}"
    else advance; basicStringF n (acc.push c)

private def literalStringF : Nat → String → P String
  | 0, _ => spent
  | n + 1, acc => do
    let c ← peek
    if ← atEnd then fail "unterminated string"
    else if c == '\n' then fail "newline in string"
    else if c == '\'' then advance; return acc
    else advance; literalStringF n (acc.push c)

private def stringLit : P String := do
  let c ← peek
  if c == '"' then
    if (← peekAt 1) == '"' && (← peekAt 2) == '"' then fail "multi-line strings are not supported"
    advance; basicStringF (← fuel) ""
  else
    if (← peekAt 1) == '\'' && (← peekAt 2) == '\'' then fail "multi-line strings are not supported"
    advance; literalStringF (← fuel) ""

private def bareKeyF : Nat → String → P String
  | 0, _ => spent
  | n + 1, acc => do
    let c ← peek
    if isBare c then advance; bareKeyF n (acc.push c) else return acc

private def bareKey (acc : String) : P String := do bareKeyF (← fuel) acc

/-- A possibly dotted key. -/
private def keyF : Nat → P (List String)
  | 0 => spent
  | n + 1 => do
    skipWs
    let c ← peek
    let k ← if c == '"' || c == '\'' then stringLit else bareKey ""
    if k.isEmpty && !(c == '"' || c == '\'') then fail s!"expected a key, found {repr c}"
    skipWs
    if (← peek) == '.' then
      advance
      return k :: (← keyF n)
    return [k]

private def key : P (List String) := do keyF (← fuel)

private def digitsF : Nat → String → P String
  | 0, _ => spent
  | n + 1, acc => do
    let c ← peek
    if c.isDigit then advance; digitsF n (acc.push c)
    else if c == '_' then advance; digitsF n acc
    else return acc

private def digits (acc : String) : P String := do digitsF (← fuel) acc

mutual
  /-- A value. -/
  private def valueF : Nat → P Toml
    | 0 => spent
    | n + 1 => do
      skipWs
      let c ← peek
      if c == '"' || c == '\'' then return .str (← stringLit)
      if c == '[' then advance; return .arr (← arrayItemsF n #[])
      if c == '{' then advance; return .tbl (← inlineTableF n #[])
      if c == '+' || c == '-' || c.isDigit then
        let neg := c == '-'
        if c == '+' || c == '-' then advance
        let ds ← digits ""
        if ds.isEmpty then fail "expected a number"
        let c' ← peek
        if c' == '.' || c' == 'e' || c' == 'E' || c' == ':' || c' == '-' then
          fail "floats and dates are not supported"
        let n : Int := ds.toNat!
        return .int (if neg then -n else n)
      let w ← bareKey ""
      if w == "true" then return .bool true
      if w == "false" then return .bool false
      fail s!"expected a value, found {repr (if w.isEmpty then c.toString else w)}"

  private def arrayItemsF : Nat → Array Toml → P (Array Toml)
    | 0, _ => spent
    | n + 1, acc => do
      skipWsNl
      if (← peek) == ']' then advance; return acc
      let v ← valueF n
      skipWsNl
      let c ← peek
      if c == ',' then advance; arrayItemsF n (acc.push v)
      else if c == ']' then advance; return acc.push v
      else fail s!"expected ',' or ']' in array, found {repr c}"

  private def inlineTableF : Nat → Array (String × Toml) → P (Array (String × Toml))
    | 0, _ => spent
    | n + 1, acc => do
      skipWs
      if (← peek) == '}' && acc.isEmpty then advance; return acc
      let k ← key
      if (← peek) != '=' then fail "expected '=' in inline table"
      advance
      let v ← valueF n
      let t ← match Toml.insert (.tbl acc) k v with
        | .ok (.tbl t) => pure t
        | .ok _ => fail "internal error"
        | .error e => fail e
      skipWs
      let c ← peek
      if c == ',' then advance; inlineTableF n t
      else if c == '}' then advance; return t
      else fail s!"expected ',' or '}' in inline table, found {repr c}"
end

private def value : P Toml := do valueF (← fuel)

/-- The rest of a line must be blank or a comment. -/
private def endOfLineF : Nat → P Unit
  | 0 => spent
  | n + 1 => do
    skipWs
    let c ← peek
    if c == '#' then skipCommentF (← fuel)
    else if c == '\r' then advance; endOfLineF n
    else if c != '\n' && !(← atEnd) then fail s!"unexpected {repr c} after value"

private def endOfLine : P Unit := do endOfLineF (← fuel)

/-- A whole document. -/
private def documentF : Nat → Toml → List String → P Toml
  | 0, _, _ => spent
  | n + 1, root, table => do
    skipWsNl
    if ← atEnd then return root
    if (← peek) == '[' then
      advance
      if (← peek) == '[' then fail "arrays of tables ([[...]]) are not supported"
      let path ← key
      if (← peek) != ']' then fail "expected ']' after table name"
      advance
      endOfLine
      match root.ensureTable path with
      | .ok r => documentF n r path
      | .error e => fail e
    else
      let k ← key
      if (← peek) != '=' then fail "expected '=' after key"
      advance
      let v ← value
      endOfLine
      match root.insert (table ++ k) v with
      | .ok r => documentF n r table
      | .error e => fail e

private def document (root : Toml) (table : List String) : P Toml := do documentF (← fuel) root table

end TomlParser

/-- Parse a TOML document into a table. -/
def parseToml (text : String) : Except String Toml :=
  (TomlParser.document (.tbl #[]) []).run' { cs := text.toList.toArray }

end Splice
