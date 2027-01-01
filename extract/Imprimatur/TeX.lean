/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Writing TeX

Escaping, and the conversion of docstrings (Markdown) to TeX. Generated TeX
must never break the document it is spliced into: braces always balance,
and every special character is escaped.
-/

namespace Imprimatur.TeX

/-- Escape TeX's special characters. Non-ASCII characters are kept; the
paper (or `imprimatur.sty`) maps them. -/
def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\textbackslash{}"
    | '{' => "\\{" | '}' => "\\}" | '#' => "\\#" | '$' => "\\$" | '%' => "\\%"
    | '&' => "\\&" | '_' => "\\_"
    | '~' => "\\textasciitilde{}" | '^' => "\\textasciicircum{}"
    | c => c.toString) ""

/-- The text of a string literal, escaped. A space that TeX would drop or a reader could
not count, at an end or beside another, is written as a visible one: `"  {"` is not `"{"`.
So is the end of a line, which TeX would set as a space. -/
def literal (s : String) : String :=
  let rec go : List Char → (before : Bool) → String
    | [], _ => ""
    | ' ' :: cs, before =>
      (if before || cs.isEmpty || cs.head? == some ' ' then "\\textvisiblespace{}" else " ") ++ go cs true
    | '\n' :: cs, _ => "\\ensuremath{\\hookleftarrow}" ++ go cs true
    | c :: cs, _ => escape c.toString ++ go cs false
  go s.toList true

/-- Whether braces balance in `s`, ignoring escaped ones. -/
def balanced (s : String) : Bool := Id.run do
  let mut depth : Int := 0
  let mut esc := false
  for c in s.toList do
    if esc then esc := false; continue
    if c == '\\' then esc := true
    else if c == '{' then depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth < 0 then return false
  return depth == 0 && !esc

/-- Convert a docstring's Markdown to TeX. Handled: `code`, **bold**,
*emphasis*, and `$…$` maths, which passes through unchanged when its braces
balance and it has no `%`. Paragraph breaks are kept. Everything else is
escaped. -/
def markdown (s : String) : String :=
  go (s.length + 1) s.toList ""
where
  /-- The text up to the next `delim`, and what follows it. -/
  upTo (delim : List Char) : List Char → List Char → Option (List Char × List Char)
    | acc, cs@(c :: rest) =>
      if cs.take delim.length == delim then some (acc.reverse, cs.drop delim.length)
      else if c == '\n' && rest.head? == some '\n' then none
      else upTo delim (c :: acc) rest
    | _, [] => none
  /-- The conversion, with fuel: a step consumes a character at least, and
  a bold or an emphasis converts a shorter text, so the characters left
  bound the steps and the fuel is never spent. -/
  go : Nat → List Char → String → String
    | 0, rest, out => out ++ escape (String.ofList rest)
    | _ + 1, [], out => out
    | fuel + 1, '`' :: rest, out =>
      match upTo ['`'] [] rest with
      | some (code, after) => go fuel after (out ++ "\\LeanCodeInline{" ++ escape (String.ofList code) ++ "}")
      | none => go fuel rest (out ++ "`")
    | fuel + 1, '*' :: '*' :: rest, out =>
      match upTo ['*', '*'] [] rest with
      | some (b, after) => go fuel after (out ++ "\\textbf{" ++ go fuel b "" ++ "}")
      | none => go fuel rest (out ++ "**")
    | fuel + 1, '*' :: rest, out =>
      match upTo ['*'] [] rest with
      | some (e, after) =>
        if e.isEmpty then go fuel rest (out ++ "*")
        else go fuel after (out ++ "\\emph{" ++ go fuel e "" ++ "}")
      | none => go fuel rest (out ++ "*")
    | fuel + 1, '$' :: rest, out =>
      match upTo ['$'] [] rest with
      | some (m, after) =>
        let m := String.ofList m
        if balanced m && !m.isEmpty && !m.contains '%' then go fuel after (out ++ "$" ++ m ++ "$")
        else go fuel rest (out ++ "\\$")
      | none => go fuel rest (out ++ "\\$")
    | fuel + 1, c :: rest, out => go fuel rest (out ++ escape c.toString)

/-- The depth of unescaped braces after `t`, starting from `d`. -/
def braceDepth (t : String) (d : Nat) : Nat := Id.run do
  let mut d := d
  let mut esc := false
  for c in t.toList do
    if esc then esc := false; continue
    if c == '\\' then esc := true
    else if c == '{' then d := d + 1
    else if c == '}' then d := d - 1
  return d

end Imprimatur.TeX
