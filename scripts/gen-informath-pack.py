#!/usr/bin/env python3
"""Generate the `informath` notation pack from the Informath Mathlib lexicon.

Aarne Ranta's symbol table for Mathlib
(https://github.com/GrammaticalFramework/mathlib-informath) gives Mathlib's
constants English wordings and, for some, a formula, with `#k` for the k-th
explicit argument:

    Nat__sqrt : "the integer square root of #1" | $\\lfloor \\sqrt{#1} \\rfloor$

This script reads the entries as the lexicon's `synopsis-data.js` lists them
(with Lean names, category, arity and usage counts) and writes
extract/Imprimatur/Packs/Informath.lean, one rule per constant, in two packs:

* `informath`: the entry's formula, when it has one;
* `informath-words`: otherwise, for a proposition, a wording that starts with an argument, as
  text around the arguments (`#1 is prime` becomes `#a \\text{ is prime}`).

Left out here: noun-phrase wordings ("the derivative of #1 at #2"), which a
formula cannot contain; GF functions; LaTeX macros of Informath's own; and
formulas the read-back cannot tell from others of any development:
an argument alone (an invisible cast); only parentheses, scripts or spacing
around the arguments (`Ideal.span` as `(#1)`, `Finset.Ioo` as `(#1, #2)`,
`#1{}_{#2}`); one Latin letter, applied or not (`Polynomial.C` as `C`,
`Dist.dist` as `d(#1, #2)`), or one Greek letter as a constant or with a
script (`Ordinal.omega0` as `\\omega`), since variables are named so; a
letter as a superscript (`#1^{c}`). The extractor screens the rest against the project's
rules and the other packs when it assembles them (`Entry.packRules`).

Rules come most used first, so that of two lexicon rules that print alike
the more used one is kept.

    scripts/gen-informath-pack.py LEXICON_CLONE > extract/Imprimatur/Packs/Informath.lean
"""
import collections, json, os, re, subprocess, sys

GREEK = {"alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta", "theta",
         "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "pi", "varpi", "rho", "varrho",
         "sigma", "varsigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega", "Gamma",
         "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi", "Omega"}
VARS = "abcdefgh"
# The formulas, and the wordings: a wording's text is a token per letter to
# the read-back, so that a formula with text in it keeps most wording rules
# in its grammar, and reading it back costs more; they are a pack of their own.
PACK = {"formula": "informath", "wording": "informath-words"}
DOC = {"formula": "the table's formulas", "wording": "propositions in the table's words"}

# The lexicon's license, which the generated file carries in its header (BSD-3-Clause:
# a redistribution of source retains the notice, the conditions and the disclaimer).
LICENSE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "LICENSES", "mathlib-informath.txt")

def lexicon_license():
    """The BSD-3-Clause text of LICENSES/mathlib-informath.txt, from its title on."""
    s = open(LICENSE, encoding="utf-8").read()
    return s[s.index("BSD 3-Clause License"):].rstrip("\n").split("\n")

def rows(repo):
    s = open(f"{repo}/synopsis-data.js", encoding="utf-8").read()
    i = s.index("const ROWS = ") + len("const ROWS = ")
    j = s.index("\n];", i)
    # rank, lean, dk, module, statement uses, value uses, signature, category, arguments, entry, source, …
    rs = json.loads(re.sub(r",\s*$", "", s[i:j]) + "]")
    # synopsis-data.js is rebuilt only with the lexicon's Lean export, so its entries
    # can lag the symbol tables. Take each constant's entry from the tables, in
    # scripts/synopsis.py's order (definitions.dkgf, then mathlib.dkgf, then
    # structures.dkgf), and keep the synopsis for the signatures and the counts.
    tables = {}
    for t in ("definitions.dkgf", "mathlib.dkgf", "structures.dkgf"):
        tables.update(dkgf(f"{repo}/{t}"))
    for r in rs:
        if r[2] in tables:
            r[9] = tables[r[2]]
    return rs

def dkgf(path):
    """dk -> entry of a symbol table (`Nat__Prime : "#1 is prime" | …`)."""
    out = {}
    if os.path.exists(path):
        for l in open(path, encoding="utf-8"):
            m = re.match(r"^([A-Za-z_][\w'?!]*) : (.*)", l.rstrip("\n"))
            if m: out[m.group(1)] = m.group(2)
    return out

def alternatives(entry):
    return [a.strip() for a in re.split(r"\s\|\s", entry or "") if a.strip()]

TEXT_ESC = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#",
            "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}

def text(s):
    return r"\text{" + "".join(TEXT_ESC.get(c, c) for c in s) + "}"

def residue(t):
    """The template without its arguments, braces, scripts, spacing, parentheses and commas."""
    t = re.sub(r"\\[ ,;:!]|\\q?quad\b", "", re.sub(r"#\d", "", t))
    return re.sub(r"[{}_^(),\s]", "", t)

def unreadable(t, arity):
    """Why the read-back could not tell this formula from others, or None."""
    body = t.strip()
    if re.fullmatch(r"#\d", body): return "an argument alone"
    r = residue(body)
    if r == "": return "only parentheses, scripts or spacing around the arguments"
    # A letter, applied or not, subscripted or not, reads as a variable of that name.
    if re.fullmatch(r"[A-Za-z]", r): return "one letter"
    if r.startswith("\\") and r[1:] in GREEK and (arity == 0 or "_" in body or "^" in body):
        return "one letter"
    if re.fullmatch(r"#\d\s*\^\s*\{?\s*[A-Za-z]\s*\}?", body): return "a letter as a superscript"
    return None

def template(r):
    """(kind, template with #k) or (reason, None)."""
    alts = alternatives(r[9])
    if not alts: return ("no entry", None)
    f = next((a for a in alts if len(a) > 1 and a.startswith("$") and a.endswith("$")), None)
    if f: return ("formula", f[1:-1].strip())
    if r[7] == "Prop":
        w = next((a[1:-1] for a in alts if re.match(r'"#\d ', a)), None)
        if w:
            parts = re.split(r"(#\d)", w)
            return ("wording", "".join(p if re.fullmatch(r"#\d", p) else (text(p) if p else "") for p in parts))
    return ("noun-phrase wording, GF function or macro", None)

def lean_name(n):
    parts = n.split(".")
    if any(not p or "«" in p or "»" in p for p in parts): return None
    return "`" + ".".join(f"«{p}»" for p in parts)

def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'

def main():
    repo = sys.argv[1]
    rev = subprocess.run(["git", "-C", repo, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    why = collections.Counter(); kept = {"formula": [], "wording": []}
    for r in sorted(rows(repo), key=lambda r: -(r[4] + r[5])):
        name, arity = r[1], r[8]
        kind, t = template(r)
        if t is None: why[kind] += 1; continue
        if arity > len(VARS): why["more than eight arguments"] += 1; continue
        used = [int(x) for x in re.findall(r"#(\d)", t)]
        if any(k < 1 or k > arity for k in used): why["an argument the constant lacks"] += 1; continue
        bad = unreadable(t, arity)
        if bad: why[bad] += 1; continue
        ln = lean_name(name)
        if ln is None: why["a name with «»"] += 1; continue
        # #k becomes #a, #b, …; a following identifier character would be read as part of the name.
        tt = re.sub(r"#(\d)(?=[\w'])", r"#\1{}", t)
        tt = re.sub(r"#(\d)", lambda m: "#" + VARS[int(m.group(1)) - 1], tt)
        # A proposition binds as a relation; another template with an argument at
        # its edge (infix, prefix or postfix) as `+`, so that it is parenthesised
        # inside tighter operators; one delimited on both sides is atomic.
        edge = re.match(r"\s*#", tt) or re.search(r"#[a-h](\{\})?\s*$", tt)
        prec = 50 if r[7] == "Prop" else (65 if edge else 1024)
        kept[kind].append(f"  lexiconRule {ln} {arity} {lean_str(tt)} {prec} {lean_str(PACK[kind])}")
        why["kept: " + kind] += 1
    chunk = 250
    out = ["/-",
           "Copyright (c) 2026 The imprimatur authors.",
           "Released under Apache 2.0 license as described in the file LICENSE.",
           "",
           "The rules below are derived from mathlib-informath",
           "(https://github.com/GrammaticalFramework/mathlib-informath), and are",
           "distributed under its license (LICENSES/mathlib-informath.txt):",
           ""] + ["  " + l if l else "" for l in lexicon_license()] + [
           "-/",
           "import Imprimatur.Notation", "",
           "/-!",
           "# The `informath` and `informath-words` packs",
           "",
           "Generated by `scripts/gen-informath-pack.py`; do not edit. The rules come from",
           "Aarne Ranta's symbol table for Mathlib, made for Informath",
           "(https://github.com/GrammaticalFramework/mathlib-informath, at",
           f"{rev}), under the license above:",
           "each Mathlib constant's formula (`informath`), or, for a proposition, its",
           "wording (`informath-words`): a wording's text is a token per letter to the",
           "read-back, so a formula with text in it keeps most wording rules in its",
           "grammar, and reading it back costs more. What was left out, and why:", ""]
    out += [f"- {k}: {v}" for k, v in sorted(why.items(), key=lambda x: -x[1])]
    out += ["", "The extractor screens the rules against the project's and the other packs'",
            "when it assembles them (`Entry.packRules`). -/", "",
            "namespace Imprimatur.Packs", "",
            "/-- A rule of the pack: a constant over its explicit arguments, `#a`, `#b`, …;",
            "the sorts come from Lean's type of the constant (`Entry.packRules`). -/",
            "def lexiconRule (head : Lean.Name) (arity : Nat) (template : String) (prec : Nat) (pack : String) :",
            "    NotationRule :=",
            "  let vars := #[`a, `b, `c, `d, `e, `f, `g, `h].extract 0 arity",
            "  { pat := .app head (vars.map .var), template, prec, origin := s!\"pack {pack}\",",
            "    holeSorts := vars.map (·, \"*\") }", ""]
    for kind, (pack, ident) in {"formula": ("informath", "informath"), "wording": ("informath-words", "informathWords")}.items():
        names = []
        rs = kept[kind]
        for i in range(0, len(rs), chunk):
            n = f"{ident}{i // chunk}"; names.append(n)
            out += [f"/-- Rules {i + 1}–{min(i + chunk, len(rs))} of the `{pack}` pack. -/",
                    f"def {n} : Array NotationRule := #[", ",\n".join(rs[i:i + chunk]) + "]", ""]
        out += [f"/-- The `{pack}` pack ({DOC[kind]}), most used constants first. -/",
                f"def {ident} : Array NotationRule :=", "  " + " ++ ".join(names), ""]
    out += ["end Imprimatur.Packs", ""]
    sys.stdout.write("\n".join(out))
    for k, v in sorted(why.items(), key=lambda x: -x[1]): print(f"{v:7}  {k}", file=sys.stderr)

if __name__ == "__main__":
    main()
