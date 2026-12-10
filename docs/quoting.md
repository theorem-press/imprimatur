# Quoting the validator's objects

A paper's Lean may name what the validator makes of the paper's notation:
the production of a rule, the productions of a namespace's rules, the
built-in forms, and, for a statement, the TeX the renderer writes for its
conclusion and the atoms it logs. The values are literals, computed by
the extractor's own code when the Lean is elaborated, so a definition
made from one is shown by the `clauses` view as its value, proved about
by `decide`, and changes with the notation.

The elaborators need `import Imprimatur`, so they belong in a notation
file (`notation` in imprimatur.toml), after the file that declares the
rules they quote. A constant a notation file defines has its source
there, as the index shows.

| Term | Value |
|---|---|
| `imprimatur_production% C` | the production (`Validate.ofRule`) of the project's rule for the constant `C`, at the default notation; an error if `C` has no rule, or only a synonym |
| `imprimatur_productions% NS` | the productions of every project rule, at the default notation, whose head is a constant of the namespace `NS`, as an `Array Prod` |
| `imprimatur_builtins%` | the built-in forms (`Validate.builtins`) under the project's styles |
| `imprimatur_tex% STMT` | the TeX the renderer writes for the conclusion of the statement `STMT` (a proposition: its binders are the variables and hypotheses, opened as the math view opens them, with the metavariable conventions), wrappers and all |
| `imprimatur_atoms% STMT` | the leaf productions (`Validate.atomProd`) of the atoms the renderer logs while writing that conclusion, each once, as `Render.leaves` makes them for the validator |

`imprimatur_tex%` and `imprimatur_atoms%` take `stripping [NS, …]` after
the statement: the namespaces the paper strips from constants' names
(`strip_namespaces`), so the TeX is the paper's.

## The validator's recipe, by hand

For a formula, `Render.validate` tokenizes its TeX (`Validate.tokenize`,
which drops the wrappers), keeps the productions of the notation whose
tokens all occur in it (`Validate.present`), adds its atoms' leaves, and
compiles them (`Validate.formulaGrammar prods atoms ts`); then it asks
`readBackWith leanSorts` for the readings at the formula's sort. A paper
can do the same with the quoted pieces:

```lean
def stepProd : Prod := imprimatur_production% Stlc.Step
def rules : Array Prod := imprimatur_productions% Stlc
def forms : Array Prod := imprimatur_builtins%
def tex : String := imprimatur_tex% ∀ (v e : Tm), IsValue v → Step v e stripping [Stlc]
def atoms : Array Prod := imprimatur_atoms% ∀ (v e : Tm), IsValue v → Step v e stripping [Stlc]
def G : Grammar := formulaGrammar (rules ++ forms) atoms (tokenize tex)
theorem G_eq : G = Grammar.of #[stepProd, atomProd "\\val" "Stlc.Tm", atomProd "e" "Stlc.Tm"] := by decide
```

`Sym`, `Prod` and `Grammar` have decidable equality for this, the
symbols' by structural recursion so that `decide` evaluates it, and
`leanSorts` tests for a type variable on a sort's characters, so facts
about it (`compat`, `expected`, `bind` on given sorts) are proved by
`decide +kernel` too; the tokenizer, being well-founded, needs `+kernel`
as well. A constant a notation file defines is listed in the index with
the project's, and its source is the file as imprimatur.toml names it.
The imprimatur paper's Example 4.2 is built this way (its
docs/step-example.md).
