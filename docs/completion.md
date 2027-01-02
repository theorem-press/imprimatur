# The completion check

*For contributors, and for anyone who asks what a printed page fixes. An experiment:
it runs beside the reading back of [DESIGN.md](../DESIGN.md) §18.4, and changes nothing
of the bundle, nor of any verdict of `imprimatur`.*

Reading back asks Lean which of a formula's readings is well typed, and what it denotes.
Lean's answers are kept in the bundle's transcript, and whoever checks the paper relies on
them. This check asks for no such answers. It takes the TeX of the page, the grammar of the
notation, and tables of the types of the constants used. It reads the TeX itself, and asks
two questions of each formula:

1. Has the formula exactly one reading?
2. What completes that reading, and is it the statement?

A reading leaves out what the page does: types and instances. To *complete* it is to fill
those in so that the whole is well typed. The page determines the statement when the
reading has one completion, and that one is the statement.

**The page hides no conversion.** A conversion is made only where the page shows the type
that it leads to, as in `(a : ℤ)`, and only one there. An example, with `a b : ℕ` and
`c : ℤ`. The formula `a - b = c` could mean two things: subtract in ℕ and convert the
result, or convert both and subtract in ℤ. They differ: with 2, 3 and 0 for `a`, `b` and
`c`, the first is true and the second false. Each needs a conversion that the page does
not show, so the formula has no completion, and the check refuses it. Where the page
writes `(a : ℤ) - (b : ℤ) = c`, there is one, and it passes. So does a formula whose
statement converts nothing.

## Running it

After `imprimatur build`:

    imprimatur complete

The extractor writes the document's tables to `.imprimatur/tables.txt`, and the verifier,
`imprimatur-verify --tables`, checks the paper, the bundle, and the tables together. The
verifier loads no Lean development, calls no elaborator, and does not use the bundle's
transcript; anyone can run it again on the files. It answers true when

- the tables are as the theorems ask;
- the document checks clean against the bundle, as `imprimatur check` has it;
- the tables leave out no statement that the paper shows: they have a line for each sentence,
  rule, and equation of a definition, and for each formula of those. The text says which
  these are, and not the tables;
- every line that the tables have of a text that the paper shows passes, and is about that
  text.

It prints each formula and block that does not pass, and what it does not read. It reads the
`prose`, `math`, `rules`, and `clauses` views, and `grammar|display`; not `lean` and the
other listings, `grammar`, the tables of conventions and of notation, or a project's own
views.

For a look at one file of tables, `imprimatur-complete [--verbose] [--bundle BUNDLE] FILE`, in
`completion/`, checks every text that it has, and with `--verbose` prints what the page says
and what Lean has.

The reading goes as a reader's would. The words of a sentence, a figure of rules, or the
rows of a definition are taken apart (`ImprimaturBundle.Layout`, and `rowsOf` in
`File.lean`). Each formula is parsed (`ImprimaturBundle.ReadBack`), and each tree gives a
term by what the published productions stand for (`Page.lean`).

## What is proved

The theorems are in `completion/Completion/`, about the code that runs. They rest on
Lean's three standard axioms (`lint/axioms`), and assume nothing of Lean's elaborator.

- **`fixesAt_sound`** (`model/Model/Determined.lean`), for the files. If the verifier
  answers true, the files hold a configuration, a bundle, a document, and tables; each
  block of the document holds the bundle's text for a key whose proof the bundle trusts;
  and each text that is typeset in a view that is read *fixes* its statements
  (`File.Fixes`): for each sentence, rule, and equation of the text, and for each
  formula of those, the tables have a statement, and the text fixes it, and whatever
  else the tables have of the text. The theorem supposes nothing: what the others ask of
  the tables, the verifier checks (`File.faults_ok`).
- **`passes_fixes`** (`Question.lean`) says what that is, for a formula or a whole block. One
  reading of the text says something. It has a completion, found without the statement,
  and any other completion that the rules of `Rules.lean` allow is the same term, up to
  conversion. That completion is the statement. And no other reading of the text says
  anything.
- **`one_statement`** (`Question.lean`): if one text fixes two statements, they are alike. This is
  what Pollack asks of a printer, of the text and not of the printer.
- **`trees_all`** (`model/Model/Page.lean`): every tree that the published grammar has of a
  formula's text is one that the check looks at. Where the parser gives up, the formula is
  refused.

`Rules.lean` says what a completion is, with no algorithm. `Ways.lean` and `Check.lean`
are the search. `Unify.lean`, `Fresh.lean`, `Convert.lean`, and `Search.lean` prove that
it misses nothing, for any equality that meets the laws of `Completion.Equality`.

**The laws are asked of typed terms only.** An equality there is partial: it holds in a
scope, and a term is equal to itself only if it is typed. The rules say that each term
they build has its type. So the laws are ones that an equality of a typed calculus can
meet: that the parts of a typed term are typed, that equal terms may be put for one
another in a typed term, β and the unfolding of definitions for typed terms, and that type
formers are apart. No law speaks of a term that is not typed. An equality on all terms
cannot both meet such laws for every term and include Lean's: in Lean the identity on
`True` is equal to a constant function, and applying both to two types would make the
types equal.

The search drops a way only for another with the same term, type, and assignment, so
every way that it goes on with is backed by a completion.

**Universe levels are in the terms.** A sort is `Sort l`, and a constant takes its levels
as its first arguments, which no page shows. So a term says at which levels it uses each
constant, as a term of Lean does. The rules ask that a type be a sort at some level, and
give a function type a sort at a level that the rule names. No law asks anything of the
levels of two equal sorts, so the search learns nothing from them, and it leaves open a
level that nothing else settles. The check does not compare levels with the statement's:
a text fixes its statement up to the levels that it does not show.

Theorem `fixesAt_sound` is at one such equality, conversion: two terms are equal when they
convert, by β for closed arguments, the unfolding of definitions, and the fields of a
structure that is written out. Conversion does not tell the levels of sorts apart: a sort
at a level unfolds to the sort. It relates all terms, typed or not, so it meets each law
(`Reduce.lean`, `Model.lean`). It is less than Lean's equality, so the rules at conversion
allow less than Lean does. That the laws hold of Lean's equality is not proved here.

**Not proved, and so trusted:**

- that the extractor's tables are right, the statements among them, and that they hold every instance that matters;
- that the published productions stand for what they are said to, and that their sorts, and
  those of constants and variables, are right: the parser drops a tree whose sorts clash;
  a sort is a type with every definition unfolded, so that a type which a definition names
  does not clash with the type that it is;
- that `Page.lean` puts a tree's parts together as a reader would: it is the definition of
  what a tree means;
- that a term which follows the rules is well typed in Lean;
- that the words of a block mean what `Claim.reading` says, and that a statement says the
  same with its variables in the page's order;
- that the encodings below mean what Lean means.

What the page shows must be the statement's own term. What it hides must be the
statement's up to unfolding abbreviations. Proofs are not compared, nor instances of which
any two are equal, such as those of `Decidable`.

## How the page is taken

The extractor writes some forms out for the checker, the same way in the reading and in
the statement.

- *Case analysis.* Lean compiles a `match` to a constant that no page shows. Here it is a
  term, and for each pattern its variables, the pattern, and what it gives. The first
  pattern that matches is meant. Nothing in the term or in a pattern is converted. Each
  `_` is a variable of its own.
- *A row of a definition* says that its left side, unconverted, is its right.
- *A `fun` given as an argument* is read after the other arguments, as Lean does.
- *A letter of a convention*, such as `V` for values, says what the convention says: the
  block assumes it, though the rule does not print it.
- *An assumption that is an instance*, such as that `X` has decidable equality, may be used
  as one in what follows. A variable that a λ binds without a type is never one.
- *A synonym* is applied to a tree only where nothing completes the tree without it:
  `v ∈ Val`, where `Val` is a predicate, says what the synonym says that it says.
- *Every constant and literal of the document* is in the lexicon that each formula is read
  by, and not those of that formula alone. So two that print alike make an ambiguity, such
  as two constants of one name.

Beside the instances that the document uses, the extractor asks Lean for their
neighbours: if it subtracts in ℕ and converts to ℤ, the table has subtraction in ℤ too.
Without them, `a - b = c` would pass in a document that never subtracts in ℤ.

## Limits

- No conversion where the page does not show the type, one where it does, and none that
  makes a value a function.
- Terms are unfolded at most 40 deep; beyond that, what is not known is taken to fit. At
  most 1,024 ways are kept, and 1,024 choices of readings for a block. Beyond that there
  is no answer, which is a refusal.
- A type that is computed by recursion is not computed, so a formula that needs it to be
  is refused.
- The levels of sorts are not compared, so `Prop` and `Type` are one, and the levels at
  which the page's term uses a constant are not compared with the statement's.
- The types of a formula's variables are given, not read from the page. In a block of
  prose they are read; in a rule or a definition they are those of the tooltips.
- Where a row of a definition holds only if no row above it applies, Lean's statement
  assumes that, and the page says it by the order of the rows. Such a row passes as "the
  statement, where no row above applies": those assumptions are not compared.
- A grammar, and what the `math` view prints, are checked by the formula, not as blocks: each
  formula fixes its part, and is in the text. Nothing is said of the rest of the text, such
  as a grammar's descriptions, nor of the row that `types=` adds to a definition.
- So where the tables lack a formula of a grammar, of the `math` view, of the prose of a
  definition, or of a row that is no equation, the check does not notice, unless they
  have nothing of that text.

## The examples

On 1 January 2027, for the two examples with the most notation:

| | formulas that pass | blocks that pass |
|---|---|---|
| `examples/semantics` | 67 of 87 | 15 of 29 |
| `examples/uktax` | 189 of 190 | 26 of 27 |

`semantics` was written before the check refused a conversion that the page hides: then 87
of its 87 formulas passed, and 27 of its 29 blocks. Those two blocks are rules with a
premise that a convention hides without a letter. `uktax` shows its conversions, and is as
it was: a theorem hides an argument that nothing on the page settles. So
`imprimatur complete` answers false of both. Of `examples/minimal` it answers true.

`test/fixtures/Completion` has a theorem for each verdict, and
`completion/test/golden/verdicts.txt` is what the check says of them. The tests also
replace each constant of each statement that passes by another, and leave the page as it
is: none passes. `imprimatur-complete --alter` does the same on any file of tables, and of
`uktax` it finds 5 of 1,633 that pass, each with another instance of `Decidable`. The tests also
leave each sign out of each formula that passes, and leave the statement: none passes.

## The file

A line for each thing. Terms, and constants, are numbered in the order they are written;
`t` is the number of a term, `c` that of a constant, and `n` a plain number. A list is its
length, and then its items.

| Line | What it says |
|---|---|
| `T h n`, `T v n`, `T x n` | a term: a hole, a bound variable (de Bruijn), a free variable |
| `T s`, `T c n`, `T n n`, `T u TEXT` | the sort, which is applied to its level; a constant; a numeral; a string |
| `T a t t`, `T l t t`, `T p k t t` | an application, a `fun` with its type and body, a `∀` or `→`, where `k` is `i` for an instance, `q` for a proof, and `e` for any other |
| `T j c n t`, `T y t t` | a field of a structure; a type that the page shows, and its term |
| `N c NAME` | a constant's name |
| `K c t v r` | a constant's type, which first takes its universe levels, as proofs are taken; its value, or `-`, a `fun` of its levels; and 1 if it is never unfolded |
| `U c n` | how many universe levels a constant takes |
| `C c c n` | a structure's constructor, the structure, and how many parameters it takes, its levels among them |
| `V c n n` | a conversion: the function, how many arguments it takes, and which is converted, its levels counted |
| `D t t` | an instance: what it is of, and the instance |
| `M c`, `Q c` | a class; a constant whose arguments are never converted |
| `S …` | the first number free for the checker, and the constants by which literals, the words of a block, and levels are written |
| `L c c LIST` | a constant that takes its arguments in another order: its name there, and the order |
| `A c WORD`, `E c c` | which of a constant's arguments the page writes, `e` or `i` for each, its levels first; a constructor's name in a pattern |
| `G NAME` | a notation: what follows belongs to it |
| `P n n n NAME SORT ORDER SIGNS` | a production: whether it is a conversion, whether a chain, its precedence; its signs are `t WORD`, `h SORT n` for a formula at a precedence, `v` for a name, and `l …` for a list |
| `R NAME SHAPE n PARTS t` | what a production stands for: how its parts are put together, whether it is a synonym, and the term, with a variable for each part |
| `Y NAME LIST TREE` | the text of a synonym, as a tree |
| `O WORD SORT t` | a constant or a literal: its text, its sort, and the term |
| `F n t t SCOPE LETTERS \| SOURCE \| TEX` | a formula: its notation, its type, the statement's term, the variables in scope with their types, and what its letters stand for |
| `X SOURCE KIND \| TEX` | the text of a view that has blocks of kind `prose`, `rule`, or `clause` |
| `B KIND t n … \| SOURCE \| NAME` | the next block of that text: its statement, its notation, the numbers of the statement's variables, what the letters of conventions say, the order of what is assumed, and what its letters stand for |

A level is a term: the constants `_level.zero`, `_level.succ`, `_level.max`, and `_level.imax`,
one constant for each level parameter of a statement, and a hole for a level that Lean left
open. Their type is the constant `_level`.

In a word, `␣` is a space. `File.parse` refuses any line that is none of these. The blocks of
a text are as many as its lines `B`, or none of them passes.
