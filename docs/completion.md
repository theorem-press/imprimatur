# The completion check

*For contributors, and for anyone who asks what a printed page fixes. An experiment:
it runs beside the reading back of [DESIGN.md](../DESIGN.md) §18.4, and changes nothing
of the bundle, nor of any verdict of `imprimatur`.*

Reading back asks Lean which of a formula's readings is well typed, and what it denotes.
Lean's answers are kept in the bundle's transcript, and whoever checks the paper relies on
them. This check asks for no such answers. It takes a printed formula, the grammar of the
notation, and tables of the types of the constants used, and asks two questions:

1. Has the formula exactly one reading?
2. What is the least that completes that reading, and is it the statement?

A reading leaves out what the page does: types, instances, and conversions. To *complete*
it is to fill those in so that the whole is well typed. The page determines the statement
when only one completion is least, and that one is the statement.

An example, with `a b : ℕ` and `c : ℤ`. The formula `a - b = c` has two completions, and
neither has less than the other: subtract in ℕ and convert the result, or convert both and
subtract in ℤ. They differ: with 2, 3 and 0 for `a`, `b` and `c`, the
first is true and the second false. The check refuses it. Where the page writes
`(a : ℤ) - (b : ℤ) = c`, there is one, and it passes.

## Running it

In the Lean project, with the requests that `imprimatur build` writes:

    lake env imprimatur-export --requests .imprimatur/requests.json --completion FILE
    imprimatur-complete [--verbose] FILE

The first is the extractor, and needs the development. The second is
`completion/.lake/build/bin/imprimatur-complete`, after `lake build` in `completion/`. It
loads no Lean development and calls no elaborator. It prints each formula and each block
that does not pass, and exits with 0 when all pass, 1 when one does not, and 2 when the
file cannot be read. With `--verbose` it prints what the page says, too, and what Lean has.

## What is proved

The theorems are in `completion/Completion/`, about the code that runs. They rest on
Lean's three standard axioms (`lint/axioms`), and assume nothing of Lean's elaborator.

- **`page_determines`** (`Valid.lean`), for a formula. If the check passes, there is a
  term, found without the statement, that is the statement. It completes the formula's
  reading, by the rules of `Rules.lean`. Any other completion that the rules allow has
  every conversion of it; and one that has no more is the same term, up to conversion and
  proofs.
- **`block_determines`** (`Block.lean`), for a block of prose, a rule, or a row of a
  definition. One choice of readings for its formulas makes of it a closed statement, and
  that is the theorem's. By no other choice does the block say anything.
- **`refused`** (`Search.lean`): where the search finds no way, the rules allow no
  completion.

`Rules.lean` says what a completion is, with no algorithm. `Ways.lean` and `Check.lean`
are the search. `Unify.lean`, `Fresh.lean`, `Convert.lean`, and `Search.lean` prove that
it misses nothing. Two terms are equal there when they convert: by β for closed arguments,
the unfolding of definitions, and the fields of a structure that is written out.
`Reduce.lean` and `Model.lean` prove that this obeys the laws that the search relies on.
It is less than Lean's equality, so the rules allow less than Lean does.

The theorems suppose `Table.Clean`, `Table.Sane`, and `Plain`: that the tables and the
scopes are closed terms, and that no constructor has a definition. The program checks
these, and stops if one does not hold.

**Not proved, and so trusted:**

- that the extractor's tables are right, and that they hold every instance that matters;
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
- *A synonym* is applied to a reading only where Lean finds the reading ill typed without
  it. This is the one question that the extractor still asks of Lean about a reading.

Beside the instances that the document uses, the extractor asks Lean for their
neighbours: if it subtracts in ℕ and converts to ℤ, the table has subtraction in ℤ too.
Without them, `a - b = c` would pass in a document that never subtracts in ℤ.

## Limits

- At most two conversions at one place, and none that makes a value a function.
- Terms are unfolded at most 40 deep; beyond that, what is not known is taken to fit. At
  most 1,024 ways are kept, and 1,024 choices of readings for a block. Beyond that there
  is no answer, which is a refusal.
- A type that is computed by recursion is not computed, so a formula that needs it to be
  is refused.
- Universe levels are not compared, so `Prop` and `Type` are one.
- The types of a formula's variables are given, not read from the page. In a block of
  prose they are read; in a rule or a definition they are those of the tooltips.
- Where a row of a definition holds only if no row above it applies, Lean's statement
  assumes that, and the page says it by the order of the rows. Such a row passes as "the
  statement, where no row above applies": those assumptions are not compared.
- The readings are those that `ImprimaturBundle.ReadBack` finds.
- A grammar, and a definition printed as an equation, are checked by the formula, not as
  blocks. Views that are not read back are not checked.

## The examples

On 31 December 2026, for the two examples with the most notation:

| | formulas that pass | blocks that pass |
|---|---|---|
| `examples/semantics` | 86 of 87 | 27 of 29 |
| `examples/uktax` | 189 of 190 | 26 of 27 |

In `semantics` the refusals are a definition's left side that may be read in several ways,
and two rules with a premise that a convention hides without a letter. In `uktax`, a
theorem hides an argument that nothing on the page settles.

`test/fixtures/Completion` has a theorem for each verdict, and
`completion/test/golden/verdicts.txt` is what the check says of them. The tests also
replace each constant of each statement that passes by another, and leave the page as it
is; `completion/test/golden/altered.txt` lists the altered statements that still pass. All
are rows of definitions where the change is in the assumption that no row above applies.

## The file

A line for each thing. Terms, and constants, are numbered in the order they are written;
`t` is the number of a term, `c` that of a constant, and `n` a plain number. A list is its
length, and then its items.

| Line | What it says |
|---|---|
| `T h n`, `T v n`, `T x n` | a term: a hole, a bound variable (de Bruijn), a free variable |
| `T s`, `T c n`, `T n n`, `T u TEXT` | a sort, a constant, a numeral, a string |
| `T a t t`, `T l t t`, `T p k t t` | an application, a `fun` with its type and body, a `∀` or `→`, where `k` is `i` for an instance, `q` for a proof, and `e` for any other |
| `T j c n t`, `T y t t` | a field of a structure; a type that the page shows, and its term |
| `N c NAME` | a constant's name |
| `K c t v r` | a constant's type; its value, or `-`; and 1 if it is never unfolded |
| `C c n` | a structure's constructor, and how many parameters it takes |
| `V c n n` | a conversion: the function, how many arguments it takes, and which is converted |
| `D t t` | an instance: what it is of, and the instance |
| `M c`, `Q c` | a class; a constant whose arguments are never converted |
| `S …` | the first number free for the checker, and the constants by which literals and the words of a block are written |
| `F t t LIST SCOPE \| TEX` | a formula: its type, the statement's term, its readings, and the variables in scope with their types |
| `B KIND t … \| NAME` | a block of kind `prose`, `rule`, or `clause`, and its statement; then what it shows (`File.block` in `Completion/File.lean`) |

The formulas and blocks come last, and `File.parse` refuses any line that is none of these.
