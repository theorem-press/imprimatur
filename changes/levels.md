- **The completion check's terms have universe levels.** A sort is `Sort l`, and a
  constant takes its levels as its first arguments, which no page shows. The extractor
  writes them (`tables.txt` has a line `U` for each constant that takes levels, and counts
  them in `A`, `C`, `V`, and `L`), and `imprimatur-complete` refuses a file of tables written
  before. No verdict of the fixture or of the examples changes.
- The rules of `Completion/Rules.lean` ask that a type be a sort at some level
  (`Equality.Sorted`), and the laws `args` and `targs` ask nothing of the levels of two
  equal sorts. Conversion does not tell the levels of sorts apart (`Par.level`). The
  theorems are proved again. Levels are not compared with the statement's: a text fixes
  its statement up to the levels that it does not show. See docs/completion.md.
- In a block, the variable of "there is", whose type the words do not give, is taken for
  no instance, as the variable of a `fun` without a type is. The fixture has such a block.
