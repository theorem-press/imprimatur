- **`imprimatur complete`, an experiment: does each text of the paper fix its statement?**
  (docs/completion.md). The check needs no transcript of Lean's answers. It reads the
  page's TeX by the published notation, finds the least completion of what that shows, the
  types, instances and conversions that it leaves out, and compares that with the
  statement. `imprimatur-export --completion FILE` writes the tables it reads, and
  `imprimatur-verify --tables FILE` checks them with the bundle and the paper. It is proved
  of the files that where the answer is true, each text that is typeset fixes its statement:
  one reading of it says anything, and the least that it says is the statement. It changes
  neither the bundle nor any verdict of `imprimatur check`.
