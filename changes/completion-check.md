- **The completion check, an experiment** (docs/completion.md). Does a printed page
  determine the statement it was printed from? `imprimatur-complete`, in `completion/`,
  answers without Lean. It reads the page's TeX by the published notation, finds the
  least completion of what that shows, the types, instances and conversions that it
  leaves out, and compares that with the statement.
  `imprimatur-export --completion FILE` writes what it reads. It is proved that where the
  check passes, for a formula or for a whole block, the statement is the page's least
  completion. It is not shipped, and changes neither the bundle nor any verdict of
  `imprimatur check`.
