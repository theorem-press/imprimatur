- Two of the laws asked of equality in `Completion/Rules.lean` are asked of less. `filler`
  (what fills a hole of a typed term is typed) holds where the fillers are closed: a filler
  with a loose variable is typed only under the binders of the term. `pic` (equal types
  under a bound variable give equal function types) holds where the function type is the
  type of a `fun` that names the variable, which says that the body is typed with the
  variable at the domain. Both were used only so; the theorems are proved again, and no
  verdict changes.
- Two fields of one variable are apart only where they are two fields of one structure
  (`Head.apart`): a term may name a structure that is not the variable's, and nothing is
  said of it. And a field of a structure that is written out is unfolded only where the
  constructor makes the structure that the field names: a line `C` of `tables.txt` has the
  structure too, and `imprimatur-complete` refuses a file of tables written before. So the
  laws hold whatever order an account of Lean keeps a structure's fields in. No verdict
  changes.
