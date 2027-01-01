- Two of the laws asked of equality in `Completion/Rules.lean` are asked of less. `filler`
  (what fills a hole of a typed term is typed) holds where the fillers are closed: a filler
  with a loose variable is typed only under the binders of the term. `pic` (equal types
  under a bound variable give equal function types) holds where the function type is the
  type of a `fun` that names the variable, which says that the body is typed with the
  variable at the domain. Both were used only so; the theorems are proved again, and no
  verdict changes.
- The head of a type that is a field of a variable no longer keeps the structure's name
  (`Head.field i x`): the variable's type gives the structure, and two terms that name it
  differently may be one term of Lean. No verdict changes.
