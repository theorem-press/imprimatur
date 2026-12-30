- **Reading back says exactly one reading, not at most one.** The theorems
  about a paper that checks clean, `verifyAt_sound` among them, said of each
  formula in a prose, rules or math view that every well-typed reading of it
  denotes its part, which a formula with no reading satisfies. They say now
  that it has exactly one, and that it denotes the part
  (`Validator.ReadsPart`), from the parser's soundness as well as its
  completeness. The check is unchanged: it always asked for exactly one.
  In the notation's whole grammar, rather than the part of it the validator
  reads a formula in, the theorem is still the weaker
  (`Validator.accepts_readsOnly_unpruned`).
