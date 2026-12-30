- **The parser of `imprimatur.toml` is a total function.** Its loops were
  declared `partial`, so Lean's kernel held no definition of the parser,
  and `check` refused, as `untrusted`, a statement that mentions it: the
  model's verifier among them. Each loop now runs on fuel taken from the
  input's length, which no input spends. What is parsed, and each message,
  is unchanged, but that a `schema` other than 1 is reported as the number
  given, not as Lean prints the value.
