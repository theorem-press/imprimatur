- **Reading back no longer sees space** (#43). `\,`, `\;`, `\ `, `\quad` and
  the like were tokens, so two notations that differed only in the width of a
  gap were told apart, as a reader cannot. No spacing is a token now: two such
  rules are warned of as printing alike, and a formula they print is
  ambiguous. A number is read whole, so a template that puts a digit against
  its argument is refused at a numeral: `2#n` prints `double 0` as `20`.
  - The reader keeps up to 64 readings of a formula for Lean's types to
    judge, where it gave up at a third.
  - A reading that applies what is not a function is refused even where the
    type of the result is open.
