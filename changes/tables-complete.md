- **Fixed: the verifier accepted tables that leave a statement out.** `imprimatur complete`
  and `imprimatur-verify --tables` asked only about the statements that `tables.txt` has, so
  a statement missing from it went unnoticed, and the answer could be true of a text that says
  something else. They now read from each text which sentences, rules, and equations it shows,
  and refuse tables that lack a line for one of these or for a formula in it. The theorem says
  so (`Completion.File.Fixes`, `fixesAt_sound`). The tables' form does not change.
