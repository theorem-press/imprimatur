- **The Riemann note is built on the proof.** `examples/riemann` stated the
  five theorems of the Lean proof of the Riemann Hypothesis with `sorry` for
  every proof. Its host now proves each from the Lean community's version of
  the proof, fetched by `host/fetch.sh` at a fixed commit, so the note's
  provenance table names Lean's three standard axioms and no `sorry`, and
  `check` no longer warns of claims. `certify` passes on it.
