- **Lean v4.36 and v4.37 are supported**, up to v4.37.1 (#219). CI tests
  v4.37.1. A newer Lean can elaborate the same source to another term, so a
  paper that moves to one of these toolchains may see `check` report drift
  though nothing in it has changed: re-read those statements, then run
  `imprimatur accept`. Hashes on the toolchains supported before are
  unchanged. The axioms listed for a result can change too, since Lean's own
  proofs do.
