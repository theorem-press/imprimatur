- **Fixed: `examples/riemann` failed its own `check`.** Six formulas with π in
  them did not read back: the notation module wrote the complex π by a
  `synonym` rule, which hid the cast at every level, so that `2 · π · i` was
  read as a cast of the real `2 · π`. The rule is gone, and the cast is shown,
  `(π : ℂ)`, where a formula needs it.
