- **Fixed: `examples/riemann` failed its own `check` again**, since reading
  back stopped seeing space (#43). Its notation wrote four functions both with
  an argument, `ζ(s)`, and without, `ζ`, and the second applied to `(s)` prints
  as the first. The bare functions are now written with a dot, `ζ(·)`.
