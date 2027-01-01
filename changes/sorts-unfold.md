- **Fixed: a reading could be lost where a definition names a type.** The validator's
  sorts took `def Count := Nat` for a type of its own, so a notation for a `Count` and one
  for a `Nat` that print alike were not seen as two readings of `full(n)`, though Lean types
  both. A sort is now the type with every definition unfolded, whatever its reducibility,
  as it already was for an `abbrev` and for a function type. `check` and `complete` may
  now report a formula as ambiguous that they passed before. A structure is still a type
  of its own.
