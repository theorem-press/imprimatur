- **The completion check assumes one law less of equality.** Its search no longer says that
  a type differs from one that contains it, as `α` from `Option α`; it takes the two as
  possibly equal, like any two types that it cannot tell apart. So `Completion.Equality` has
  no law `apart`, and the search is proved complete for any equality that meets the laws
  that are left. `complete` can only refuse more than it did; it refuses nothing more in
  the tests or the examples.
