- **The completion check hides no conversion.** A conversion is made only where the page
  shows the type that it leads to, as in `(a : ℤ)`, and one at most. A formula whose
  statement needs a conversion at an argument, or around the whole, that the page does not
  show is now refused: `complete` says that it says nothing. Before, the check took the
  completion with the fewest conversions. Write the type, or give the conversion a notation.
- **A text that passes has one completion.** `Question.Least` now says that any other
  completion of the reading is the same term, with no comparison of conversions.
- **The laws of `Completion.Equality` are asked of typed terms only.** Equality there is
  partial and holds in a scope; the rules say that what they build is typed. The laws
  `refl`, `lam`, `pi`, `asc`, and `bind` are gone; there are laws for the parts of a typed
  term, for putting equal terms into one, and for binders that name their variable. The
  search's theorems (`finds`, `refused`, `least`, `determined`) are proved again for such an
  equality, and conversion is shown to be one. See docs/completion.md.
- The search drops a way only for another with the same term, type, and assignment, and
  not for one with fewer conversions.
