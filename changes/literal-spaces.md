- **Fixed: a string's spaces were lost in print.** TeX sets two spaces as one, and drops one
  at the end of a line, so `"  {"` and `"{"` could print alike. A space in a string literal
  that is at an end, or beside another, is now written as a visible one,
  `\textvisiblespace`; and the end of a line, which TeX sets as a space, as
  `$\hookleftarrow$`.
