- **A formula with several unused pattern variables reads back.** A
  variable nothing uses is written `_`. Where a formula had two or more
  of them, of different types (`f (_ :: _ :: _)`), reading it back took
  each `_` for the first, found the reading ill typed, and reported the
  formula as `misread`. Each such `_` now reads as a hole, which says
  nothing of what stands there.
