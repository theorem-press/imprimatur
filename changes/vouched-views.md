- **`check` warns of what the theorems do not see.** Two new warnings:
  `custom-view`, for a typeset block shown in a view of the project's own,
  which prints whatever its code says; and `redefined-macro`, for a macro of
  generated content that the document defines again. List the ones you vouch
  for in `custom_views` and `redefined_macros` in `imprimatur.toml`. A paper
  that has either gets a new warning until it does.
- **A custom view may not take a built-in view's name.** One called `prose`
  used to replace the real one, silently.
- `docs/SECURITY.md` says which attacks pass which command, and how to
  red-team a paper.
