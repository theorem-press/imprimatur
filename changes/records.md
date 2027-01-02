- **Changed: `grammar|display` sets a structure as a record.** `T ≜ { f : A, g : B }`, and no
  longer `T ::=` with a row for each field, which read as alternatives. The head is a new macro,
  `\LeanRecord`, without the category's letter. A structure shown by this view is stale until the
  paper is built again. Inductive types are set as before.
