- **A dependency cone may have 4,000 members, not 2,000.** A statement
  whose cone, outside the trusted modules, had more than 2,000 constants
  got no statement hash and no trust check of the cone: a `\leancheck` of
  it reported `no-hash`, and a block of it reported nothing. Statements
  about imprimatur's own model had come to that size. *Upgrading:* a
  statement with a cone of between 2,000 and 4,000 members is now checked,
  and `check` may report `untrusted` of it where it was silent.
