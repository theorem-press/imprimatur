# Contributing to imprimatur

*How imprimatur's code is developed. Code contributions are likely not
useful: the code is written by the maintainer and by agents working from
issues, under the rules below. Issues are welcome, and the more detailed and
precise they are, the more likely is that an agent will be let work on them;
the issue templates ask for what that takes (the smallest reproduction, the
versions, the part of [DESIGN.md](DESIGN.md) touched, how one would know it
works). DESIGN.md says what to build, [docs/TESTING.md](docs/TESTING.md) how
each part is tested, and the
[issues](https://github.com/theorem-press/imprimatur/issues) what is still to
do: labelled `functionality`, `paper` or `outreach`, with release scope in
milestones.*

## Principles

1. **Every requirement has a test, and every test names its requirement.**
   `docs/TESTING.md` keeps a traceability matrix from each design section
   (D§…) to the tests that cover it. Lean has no coverage tool, so this
   matrix stands in for coverage. A pull request that changes behaviour
   updates the matrix.
2. **Tackle the risks first.** An assumption the design rests on, which
   could fail, gets a short spike before code is built on it, with a written
   result in `docs/spikes/`. External mode (S1) and stable hashing (S2) were
   settled this way; S3, which classified project A's 254 rendering special
   cases and set M5's scope, keeps its report in project A.
3. **Test-first for the splicer and the trust checks.** These are the parts
   whose bugs do harm. A bug in the splicer corrupts authors' files. A bug in
   the trust checks lets an unchecked claim through. Their tests are written
   before their code.
4. **Golden files for rendering.** We can't specify rendered LaTeX exactly in
   advance. So views are pinned by golden output: reviewed once, then
   changed only deliberately (`UPDATE_GOLDEN=1`, with the diff reviewed in
   the pull request).
5. **Failure modes are features.** Every error and warning the design
   promises (hand edit, orphaned slot, drift, `sorry` deep in a dependency
   cone, disallowed axiom, missing key, anonymity leak) has a fixture that
   triggers it and a test that the message and exit code are right.
6. **No dependencies in shipped code** (D§4, constraint 6). Test code may
   have dependencies, but only in separate test packages that users never
   build.

## Layout

| Directory | What it is |
|---|---|
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | the root package: the extractor, read from `extract/`, so that Reservoir lists the repository and a `require` without a `subDir` gets the extractor (`lint/root-package` keeps it equal to `extract/lakefile.toml`) |
| `extract/` | Lake package `imprimatur`: the extractor and the `imprimatur-export` executable. Lean core only, no Lake dependencies |
| `splice/` | Lake package `imprimatur-splice`: the splicer. Text only, no Lean internals, no Lake dependency but `bundle/` |
| `testkit/` | test-only package: harness, golden files, seeded generator |
| `model/` | Lake package `imprimatur-model`, not shipped: the model of the extractor over both shipped packages, and its adequacy (docs/verified-extraction.md, phase F) |
| `completion/` | Lake package `imprimatur-completion`, not shipped: the completion check, an experiment, and its theorems (docs/completion.md). Lean core only, no Lake dependency but `bundle/` |
| `extract/test/`, `splice/test/`, `completion/test/` | test packages; each requires its parent and `testkit/` |
| `test/` | fixtures shared by the tests: Lean projects, TeX documents, bundles |
| `bundle/` | the Lake package both shipped packages require by path (`imprimatur-bundle`, no dependencies of its own): the bundle's type, the views' layouts, and the parser that reads formulas back |
| `schema/` | the bundle's JSON schema |
| `scripts/` | `test-all.sh`, `lint.sh`, `e2e.sh` and the lint checks |
| `docs/` | documentation; `docs/spikes/` holds spike write-ups, `docs/SECURITY.md` the threat model |
| `.claude/skills/` | skills for agents working on this repository; `verify` says how a change is checked (`skills/` holds those for its users) |

## Before a pull request is opened

A pull request is normally opened by the maintainer or by an agent working
from an issue (see above). `scripts/test-all.sh` must pass; it runs every
layer CI runs. Every commit is signed off (Licensing and sign-off, below).
The definition of done:

- **Tests** come first, or with the code, with the reason stated in the pull
  request. Every new error or warning has a test that triggers it.
- **Traceability.** Update the matrix in `docs/TESTING.md`. If behaviour
  differs from DESIGN.md, update DESIGN.md too.
- **Golden files.** Review every changed line. Never commit the output of
  `UPDATE_GOLDEN=1` unread.
- **CI** is green on every toolchain in the matrix.
- **Changelog.** For anything a user would notice, add an entry as a file of
  its own in `changes/` ([changes/README.md](changes/README.md)), not to
  `CHANGELOG.md`: two pull requests' entries then do not conflict.

## Conventions

- Every source file starts with the Apache-2.0 header used in the existing
  files.
- `autoImplicit` is off and every linter is on. CI builds with
  `lake build --wfail`.
- Every public declaration has a docstring.
- Test names have the form `package/area/what` and are unique; the
  traceability matrix refers to them.
- Code that differs between Lean versions lives in `extract/Imprimatur/Compat/`
  and nowhere else (DESIGN §13).
- The extractor must build on every toolchain in the matrix. Avoid APIs that
  were added, renamed or deprecated inside that range. For example,
  `String.mk` and `String.trim` are deprecated from v4.28; use
  `String.ofList` and `String.trimAscii`. Check an API in each toolchain's
  sources (`~/.elan/toolchains/*/src/lean`) before relying on it.

## Licensing and sign-off

imprimatur is licensed under the [Apache License 2.0](LICENSE). You keep the
copyright in what you contribute; by submitting it for inclusion, you
license it under Apache 2.0 (the licence's section 5), which includes its
patent grant.

Every commit must be signed off under the
[Developer Certificate of Origin 1.1](https://developercertificate.org/). By
adding the line

```
Signed-off-by: Your Name <you@example.org>
```

to a commit, you certify that you wrote it, or otherwise have the right to
submit it under the project's licence: in particular, if your employer or
university owns what you write, that you have its permission. The name and
address must be the commit's author's. `git commit -s` adds the line; for
commits already made, `git rebase --signoff main`, then push with
`--force-with-lease`. CI's `dco` job (`scripts/check-dco.sh`) checks every
commit of a pull request.

The source files' headers say "Copyright (c) 2026 The imprimatur authors":
the people listed in [AUTHORS](AUTHORS). A contributor whose pull request is
accepted adds themselves there in it.

## Branches and releases

`main` is protected. Every change arrives as a pull request with green CI.
The maintainer's pull requests are set to merge themselves, squashed, once
CI is green (`gh pr merge --auto --squash`), so nobody waits on a run to
press the button. A pull request carries a whole piece of work, not one
step of it: where a paper built with imprimatur shows the change, the
branch is tried against that paper before the pull request is opened.
Releases are annotated tags `vX.Y.Z` on `main` following semantic
versioning, each a GitHub release whose notes are the version's section of
`CHANGELOG.md`. DESIGN §13 says what counts as a breaking change and how
the number moves; [docs/releasing.md](docs/releasing.md) is the procedure.
