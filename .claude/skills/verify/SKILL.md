---
name: verify
description: Check that a change to imprimatur is really done, before a pull request is opened or the work is reported as finished. Picks the test layers the change needs, reviews golden files, and tries the change on a real paper. Use after changing the extractor, splicer, bundle, model, macros or scripts, and when asked to verify or test imprimatur.
---

# Verifying a change to imprimatur

The definition of done is in [CONTRIBUTING.md](../../../CONTRIBUTING.md), and
the layers are in [docs/TESTING.md](../../../docs/TESTING.md). This skill says
which to run when, and what a green run does not tell you.

## 1. Run the layers the change reaches

| Changed | Run while working (`scripts/test-all.sh --only …`) |
|---|---|
| `splice/` | `splice`, then `model` and `e2e` |
| `extract/` | `extract`, then `model` and `e2e` |
| `bundle/` | `splice`, `extract`, `model`, `e2e`: both tools share it |
| `model/` | `model` |
| `completion/`, `extract/Imprimatur/Completion.lean`, `extract/Imprimatur/Skeleton.lean` | `completion`, and `extract` |
| `testkit/` | `testkit`, `splice`, `extract`, `completion` |
| `tex/`, `examples/` | `e2e` |
| `docs/`, `schema/`, `scripts/` | `lint`, and whatever the script serves |

Before the pull request, run `scripts/test-all.sh` with no arguments. It runs
the extractor on the pinned toolchain only; CI runs the whole matrix. If you
touched `Compat/` or a Lean API that varies by version, also run
`--only extract --toolchain` on the oldest toolchain in the matrix
(`.github/workflows/ci.yml`).

## 2. Check that the tests test the change

- A new error or warning has a fixture that triggers it.
- For a bug fix, the new test fails without the fix. Try it.
- The matrix in `docs/TESTING.md` names the new tests, and `DESIGN.md` still
  describes what the code does.
- For a splicer or trust-check change, the tests came first.

## 3. Read every golden change

After `UPDATE_GOLDEN=1`, read each changed line of the diff and say why it
changed. A golden file you can't explain is a failure. Do not regenerate to
make a test pass.

## 4. Try it on a paper

Tests use small fixtures. If the change affects what a paper shows, checks or
costs, build a real one against this checkout. For the imprimatur paper, if
you have access to its repository, run there:

    ./dev-link.sh on PATH-TO-THIS-CHECKOUT
    ./refresh.sh
    ./dev-link.sh off

Do not commit a paper built with the link on.

For caching or installation, run the command **twice** and compare. #214 was
a bug that showed only on the second `toolchain install`: every install
succeeded, and each rebuilt everything.

## 5. Guard the trust boundary

Read [docs/SECURITY.md](../../../docs/SECURITY.md) if the change touches
trust checks, hashing, read-back, the scanner or the bundle. Then answer:
can a paper now check clean when it would not have before? If so, say why
that is right, and add a test for the case that must still fail.

A proof must not gain an axiom, `sorry` or unverified replacement. `splice`,
`model` and `lint` check this; do not loosen those checks to pass.

Run `imprimatur accept KEY` on a paper only after reading its prose against
the new statement, key by key, and list the keys in the report.

## Report

Give the layers run and their result, the golden changes and reasons, the
paper tried, and anything not run.
