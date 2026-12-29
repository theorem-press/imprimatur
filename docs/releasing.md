# Releasing

How a version of imprimatur is tagged, under the policy of DESIGN §13: what
a breaking change is, how the number moves, and that the first tag is
v0.5.0. Every step runs on `main`, after the pull requests of the release
have merged, and the release itself is one more pull request plus a tag.

1. **Choose the number.** DESIGN §13: a patch release for bug fixes and a
   toolchain joining the supported range; a minor release for features,
   rendering changes by design, a toolchain leaving the range, and, before
   1.0, a breaking change.

2. **Write the changelog section.** `python3 scripts/changelog.py
   --release X.Y.Z` renames `## Unreleased` in `CHANGELOG.md` to
   `## [X.Y.Z] - YYYY-MM-DD`, puts the entries of `changes/` at its head,
   newest first, deletes those files, and opens a new, empty
   `## Unreleased` above it ([changes/README.md](../changes/README.md);
   `--preview` prints the entries first). Read the section through. Then,
   by hand, at its head:
   - an *Upgrading* paragraph if any change is breaking, saying what a user
     does (for a change to the hash or the checksum normalisation: re-read
     the drifted prose, then `imprimatur accept`);
   - the toolchain range, `Toolchains: v4.28.0-rc1 to v4.37.1`, as
     `ImprimaturBundle.Toolchain.supported` declares it (move it, with the
     CI matrix in `.github/workflows/ci.yml`, the README's sentence and
     `extract/Imprimatur/Compat.lean`'s docstring, when a toolchain joins
     or leaves; the tests `splice/toolchain/supported-text` and
     `e2e/unsupported-toolchain` quote the range).

   The section is the GitHub release's notes, read by
   `scripts/check-version.py --notes X.Y.Z`.

3. **Set the version.** `python3 scripts/check-version.py --set X.Y.Z`
   writes it into the five shipped lakefiles, the two `Version.lean` and
   the `\ProvidesPackage` of `tex/imprimatur.sty`, with today's date. Then
   what records the version: the extractor's golden bundles hold
   `producer.version`, so `UPDATE_GOLDEN=1 scripts/test-all.sh --only
   extract`; the examples' committed bundles too, so `scripts/e2e.sh` and
   copy them from `e2e-out/`. Review the diff: only the version changes.
   Update the README's paragraph about releases and, if the range changed,
   its sentence on the toolchains it works on.

4. **The pull request** "Release vX.Y.Z", with those changes.
   `scripts/lint.sh` passes (`lint/version` checks the fields agree); merge
   it.

5. **Tag the merge commit.**

   ```sh
   git checkout main && git pull --ff-only
   git tag -a vX.Y.Z -m "imprimatur vX.Y.Z"
   git push origin vX.Y.Z
   ```

   The tag runs `.github/workflows/release.yml`, which checks that the
   commit is on `main`, that every version field is X.Y.Z, and that the
   changelog has the section, then creates the GitHub release with the
   section as its notes. A tag with a suffix (`v0.6.0-rc.1`) is marked a
   pre-release.

6. **Afterwards.** Confirm the release page, and a day or so later the
   version at <https://reservoir.lean-lang.org/@theorem-press/imprimatur>.
   Close the milestone, moving what is left open to the next. Hosts pin
   the release with `rev = "vX.Y.Z"`; a paper is pinned to the tag at
   submission.

**Pre-releases** go through the same steps, with their own changelog
section (`## [0.6.0-rc.1] - date`), which the final release's section then
absorbs.

**A fix to a released version** is a patch tag on `main` (DESIGN §13);
there are no release branches. If `main` has since taken a change that the
patch must not carry, that is the point to ask whether the change should
have been a minor release.

**The first release**, v0.5.0, turns the whole `Unreleased` section, which
has recorded every change since the repository began, into
`## [0.5.0] - date`; the changelog's preamble says that versions 0.1 to 0.4
were milestones merged without tags.
