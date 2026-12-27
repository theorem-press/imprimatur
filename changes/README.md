# Changelog entries, one file to a pull request

A pull request that changes anything a user would notice adds one file
here, and leaves [CHANGELOG.md](../CHANGELOG.md) alone. Two pull requests
that each added an entry at the head of the changelog's `Unreleased`
section conflicted, though they had nothing else in common; two files do
not.

## Writing one

- **Name.** `changes/NAME.md`, where the name says what changed:
  `install-keeps-build.md`. An issue's number in front is fine:
  `211-one-bundle.md`. The name is not printed.
- **Content.** The entry as it is to read in the changelog: a list item,
  with items indented under it if it needs them.

  ```markdown
  - **Fixed: `imprimatur toolchain install` built the extractor from nothing
    each time.** The build directories now stay: an install whose sources
    have not changed takes a fraction of a second.
  ```

- **A breaking change** says what a user does, after *Upgrading:*, as the
  changelog's entries do. Whoever makes the release gathers these into
  the paragraph at the head of its section.

`scripts/lint.sh` checks the form (`lint/changelog`): a file starts with
`- `, holds list items only, and ends with one newline.

## At a release

`python3 scripts/changelog.py --release X.Y.Z` puts the entries at the head
of the release's section, newest first by when each file was first
committed, and deletes the files ([docs/releasing.md](../docs/releasing.md)).
`python3 scripts/changelog.py --preview` prints them as they would be.

Entries written before this directory are in `CHANGELOG.md`, under
`Unreleased`, and stay there until the release.
