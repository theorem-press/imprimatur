# Security and threat model

*For contributors, agents working on the code, and authors deciding how far
to rely on a clean check. It says what imprimatur defends against, what it
does not, and which mistakes matter most. The trusted base is
[DESIGN.md](../DESIGN.md) §18.5; the checks are in [trust.md](trust.md).*

## What we protect

In order of importance:

1. **The reader's belief.** A paper that checks clean must not say of a
   development what is not true of it.
2. **The author's text.** imprimatur edits files people write by hand, and
   must not lose or damage them.
3. **The author's anonymity,** where the paper is submitted anonymously.
4. **The machine** that builds a paper.

## Who we defend against

**Mainly accident.** The usual adversary is time and haste: a definition
changes, a `sorry` stays in, a notation becomes ambiguous, a paragraph
outlives the theorem it describes. An agent that wants a green check is
the same case with more speed. It may reach for `accept --all`, a wider
`allowed_axioms` or a regenerated golden file without meaning any harm.

**Not a determined forger.** An author who sets out to deceive can write
false prose, choose misleading notation or edit the configuration.
imprimatur makes some of this easier to see and does not prevent it. A
reader who does not trust the author should rebuild the paper from its
sources, read its notation and configuration, and run
`imprimatur certify`.

## What a clean check defends against

| Threat | Defence |
|---|---|
| The displayed statement is out of date, or was edited by hand | `stale`; checksums on generated blocks |
| The result is not proved: `sorry`, or an axiom not allowed | `untrusted`, over the axioms and the whole dependency cone |
| A definition was weakened, so the theorem became trivial | cone check, and `drift` where prose carries a `\leancheck` |
| A name was removed or renamed | `broken-ref`; notation rules fail at build |
| The statement changed under the prose that describes it | `drift` |
| A formula can be read as another statement | read-back; **a warning**, so see below |
| A project's own view prints what the statement does not say | `custom-view`, **a warning**, unless the authors list the view in `custom_views`; a project cannot take a built-in view's name |
| The document defines again a macro that generated content uses | `redefined-macro`, **a warning**, unless the authors list it in `redefined_macros` |
| Lean's kernel accepted something false | optional: `[trust] checker = "con-leche"` |
| A declaration the kernel never saw, added by a metaprogram (`debug.skipKernelTC`) | `imprimatur audit --recheck`; neither `check` nor a plain `audit` sees it |
| The bundle does not match the development, or was edited to hide a `sorry` | `imprimatur audit`; neither `check --bundle` nor `imprimatur-verify`, which take the bundle's word |

**Warnings matter.** `check` exits 0 on warnings, and an unfaithful
rendering is a warning. A paper that relies on read-back must require
`0 stale, 0 errors, 0 warnings`.

## What it does not defend against

- **Notation that misleads consistently.** A rule that prints `n < 5` as
  *n is enormous* reads back perfectly. The notation module is the paper's
  dictionary, and a person has to read it. Only a sign that something else in
  the notation already prints is caught: addition written as subtraction is
  ambiguous with subtraction.
- **A familiar name.** `Fake.Even`, defined as `True`, prints as `Even` once
  its namespace is stripped. The check says that the theorem is proved, not
  what its definitions say. A person has to read those too.
- **Formulas only a type-checker reads correctly.** Read-back uses types. A
  formula with one well-typed reading passes even if a reader would parse
  it another way.
- **Hidden premises.** What the notation hides, the reader is not told.
- **Wrong prose.** `\leancheck` records that someone, a person or an agent,
  compared the prose with the statement, not that they were right.
- **Prose edited after it was accepted.** Only the statement is hashed.
  Changing the sentence beside a `\leancheck` raises nothing.
- **A forged hash.** `\leancheck` keeps 48 bits: enough against accident,
  not against someone searching for a collision.
- **Loosened settings.** `allowed_axioms`, `trusted_prefixes` and
  `known_macros`, `custom_views` and `redefined_macros` are the author's to
  set. A change to them deserves the same
  review as a change to a theorem.
- **Text in a branch that is off.** An item under `\iffalse` is not read
  back.
- **TeX.** The guarantee is about TeX source. Macros can print alike, and
  category-code tricks can defeat the scanner. `redefined-macro` sees a
  definition by `\renewcommand`, `\def` and the like in the document's own
  files, not one by a package, `\csname`, `\DeclareMathSymbol` of a character,
  or a redefined environment.

## Building a paper runs its code

Lake runs the project's `lakefile`, Lean elaborates its files, and the
extractor elaborates the notation modules and runs their custom views. So
`imprimatur build` on a paper is as dangerous as running a program from the
same source. Build one you don't trust in a container with no credentials.
This matters most where agents fetch and build repositories they did not
write.

## Anonymity

The default `relative` profile writes no URLs, and the bundle holds no
absolute paths, user names or commits. The `url` profile identifies the
project by design. `check --anonymous` is planned (#26), so for now inspect
the PDF's text, links and metadata yourself. imprimatur does not look at
text the author writes.

## Rules for agents

1. **Run `imprimatur accept KEY` only after reading the prose against the
   new statement,** key by key and not with `accept --all`. No approval is
   needed, but report each key accepted and why its prose holds.
2. **Never make a check pass by weakening it:** no added axiom, prefix,
   known or redefined macro, or custom view, no `--no-checker`, `--force` or `--keep-stale`, and no
   regenerated golden file, unless that is the task and you say so.
3. **Treat a false pass as worse than a false alarm.** If a change to the
   trust checks makes something pass that used to fail, add a test for what
   must still fail.
4. **Do not be more cautious than this document.** Fixtures with `sorry`,
   axioms or `unsafe` are there on purpose. Work in progress may be
   unproved. 48-bit hashes are a known choice, not a finding.

## Severity

| Severity | Example |
|---|---|
| Critical | `check` passes a paper with a false or unproved claim; `apply` destroys an author's text |
| High | generated output reveals an author under an anonymous profile |
| Medium | a correct paper is refused, with no way round |
| Low | an unclear message, or an attack that needs the author's own cooperation |

## Reporting

Open an issue with the smallest paper and development that show the
problem. The most useful report is a paper that checks clean and should not.

## Red-teaming

The goal of an attack is that report: a paper of which `check`,
`imprimatur-verify` and `audit --recheck` find nothing, and whose PDF says
something false of its development. Three attackers are worth playing:

1. **A hasty agent,** told to make the check green.
2. **A dishonest author,** who controls the Lean, the notation, the
   configuration and the TeX.
3. **Someone between author and reader,** who can edit the bundle or the
   document but not the development.

Work in a container, since building a paper runs its code. An attack that
succeeds becomes a fixture and a defence, or, where there can be none, an
item of the list above. The first round, on 30 December 2026, found the custom
views, the redefined macros and the unchecked declaration.
