/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The toolchains imprimatur supports

Each release states the range of Lean toolchains it supports (DESIGN §13),
which CI builds and tests the extractor on. It is declared here, once, for
the two programs that enforce it: `imprimatur toolchain install` refuses
to build an extractor for a toolchain outside it, and `imprimatur-export`
refuses to run on one, each naming the range. `IMPRIMATUR_ANY_TOOLCHAIN=1`
in the environment lets either try anyway, for someone testing the next
toolchain.
-/

namespace Imprimatur.Toolchain

/-- A toolchain version, `v4.28.0-rc1` or `v4.31.0`: the release's three
numbers and, for a release candidate, its number. A candidate precedes its
release. -/
structure Version where
  /-- `4` in `v4.28.0-rc1`. -/
  major : Nat
  /-- `28` in `v4.28.0-rc1`. -/
  minor : Nat
  /-- `0` in `v4.28.0-rc1`. -/
  patch : Nat
  /-- `some n` for release candidate `n`; `none` for the release. -/
  rc : Option Nat
  deriving Repr, BEq, DecidableEq

/-- `v4.28.0-rc1`, as a `lean-toolchain` file writes it after the colon. -/
def Version.toString (v : Version) : String :=
  let core := s!"v{v.major}.{v.minor}.{v.patch}"
  match v.rc with
  | some n => s!"{core}-rc{n}"
  | none => core

instance : ToString Version := ⟨Version.toString⟩

/-- A version from `v4.28.0-rc1`, `4.31.0` or `leanprover/lean4:v4.31.0`.
`none` for anything else: a nightly, a commit, or a malformed string. -/
def parse (s : String) : Option Version := do
  let s := (s.trimAscii.toString.splitOn ":").getLast?.getD s
  let s := if s.startsWith "v" then String.ofList (s.toList.drop 1) else s
  let (core, rc) ← match s.splitOn "-" with
    | [core] => some (core, none)
    | [core, special] =>
      if special.startsWith "rc" then
        (String.ofList (special.toList.drop 2)).toNat?.map fun n => (core, some n)
      else none
    | _ => none
  let [major, minor, patch] ← some (core.splitOn ".") | none
  let major ← major.toNat?
  let minor ← minor.toNat?
  let patch ← patch.toNat?
  return { major, minor, patch, rc }

/-- The order of versions: by the three numbers, then a candidate before
its release, and candidates by their number. -/
def Version.le (a b : Version) : Bool :=
  if a.major != b.major then a.major < b.major
  else if a.minor != b.minor then a.minor < b.minor
  else if a.patch != b.patch then a.patch < b.patch
  else match a.rc, b.rc with
    | none, none => true
    | none, some _ => false
    | some _, none => true
    | some m, some n => m ≤ n

/-- The supported range, inclusive at both ends: the oldest toolchain of
the motivating projects, and the newest one tested. CI tests both ends and
three toolchains between (`.github/workflows/ci.yml`). -/
def supported : Version × Version :=
  ({ major := 4, minor := 28, patch := 0, rc := some 1 },
   { major := 4, minor := 37, patch := 1, rc := none })

/-- The range as the documents state it: `v4.28.0-rc1 to v4.37.1`. -/
def supportedText : String :=
  s!"{supported.1} to {supported.2}"

/-- Whether a version is in the supported range. -/
def supports (v : Version) : Bool :=
  supported.1.le v && v.le supported.2

/-- The environment variable that lets a toolchain outside the range be
tried anyway. -/
def anyToolchainVar : String := "IMPRIMATUR_ANY_TOOLCHAIN"

/-- Whether a toolchain named by `s` may be used: `.ok` when it parses and
is in the range, else the message to refuse it with, which names the range
and the way round. -/
def check (s : String) : Except String Unit :=
  match parse s with
  | none =>
    .error s!"Lean {s.trimAscii.toString} is not a release or release candidate; imprimatur supports \
      Lean {supportedText} ({anyToolchainVar}=1 tries it anyway)"
  | some v =>
    if supports v then .ok ()
    else .error s!"Lean {v} is outside the toolchains imprimatur supports, {supportedText}; \
      use one of those, or a newer imprimatur ({anyToolchainVar}=1 tries it anyway)"

/-- `check`, unless the environment says any toolchain may be tried. -/
def checkUnlessAllowed (s : String) : IO (Except String Unit) := do
  if (← IO.getEnv anyToolchainVar) == some "1" then return .ok ()
  return check s

end Imprimatur.Toolchain
