/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Splice
import Testkit
import SpliceTest.Golden

/-!
# Unit tests of the splicer
-/

open Testkit Splice Imprimatur

namespace SpliceTest.Unit

/-- Whether `needle` occurs in `haystack`. -/
def contains (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Whether an `Except` succeeded. -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The TOML subset parser. -/
def testToml : TestM Unit := group "toml" do
  let doc := "# comment\nschema = 1\nmain = \"p.tex\" # trailing\n\
    lit = 'C:\\path'\nesc = \"a\\tb\\u00e9\"\nneg = -3\nflag = true\n\
    arr = [\n  \"x\", # c\n  \"y\",\n]\n\
    [aliases]\nleanlemma = { view = \"math\", slots = { macros = [\"\\\\entry\"], arg = 2 } }\n\
    [profile.camera-ready]\nsource_links = \"url\"\n\"quoted key\" = 1\na.b = 2\n"
  match parseToml doc with
  | .error e => fail "splice/toml/parses" e
  | .ok t =>
    pass
    checkEq "splice/toml/int" (t.find? "schema") (some (.int 1))
    checkEq "splice/toml/string" (t.find? "main") (some (.str "p.tex"))
    checkEq "splice/toml/literal-string" (t.find? "lit") (some (.str "C:\\path"))
    checkEq "splice/toml/escapes" (t.find? "esc") (some (.str "a\tbé"))
    checkEq "splice/toml/negative" (t.find? "neg") (some (.int (-3)))
    checkEq "splice/toml/bool" (t.find? "flag") (some (.bool true))
    checkEq "splice/toml/multiline-array" (t.find? "arr") (some (.arr #[.str "x", .str "y"]))
    let alias := (t.find? "aliases").bind (·.find? "leanlemma")
    checkEq "splice/toml/inline-table" ((alias.bind (·.find? "slots")).bind (·.find? "macros"))
      (some (.arr #[.str "\\entry"]))
    let prof := (t.find? "profile").bind (·.find? "camera-ready")
    checkEq "splice/toml/dotted-table" (prof.bind (·.find? "source_links")) (some (.str "url"))
    checkEq "splice/toml/quoted-key" (prof.bind (·.find? "quoted key")) (some (.int 1))
    checkEq "splice/toml/dotted-key" ((prof.bind (·.find? "a")).bind (·.find? "b")) (some (.int 2))
  checkError "splice/toml/duplicate-key" (parseToml "a = 1\na = 2\n") "defined twice"
  checkError "splice/toml/unterminated" (parseToml "a = \"x\n") "line 1"
  checkError "splice/toml/array-of-tables" (parseToml "[[x]]\n") "not supported"
  checkError "splice/toml/float" (parseToml "a = 1.5\n") "not supported"
  checkError "splice/toml/junk-after-value" (parseToml "a = 1 2\n") "after value"
  -- The parser's loops run on fuel from the input's length (`Splice/Toml.lean`),
  -- which no input spends: a long array, values nested deep, long blank
  -- stretches and comments.
  let long := "a = [" ++ ", ".intercalate ((List.range 3000).map toString) ++ "]\n"
  checkEq "splice/toml/long-array" ((parseToml long).toOption.bind (·.find? "a") |>.map fun
    | .arr xs => xs.size | _ => 0) (some 3000)
  let deep := "a = " ++ String.join (List.replicate 400 "[") ++ "1" ++ String.join (List.replicate 400 "]") ++ "\n"
  checkEq "splice/toml/deep-array" ((parseToml deep).toOption.map (·.keys)) (some #["a"])
  let blank := String.join (List.replicate 500 "  \n# a comment that goes on\n") ++ "a = { b = { c = [ { d = 1 } ] } } # end\n"
  checkEq "splice/toml/blank-and-nested" ((parseToml blank).toOption.map (·.keys)) (some #["a"])
  checkError "splice/config/schema-not-one" (Config.parse "schema = 2\nmain = \"p.tex\"\n") "schema must be 1, not 2"
  checkError "splice/toml/error-line" (parseToml "a = 1\n\nb = \n") "line 3"

/-- Reading `imprimatur.toml`. -/
def testConfig : TestM Unit := group "config" do
  let ok := "schema = 1\nmain = \"paper.tex\"\nlean_project = \"lean\"\n\
    default_profile = \"submission\"\n\
    [profile.submission]\nsource_links = \"relative\"\n\
    [aliases]\nleangrammar = { view = \"grammar\", slots = { macros = [\"\\\\entry\"], arg = 2, id = \"arg1\" } }\n\
    [trust]\nallowed_axioms = [\"propext\"]\n"
  match Config.parse ok with
  | .error e => fail "splice/config/parses" e
  | .ok c =>
    pass
    checkEq "splice/config/main" c.main "paper.tex"
    checkEq "splice/config/default-profile" c.defaultProfile "submission"
    checkEq "splice/config/alias-slots" ((c.alias? "leangrammar").bind (·.slots))
      (some { macros := #["\\entry"], arg := 2, idArg := 1 })
    check "splice/config/leanblock-builtin" (c.alias? "leanblock").isSome
    checkEq "splice/config/allowed-axioms" c.allowedAxioms #["propext"]
    -- A key in a label: spaces as `-`, a character outside ASCII as its code point.
    checkEq "splice/config/label-key" (labelKey "WeakFEPair.Λ₀ x") "WeakFEPair.u39bu2080-x"
  match Config.parse "schema = 1\nmain = \"a\"\nvalidate = \"error\"\n" with
  | .ok c => check "splice/config/validate-error" (c.strictValidation && c.validate == some true)
  | .error e => check "splice/config/validate-error" false e
  checkError "splice/config/validate-bad" (Config.parse "schema = 1\nmain = \"a\"\nvalidate = \"strict\"\n")
    "true, false or \"error\""
  checkError "splice/config/unknown-key" (Config.parse "schema = 1\nmain = \"a\"\nmian = 1\n")
    "unknown key 'mian'"
  checkError "splice/config/missing-schema" (Config.parse "main = \"a\"\n") "schema = 1"
  checkError "splice/config/alias-needs-view"
    (Config.parse "schema = 1\nmain = \"a\"\n[aliases]\nx = { wrap = \"y\" }\n") "needs a view"
  checkError "splice/config/slot-macro-backslash"
    (Config.parse "schema = 1\nmain = \"a\"\n[aliases]\nx = { view = \"v\", slots = { macros = [\"entry\"] } }\n")
    "backslash"
  checkError "splice/config/url-needs-template"
    (Config.parse "schema = 1\nmain = \"a\"\n[profile.p]\nsource_links = \"url\"\n") "url_template"
  checkError "splice/config/unknown-profile"
    (Config.parse "schema = 1\nmain = \"a\"\ndefault_profile = \"p\"\n") "not a profile"
  -- The verified checker (DESIGN §7.8): off unless asked for, and only con-leche.
  checkEq "splice/config/checker-off" (Config.parse ok |>.toOption.bind (·.checker)) none
  checkEq "splice/config/checker"
    (Config.parse "schema = 1\nmain = \"a\"\n[trust]\nchecker = \"con-leche\"\n" |>.toOption.bind (·.checker))
    (some "con-leche")
  checkError "splice/config/checker-unknown"
    (Config.parse "schema = 1\nmain = \"a\"\n[trust]\nchecker = \"nanoda\"\n") "must be con-leche"

/-- Reading bundles. -/
def testBundle : TestM Unit := group "bundle" do
  let b := "{\"schema\": \"imprimatur-bundle/1\", \"producer\": {}, \"entries\": {\
    \"B\": {\"kind\": \"theorem\", \"decl\": \"B\", \"views\": {\"lean\": \"b\"}, \"sorry\": true},\
    \"A\": {\"kind\": \"theorem\", \"decl\": \"A\", \"views\": {\"lean\": \"a\"},\
      \"source\": {\"path\": \"A.lean\", \"line\": 3}, \"axioms\": [\"propext\"],\
      \"cone\": {\"size\": 2, \"untrusted\": [\"X\"]}, \"errors\": {\"math\": \"why\"}, \"future\": 1}}}"
  match Bundle.parse b with
  | .error e => fail "splice/bundle/parses" e
  | .ok bundle =>
    pass
    checkEq "splice/bundle/sorted" (bundle.entries.map (·.1)) #["A", "B"]
    let a := bundle.find? "A"
    checkEq "splice/bundle/view" (a.bind (·.statement.view? "lean")) (some "a")
    checkEq "splice/bundle/error" (a.bind (·.statement.error? "math")) (some "why")
    checkEq "splice/bundle/source" (a.bind (·.decl.source)) (some { path := "A.lean", line := 3 })
    checkEq "splice/bundle/cone" ((a.bind (·.verdict.cone)).map (·.untrusted)) (some #["X"])
    checkEq "splice/bundle/sorry" ((bundle.find? "B").map (·.verdict.usesSorry)) (some true)
  -- The file is the JSON of the type: a bundle the extractor wrote, read and
  -- written back, is the same byte for byte.
  let golden := "../../extract/test/golden/Semantics.bundle.json"
  let text ← IO.FS.readFile golden
  match Bundle.parse text with
  | .error e => fail "splice/bundle/round-trip" e
  | .ok b =>
    check "splice/bundle/round-trip" (b.render == text) s!"{golden} does not survive parse and render"
  checkError "splice/bundle/schema-version"
    (Bundle.parse "{\"schema\": \"imprimatur-bundle/9\", \"producer\": {}, \"entries\": {}}") "not one"
  checkError "splice/bundle/absolute-path"
    (Bundle.parse "{\"schema\": \"imprimatur-bundle/1\", \"producer\": {}, \"entries\": {\"A\": \
      {\"kind\": \"theorem\", \"decl\": \"A\", \"views\": {}, \"source\": {\"path\": \"C:/x.lean\", \"line\": 1}}}}")
    "must be relative"
  checkError "splice/bundle/missing-views"
    (Bundle.parse "{\"schema\": \"imprimatur-bundle/1\", \"producer\": {}, \"entries\": {\"A\": \
      {\"kind\": \"theorem\", \"decl\": \"A\"}}}") "views"
  checkError "splice/bundle/not-json" (Bundle.parse "{") "not valid JSON"
  -- A checker's verdict (DESIGN §7.8) is read, and survives parse and render.
  let checked := "{\"schema\": \"imprimatur-bundle/1\", \"producer\": {}, \"entries\": {}, \
    \"checker\": {\"tool\": \"con-leche\", \"verdict\": \"accepted\", \"modules\": [\"M\"], \"report\": \"ok\"}}"
  match Bundle.parse checked with
  | .error e => fail "splice/bundle/checker" e
  | .ok b =>
    checkEq "splice/bundle/checker" (b.checker.map (·.verdict)) (some .accepted)
    check "splice/bundle/checker-accepted" (b.acceptedBy "con-leche" && !b.acceptedBy "nanoda")
    checkEq "splice/bundle/checker-round-trip" (Bundle.parse b.render |>.toOption.map (·.render)) (some b.render)
  checkError "splice/bundle/checker-verdict"
    (Bundle.parse "{\"schema\": \"imprimatur-bundle/1\", \"producer\": {}, \"entries\": {}, \
      \"checker\": {\"tool\": \"con-leche\", \"verdict\": \"maybe\"}}") "accepted, rejected or declined"

/-- SHA-256 against published test vectors, and normalisation. -/
def testHash : TestM Unit := group "checksums" do
  checkEq "splice/sha256/empty" (Sha256.hexOf "")
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  checkEq "splice/sha256/abc" (Sha256.hexOf "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  checkEq "splice/sha256/two-blocks"
    (Sha256.hexOf "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  checkEq "splice/sha256/base64url" (Sha256.base64url (Sha256.hash "abc".toUTF8))
    "ungWv48Bz-pBQUDeXa4iI7ADYaOWF3qctBD_YfIAFa0"
  checkEq "splice/normalize/crlf-and-trailing" (normalize "\n a  \r\nb\t\r\n\n") " a\nb"
  checkEq "splice/checksum/length" (checksum none "x").length 10
  checkEq "splice/checksum/ignores-slot-text"
    (checksum none "a \\leanslot{s}{one} b") (checksum none "a \\leanslot{s}{two} b")
  check "splice/checksum/sees-slot-id"
    (checksum none "a \\leanslot{s}{one} b" != checksum none "a \\leanslot{t}{one} b")

/-- Filling an alias's template. -/
def testFill : TestM Unit := group "fill" do
  let a : Alias := { name := "g", view := "grammar" }
  let a := { a with label := some "gram:{key}", template := some "\\label{{label}}{content}" }
  checkEq "splice/config/fill-placeholders-in-content"
    (a.fill "\\LeanField{key}{T}" "K" "" (some "gram:K")) "\\label{gram:K}\\LeanField{key}{T}"

private def cfgWith (aliases : Array Alias) : Config :=
  { main := "m.tex", aliases := #[{ name := "leanblock", view := "lean" }] ++ aliases }

private def scanItems (cfg : Config) (t : String) : Array Item :=
  match scanText cfg "m.tex" t with
  | .ok r => r.items
  | .error _ => #[]

/-- The scanner. -/
def testScan : TestM Unit := group "scan" do
  let cfg := cfgWith #[{ name := "leanlemma", view := "math" }]
  let t := "x \\begin{leanblock}[view=math, wrap={a,b}]{K.a}{T}%\nbody\n  \\end{leanblock}\n\
    \\leaninline{K.b}{c} \\leanref[x]{K.c}{} \\leancheck{K.d , K.e} \\leanindex\n\
    \\begin{leanlemma}{K.f}{T}\\end{leanlemma}"
  let s := Src.ofString "m.tex" t
  match scanSrc cfg s with
  | .error d => fail "splice/scan/forms" d.render
  | .ok r =>
    checkEq "splice/scan/forms" (r.items.map (·.kind))
      #[.block, .inline, .ref, .check, .index, .block]
    let b := r.items[0]!
    checkEq "splice/scan/key" b.key "K.a"
    checkEq "splice/scan/options" (b.opts.map (fun o => (o.key, o.value)))
      #[("view", "math"), ("wrap", "a,b")]
    checkEq "splice/scan/region-after-comment-line" (s.slice b.regionStart b.regionEnd) "body\n"
    checkEq "splice/scan/check-keys" r.items[3]!.keys #["K.d", "K.e"]
    let one := r.items[5]!
    checkEq "splice/scan/one-line-block" (one.regionStart, one.regionEnd) (one.headerEnd, one.headerEnd)
  checkEq "splice/scan/comment-skipped" (scanItems cfg "% \\leaninline{A}{b}\n").size 0
  checkEq "splice/scan/escaped-percent" (scanItems cfg "50\\% \\leaninline{A}{b}\n").size 1
  checkEq "splice/scan/verb-skipped" (scanItems cfg "\\verb|\\leaninline{A}{b}| \\verb*+x+").size 0
  checkEq "splice/scan/verbatim-skipped"
    (scanItems cfg "\\begin{verbatim}\n\\begin{leanblock}{A}{b}\n\\end{verbatim}\n").size 0
  checkEq "splice/scan/definition-not-a-use" (scanItems cfg "\\newcommand{\\leaninline}[2]{#2}").size 0
  checkEq "splice/scan/inputs"
    ((scanText cfg "m" "\\input{a} \\include{b/c} \\subfile{d.tex} \\input x").map
      (·.inputs.map (·.2.1))).toOption (some #["a", "b/c", "d.tex"])
  let err (t : String) : String := match scanText cfg "m.tex" t with
    | .ok _ => "no error"
    | .error d => d.render
  check "splice/scan/unclosed-block" (contains (err "\n\\begin{leanblock}{A}{b}\nx\n") "m.tex:2:1:")
  check "splice/scan/nested-block"
    (contains (err "\\begin{leanblock}{A}{b}\n\\begin{leanblock}{C}{d}\n") "cannot nest")
  check "splice/scan/unclosed-brace" (contains (err "\\leaninline{A}{b") "never closed")
  check "splice/scan/missing-title" (contains (err "\\begin{leanblock}{A}\n\\end{leanblock}") "a key and a title")

/-- Slots. -/
def testSlots : TestM Unit := group "slots" do
  let spec : SlotSpec := { macros := #["\\entry"], arg := 2, idArg := 1 }
  let t := "\\entry{x}{var}\\\\ \\entry{y}{\\leanslot{Y}{why}} \\leanslot{Z}{zed} \\entry{x}{again}"
  let ss := findSlots spec t
  checkEq "splice/slots/found" (ss.map (fun s => (s.id, s.occ, s.isMacro, s.text t)))
    #[("x", 0, false, "var"), ("Y", 0, true, "why"), ("Z", 0, true, "zed"), ("x", 1, false, "again")]
  checkEq "splice/slots/outer" (ss.map (·.outer)) #[none, some "y", none, none]
  checkEq "splice/slots/no-spec" ((findSlots none t).map (·.id)) #["Y", "Z"]
  checkEq "splice/slots/unwrap" (unwrapSlots "a \\leanslot{i}{b {c}} d") "a b {c} d"
  let (merged, orphans) := mergeSlots {} none "\\leanslot{a}{mine} \\leanslot{gone}{text}"
    "\\leanslot{a}{default} \\leanslot{new}{fresh}"
  checkEq "splice/slots/merge" merged "\\leanslot{a}{mine} \\leanslot{new}{fresh}"
  checkEq "splice/slots/orphans" (orphans.map (·.id)) #["gone"]
  -- Undefined macros (DESIGN §10.3): what a file defines, and what it loads.
  checkEq "splice/macros/defined"
    (definedMacros "\\newcommand{\\a}{1} \\newcommand*\\b{2} \\def\\c#1{3} \\let\\d\\relax \\DeclareMathOperator{\\e}{e} \\use\\f")
    #["\\a", "\\b", "\\c", "\\d", "\\e"]
  checkEq "splice/macros/uncommented" (uncommented "a % \\def\\x{}\n50\\% b\\\\% c\n") "a \n50\\% b\\\\\n"
  checkEq "splice/macros/loaded"
    (loadedFiles "\\usepackage[opt]{a,b} \\RequirePackage{c} \\input{d.tex} \\include{e}")
    #["d.tex", "e", "a", "b", "c"]
  let (renamed, _) := mergeSlots { renames := #[("gone", "new")] } none
    "\\leanslot{gone}{text}" "\\leanslot{new}{fresh}"
  checkEq "splice/slots/rename" renamed "\\leanslot{new}{text}"

/-- Small helpers: paths, diffs, escaping. -/
def testHelpers : TestM Unit := group "helpers" do
  checkEq "splice/paths/normalize" (normPath "./a//b/../c/./d.tex") "a/c/d.tex"
  checkEq "splice/paths/input-candidates" (inputCandidates "paper" "input" "../x/y")
    ["x/y.tex", "x/y"]
  checkEq "splice/paths/include-adds-tex" (inputCandidates "" "include" "ch1") ["ch1.tex"]
  checkEq "splice/diff/lines" (lineDiff "a\nb\nc\n" "a\nB\nc\nd\n")
    #[" a", "-b", "+B", " c", "+d"]
  checkEq "splice/tex-escape" (texEscape "a_b#c%d&e{f}") "a\\_b\\#c\\%d\\&e\\{f\\}"
  checkEq "splice/eol/dominant" (dominantEol "a\r\nb\r\nc\n".toList.toArray) "\r\n"

/-- The golden runner's word splitting. -/
def testWords : TestM Unit := group "golden-runner" do
  checkEq "splice/golden-runner/words"
    (SpliceTest.Golden.splitWords "!replace f.tex \"a \\b\" \"say \\\"hi\\\"\"")
    ["!replace", "f.tex", "a \\b", "say \"hi\""]

/-- Source links of a dependency's declarations (DESIGN §11). -/
def testLinks : TestM Unit := group "links" do
  let manifest := "{\"packages\": [{\"url\": \"https://github.com/leanprover-community/mathlib4.git\", \
    \"rev\": \"abc\", \"name\": \"mathlib\"}, {\"url\": \"git@example.org:x.git\", \"rev\": \"def\", \
    \"name\": \"x\"}, {\"url\": \"git@example.org:y.git\", \"rev\": \"0\", \"name\": \"y\"}]}"
  match packageTemplates manifest #[("x", "https://example.org/x/{rev}/{path}#L{line}")] with
  | .ok ps =>
    checkEq "splice/links/manifest-github" ((ps.find? (·.1 == "mathlib")).map (·.2))
      (some "https://github.com/leanprover-community/mathlib4/blob/abc/{path}#L{line}")
    checkEq "splice/links/manifest-configured" ((ps.find? (·.1 == "x")).map (·.2))
      (some "https://example.org/x/def/{path}#L{line}")
    check "splice/links/manifest-unlinked" (ps.all (·.1 != "y")) "a package off GitHub with no template has no link"
  | .error e => check "splice/links/manifest-github" false e
  let pks := #[("mathlib", "https://m/abc/{path}#L{line}")]
  checkEq "splice/links/template-package"
    (templateFor "h" pks { path := "Mathlib/A.lean", line := 3, package := some "mathlib" }) (some "https://m/abc/{path}#L{line}")
  checkEq "splice/links/template-unknown-package"
    (templateFor "h" pks { path := "A.lean", line := 1, package := some "x" }) none
  checkEq "splice/links/template-project" (templateFor "h" pks { path := "A.lean", line := 1 }) (some "h")
  let links := SourceLinks.url "https://h/{commit}/{path}#L{line}" pks
  match baseOf links (some "c0") "\\LeanSourceRef[mathlib]{Mathlib/A.lean}{3}{x} \\LeanSourceRef{B.lean}{1}{y}" with
  | .ok (some b) =>
    let want := "https://h/c0/\\LeanSrcPath\\#L\\LeanSrcLine|mathlib|https://m/abc/\\LeanSrcPath\\#L\\LeanSrcLine"
    checkEq "splice/links/srcbase-packages" b want
  | _ => check "splice/links/srcbase-packages" false "no srcbase"

/-- The toolchains imprimatur supports (DESIGN §13): versions parse and
order as `lean-toolchain` files write them, the range is inclusive, and
`toolchain install` refuses one outside it before it copies or builds. -/
def testToolchain : TestM Unit := group "toolchain" do
  let v (major minor patch : Nat) (rc : Option Nat := none) : Toolchain.Version :=
    { major, minor, patch, rc }
  checkEq "splice/toolchain/parse" (Toolchain.parse "v4.28.0-rc1") (some (v 4 28 0 (some 1)))
  checkEq "splice/toolchain/parse-plain" (Toolchain.parse "4.31.0") (some (v 4 31 0))
  checkEq "splice/toolchain/parse-prefixed" (Toolchain.parse "leanprover/lean4:v4.31.0\n") (some (v 4 31 0))
  checkEq "splice/toolchain/parse-nightly" (Toolchain.parse "nightly-2026-12-01") none
  checkEq "splice/toolchain/to-string" (toString (v 4 28 0 (some 1))) "v4.28.0-rc1"
  check "splice/toolchain/order-rc-before-release" ((v 4 28 0 (some 1)).le (v 4 28 0) && !(v 4 28 0).le (v 4 28 0 (some 1)))
  check "splice/toolchain/order-rc-numbers" ((v 4 28 0 (some 1)).le (v 4 28 0 (some 2)) && !(v 4 28 0 (some 2)).le (v 4 28 0 (some 1)))
  check "splice/toolchain/order-numbers" ((v 4 28 0).le (v 4 31 0) && (v 4 31 0).le (v 4 31 1) && !(v 4 35 0).le (v 4 34 1))
  checkEq "splice/toolchain/supported-text" Toolchain.supportedText "v4.28.0-rc1 to v4.37.1"
  check "splice/toolchain/supported-ends" (Toolchain.supports (v 4 28 0 (some 1)) && Toolchain.supports (v 4 37 1))
  check "splice/toolchain/supported-inside" (Toolchain.supports (v 4 31 0) && Toolchain.supports (v 4 35 0))
  check "splice/toolchain/unsupported-below" (!Toolchain.supports (v 4 27 0) && !Toolchain.supports (v 4 28 0 (some 0)))
  check "splice/toolchain/unsupported-above" (!Toolchain.supports (v 4 37 2) && !Toolchain.supports (v 4 38 0 (some 1)))
  checkError "splice/toolchain/refused" (Toolchain.check "v4.99.0") "outside the toolchains imprimatur supports, v4.28.0-rc1 to v4.37.1"
  checkError "splice/toolchain/refused-nightly" (Toolchain.check "nightly-2026-12-01") "not a release or release candidate"
  check "splice/toolchain/accepted" (isOk (Toolchain.check "leanprover/lean4:v4.37.1"))
  -- The install refuses before it looks for sources, so this needs none.
  let r ← (Wrapper.installToolchain "v4.99.0").run
  checkError "splice/toolchain/install-refused" r "outside the toolchains imprimatur supports"
  checkError "splice/toolchain/install-refused-names-override" r Toolchain.anyToolchainVar
  -- Clearing an install for a rebuild keeps each package's build directory
  -- and removes its sources, and the sources of the older layout at the top.
  let kept ← IO.FS.withTempDir fun dst => do
    for d in ["extract/.lake/build", "extract/Imprimatur", "bundle/.lake/build", "OldLayout"] do
      IO.FS.createDirAll (dst / d)
    for f in ["extract/.lake/build/built", "extract/Imprimatur/A.lean", "extract/lakefile.toml",
        "bundle/.lake/build/built", "bundle/lakefile.toml", "OldLayout/A.lean", "Main.lean",
        "sources.sha256"] do
      IO.FS.writeFile (dst / f) "x"
    Wrapper.clearInstall dst
    let mut left := #[]
    for f in ["extract/.lake/build/built", "bundle/.lake/build/built", "extract/Imprimatur",
        "extract/lakefile.toml", "bundle/lakefile.toml", "OldLayout", "Main.lean", "sources.sha256"] do
      if ← (dst / f).pathExists then left := left.push f
    pure left
  checkEq "splice/toolchain/clear-keeps-builds" kept #["extract/.lake/build/built", "bundle/.lake/build/built"]

/-- All unit tests. -/
def tests : TestM Unit := do
  testToolchain
  testToml
  testConfig
  testBundle
  testLinks
  testHash
  testFill
  testScan
  testSlots
  testHelpers
  testWords

end SpliceTest.Unit
