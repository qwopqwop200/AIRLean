import AIRLean.JsonUtil
import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Report Formatters (`AIRLean.Report.Formats`)

Pure, kernel-checked Lean 4 formatters for `airlean-findings` schema-v1 JSON documents:
`renderSarif`, `renderJunit`, `renderGithub`, `renderMarkdown`, `renderXcode`,
`renderSuppressToml`, and `renderHtml`.

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.
-/

namespace AIRLean.Report.Formats
open Lean AIRLean.JsonUtil

/-! ## Constants & static metadata tables -/

def repoUrl : String := "https://github.com/qwopqwop200/AIRLean"
def sarifSchema : String := "https://json.schemastore.org/sarif-2.1.0.json"
def sarifVersion : String := "2.1.0"
def githubMaxAnnotations : Nat := 10

/-- Static per-kind `(CWE, security-severity)` table for SARIF output (`Cmd.ReportCmd`). -/
def kindCweTable : List (String × String × String) := [
  ("oob-write", ("CWE-787", "8.8")), ("oob-read", ("CWE-125", "7.5")),
  ("oob-tensor", ("CWE-125", "6.5")), ("oob-annotated", ("CWE-125", "6.5")),
  ("use-after-free", ("CWE-416", "8.8")), ("stack-overflow", ("CWE-121", "7.8")),
  ("race", ("CWE-362", "7.0")), ("dispatch-race", ("CWE-362", "7.0")),
  ("host-race", ("CWE-362", "7.0")), ("api-concurrent-use", ("CWE-362", "6.5")),
  ("uninit-read", ("CWE-908", "5.5")), ("unwritten-read", ("CWE-908", "5.5")),
  ("undef-use", ("CWE-908", "5.5")), ("int-overflow", ("CWE-190", "6.5")),
  ("div-by-zero", ("CWE-369", "5.3")), ("misaligned", ("CWE-704", "4.0")),
  ("infinite-loop", ("CWE-835", "5.3")), ("nonterminating", ("CWE-835", "5.3")),
  ("occupancy-hang", ("CWE-833", "5.3")), ("barrier-divergence", ("CWE-833", "5.3"))
]

def lookupKindCwe (kind : String) : Option (String × String) :=
  (kindCweTable.find? (·.1 == kind)).map Prod.snd

/-- Short remediation guidance per finding kind. -/
def kindAdviceTable : List (String × String) := [
  ("oob-read", "bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups"),
  ("oob-write", "bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups"),
  ("race", "add a threadgroup_barrier(mem_flags::mem_threadgroup) or atomic synchronization between conflicting accesses"),
  ("dispatch-race", "serialize conflicting dispatches with a barrier, fence, or MTLEvent"),
  ("host-race", "wait for the command buffer to complete before reading or modifying shared buffers on the host"),
  ("use-after-free", "retain Metal buffers until all command buffers referencing them have completed"),
  ("uninit-read", "initialize threadgroup or device memory before reading it"),
  ("barrier-divergence", "ensure all threads in the threadgroup execute the barrier uniformly"),
  ("div-by-zero", "guard against a zero divisor before dividing"),
  ("int-overflow", "check index and offset arithmetic for signed/unsigned overflow"),
  ("misaligned", "ensure buffer offsets and pointer casts satisfy the target type alignment")
]

def lookupKindAdvice (kind : String) : Option String :=
  (kindAdviceTable.find? (·.1 == kind)).map Prod.snd

/-! ## Pure ASCII & escaping helpers -/

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def toLowerChar (c : Char) : Char := if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c
def toUpperChar (c : Char) : Char := if isAsciiLower c then Char.ofNat (c.toNat - 32) else c
def toLowerStr (s : String) : String := String.ofList (s.toList.map toLowerChar)
def toUpperStr (s : String) : String := String.ofList (s.toList.map toUpperChar)

/-- XML 1.0 valid character predicate (`#x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`). -/
def isValidXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD ||
  (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

private def replaceChar (tbl : List (Char × String)) (fb : Char → List Char) (c : Char) : List Char :=
  match tbl.find? (·.1 == c) with
  | some (_, rep) => rep.toList
  | none => fb c

private def escapeStr (f : Char → List Char) (s : String) : String :=
  String.ofList (s.toList.flatMap f)

private def xmlEscTable : List (Char × String) :=
  [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&apos;"),
   ('\n', "&#10;"), ('\r', "&#13;"), ('\t', "&#9;")]

private def htmlEscTable : List (Char × String) :=
  [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#x27;")]

private def githubEscTable (prop : Bool) : List (Char × String) :=
  [('%', "%25"), ('\r', "%0D"), ('\n', "%0A")] ++ if prop then [(':', "%3A"), (',', "%2C")] else []

/-- Per-character XML escaper: handles `&`, `<`, `>`, `"`, `'`, `\n`, `\r`, `\t`, and invalid XML 1.0 chars. -/
def xmlEscapeChar (c : Char) : List Char :=
  replaceChar xmlEscTable (fun c => if !isValidXmlChar c then [Char.ofNat 0xFFFD] else [c]) c

/-- Escape a string for XML text and attribute values. -/
def xmlEscape : String → String := escapeStr xmlEscapeChar

/-- Per-character HTML escaper: handles `&`, `<`, `>`, `"`, `'`. -/
def htmlEscapeChar : Char → List Char := replaceChar htmlEscTable (fun c => [c])

/-- Escape a string for safe inclusion in HTML5 text and attribute values. -/
def htmlEscape : String → String := escapeStr htmlEscapeChar

/-- Per-character GitHub Actions workflow command escaper (`%`, `\r`, `\n`, and `:`/`,` for properties). -/
def githubEscapeChar (prop : Bool) : Char → List Char :=
  replaceChar (githubEscTable prop) (fun c => [c])

/-- Escape a string for GitHub Actions workflow command messages or properties. -/
def githubEscape (s : String) (prop : Bool := false) : String := escapeStr (githubEscapeChar prop) s

/-- Escape text for a single-line Markdown table cell. -/
def mdCellEscapeChar : Char → List Char :=
  replaceChar [('|', "\\|"), ('\r', " "), ('\n', " ")] (fun c => [c])

def mdCellEscape : String → String := escapeStr mdCellEscapeChar

/-- Collapse whitespace runs (including `\r`/`\n`/`\t`) into single spaces and trim ends. -/
def oneLineChars : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | c :: cs, prevSpace, acc =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then oneLineChars cs true acc
    else oneLineChars cs false (if prevSpace && !acc.isEmpty then c :: ' ' :: acc else c :: acc)

def oneLine (s : String) : String := String.ofList (oneLineChars s.toList false [])

/-- Pure Lean 4 SHA-256 hex digest of a UTF-8 string (64 lowercase hex chars). -/
def sha256Hex (s : String) : String :=
  AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash s.toUTF8)

/-! ## List & string helpers -/

private def dedupSortedStrings : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSortedStrings (y :: rest) else x :: dedupSortedStrings (y :: rest)

def uniqueSorted (xs : List String) : List String :=
  dedupSortedStrings (xs.mergeSort (· ≤ ·))

private def hasSubstrChars (hay needle : List Char) : Bool :=
  match needle, hay with
  | [], _ => true
  | _, [] => false
  | _, _ :: rest => needle.isPrefixOf hay || hasSubstrChars rest needle

def containsSubstr (hay needle : String) : Bool :=
  hasSubstrChars hay.toList needle.toList

private def toPosixSlashes (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\\' then '/' else c)

/-! ## Finding fields, tier levels, fingerprints, and grouping -/

/-- Canonical SARIF 2.1.0 severity level for a finding tier. -/
def sarifLevel (tier : String) : String :=
  match toLowerStr tier with
  | "definite"  => "error"
  | "confirmed" => "error"
  | "warning"   => "warning"
  | _           => "note"

def isBugTier (tier : String) : Bool :=
  let low := toLowerStr tier
  low == "confirmed" || low == "definite"

def findingSuppressed (f : Json) : Option String := jStrNE? (jGet f "details") "suppressed"
def findingOwner (f : Json) : Option String := jStrNE? (jGet f "details") "owner"

def findingTitle (f : Json) : String :=
  let base := s!"[{toUpperStr (jStr f "tier" "suspect")}] {jStr f "kind" "finding"} in {jStr f "kernel" ""}"
  (findingOwner f).elim base (fun owner => s!"{base} [{owner}]")

def findingWhere (f : Json) : String :=
  let src := jStr f "src" ""
  if !src.isEmpty then src
  else let line := jNat f "line" 0; if line > 0 then s!"AIR line {line}" else ""

/-- Parse a `path:line` or `path:line:col` location string. -/
def parseFileLineCol (src : String) : Option (String × Nat × Option Nat) :=
  let s := src.trimAscii.toString
  if s.isEmpty || s.toList.any (fun c => c == '\r' || c == '\n') then none
  else match (s.splitOn ":").reverse with
    | lastStr :: prevStr :: revPrefix =>
      match lastStr.toNat? with
      | none => none
      | some lastNum =>
        match prevStr.toNat?, revPrefix with
        | some lineNum, _ :: _ =>
          let path := String.intercalate ":" revPrefix.reverse
          if path.isEmpty then none else some (path, lineNum, some lastNum)
        | _, _ =>
          let path := String.intercalate ":" (prevStr :: revPrefix).reverse
          if path.isEmpty then none else some (path, lastNum, none)
    | _ => none

private def parseFileLineNoSpace? (src : String) : Option (String × Nat) :=
  match parseFileLineCol src with
  | some (p, ln, none) => if p.toList.any (fun c => c == ' ' || c == '\t') then none else some (p, ln)
  | _ => none

/-- Extract the basename of a POSIX/Windows path. -/
def pathBasename (p : String) : String :=
  let norm := toPosixSlashes p
  (norm.splitOn "/").getLastD norm

/-- Compute canonical 16-hex finding fingerprint (`Cmd.ReportCmd`, matches `FindingsCore.fingerprintParts`). -/
def computeFingerprint (kind kernel src : String) (line : Nat) (anchor : String := "") : String :=
  let place := match parseFileLineNoSpace? src with
    | some (p, ln) => s!"{pathBasename p}:{ln}"
    | none =>
      if !src.isEmpty then src
      else if !anchor.isEmpty then s!"AIR {anchor}"
      else s!"AIR line {line}"
  let nul := String.ofList ['\x00']
  String.ofList ((sha256Hex (kind ++ nul ++ kernel ++ nul ++ place)).toList.take 16)

def findingFingerprint (f : Json) : String :=
  let fp := jStr f "fingerprint" ""
  if !fp.isEmpty then fp
  else computeFingerprint (jStr f "kind" "") (jStr f "kernel" "") (jStr f "src" "")
    (jNat f "line" 0) (jStr (jGet f "details") "air_anchor" "")

/-- Group findings by `(group, isSuppressed)` in document order (`Cmd.ReportCmd`). -/
private def appendToGroup (key : Int × Bool) (f : Json) :
    List ((Int × Bool) × List Json) → List ((Int × Bool) × List Json)
  | [] => [(key, [f])]
  | (k, fs) :: rest => if k == key then (k, fs ++ [f]) :: rest else (k, fs) :: appendToGroup key f rest

def groupFindings (doc : Json) : List (List Json) :=
  let grouped := ((jArr doc "findings").zipIdx).foldl (fun acc (f, idx) =>
    appendToGroup (jInt f "group" (-(Int.ofNat idx)), (findingSuppressed f).isSome) f acc) []
  grouped.map Prod.snd

private structure FindingView where
  tierOpt : Option String
  tier : String
  kind : String
  kernel : String
  src : String
  msg : String
  whereStr : String
  fp : String
  suppressed : Option String
  title : String

private def parseFinding (f : Json) : FindingView :=
  let tierOpt := jStr? f "tier"
  { tierOpt, tier := tierOpt.getD "suspect", kind := jStr f "kind" "finding",
    kernel := jStr f "kernel" "", src := jStr f "src" "", msg := jStr f "message" "",
    whereStr := findingWhere f, fp := findingFingerprint f,
    suppressed := findingSuppressed f, title := findingTitle f }

private def groupedViews (doc : Json) : List (FindingView × Nat) :=
  (groupFindings doc).filterMap fun | [] => none | f :: rest => some (parseFinding f, rest.length + 1)

private def tierCounts (gvs : List (FindingView × Nat)) : Nat × Nat × Nat × Nat :=
  let cnt (t : String) := (gvs.filter fun (v, _) => toLowerStr (v.tierOpt.getD "") == t && v.suppressed.isNone).length
  let sup := (gvs.filter fun (v, _) => v.suppressed.isSome).length
  (cnt "confirmed", cnt "definite", cnt "suspect", sup)

private def sortedNotAnalysed (cov : Json) : List (String × Json) :=
  (jObjEntries (jGet cov "not_analysed")).mergeSort (·.1 ≤ ·.1)

/-! ## Path normalization for SARIF & Xcode -/

private def normPosixSegments (acc : List String) : List String → List String
  | [] => acc.reverse
  | seg :: rest =>
    if seg.isEmpty || seg == "." then normPosixSegments acc rest
    else if seg == ".." then
      match acc with
      | [] | ".." :: _ => normPosixSegments (".." :: acc) rest
      | _ :: tail => normPosixSegments tail rest
    else normPosixSegments (seg :: acc) rest

def normalizePosixPath (raw : String) : String :=
  let slash := toPosixSlashes raw
  let body := String.intercalate "/" (normPosixSegments [] (slash.splitOn "/"))
  if slash.startsWith "/" then "/" ++ body else body

/-- Normalize a source path to a clean repo-relative POSIX URI for SARIF 2.1.0 (never leaking host paths). -/
def normalizeSarifUri (path cwd : String) : Option String :=
  if path.isEmpty || path.startsWith "~" then none
  else
    let p := toPosixSlashes path
    let rel? :=
      if p.startsWith "/" then
        let np := normalizePosixPath p
        let ncwd := normalizePosixPath cwd
        if !ncwd.isEmpty && ncwd.startsWith "/" then
          let pref := if ncwd.endsWith "/" then ncwd else ncwd ++ "/"
          if np.startsWith pref then some (String.ofList (np.toList.drop pref.length)) else none
        else none
      else some p
    rel?.bind fun r =>
      let norm := normalizePosixPath r
      if norm.isEmpty || norm == "." || norm == ".." || norm.startsWith "../" || norm.startsWith "/" then none
      else some norm

private def textObj (s : String) : Json := Json.mkObj [("text", .str s)]

private def sarifPhysLoc (src cwd : String) : Option Json :=
  (parseFileLineNoSpace? src).bind fun (path, line) =>
    if line < 1 then none
    else (normalizeSarifUri path cwd).map fun uri =>
      Json.mkObj [("artifactLocation", Json.mkObj [("uri", .str uri)]),
                  ("region", Json.mkObj [("startLine", .num line)])]

private def sarifLoc (kernel src msg cwd : String) : Json :=
  Json.mkObj (
    jOptField "physicalLocation" id (sarifPhysLoc src cwd) ++
    (if kernel.isEmpty then [] else [("logicalLocations", .arr #[Json.mkObj [("name", .str kernel), ("kind", .str "function")]])]) ++
    (if msg.isEmpty then [] else [("message", textObj msg)]))

/-! ## 1. SARIF 2.1.0 Formatter (`renderSarif`) -/

private def sarifCoverageSummary (cov : Json) : String :=
  let gpuVal := jStr cov "gpu_validation" ""
  let naEntries := sortedNotAnalysed cov
  let recGaps := jArr cov "recording"
  let gen := jNat cov "generated_inputs" 0
  let rep := jNat cov "represented" 0
  let parts : List (Option String) := [
    some s!"Coverage: every threadgroup analysed with exact inputs in {jNat cov "full" 0} of {jNat cov "launches" 0} launches",
    if gpuVal.isEmpty then none else some s!"GPU validation: {gpuVal}",
    if naEntries.isEmpty then none else some s!"not analysed ({String.intercalate ", " (naEntries.map fun (k, v) => s!"{k}: {v.compress}")})",
    if recGaps.isEmpty then none else some s!"recording gaps: {recGaps.length}",
    if gen > 0 then some s!"generated inputs: {gen}" else none,
    if rep > 0 then some s!"represented by dedup: {rep}" else none,
    if jBool cov "crashed" false then some "recorded process crashed" else none
  ]
  String.intercalate "; " (parts.filterMap id)

private def cweFields (kind : String) (withTags : Bool := false) : List (String × Json) :=
  match lookupKindCwe kind with
  | some (cwe, sev) =>
    [("cwe", .str cwe), ("security-severity", .str sev)] ++
    if withTags then [("tags", .arr #[.str "security", .str s!"external/cwe/{toLowerStr cwe}"])] else []
  | none => []

private def buildSarifResult (kinds : List String) (cwd : String) (f : Json) : Json :=
  let v := parseFinding f
  let det := jGet f "details"
  let jFlag (k : String) := if jBool det k false then [(k, .bool true)] else []
  let ctrlProps := match jBool? det "input_controllable" with
    | some true => [("input-controllable", .bool true), ("tags", .arr #[.str "input-controllable"])]
    | some false => [("input-controllable", .bool false)]
    | none => []
  let trustProps := match jGet? det "trust" with
    | some (.obj kv) => if kv.isEmpty then [] else [("trust", .obj kv)]
    | _ => []
  let props := Json.mkObj (
    [("tier", .str v.tier), ("kernel", .str v.kernel), ("group", jGet f "group"),
     ("owner", jGet det "owner"), ("air_line", jGet f "line")] ++
    cweFields v.kind ++ jOptField "primitive" id (jGet? det "primitive") ++
    ctrlProps ++ jFlag "preview" ++ jFlag "untested_hardware" ++ trustProps)
  let atPart := if v.whereStr.isEmpty then "" else s!" at {v.whereStr}"
  let supFields := v.suppressed.elim [] fun reason =>
    [("suppressions", .arr #[Json.mkObj [("kind", .str "external"), ("status", .str "accepted"), ("justification", .str reason)]])]
  Json.mkObj ([
    ("ruleId", .str v.kind), ("ruleIndex", .num ((kinds.idxOf? v.kind).getD 0)),
    ("level", .str (sarifLevel v.tier)), ("message", textObj s!"{v.title}{atPart}: {v.msg}"),
    ("locations", .arr #[sarifLoc v.kernel v.src "" cwd]),
    ("fingerprints", Json.mkObj [("airlean/v2", .str v.fp)]),
    ("partialFingerprints", Json.mkObj [("airlean/v2", .str v.fp)]),
    ("properties", props)
  ] ++ supFields)

private def buildSarifRule (kind : String) : Json :=
  let helpText := (lookupKindAdvice kind).getD s!"See {repoUrl}/blob/main/docs/findings.md for {kind}."
  let cw := cweFields kind true
  Json.mkObj ([
    ("id", .str kind), ("name", .str kind),
    ("helpUri", .str s!"{repoUrl}/blob/main/docs/findings.md"),
    ("shortDescription", textObj s!"{kind} (docs/findings.md)"),
    ("help", textObj helpText)
  ] ++ if cw.isEmpty then [] else [("properties", Json.mkObj cw)])

/-- Render a SARIF 2.1.0 JSON object from an `airlean-findings` schema-v1 JSON document. -/
def renderSarif (doc : Json) : Json :=
  let findings := jArr doc "findings"
  let kinds := uniqueSorted (findings.map fun f => jStr f "kind" "finding")
  let cwd := jStr doc "cwd" ""
  let code := jInt doc "exit_code" 0
  let noteNotifs := (jStrList doc "notes").map fun n =>
    Json.mkObj [("level", .str "error"), ("message", textObj n)]
  let cov := jGet doc "coverage"
  let (covNotifs, runPropFields) := match cov with
    | .obj _ =>
      ([Json.mkObj [("descriptor", Json.mkObj [("id", .str "airlean/coverage")]),
                    ("level", .str "note"), ("message", textObj (sarifCoverageSummary cov))]],
       [("properties", Json.mkObj [("coverage", cov)])])
    | _ => ([], [])
  let runObj := Json.mkObj ([
    ("tool", Json.mkObj [("driver", Json.mkObj [
      ("name", .str "AIRLean"), ("version", .str (jStr doc "airlean_version" "?")),
      ("informationUri", .str repoUrl), ("rules", .arr (kinds.map buildSarifRule).toArray)])]),
    ("invocations", .arr #[Json.mkObj [
      ("executionSuccessful", .bool (code == 0 || code == 1)), ("exitCode", .num code),
      ("toolExecutionNotifications", .arr (noteNotifs ++ covNotifs).toArray)]]),
    ("results", .arr (findings.map (buildSarifResult kinds cwd)).toArray)
  ] ++ runPropFields)
  Json.mkObj [("$schema", .str sarifSchema), ("version", .str sarifVersion), ("runs", .arr #[runObj])]

/-! ## 2. JUnit XML Formatter (`renderJunit`) -/

private def xmlAttr (s : String) : String := "\"" ++ xmlEscape s ++ "\""

private structure JUnitCase where
  name : String
  classname : String
  state : Option String
  text : String

/-- Render JUnit XML from an `airlean-findings` document. -/
def renderJunit (doc : Json) : String :=
  let notes := jStrList doc "notes"
  let runCase : JUnitCase := {
    name := "run", classname := "airlean.run",
    state := if notes.isEmpty then none else some "error",
    text := String.intercalate "; " notes
  }
  let groupCases := (groupedViews doc).map fun (v, cnt) =>
    let name := s!"{v.kind} in {v.kernel}" ++ (if v.whereStr.isEmpty then "" else s!" at {v.whereStr}")
    let baseText := s!"{v.title}: {v.msg}" ++ (if cnt > 1 then s!" ({cnt} findings)" else "")
    let (st, txt) := v.suppressed.elim
      (some (if isBugTier v.tier then "failure" else "skipped"), baseText)
      (fun sup => (some "skipped", s!"suppressed: {sup}; {baseText}"))
    { name, classname := s!"airlean.{v.tier}", state := st, text := txt : JUnitCase }
  let cases := runCase :: groupCases
  let countState (t : String) := (cases.filter (·.state == some t)).length
  let head := s!"tests=\"{cases.length}\" failures=\"{countState "failure"}\" errors=\"{countState "error"}\" skipped=\"{countState "skipped"}\""
  let body := String.join (cases.map fun c =>
    let inner := c.state.elim "" fun st => s!"  <{st} message={xmlAttr c.text}/>\n"
    s!"<testcase name={xmlAttr c.name} classname={xmlAttr c.classname}>\n{inner}</testcase>\n")
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  s!"<testsuites name=\"airlean\" {head}>\n<testsuite name=\"airlean\" {head}>\n" ++
  body ++ "</testsuite>\n</testsuites>\n"

/-! ## 3. GitHub Actions Workflow Commands Formatter (`renderGithub`) -/

/-- Render GitHub Actions workflow commands (`::error`, `::warning`, `::notice`) from `doc`. -/
def renderGithub (doc : Json) : String :=
  let bugs := (groupedViews doc).filter fun (v, _) => isBugTier (v.tierOpt.getD "") && v.suppressed.isNone
  let emitted := (bugs.take githubMaxAnnotations).map fun (v, cnt) =>
    let atPart := match parseFileLineNoSpace? v.src with
      | some (path, line) =>
        if !path.startsWith "/" && !path.startsWith "~" then s!"file={githubEscape path true},line={line}," else ""
      | none => ""
    let more := if cnt > 1 then s!" ({cnt} findings)" else ""
    let wherePref := if v.whereStr.isEmpty then "" else s!"{v.whereStr}: "
    s!"::error {atPart}title={githubEscape v.title true}::{githubEscape wherePref}{githubEscape (v.msg ++ more)}"
  let overflow := if bugs.length > githubMaxAnnotations then
    [s!"::warning title=AIRLean::{bugs.length - githubMaxAnnotations} more groups of findings: see the step summary or the SARIF/JSON output"] else []
  let noteLines := (jStrList doc "notes").map fun n => s!"::warning title=AIRLean::{githubEscape n}"
  String.join ((emitted ++ overflow ++ noteLines).map (· ++ "\n"))

/-! ## 4. Markdown Summary & Grouped Findings Formatter (`renderMarkdown`) -/

/-- Render a concise standalone Markdown report (summary table, grouped findings, coverage) from `doc`. -/
def renderMarkdown (doc : Json) : String :=
  let gvs := groupedViews doc
  let (nConf, nDef, nSus, nSup) := tierCounts gvs
  let cov := jGet doc "coverage"
  let full := jNat cov "full" 0
  let launches := jNat cov "launches" 0
  let gpuVal := jStr cov "gpu_validation" ""
  let notes := jStrList doc "notes"
  let header : List String := [
    s!"# AIRLean Report (v{jStr doc "airlean_version" "?"})", "",
    s!"- **Exit code**: `{jInt doc "exit_code" 0}`",
    s!"- **Findings**: {nConf} CONFIRMED, {nDef} DEFINITE, {nSus} SUSPECT ({nSup} suppressed)",
    s!"- **Coverage**: every threadgroup analysed with exact inputs in {full} of {launches} launches" ++
      (if gpuVal.isEmpty then "" else s!"; GPU validation: {gpuVal}")
  ]
  let noteSec := if notes.isEmpty then [] else ["", "## Notes", ""] ++ notes.map ("- " ++ ·)
  let summaryTable := if gvs.isEmpty then [] else
    ["", "## Summary", "", "| Tier | Finding | Location | Fingerprint | Count |", "|---|---|---|---|---:|"] ++
    gvs.map fun (v, cnt) =>
      let tierRaw := toUpperStr v.tier
      let tierCell := v.suppressed.elim tierRaw fun _ => s!"{tierRaw} (suppressed)"
      s!"| {mdCellEscape tierCell} | `{mdCellEscape v.kind}` in `{mdCellEscape v.kernel}` | {mdCellEscape v.whereStr} | `{mdCellEscape v.fp}` | {cnt} |"
  let findingSec := ["", "## Findings", ""] ++
    if gvs.isEmpty then ["No findings."]
    else gvs.flatMap fun (v, cnt) =>
      let tier := toUpperStr v.tier
      let badge := v.suppressed.elim tier fun r => s!"{tier} (suppressed: {r})"
      let metaBits := [s!"fingerprint `{v.fp}`"] ++
        (if v.whereStr.isEmpty then [] else [s!"at `{v.whereStr}`"]) ++
        (if cnt > 1 then [s!"{cnt} grouped findings"] else [])
      let sibLines := if cnt > 1 then ["", s!"- Additional grouped findings: {cnt - 1}"] else []
      [s!"### [{badge}] `{v.kind}` in `{v.kernel}`", "", String.intercalate " | " metaBits, "", v.msg] ++ sibLines ++ [""]
  let covSec := [
    "## Coverage", "", "| Metric | Value |", "|---|---|",
    s!"| Launches recorded | {launches} |",
    s!"| Every threadgroup analysed with exact inputs | {full} |"
  ]
  String.intercalate "\n" (header ++ noteSec ++ summaryTable ++ findingSec ++ covSec) ++ "\n"

/-! ## 5. Xcode Issue Navigator Diagnostics Formatter (`renderXcode`) -/

private def resolveXcodePath (path base : String) : String :=
  if path.startsWith "/" || base.isEmpty then normalizePosixPath path
  else normalizePosixPath (if base.endsWith "/" then base ++ path else base ++ "/" ++ path)

private def xcodeLocation (f : Json) (base : String) : String × Nat × Nat × String :=
  let src := (jStr f "src").trimAscii.toString
  let fallback :=
    let kern := String.ofList ((oneLine (jStr f "kernel")).toList.map fun c => if c == ':' then '_' else c)
    let fb := if kern.isEmpty then "<airlean>" else s!"<{kern}>"
    let extra := if !src.isEmpty then src else let l := jNat f "line"; if l > 0 then s!"AIR line {l}" else ""
    (fb, 1, 1, extra)
  match parseFileLineCol src with
  | some (p, ln, col?) =>
    let pt := p.trimAscii.toString
    if !pt.isEmpty && !pt.startsWith "<" then (resolveXcodePath pt base, max 1 ln, max 1 (col?.getD 1), "")
    else fallback
  | none => fallback

def xcodeSeverity (tier : String) : String :=
  match toLowerStr tier with
  | "confirmed" | "definite" => "error"
  | "note" | "info" => "note"
  | _ => "warning"

/-- Render Xcode Issue Navigator diagnostics (`file:line:col: error|warning|note: ...`) from `doc`. -/
def renderXcode (doc : Json) (cwd? : Option String := none) : String :=
  let base := oneLine (cwd?.getD (jStr doc "cwd" ""))
  let findingLines := (jArr doc "findings").filterMap fun f =>
    if (findingSuppressed f).isSome then none
    else
      let v := parseFinding f
      let kind := oneLine v.kind
      let kernel := oneLine v.kernel
      let msg := oneLine v.msg
      let (loc, line, col, extraWhere) := xcodeLocation f base
      let addr := oneLine (jStr f "address" "")
      let ctxParts := (if extraWhere.isEmpty then [] else [oneLine extraWhere]) ++
        (if !addr.isEmpty && !containsSubstr msg addr then [addr] else [])
      let headParts := (if kernel.isEmpty then [] else [s!"in {kernel}"]) ++
        (if ctxParts.isEmpty then [] else [s!"({String.intercalate ", " ctxParts})"])
      let prefixStr := String.intercalate " " headParts
      let body :=
        if !prefixStr.isEmpty && !msg.isEmpty then s!"{prefixStr}: {msg}"
        else if !prefixStr.isEmpty then prefixStr else msg
      some (s!"{loc}:{line}:{col}: {xcodeSeverity v.tier}: [AIRLean {toUpperStr v.tier} {kind}] {body}").trimAsciiEnd.toString
  let noteLines := (jStrList doc "notes").filterMap fun n =>
    let clean := oneLine n
    if clean.isEmpty then none else some s!"<airlean>:1:1: warning: [AIRLean NOTE] {clean}"
  String.join ((findingLines ++ noteLines).map (· ++ "\n"))

/-! ## 6. Suppression TOML Formatter (`renderSuppressToml`) -/

private def tomlQuote (s : String) : String := (Json.str s).compress

private def parseLibraryOwner (owner : String) : Option (String × String) :=
  match owner.splitOn " " with
  | ["library", lib, ver] =>
    let numPrefix := String.ofList (ver.toList.takeWhile fun c => isAsciiDigit c || c == '.')
    let trimmed := String.ofList (numPrefix.toList.reverse.dropWhile (· == '.')).reverse
    if !lib.isEmpty && !trimmed.isEmpty && trimmed.toList.any isAsciiDigit then some (lib, trimmed) else none
  | _ => none

private def formatSuppressStanza (f : Json) (reason : String) (expires? : Option String) : String :=
  let v := parseFinding f
  let header := s!"# {v.kind} in {v.kernel}" ++ (if v.whereStr.isEmpty then "" else s!" ({v.whereStr})")
  let libLines := ((findingOwner f).bind parseLibraryOwner).elim [] fun (lib, ver) =>
    [s!"library = {tomlQuote lib}", s!"versions = {tomlQuote ("==" ++ ver)}"]
  let expLines := expires?.elim [] fun exp => if exp.isEmpty then [] else [s!"expires = {tomlQuote exp}"]
  String.intercalate "\n" (["[[suppress]]", header, s!"fingerprint = {tomlQuote v.fp}"] ++ libLines ++ expLines ++
    [s!"reason = {tomlQuote reason}"]) ++ "\n"

/-- Render canonical `[[suppress]]` TOML stanzas deduped by fingerprint for all unsuppressed findings. -/
def renderSuppressToml (doc : Json)
    (reason : String := "TODO: explain why this finding is accepted")
    (expires? : Option String := none) : String :=
  let (_, stanzasRev) := (jArr doc "findings").foldl (fun (seen, acc) f =>
    if (findingSuppressed f).isSome then (seen, acc)
    else
      let fp := findingFingerprint f
      if seen.contains fp then (seen, acc)
      else (fp :: seen, formatSuppressStanza f reason expires? :: acc)) ([], [])
  String.intercalate "\n" stanzasRev.reverse

/-! ## 7. Self-Contained HTML5 Report Formatter (`renderHtml`) -/

private def htmlCss : String :=
  ":root{--bg:#fff;--fg:#1f2328;--muted:#59636e;--border:#d0d7de;--card:#f6f8fa;--confirmed:#cf222e;--definite:#bc4c00;--suspect:#6e7781;}body{font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--fg);max-width:1080px;margin:0 auto;padding:24px;line-height:1.5;}.meta{color:var(--muted);margin-bottom:16px;}.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin:16px 0;}.card{background:var(--card);border:1px solid var(--border);border-radius:8px;padding:12px 16px;}.card .label{font-size:12px;text-transform:uppercase;color:var(--muted);}.card .value{font-size:24px;font-weight:700;}table{width:100%;border-collapse:collapse;margin:12px 0;}th,td{border:1px solid var(--border);padding:8px 10px;text-align:left;vertical-align:top;}th{background:var(--card);}.badge{display:inline-block;padding:2px 8px;border-radius:12px;font-size:12px;font-weight:600;color:#fff;}.badge-confirmed{background:var(--confirmed);}.badge-definite{background:var(--definite);}.badge-suspect{background:var(--suspect);}.note{background:#fff8c5;border:1px solid #d4a72c;border-radius:6px;padding:10px 14px;margin:8px 0;}code{font-family:ui-monospace,Menlo,monospace;font-size:90%;}"

private def htmlCard (label val : String) (color? : Option String := none) : String :=
  let sty := color?.elim "" fun c => s!" style=\"color:var(--{c})\""
  s!"<div class=\"card\"><div class=\"label\">{label}</div><div class=\"value\"{sty}>{val}</div></div>"

/-- Render a self-contained single-file HTML5 report (zero external assets) from `doc`. -/
def renderHtml (doc : Json) : String :=
  let gvs := groupedViews doc
  let (nConf, nDef, nSus, nSup) := tierCounts gvs
  let ver := htmlEscape (jStr doc "airlean_version" "?")
  let code := jInt doc "exit_code" 0
  let cov := jGet doc "coverage"
  let full := jNat cov "full" 0
  let launches := jNat cov "launches" 0
  let env := jGet doc "environment"
  let gpu := jStr env "gpu" ""
  let macos := jStr env "macos" ""
  let notes := jStrList doc "notes"
  let metaHtml :=
    s!"<div class=\"meta\">AIRLean {ver} &middot; exit code <code>{code}</code>" ++
    (if gpu.isEmpty then "" else s!" &middot; {htmlEscape gpu}") ++
    (if macos.isEmpty then "" else s!" &middot; macOS {htmlEscape macos}") ++ "</div>"
  let cardsHtml := [
    "<div class=\"cards\">",
    htmlCard "Confirmed" (toString nConf) (some "confirmed"),
    htmlCard "Definite" (toString nDef) (some "definite"),
    htmlCard "Suspect" (toString nSus) (some "suspect"),
    htmlCard "Suppressed" (toString nSup),
    htmlCard "Full Coverage" s!"{full}/{launches}",
    "</div>"
  ]
  let notesHtml := if notes.isEmpty then [] else
    ["<h2>Run Notes</h2>"] ++ notes.map fun n => s!"<div class=\"note\">{htmlEscape n}</div>"
  let findingsHtml := ["<h2>Findings</h2>"] ++
    if gvs.isEmpty then ["<p>No findings reported.</p>"]
    else
      ["<table><thead><tr><th>Tier</th><th>Kind</th><th>Kernel</th><th>Location</th><th>Fingerprint</th><th>Message</th><th>Count</th></tr></thead><tbody>"] ++
      (gvs.map fun (v, cnt) =>
        let tierLow := toLowerStr v.tier
        let supTag := v.suppressed.elim "" fun r => s!" <span class=\"meta\">(suppressed: {htmlEscape r})</span>"
        s!"<tr><td><span class=\"badge badge-{htmlEscape tierLow}\">{htmlEscape (toUpperStr tierLow)}</span>{supTag}</td><td><code>{htmlEscape v.kind}</code></td><td><code>{htmlEscape v.kernel}</code></td><td><code>{htmlEscape v.whereStr}</code></td><td><code>{htmlEscape v.fp}</code></td><td>{htmlEscape v.msg}</td><td>{cnt}</td></tr>") ++
      ["</tbody></table>"]
  let naRows := (sortedNotAnalysed cov).map fun (reason, cnt) =>
    s!"<tr><th>Not analysed: <code>{htmlEscape reason}</code></th><td>{htmlEscape cnt.compress}</td></tr>"
  let covHtml := [
    "<h2>Coverage</h2>",
    "<table><thead><tr><th>Metric</th><th>Value</th></tr></thead><tbody>",
    s!"<tr><th>Launches recorded</th><td>{launches}</td></tr>",
    s!"<tr><th>Every threadgroup analysed with exact inputs</th><td>{full}</td></tr>"
  ] ++ naRows ++ ["</tbody></table>"]
  String.intercalate "\n" ([
    "<!DOCTYPE html>", "<html lang=\"en\">", "<head>", "<meta charset=\"utf-8\">",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">",
    s!"<title>AIRLean Report (v{ver}, exit {code})</title>",
    s!"<style>\n{htmlCss}\n</style>", "</head>", "<body>", "<h1>AIRLean Report</h1>", metaHtml
  ] ++ cardsHtml ++ notesHtml ++ findingsHtml ++ covHtml ++ ["</body>", "</html>", ""])

/-! ## Headline Theorems -/

private theorem escapeStr_not_mem (f : Char → List Char) (bad : Char)
    (hf : ∀ c, bad ∉ f c) (s : String) : bad ∉ (escapeStr f s).toList := by
  unfold escapeStr
  rw [String.toList_ofList, List.mem_flatMap]
  rintro ⟨c, _, hc⟩; exact hf c hc

private theorem replaceChar_not_mem (tbl : List (Char × String)) (fb : Char → List Char) (bad : Char)
    (hTbl : ∀ p ∈ tbl, bad ∉ p.2.toList)
    (hFb : ∀ c, (∀ p ∈ tbl, p.1 ≠ c) → bad ∉ fb c) (c : Char) :
    bad ∉ replaceChar tbl fb c := by
  unfold replaceChar
  cases hf : tbl.find? (·.1 == c) with
  | some p => exact hTbl p (List.mem_of_find?_eq_some hf)
  | none =>
    refine hFb c fun p hp heq => ?_
    have := List.find?_eq_none.mp hf p hp
    simp [heq] at this

/-- XML escaping never leaves a raw `<` character in its output. -/
theorem xmlEscape_no_raw_lt (s : String) : '<' ∉ (xmlEscape s).toList :=
  escapeStr_not_mem xmlEscapeChar '<' (replaceChar_not_mem xmlEscTable _ '<' (by decide) fun c hc => by
    have hne : '<' ≠ c := hc ('<', "&lt;") (by decide)
    split <;> first | decide | simp [hne]) s

/-- HTML escaping never leaves a raw `<` character in its output. -/
theorem htmlEscape_no_raw_lt (s : String) : '<' ∉ (htmlEscape s).toList :=
  escapeStr_not_mem htmlEscapeChar '<' (replaceChar_not_mem htmlEscTable _ '<' (by decide) fun c hc => by
    have hne : '<' ≠ c := hc ('<', "&lt;") (by decide)
    simp [hne]) s

/-- `DEFINITE` findings always map to SARIF level `"error"`. -/
theorem sarifLevel_definite_is_error :
    sarifLevel "definite" = "error" ∧ sarifLevel "DEFINITE" = "error" := by
  constructor <;> decide

/-- `CONFIRMED` findings always map to SARIF level `"error"`. -/
theorem sarifLevel_confirmed_is_error :
    sarifLevel "confirmed" = "error" ∧ sarifLevel "CONFIRMED" = "error" := by
  constructor <;> decide

/-- Every rendered SARIF document declares SARIF schema version `"2.1.0"`. -/
theorem sarif_version_210 (doc : Json) :
    (renderSarif doc).getObjVal? "version" = .ok (.str "2.1.0") := rfl

/-- GitHub Actions workflow escaping never leaves a raw newline `\n` in its output. -/
theorem githubEscape_no_newline (s : String) (prop : Bool) :
    '\n' ∉ (githubEscape s prop).toList := by
  cases prop <;>
  exact escapeStr_not_mem _ '\n' (replaceChar_not_mem _ _ '\n' (by decide) fun c hc => by
    have hne : '\n' ≠ c := hc ('\n', "%0A") (by decide)
    simp [hne]) s

end AIRLean.Report.Formats
