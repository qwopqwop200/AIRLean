import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.StopReasons
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Info
import AIRLean.Rec.Recording
import AIRLean.Rec.Sha256
import AIRLean.Hazard.TraceExtract
import AIRLean.Sem.EvalDriver
import AIRLean.Coverage.Rules
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.FindingsCore
import AIRLean.Engine.Sampling
import AIRLean.Report.Formats
import AIRLean.IR.Parse
import AIRLean.IR.Metallib
import AIRLean.Native.MetalHost

/-!
# Pure Lean 4 Native Analysis Pipeline (`AIRLean.Native.Pipeline`)

Direct in-process Lean 4 analysis pipeline replacing the Python orchestration layer for
recording validation, inter-dispatch hazard extraction, Stage B AIR evaluation (`LeanEval.run`),
optional Stage C symbolic search (`LeanEval.symb`), optional Stage A GPU replay via the
standalone `airlean-metal-host` helper (`IO.Process`), coverage rollup (`AIRLean.Coverage`),
canonical SHA-256 finding fingerprinting/grouping/suppression (`AIRLean.Engine.FindingsCore`),
schema-v1 `findings-v1` JSON emission, and multi-format reporting (`AIRLean.Report.Formats`).

**TCB invariant**: 100% pure Lean 4 + standard `IO`/`IO.Process` (zero `sorry`, zero
`partial def`, zero FFI, standard 3 axioms only).
-/

namespace AIRLean.Native.Pipeline

open Lean
open AIRLean.JsonUtil
open AIRLean.Engine.ShardMerge (Tier)
open AIRLean.Engine.FindingsCore
  (EngineFinding SuppressionRule FindingGroup fingerprintFinding applySuppressions
   sortFindings groupFindings)

/-! ## Canonical constants and tier normalization -/

/-- Canonical schema version string for emitted `findings-v1` JSON documents. -/
def findingsV1SchemaVersion : String := "findings-v1"

/-- Normalize a raw tier string into the closed `{confirmed, definite, suspect}` domain. -/
def normalizeTier (s : String) : Tier := Tier.ofString s.trimAscii.toString

/-- Headline theorem: tier normalization is closed over `confirmed | definite | suspect`. -/
theorem pipelineFinding_tier_closed (s : String) :
    normalizeTier s = .confirmed ∨ normalizeTier s = .definite ∨ normalizeTier s = .suspect := by
  cases h : normalizeTier s <;> simp

/-! ## Core pipeline data structures -/

/-- Configuration options for `analyzeRecordingIO`. -/
structure PipelineOpts where
  gpu : Bool := true
  sem : Bool := true
  symbolic : Bool := false
  noHazard : Bool := false
  failOn : List Tier := [.confirmed, .definite]
  format : String := "text"
  kernelFilter : List String := []
  skipKernel : List String := []
  maxPerKernel : Option Nat := none
  maxTgs : Nat := 16
  maxStepsPerThread : Nat := 100000
  seed : Nat := 1
  suppressions : List SuppressionRule := []
  hostBin : Option String := none
  cadical : Option String := none
  requireCoverage : Option (Nat × Nat) := none
  strictComplete : Bool := false
  includeSidecars : Bool := true
  cwd : Option String := none
  deriving Repr, Inhabited

/-- One finding produced by the native Lean pipeline. -/
structure PipelineFinding where
  tier : Tier
  kind : String
  kernel : String
  rule : String := ""
  line : Nat := 0
  src : String := ""
  airAnchor : String := ""
  message : String := ""
  source : String := "sem"
  seq : Option Nat := none
  fingerprint : String := ""
  suppressed : Bool := false
  suppressedReason : String := ""
  owner : String := ""
  group : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Convert a `PipelineFinding` into an `EngineFinding` for canonical fingerprinting & grouping. -/
def PipelineFinding.toEngineFinding (f : PipelineFinding) : EngineFinding :=
  { tier := f.tier, kind := f.kind, kernel := f.kernel, rule := f.rule, line := f.line,
    src := f.src, airAnchor := f.airAnchor, message := f.message, owner := f.owner,
    suppressed := f.suppressed, suppressedReason := f.suppressedReason }

/-- Populate canonical 16-hex SHA-256 fingerprint if empty. -/
def PipelineFinding.withFingerprint (f : PipelineFinding) : PipelineFinding :=
  if !f.fingerprint.isEmpty then f
  else { f with fingerprint := fingerprintFinding f.toEngineFinding }

/-- Serialize `PipelineFinding` to `findings-v1` finding JSON. -/
def PipelineFinding.toJson (f : PipelineFinding) : Json :=
  let fp := if f.fingerprint.isEmpty then fingerprintFinding f.toEngineFinding else f.fingerprint
  Json.mkObj [
    ("tier", .str f.tier.toString), ("kind", .str f.kind), ("kernel", .str f.kernel),
    ("rule", .str f.rule), ("line", .num f.line), ("src", .str f.src),
    ("air_anchor", .str f.airAnchor), ("message", .str f.message), ("source", .str f.source),
    ("seq", jOptNat f.seq), ("fingerprint", .str fp),
    ("suppressed", if f.suppressed then .str f.suppressedReason else .null),
    ("suppressed_bool", .bool f.suppressed),
    ("owner", if f.owner.isEmpty then .null else .str f.owner),
    ("group", .num f.group)
  ]

/-- Coverage rollup matching `AIRLean.Coverage.Claims`. -/
structure PipelineCoverage where
  launches : Nat := 0
  full : Nat := 0
  sampled : Nat := 0
  timeLimited : Nat := 0
  generated : Nat := 0
  represented : Nat := 0
  appleReplayed : Nat := 0
  notAnalysed : List (String × Nat) := []
  appleNotReplayed : List (String × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- Build `PipelineCoverage` from Lean's `AIRLean.Coverage.Claims`. -/
def PipelineCoverage.ofClaims (c : AIRLean.Coverage.Claims) : PipelineCoverage :=
  { launches := c.launches, full := c.full, sampled := c.sampled.length,
    timeLimited := c.timeLimited.length, generated := c.generated,
    represented := c.represented, appleReplayed := c.appleReplayed,
    notAnalysed := c.notAnalysed, appleNotReplayed := c.appleNotReplayed }

/-- Serialize `PipelineCoverage` to `findings-v1` JSON. -/
def PipelineCoverage.toJson (c : PipelineCoverage) : Json :=
  let mapObj (xs : List (String × Nat)) : Json := Json.mkObj (xs.map fun (k, v) => (k, .num v))
  Json.mkObj [
    ("launches", .num c.launches), ("full", .num c.full), ("sampled", .num c.sampled),
    ("time_limited", .num c.timeLimited), ("generated", .num c.generated),
    ("represented", .num c.represented), ("apple_replayed", .num c.appleReplayed),
    ("not_analysed", mapObj c.notAnalysed), ("apple_not_replayed", mapObj c.appleNotReplayed)
  ]

/-- Canonical terminal status of a pipeline run. -/
inductive PipelineStatus where
  | clean | findings | usage | untrusted | toolFailure
  deriving DecidableEq, Repr, Inhabited

/-- Canonical CLI exit code of a `PipelineStatus`: 0 clean, 1 findings, 2 usage, 3 untrusted, 4 tool. -/
def PipelineStatus.toExitCode : PipelineStatus → Nat
  | .clean => 0 | .findings => 1 | .usage => 2 | .untrusted => 3 | .toolFailure => 4

/-- Canonical lowercase wire name of a `PipelineStatus`. -/
def PipelineStatus.toString : PipelineStatus → String
  | .clean => "clean" | .findings => "findings" | .usage => "usage"
  | .untrusted => "untrusted" | .toolFailure => "tool_failure"

instance : ToString PipelineStatus := ⟨PipelineStatus.toString⟩

/-- Complete structured output of a native pipeline run. -/
structure PipelineResult where
  recording : String
  status : PipelineStatus
  exitCode : Nat
  findings : List PipelineFinding
  groups : List FindingGroup := []
  coverage : PipelineCoverage := {}
  toolFailures : List String := []
  untrusted : List String := []
  notes : List String := []
  recordingInfo : Option Json := none
  hazardSummary : Option Json := none
  gpuReplay : Option Json := none
  checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {}
  deriving Inhabited

/-! ## Pure exit-code & status decision rules + formal proofs -/

/-- True iff finding `f` is unsuppressed and its tier is in `failOn`. -/
def findingFailsGate (failOn : List Tier) (f : PipelineFinding) : Bool :=
  !f.suppressed && failOn.contains f.tier

/-- Canonical pipeline status decision (matching frozen `airlean.errors` precedence `1 > 4 > 3 > 0`). -/
def decidePipelineStatus (findings : List PipelineFinding) (failOn : List Tier)
    (toolFailures untrusted : List String) : PipelineStatus :=
  if findings.any (findingFailsGate failOn) then .findings
  else if !toolFailures.isEmpty then .toolFailure
  else if !untrusted.isEmpty then .untrusted
  else .clean

/-- Canonical pipeline exit code decision (`0`, `1`, `3`, or `4`). -/
def decidePipelineExit (findings : List PipelineFinding) (failOn : List Tier)
    (toolFailures untrusted : List String) : Nat :=
  (decidePipelineStatus findings failOn toolFailures untrusted).toExitCode

/-- Sorted `"<stage>=<status>"` labels for every stage in `m` that reported `"incomplete"` or `"not_run"`,
    matching `airlean.errors.incomplete_stages`. -/
def incompleteStageLabels (m : AIRLean.Verdict.StopReasons.ChecksMatrix) : List String :=
  [("inter_dispatch", m.interDispatch), ("stage_a", m.stageA),
   ("stage_b", m.stageB), ("stage_c", m.stageC), ("stage_d", m.stageD)].filterMap fun (name, st) =>
    if st == .incomplete || st == .notRun then some s!"{name}={st.toString}" else none

/-- Headline theorem 1: with no failing findings, any non-empty `toolFailures` exits 4. -/
theorem decidePipelineExit_tool_precedence (findings : List PipelineFinding) (failOn : List Tier)
    (toolFailures untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (htf : toolFailures ≠ []) :
    decidePipelineExit findings failOn toolFailures untrusted = 4 := by
  cases toolFailures with
  | nil => exact absurd rfl htf
  | cons _ _ => simp [decidePipelineExit, decidePipelineStatus, hno, PipelineStatus.toExitCode]

/-- Headline theorem 2: any unsuppressed finding in `failOn` always exits 1 (even with in-run tool failures). -/
theorem decidePipelineExit_findings_precedence (findings : List PipelineFinding)
    (failOn : List Tier) (toolFailures untrusted : List String) {f : PipelineFinding}
    (hmem : f ∈ findings) (hunsup : f.suppressed = false) (htier : failOn.contains f.tier = true) :
    decidePipelineExit findings failOn toolFailures untrusted = 1 := by
  have hany : findings.any (findingFailsGate failOn) = true :=
    List.any_eq_true.mpr ⟨f, hmem, by simp only [findingFailsGate, hunsup, htier]; rfl⟩
  simp [decidePipelineExit, decidePipelineStatus, hany, PipelineStatus.toExitCode]

/-- Headline theorem 3: with no tool failures or failing findings, non-empty `untrusted` exits 3. -/
theorem decidePipelineExit_untrusted (findings : List PipelineFinding) (failOn : List Tier)
    (untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (hu : untrusted ≠ []) :
    decidePipelineExit findings failOn [] untrusted = 3 := by
  cases untrusted with
  | nil => exact absurd rfl hu
  | cons _ _ => simp [decidePipelineExit, decidePipelineStatus, hno, PipelineStatus.toExitCode]

/-- Headline theorem 4: with no tool failures, no failing findings, and no untrusted reasons, exit is 0. -/
theorem decidePipelineExit_clean (findings : List PipelineFinding) (failOn : List Tier)
    (hno : findings.any (findingFailsGate failOn) = false) :
    decidePipelineExit findings failOn [] [] = 0 := by
  simp [decidePipelineExit, decidePipelineStatus, hno, PipelineStatus.toExitCode]

/-! ## Finding rollup, `findings-v1` JSON emission, and formatters -/

private def countTierActive (t : Tier) (fs : List PipelineFinding) : Nat :=
  (fs.filter fun f => !f.suppressed && f.tier == t).length

/-- Apply canonical SHA-256 fingerprinting, non-destructive suppressions, deterministic sorting,
    and deterministic grouping by `(tier, kind, kernel, rule)` via `AIRLean.Engine.FindingsCore`. -/
def finalizeFindings (rules : List SuppressionRule) (fs : List PipelineFinding) :
    List PipelineFinding × List FindingGroup :=
  let fingerprinted := fs.map PipelineFinding.withFingerprint
  let suppressedEng := applySuppressions rules (fingerprinted.map PipelineFinding.toEngineFinding)
  let groups := groupFindings (sortFindings suppressedEng)
  let assigned := (fingerprinted.zip suppressedEng).map fun (pf, ef) =>
    let pf' := { pf with suppressed := ef.suppressed, suppressedReason := ef.suppressedReason }
    let k := AIRLean.Engine.FindingsCore.findingGroupKey pf'.toEngineFinding
    let grp := (groups.findIdx? (·.key == k)).elim 0 (· + 1)
    { pf' with group := grp }
  (assigned, groups)

/-- Emit a schema-valid `findings-v1` JSON document. -/
def PipelineResult.toJson (r : PipelineResult) : Json :=
  Json.mkObj [
    ("schema_version", .str findingsV1SchemaVersion),
    ("schema", .str "airlean-findings"),
    ("recording", .str r.recording),
    ("status", .str r.status.toString),
    ("exit_code", .num r.exitCode),
    ("summary", Json.mkObj [
      ("confirmed", .num (countTierActive .confirmed r.findings)),
      ("definite", .num (countTierActive .definite r.findings)),
      ("suspect", .num (countTierActive .suspect r.findings)),
      ("suppressed", .num (r.findings.filter (·.suppressed)).length),
      ("total", .num r.findings.length),
      ("groups", .num r.groups.length)
    ]),
    ("findings", .arr (r.findings.map PipelineFinding.toJson).toArray),
    ("groups", .arr (r.groups.map FindingGroup.toJson).toArray),
    ("coverage", r.coverage.toJson),
    ("tool_failures", jStrArr r.toolFailures),
    ("untrusted", jStrArr r.untrusted),
    ("notes", jStrArr r.notes),
    ("recording_info", r.recordingInfo.getD .null),
    ("hazard_summary", r.hazardSummary.getD .null),
    ("gpu_replay", r.gpuReplay.getD .null),
    ("checks", r.checks.toJson)
  ]

set_option maxHeartbeats 400000 in
/-- Headline theorem 5: emitted `findings-v1` JSON always carries `"schema_version": "findings-v1"`. -/
theorem findingsV1_schema_version (r : PipelineResult) :
    (r.toJson).getObjVal? "schema_version" = .ok (.str "findings-v1") := by
  unfold PipelineResult.toJson findingsV1SchemaVersion
  rfl

/-- Render a concise human-readable text report for `PipelineResult`. -/
def renderPipelineText (r : PipelineResult) : String :=
  let header :=
    s!"AIRLean Native Pipeline ({r.recording})\n" ++
    s!"Status: {r.status.toString} (exit {r.exitCode})\n" ++
    s!"Coverage: {r.coverage.full}/{r.coverage.launches} full" ++
    (if r.coverage.sampled > 0 then s!", {r.coverage.sampled} sampled" else "") ++
    (if r.coverage.appleReplayed > 0 then s!", {r.coverage.appleReplayed} apple-replayed" else "")
  let findingLines :=
    if r.findings.isEmpty then ["Findings: 0"]
    else s!"Findings: {r.findings.length}" :: r.findings.map fun f =>
      let sup := if f.suppressed then s!" [suppressed: {f.suppressedReason}]" else ""
      let loc := if !f.src.isEmpty then f.src else s!"line {f.line}"
      s!"  [{f.tier.toString.toUpper}] {f.kind} in {f.kernel} ({loc}): {f.message}{sup}"
  let bulletSec (hdr : String) (xs : List String) :=
    if xs.isEmpty then [] else hdr :: xs.map ("  - " ++ ·)
  String.intercalate "\n" ([header] ++ findingLines ++
    bulletSec "Tool failures:" r.toolFailures ++ bulletSec "Untrusted:" r.untrusted) ++ "\n"

/-- Format `PipelineResult` into `text`, `json`, `sarif`, `junit`, `github`, `markdown`, `xcode`,
    `html`, or `suppress` directly via `AIRLean.Report.Formats`. -/
def formatPipelineResult (fmt : String) (r : PipelineResult) (cwd? : Option String := none) : String :=
  let doc := r.toJson
  match fmt.trimAscii.toString.toLower with
  | "json" => doc.pretty ++ "\n"
  | "sarif" => (AIRLean.Report.Formats.renderSarif doc).pretty ++ "\n"
  | "junit" => AIRLean.Report.Formats.renderJunit doc
  | "github" => AIRLean.Report.Formats.renderGithub doc
  | "markdown" | "md" => AIRLean.Report.Formats.renderMarkdown doc
  | "xcode" => AIRLean.Report.Formats.renderXcode doc cwd?
  | "html" => AIRLean.Report.Formats.renderHtml doc
  | "suppress" | "suppress-toml" => AIRLean.Report.Formats.renderSuppressToml doc
  | _ => renderPipelineText r

/-! ## Pure IO helpers (Metal toolchain, metal-host, case synthesis, in-process Stage B/C) -/

/-- Locate the standalone `airlean-metal-host` binary (outside Lean's TCB). -/
def locateMetalHost (explicit? : Option String := none) : IO (Option System.FilePath) :=
  AIRLean.Native.MetalHost.locateMetalHost explicit? [System.FilePath.mk ".build/airlean-metal-host"]

/-- Query `airlean-metal-host --info` via `IO.Process`. -/
def runMetalHostInfo (explicitBin? : Option String := none) : IO (Except String Json) := do
  match ← AIRLean.Native.MetalHost.runHostJson explicitBin? #["--info"] ""
      [System.FilePath.mk ".build/airlean-metal-host"] with
  | .error e => pure (.error e)
  | .ok (j, stderr, exitCode) =>
    if exitCode == 0 then pure (.ok j)
    else
      let err := stderr.trimAscii.toString
      pure (.error (if !err.isEmpty then err else s!"airlean-metal-host exited with code {exitCode}"))

/-- Compile a `.metal` file to LLVM/AIR textual IR (`.ll`) using `xcrun -sdk macosx metal`. -/
def compileMetalToLl (metalPath llOutPath : String) (extraFlags : List String := []) :
    IO (Except String Unit) := do
  try
    let args : Array String :=
      #["-sdk", "macosx", "metal", "-x", "metal", "-S", "-emit-llvm"] ++
      extraFlags.toArray ++ #["-o", llOutPath, "-c", metalPath]
    let out ← IO.Process.output { cmd := "xcrun", args }
    if out.exitCode == 0 then pure (.ok ())
    else
      let err := out.stderr.trimAscii.toString
      pure (.error (if !err.isEmpty then err else s!"xcrun metal exited with status {out.exitCode}"))
  catch e => pure (.error s!"failed to invoke xcrun metal: {e}")

/-- Disassemble a `.metallib` (or its sliced embedded bitcode) to `.ll` via `xcrun` / `llvm-dis`. -/
def disassembleMetallibToLl (metallibPath llOutPath : String) (kernel? : Option String := none) :
    IO (Except String Unit) := do
  try
    let bytes ← IO.FS.readBinFile metallibPath
    match AIRLean.IR.Metallib.parseMetallib bytes with
    | .error e => pure (.error s!"metallib parse failed: {e}")
    | .ok mlib =>
      let fn? : Option AIRLean.IR.Metallib.MetallibFn := match kernel? with
        | some k => mlib.functions.find? (fun f : AIRLean.IR.Metallib.MetallibFn => f.name == k)
        | none => (mlib.functions.find? (fun f : AIRLean.IR.Metallib.MetallibFn => f.kind == .kernel)) <|> mlib.functions.head?
      let some fn := fn? | return .error s!"no matching function in metallib '{metallibPath}'"
      let bcPath := llOutPath ++ ".bc"
      IO.FS.writeBinFile bcPath fn.bitcode
      let tryDis (cmd : String) (args : Array String) : IO (Except String Unit) := do
        try
          let out ← IO.Process.output { cmd, args }
          pure (if out.exitCode == 0 then .ok () else .error out.stderr.trimAscii.toString)
        catch e => pure (.error (toString e))
      let candidates : List (String × Array String) := [
        ("xcrun", #["-sdk", "macosx", "metal-opt", "-S", bcPath, "-o", llOutPath]),
        ("llvm-dis", #["-o", llOutPath, bcPath]),
        ("/opt/homebrew/opt/llvm/bin/llvm-dis", #["-o", llOutPath, bcPath])
      ]
      let mut res : Except String Unit := .error ""
      let mut err2 : String := ""
      for ((cmd, args), idx) in candidates.zipIdx do
        match ← tryDis cmd args with
        | .ok () => res := .ok (); break
        | .error e => if idx == 1 then err2 := e
      if !res.isOk then res := .error s!"unable to disassemble metallib bitcode: {err2}"
      try IO.FS.removeFile bcPath catch _ => pure ()
      pure res
  catch e => pure (.error s!"cannot read metallib '{metallibPath}': {e}")

/-- Produce a textual AIR `.ll` file inside `workDir` from a `.ll`, `.metal`, or `.metallib` path. -/
def extractAirFromPath (inputPath workDir : String) (kernel? : Option String := none)
    (extraFlags : List String := []) : IO (Except String String) := do
  let llPath := (System.FilePath.mk workDir / "kernel.ll").toString
  if inputPath.endsWith ".ll" then
    try
      IO.FS.writeFile llPath (← IO.FS.readFile inputPath)
      pure (.ok llPath)
    catch e => pure (.error s!"cannot read AIR file '{inputPath}': {e}")
  else if inputPath.endsWith ".metallib" then
    (·.map fun _ => llPath) <$> disassembleMetallibToLl inputPath llPath kernel?
  else
    (·.map fun _ => llPath) <$> compileMetalToLl inputPath llPath extraFlags

private def runStageOnCaseDir (act : ExceptT String IO Json) : IO (Except String Json) := do
  let res ← try act.run catch e =>
    pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]).compress)
  match res with
  | .ok j => pure (.ok j)
  | .error raw =>
    pure <| match AIRLean.Verdict.JsonLax.parse raw with
      | .ok j => .ok j | .error _ => .error raw

/-- Run Stage B directly in-process via `LeanEval.run` (zero subprocess, zero JSON-RPC). -/
def runStageBOnCaseDir (caseDir : System.FilePath) : IO (Except String Json) :=
  runStageOnCaseDir (LeanEval.run caseDir false none none)

/-- Run Stage C symbolic search directly in-process via `LeanEval.symb`. -/
def runStageCOnCaseDir (caseDir : System.FilePath) (cadical? : Option String := none) :
    IO (Except String Json) := do
  let cad ← cadical?.getDM LeanEval.cadicalPath
  runStageOnCaseDir (LeanEval.symb caseDir cad false none none)

private def parseDim3List (xs : List Nat) (fallback : Nat × Nat × Nat := (1, 1, 1)) :
    Nat × Nat × Nat :=
  match xs with
  | [x] => (max 1 x, 1, 1)
  | [x, y] => (max 1 x, max 1 y, 1)
  | x :: y :: z :: _ => (max 1 x, max 1 y, max 1 z)
  | [] => fallback

private def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 1 else max 1 ((a + b - 1) / b)

/-- Parse findings emitted by `LeanEval.run` or `LeanEval.symb` into `PipelineFinding` records. -/
def parseEvalFindings (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (source : String := "sem") : List PipelineFinding :=
  let fromFindingsArr := (jArr evalJson "findings").map fun fj =>
    let kind := jStr fj "kind" "unknown"
    let pf : PipelineFinding := {
      tier := normalizeTier (jStr fj "tier" "definite"), kind,
      kernel := (jStrNE? fj "kernel").getD defaultKernel,
      rule := jStr fj "rule", line := jNat fj "line" 0, src := jStr fj "src",
      airAnchor := jStr fj "air_anchor",
      message := (jStrNE? fj "message").getD (jStr fj "detail" kind),
      source, seq := seq?
    }
    pf.withFingerprint
  if !fromFindingsArr.isEmpty then fromFindingsArr
  else match jGet? evalJson "fault" with
    | some faultObj =>
      let kind := jStr faultObj "kind"
      if kind.isEmpty then []
      else [{ tier := .definite, kind, kernel := defaultKernel, line := jNat faultObj "line" 0,
              message := jStr evalJson "reason" kind, source, seq := seq? : PipelineFinding }.withFingerprint]
    | none => []

private def mkAllocJson (allocId idx space sz : Nat) (kind fname : String)
    (generated : Array Json := #[]) : Json :=
  Json.mkObj [
    ("id", .num allocId), ("name", .str s!"{kind}({idx})"), ("kind", .str kind),
    ("space", .num space), ("size", .num sz), ("file", .str fname),
    ("generated", .arr generated), ("stale", .arr #[])
  ]

private def mkBindingJson (idx allocId offset : Nat) (kind : String) : Json :=
  Json.mkObj [("index", .num idx), ("kind", .str kind), ("alloc", .num allocId), ("offset", .num offset)]

private def mkNilBindingJson (idx : Nat) : Json :=
  Json.mkObj [("index", .num idx), ("kind", .str "nil")]

private def prepareCaseAir (workDir llPath : String) :
    IO (Except String (System.FilePath × AIRLean.IR.Module)) := do
  let dir : System.FilePath := workDir
  IO.FS.createDirAll dir
  let airBytes ← IO.FS.readBinFile llPath
  let localLl := dir / "kernel.ll"
  if (System.FilePath.mk llPath).toString != localLl.toString then
    IO.FS.writeBinFile localLl airBytes
  match AIRLean.IR.Parse.parseModule airBytes with
  | .ok m => pure (.ok (dir, m))
  | .error e => pure (.error s!"AIR parse error at line {e.line}: {e.msg}")

private def writeCaseJson (dir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel dispatchKind : String) (grid tg tpg : Nat × Nat × Nat)
    (maxTgs seed maxSteps : Nat) (allocs bindings : Array Json) : IO Unit := do
  let sampled := AIRLean.Engine.Sampling.sampleTgs
    { x := grid.1, y := grid.2.1, z := grid.2.2 } { x := tg.1, y := tg.2.1, z := tg.2.2 } maxTgs
  let tgJson : Array Json := sampled.toArray.map fun d => Json.arr #[.num d.x, .num d.y, .num d.z]
  let d3 (t : Nat × Nat × Nat) : Json := Json.arr #[.num t.1, .num t.2.1, .num t.2.2]
  let caseObj := Json.mkObj [
    ("format", .num 1), ("air", .str "kernel.ll"), ("kernel", .str kernel),
    ("dispatch", .str dispatchKind), ("grid", d3 grid), ("threadgroup_size", d3 tg),
    ("threadgroups_per_grid", d3 tpg), ("threadgroups", .arr tgJson),
    ("tg_threads", .num (if sampled.length >= 2 then 4 else 1)),
    ("seed", .num seed), ("max_steps_per_thread", .num maxSteps),
    ("options", Json.mkObj [("ftz", .bool (mod.compileOptions.contains "air.compile.denorms_disable"))]),
    ("function_constants", Json.mkObj []), ("threadgroup_memory", Json.mkObj []),
    ("allocs", .arr allocs), ("bindings", .arr bindings), ("findings_only", .bool true)
  ]
  IO.FS.writeFile (dir / "case.json") caseObj.compress

/-- Build a self-contained `case.json` directory for a standalone kernel `.ll` file with zero-initialized
    buffers for every buffer argument of `kernel`. -/
def buildSyntheticCaseDir (workDir llPath kernel : String)
    (grid tg : List Nat) (bufSizes : List Nat := [])
    (maxTgs : Nat := 16) (maxSteps : Nat := 100000) (seed : Nat := 1) :
    IO (Except String System.FilePath) := do
  try
    let (dir, mod) ← match ← prepareCaseAir workDir llPath with
      | .ok p => pure p | .error e => return .error e
    let some ki := mod.kernels.find? (·.name == kernel)
      | return .error s!"kernel '{kernel}' not found in AIR module"
    let (gx, gy, gz) := parseDim3List grid (16, 1, 1)
    let (tx, ty, tz) := parseDim3List tg (min gx 16, 1, 1)
    let mut allocs : Array Json := #[]
    let mut bindings : Array Json := #[]
    let mut allocId : Nat := 0
    for ka in ki.args do
      if ka.kind == .buffer && !ka.unused then
        let idx := ka.location.getD allocId
        let sz := (bufSizes[allocId]?).getD (max 64 (gx * gy * gz * 4))
        let fname := s!"a{allocId}.bin"
        IO.FS.writeBinFile (dir / fname) (ByteArray.mk (Array.replicate sz 0))
        allocs := allocs.push (mkAllocJson allocId idx 1 sz "buffer" fname)
        bindings := bindings.push (mkBindingJson idx allocId 0 "buffer")
        allocId := allocId + 1
    writeCaseJson dir mod kernel "threads" (gx, gy, gz) (tx, ty, tz)
      (ceilDiv gx tx, ceilDiv gy ty, ceilDiv gz tz) maxTgs seed maxSteps allocs bindings
    pure (.ok dir)
  catch e => pure (.error s!"failed to build case directory: {e}")

/-! ## Recording analysis pipeline (`analyzeRecordingIO`) -/

private def readOptionalFile (path : String) : IO (Option String) := do
  let fp : System.FilePath := path
  if ← fp.pathExists then try some <$> IO.FS.readFile fp catch _ => pure none
  else pure none

private def kernelMatchesFilter (opts : PipelineOpts) (kernel : String) : Bool :=
  let incPats := opts.kernelFilter.filter (!·.isEmpty)
  let skipPats := opts.skipKernel.filter (!·.isEmpty)
  (incPats.isEmpty || incPats.any (AIRLean.Rec.Info.matchKernelPattern · kernel)) &&
  !skipPats.any (AIRLean.Rec.Info.matchKernelPattern · kernel)

private def hazardTierToTier (t : AIRLean.HazardRules.Tier) : Tier :=
  Tier.ofString (AIRLean.Hazard.TraceExtract.tierStr t)

private def launchViolationToFinding (v : AIRLean.Hazard.TraceExtract.LaunchViolation) :
    PipelineFinding :=
  ({ tier := hazardTierToTier v.tier, kind := "launch-limit", kernel := v.kernel, rule := v.rule,
     message := s!"{v.what}: observed {v.observed} exceeds limit {v.limit}",
     source := "launch", seq := some v.seq : PipelineFinding }).withFingerprint

private def gpuErrorToFinding (r : AIRLean.Hazard.TraceExtract.GpuErrorRecord) : PipelineFinding :=
  ({ tier := hazardTierToTier r.classification.tier, kind := "gpu-error", kernel := r.kernel,
     rule := r.classification.errorClass,
     message := if r.error.isEmpty then r.classification.errorClass else r.error,
     source := "hazard" : PipelineFinding }).withFingerprint

private def buildRecordedCaseDir (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch)
    (workDir llPath : String) (opts : PipelineOpts) : IO (Except String System.FilePath) := do
  try
    let (dir, mod) ← match ← prepareCaseAir workDir llPath with
      | .ok p => pure p | .error e => return .error e
    let (gx, gy, gz) := parseDim3List d.grid.toList (1, 1, 1)
    let (tx, ty, tz) := parseDim3List d.tpt.toList (1, 1, 1)
    let tpg := parseDim3List d.threadgroupsPerGrid.toList (ceilDiv gx tx, ceilDiv gy ty, ceilDiv gz tz)
    let writeAlloc (idx space offset : Nat) (kind : String) (bs : ByteArray)
        (gen : Array Json) (st : Array Json × Array Json × Nat × List Nat) :
        IO (Array Json × Array Json × Nat × List Nat) := do
      let (curA, curB, curId, seen) := st
      let fname := s!"a{curId}.bin"
      IO.FS.writeBinFile (dir / fname) bs
      pure (curA.push (mkAllocJson curId idx space bs.size kind fname gen),
            curB.push (mkBindingJson idx curId offset kind), curId + 1, idx :: seen)
    let materializeBuffer (idx : Nat) (b : AIRLean.Rec.Binding) (space : Nat)
        (st : Array Json × Array Json × Nat × List Nat) : IO (Array Json × Array Json × Nat × List Nat) := do
      let (rawBytes, wasReadOk) ← match b.data with
        | some src => try pure (← rec.bytes src, true)
          catch _ => pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
        | none => pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
      let sz := max b.length rawBytes.size
      let padded := if rawBytes.size < sz then rawBytes ++ ByteArray.mk (Array.replicate (sz - rawBytes.size) 0) else rawBytes
      let gen : Array Json :=
        if wasReadOk && b.valid then
          if rawBytes.size < sz then #[Json.arr #[.num rawBytes.size, .num sz]] else #[]
        else if sz > 0 then #[Json.arr #[.num 0, .num sz]] else #[]
      writeAlloc idx space b.offset "buffer" padded gen st
    let mut st : Array Json × Array Json × Nat × List Nat := (#[], #[], 0, [])
    match mod.kernels.find? (·.name == d.kernel) with
    | some ki =>
      for ka in ki.args do
        if ka.kind != .buffer then continue
        let idx := ka.location.getD 0
        if st.2.2.2.contains idx then continue
        let idxInt : Int := Int.ofNat idx
        match d.buffers.find? (·.index == idxInt) with
        | some b => st ← materializeBuffer idx b (ka.addressSpace.getD 1) st
        | none => match d.bytesArgs.find? (·.1 == idxInt) with
          | some (_, bs) => st ← writeAlloc idx (ka.addressSpace.getD 2) 0 "bytes" bs #[] st
          | none => if d.nilBuffers.contains idxInt then
              st := (st.1, st.2.1.push (mkNilBindingJson idx), st.2.2.1, idx :: st.2.2.2)
    | none =>
      for b in d.buffers do
        if b.index >= 0 && !st.2.2.2.contains b.index.toNat then st ← materializeBuffer b.index.toNat b 1 st
      for (bi, bs) in d.bytesArgs do
        if bi >= 0 && !st.2.2.2.contains bi.toNat then st ← writeAlloc bi.toNat 2 0 "bytes" bs #[] st
      for ni in d.nilBuffers do
        if ni >= 0 && !st.2.2.2.contains ni.toNat then
          st := (st.1, st.2.1.push (mkNilBindingJson ni.toNat), st.2.2.1, ni.toNat :: st.2.2.2)
    writeCaseJson dir mod d.kernel d.dispatchKind (gx, gy, gz) (tx, ty, tz) tpg
      opts.maxTgs opts.seed opts.maxStepsPerThread st.1 st.2.1
    pure (.ok dir)
  catch e => pure (.error s!"failed to materialize recorded case: {e}")

private def analyzeSingleDispatchIO (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch)
    (llRes : Except String String) (workDir : String) (opts : PipelineOpts)
    (totalTgs : Nat) (allExact : Bool) :
    IO (Array PipelineFinding × AIRLean.Coverage.Fact × Array String) := do
  let mut findings : Array PipelineFinding := #[]
  let mut notes : Array String := #[]
  let mkFact (how unsup err : String) (ll : Bool) (run : Nat) : AIRLean.Coverage.Fact :=
    { sel := .chosen, skipped := !allExact, replay := none,
      rep := some { how, unsupported := unsup, error := err, ll, own := true,
                    run, total := totalTgs, timeLimited := false, exact := allExact } }
  let fact ← match llRes with
    | .error e => pure (mkFact "compile" "" e false 0)
    | .ok llPath =>
      match ← buildRecordedCaseDir rec d workDir llPath opts with
      | .error e => pure (mkFact "case" "" e true 0)
      | .ok caseDir =>
        match ← runStageBOnCaseDir caseDir with
        | .error e => pure (mkFact "stageb" "" e true 0)
        | .ok evJson =>
          let statusStr := jStr evJson "status"
          let stageBFindings := parseEvalFindings evJson d.kernel (some d.seq) "sem"
          findings := findings ++ stageBFindings.toArray
          let runTgs := (jArr? evJson "threadgroups").elim
            (if statusStr == "ok" then min totalTgs opts.maxTgs else 0) (·.length)
          let unsup := if statusStr == "unsupported" && stageBFindings.isEmpty then jStr evJson "reason" "unsupported" else ""
          let errStr := if statusStr == "error" then jStr evJson "reason" "error" else ""
          if opts.symbolic then
            match ← runStageCOnCaseDir caseDir opts.cadical with
            | .ok symJson => findings := findings ++ (parseEvalFindings symJson d.kernel (some d.seq) "symb").toArray
            | .error e => notes := notes.push s!"symbolic check skipped for {d.kernel}: {e}"
          pure (mkFact "stageb" unsup errStr true runTgs)
  try IO.FS.removeDirAll workDir catch _ => pure ()
  pure (findings, fact, notes)

/-- Direct in-process Lean 4 recording analysis pipeline. -/
def analyzeRecordingIO (recPath : String) (opts : PipelineOpts := {}) :
    IO (Except String PipelineResult) := do
  let text ← try IO.FS.readFile recPath catch e => return .error s!"cannot read recording '{recPath}': {e}"
  let metaText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".meta.jsonl") else pure none
  let eventsText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".events.jsonl") else pure none
  let valRep := AIRLean.Rec.Validate.validateJsonl text .dispatch
  let recInfo := AIRLean.Rec.Info.computeInfoFromJsonl text metaText? eventsText?
  let mut toolFailures : Array String := #[]
  let mut untrusted : Array String := #[]
  let mut notes : Array String := #[]
  let mut rawFindings : Array PipelineFinding := #[]
  let mut hazardSummary? : Option Json := none
  if !valRep.isValid then
    for iss in valRep.errors.take 10 do
      toolFailures := toolFailures.push s!"recording validation line {iss.line}: {iss.message}"
  if !valRep.gaps.isEmpty then
    notes := notes.push s!"recording has {valRep.gaps.length} sequence gap(s)"
  if !opts.noHazard then
    if let some evTxt := eventsText? then
      match AIRLean.Hazard.TraceExtract.parseTraceJsonl evTxt with
      | .error e => notes := notes.push s!"events trace parse warning: {e}"
      | .ok trace =>
        let launchViols := AIRLean.Hazard.TraceExtract.extractLaunchViolations trace
        let gpuErrs := AIRLean.Hazard.TraceExtract.extractGpuErrors trace
        let remObs := AIRLean.Hazard.TraceExtract.extractRemanence trace
        let ringObs := AIRLean.Hazard.TraceExtract.extractFrameRing trace trace.frameSlots
        let assumptions := AIRLean.Hazard.TraceExtract.buildHazardAssumptions trace
        rawFindings := rawFindings ++ (launchViols.map launchViolationToFinding).toArray ++
          (gpuErrs.map gpuErrorToFinding).toArray
        hazardSummary? := some (Json.mkObj [
          ("launch_violations", .num launchViols.length), ("gpu_errors", .num gpuErrs.length),
          ("remanence_obligations", .num remObs.length), ("frame_ring_obligations", .num ringObs.length),
          ("assumptions", AIRLean.Hazard.TraceExtract.hazardAssumptionsToJson assumptions)
        ])
  let mut covFacts : Array AIRLean.Coverage.Fact := #[]
  let mut perKernelSeen : Std.HashMap String Nat := {}
  let runTmpDir ← IO.FS.createTempDir
  let cacheDir := (runTmpDir / "aircache").toString
  let mut airCache : Std.HashMap String (Except String String) := {}
  let recOpenRes : Except String AIRLean.Rec.Recording ←
    try Except.ok <$> AIRLean.Rec.Recording.open recPath catch e => pure (.error (toString e))
  match recOpenRes with
  | .error e => toolFailures := toolFailures.push s!"recording reader failed: {e}"
  | .ok rec =>
    let dispatches ← try rec.forDispatches #[] fun acc _ _ d => pure (acc.push d)
      catch e => toolFailures := toolFailures.push s!"failed iterating dispatches: {e}"; pure #[]
    let mut workItems : Array (Nat × AIRLean.Rec.Dispatch × Except String String × String × Nat × Bool) := #[]
    for d in dispatches do
      if !opts.noHazard then
        let grid3 := parseDim3List d.grid.toList (1, 1, 1)
        let tpt3 := parseDim3List d.tpt.toList (1, 1, 1)
        let directViols := AIRLean.Hazard.TraceExtract.checkLaunchLimits {
          kernel := d.kernel, seq := d.seq, tpt := tpt3, grid := grid3, dispatchKind := d.dispatchKind
        }
        rawFindings := rawFindings ++ (directViols.map launchViolationToFinding).toArray
      let seenCount := perKernelSeen.getD d.kernel 0
      if !kernelMatchesFilter opts d.kernel || !(opts.maxPerKernel.elim true (seenCount < ·)) then
        covFacts := covFacts.push { sel := .filtered, rep := none, skipped := false, replay := none }
        continue
      perKernelSeen := perKernelSeen.insert d.kernel (seenCount + 1)
      let (tpgX, tpgY, tpgZ) := parseDim3List d.threadgroupsPerGrid.toList (1, 1, 1)
      let totalTgs := max 1 (tpgX * tpgY * tpgZ)
      let allExact := d.buffers.all (·.valid)
      if !opts.sem then
        covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
        continue
      let getOrBuildAir (key : String) (build : String → IO (Except String String))
          (cache : Std.HashMap String (Except String String)) :
          IO (Except String String × Std.HashMap String (Except String String)) := do
        match cache[key]? with
        | some cached => pure (cached, cache)
        | none =>
          let itemDir := s!"{cacheDir}/k{cache.size}"
          try IO.FS.createDirAll itemDir catch _ => pure ()
          let res ← build itemDir
          pure (res, cache.insert key res)
      let (llRes, airCache') ← match d.source, d.libraryPath with
        | some srcTxt, _ =>
          getOrBuildAir ("src:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash srcTxt.toUTF8))
            (fun itemDir => do
              let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
              IO.FS.writeFile mp srcTxt; (·.map fun _ => lp) <$> compileMetalToLl mp lp) airCache
        | none, some libPath =>
          getOrBuildAir s!"lib:{libPath}:{d.kernel}" (fun itemDir => extractAirFromPath libPath itemDir (some d.kernel)) airCache
        | none, none => pure (.error "no source or library path recorded", airCache)
      airCache := airCache'
      let factIdx := covFacts.size
      covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
      workItems := workItems.push (factIdx, d, llRes, (runTmpDir / s!"pipe-{factIdx}-{d.seq}").toString, totalTgs, allExact)
    if h1 : workItems.size == 1 then
      let (factIdx, d, llRes, workDir, totalTgs, allExact) := workItems[0]'(by have := beq_iff_eq.mp h1; omega)
      let (fs, fact, ns) ← analyzeSingleDispatchIO rec d llRes workDir opts totalTgs allExact
      covFacts := covFacts.set! factIdx fact; rawFindings := rawFindings ++ fs; notes := notes ++ ns
    else if workItems.size > 1 then
      let mut start : Nat := 0
      while start < workItems.size do
        let stop := min workItems.size (start + 4)
        let mut tasks : Array (Nat × Task (Except IO.Error (Array PipelineFinding × AIRLean.Coverage.Fact × Array String))) := #[]
        for idx in [start:stop] do
          if hIdx : idx < workItems.size then
            let (factIdx, d, llRes, workDir, totalTgs, allExact) := workItems[idx]
            let t ← IO.asTask (prio := .dedicated) (analyzeSingleDispatchIO rec d llRes workDir opts totalTgs allExact)
            tasks := tasks.push (factIdx, t)
        for (factIdx, t) in tasks do
          match t.get with
          | .ok (fs, fact, ns) =>
            covFacts := covFacts.set! factIdx fact; rawFindings := rawFindings ++ fs; notes := notes ++ ns
          | .error e => toolFailures := toolFailures.push s!"parallel dispatch task failed: {e}"
        start := stop
  try IO.FS.removeDirAll runTmpDir catch _ => pure ()
  let noGpuEnv ← IO.getEnv "AIRLEAN_NO_GPU"
  let gpuReplay? : Option Json ←
    if opts.gpu && noGpuEnv != some "1" then
      match ← runMetalHostInfo opts.hostBin with
      | .ok j => pure (some j)
      | .error msg => notes := notes.push s!"GPU stage unavailable: {msg}"; pure none
    else pure none
  let claims := AIRLean.Coverage.claims opts.sem covFacts.toList
  let coverage := PipelineCoverage.ofClaims claims
  if coverage.launches > 0 && claims.nothing then untrusted := untrusted.push "no launches analysed"
  if let some (num, den) := opts.requireCoverage then
    if AIRLean.Coverage.below coverage.full coverage.launches num den then
      untrusted := untrusted.push s!"coverage {coverage.full}/{coverage.launches} below required {num}/{den}"
  let (finalFindings, groups) := finalizeFindings opts.suppressions rawFindings.toList
  let hasActiveFor (srcPred : String → Bool) : Bool :=
    finalFindings.any fun f => srcPred f.source && findingFailsGate opts.failOn f
  let covIncomplete := coverage.sampled > 0 || coverage.timeLimited > 0 ||
    !coverage.notAnalysed.isEmpty || coverage.full < coverage.launches
  let stageEvalStatus (enabled : Bool) (src : String) (extraIncomplete : Bool := false) :
      AIRLean.Verdict.StopReasons.CheckStatus :=
    if !enabled then .notRequested
    else if hasActiveFor (· == src) then .failed
    else if coverage.launches == 0 || claims.nothing then .notRun
    else if extraIncomplete || covIncomplete then .incomplete
    else .passed
  let checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {
    stageA := if !opts.gpu then .notRequested else if hasActiveFor (· == "gpu") then .failed
      else if gpuReplay?.isSome then .passed else .notRun,
    stageB := stageEvalStatus opts.sem "sem",
    stageC := stageEvalStatus opts.symbolic "symb" (notes.any (·.startsWith "symbolic check skipped")),
    stageD := .notRequested,
    interDispatch := if opts.noHazard then .notRequested
      else if hasActiveFor (fun s => s == "launch" || s == "hazard") then .failed else .passed
  }
  if opts.strictComplete then
    for lbl in incompleteStageLabels checks do untrusted := untrusted.push s!"strict-complete: {lbl}"
  let toolFailuresL := toolFailures.toList
  let untrustedL := untrusted.toList
  pure (.ok {
    recording := recPath,
    status := decidePipelineStatus finalFindings opts.failOn toolFailuresL untrustedL,
    exitCode := decidePipelineExit finalFindings opts.failOn toolFailuresL untrustedL,
    findings := finalFindings, groups, coverage, toolFailures := toolFailuresL,
    untrusted := untrustedL, notes := notes.toList,
    recordingInfo := some recInfo.toJson, hazardSummary := hazardSummary?,
    gpuReplay := gpuReplay?, checks
  })

end AIRLean.Native.Pipeline
