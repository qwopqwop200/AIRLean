import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.StopReasons
import AIRLean.Rec.Validate
import AIRLean.Rec.Info
import AIRLean.Rec.Recording
import AIRLean.Rec.Sha256
import AIRLean.Hazard.TraceExtract
import AIRLean.Hazard.HazardRules
import AIRLean.Sem.EvalDriver
import AIRLean.Coverage.Rules
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.FindingsCore
import AIRLean.Engine.Sampling
import AIRLean.Report.Formats
import AIRLean.IR.Parse
import AIRLean.IR.Metallib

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

## Headline theorems
* `decidePipelineExit_tool_precedence`
* `decidePipelineExit_findings_precedence`
* `decidePipelineExit_untrusted`
* `decidePipelineExit_clean`
* `findingsV1_schema_version`
* `pipelineFinding_tier_closed`
-/

namespace AIRLean.Native.Pipeline

open Lean
open AIRLean.Engine.ShardMerge (Tier)
open AIRLean.Engine.FindingsCore
  (EngineFinding SuppressionRule FindingGroup fingerprintFinding applySuppressions
   sortFindings groupFindings)

/-! ## Canonical constants and tier normalization -/

/-- Canonical schema version string for emitted `findings-v1` JSON documents. -/
def findingsV1SchemaVersion : String := "findings-v1"

/-- Normalize a raw tier string into the closed `{confirmed, definite, suspect}` domain. -/
def normalizeTier (s : String) : Tier :=
  match s.trimAscii.toString.toLower with
  | "confirmed" => .confirmed
  | "definite" => .definite
  | _ => .suspect

/-- Headline theorem: tier normalization is closed over `confirmed | definite | suspect`. -/
theorem pipelineFinding_tier_closed (s : String) :
    normalizeTier s = .confirmed ∨ normalizeTier s = .definite ∨ normalizeTier s = .suspect := by
  cases h : normalizeTier s with
  | confirmed => exact Or.inl rfl
  | definite => exact Or.inr (Or.inl rfl)
  | suspect => exact Or.inr (Or.inr rfl)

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
  { tier := f.tier
    kind := f.kind
    kernel := f.kernel
    rule := f.rule
    line := f.line
    src := f.src
    airAnchor := f.airAnchor
    message := f.message
    owner := f.owner
    suppressed := f.suppressed
    suppressedReason := f.suppressedReason }

/-- Populate canonical 16-hex SHA-256 fingerprint if empty. -/
def PipelineFinding.withFingerprint (f : PipelineFinding) : PipelineFinding :=
  if !f.fingerprint.isEmpty then f
  else { f with fingerprint := fingerprintFinding f.toEngineFinding }

/-- Serialize `PipelineFinding` to `findings-v1` finding JSON. -/
def PipelineFinding.toJson (f : PipelineFinding) : Json :=
  let fp := if f.fingerprint.isEmpty then fingerprintFinding f.toEngineFinding else f.fingerprint
  let supField : Json := if f.suppressed then .str f.suppressedReason else .null
  let seqField : Json := match f.seq with | some n => .num n | none => .null
  Json.mkObj [
    ("tier", .str f.tier.toString),
    ("kind", .str f.kind),
    ("kernel", .str f.kernel),
    ("rule", .str f.rule),
    ("line", .num f.line),
    ("src", .str f.src),
    ("air_anchor", .str f.airAnchor),
    ("message", .str f.message),
    ("source", .str f.source),
    ("seq", seqField),
    ("fingerprint", .str fp),
    ("suppressed", supField),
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
  { launches := c.launches
    full := c.full
    sampled := c.sampled.length
    timeLimited := c.timeLimited.length
    generated := c.generated
    represented := c.represented
    appleReplayed := c.appleReplayed
    notAnalysed := c.notAnalysed
    appleNotReplayed := c.appleNotReplayed }

/-- Serialize `PipelineCoverage` to `findings-v1` JSON. -/
def PipelineCoverage.toJson (c : PipelineCoverage) : Json :=
  let mapObj (xs : List (String × Nat)) : Json :=
    Json.mkObj (xs.map fun (k, v) => (k, .num v))
  Json.mkObj [
    ("launches", .num c.launches),
    ("full", .num c.full),
    ("sampled", .num c.sampled),
    ("time_limited", .num c.timeLimited),
    ("generated", .num c.generated),
    ("represented", .num c.represented),
    ("apple_replayed", .num c.appleReplayed),
    ("not_analysed", mapObj c.notAnalysed),
    ("apple_not_replayed", mapObj c.appleNotReplayed)
  ]

/-- Canonical terminal status of a pipeline run. -/
inductive PipelineStatus where
  | clean
  | findings
  | usage
  | untrusted
  | toolFailure
  deriving DecidableEq, Repr, Inhabited

/-- Canonical CLI exit code of a `PipelineStatus`: 0 clean, 1 findings, 2 usage, 3 untrusted, 4 tool. -/
def PipelineStatus.toExitCode : PipelineStatus → Nat
  | .clean => 0
  | .findings => 1
  | .usage => 2
  | .untrusted => 3
  | .toolFailure => 4

/-- Canonical lowercase wire name of a `PipelineStatus`. -/
def PipelineStatus.toString : PipelineStatus → String
  | .clean => "clean"
  | .findings => "findings"
  | .usage => "usage"
  | .untrusted => "untrusted"
  | .toolFailure => "tool_failure"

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

/-- Canonical pipeline status decision (matching frozen `airlean.errors` precedence `1 > 4 > 3 > 0`):
    1. Any unsuppressed finding matching `failOn` → `.findings` (exit 1)
    2. Else any non-fatal in-run tool failure → `.toolFailure` (exit 4)
    3. Else any untrusted condition → `.untrusted` (exit 3)
    4. Else → `.clean` (exit 0). -/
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
  let entries : List (String × AIRLean.Verdict.StopReasons.CheckStatus) := [
    ("inter_dispatch", m.interDispatch),
    ("stage_a", m.stageA),
    ("stage_b", m.stageB),
    ("stage_c", m.stageC),
    ("stage_d", m.stageD)
  ]
  entries.filterMap fun (name, st) =>
    if st == .incomplete || st == .notRun then some s!"{name}={st.toString}" else none

/-- Headline theorem 1: with no failing findings, any non-empty `toolFailures` exits 4. -/
theorem decidePipelineExit_tool_precedence (findings : List PipelineFinding) (failOn : List Tier)
    (toolFailures untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (htf : toolFailures ≠ []) :
    decidePipelineExit findings failOn toolFailures untrusted = 4 := by
  unfold decidePipelineExit decidePipelineStatus
  cases toolFailures with
  | nil => exact absurd rfl htf
  | cons _ _ => simp [hno, PipelineStatus.toExitCode]

/-- Headline theorem 2: any unsuppressed finding in `failOn` always exits 1 (even with in-run tool failures). -/
theorem decidePipelineExit_findings_precedence (findings : List PipelineFinding)
    (failOn : List Tier) (toolFailures untrusted : List String) {f : PipelineFinding}
    (hmem : f ∈ findings) (hunsup : f.suppressed = false) (htier : failOn.contains f.tier = true) :
    decidePipelineExit findings failOn toolFailures untrusted = 1 := by
  unfold decidePipelineExit decidePipelineStatus
  have hany : findings.any (findingFailsGate failOn) = true := by
    rw [List.any_eq_true]
    refine ⟨f, hmem, ?_⟩
    rw [findingFailsGate, hunsup, htier]
    rfl
  simp [hany, PipelineStatus.toExitCode]

/-- Headline theorem 3: with no tool failures or failing findings, non-empty `untrusted` exits 3. -/
theorem decidePipelineExit_untrusted (findings : List PipelineFinding) (failOn : List Tier)
    (untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (hu : untrusted ≠ []) :
    decidePipelineExit findings failOn [] untrusted = 3 := by
  unfold decidePipelineExit decidePipelineStatus
  cases untrusted with
  | nil => exact absurd rfl hu
  | cons _ _ => simp [hno, PipelineStatus.toExitCode]

/-- Headline theorem 4: with no tool failures, no failing findings, and no untrusted reasons, exit is 0. -/
theorem decidePipelineExit_clean (findings : List PipelineFinding) (failOn : List Tier)
    (hno : findings.any (findingFailsGate failOn) = false) :
    decidePipelineExit findings failOn [] [] = 0 := by
  unfold decidePipelineExit decidePipelineStatus
  simp [hno, PipelineStatus.toExitCode]

/-! ## Finding rollup, `findings-v1` JSON emission, and formatters -/

private def countTierActive (t : Tier) (fs : List PipelineFinding) : Nat :=
  (fs.filter fun f => !f.suppressed && f.tier == t).length

private def countSuppressed (fs : List PipelineFinding) : Nat :=
  (fs.filter (·.suppressed)).length

/-- Apply canonical SHA-256 fingerprinting, non-destructive suppressions, deterministic sorting,
    and deterministic grouping by `(tier, kind, kernel, rule)` via `AIRLean.Engine.FindingsCore`. -/
def finalizeFindings (rules : List SuppressionRule) (fs : List PipelineFinding) :
    List PipelineFinding × List FindingGroup :=
  let fingerprinted := fs.map PipelineFinding.withFingerprint
  let engineFs := fingerprinted.map PipelineFinding.toEngineFinding
  let suppressedEng := applySuppressions rules engineFs
  let merged := (fingerprinted.zip suppressedEng).map fun (pf, ef) =>
    { pf with
      suppressed := ef.suppressed
      suppressedReason := ef.suppressedReason }
  let sortedEng := sortFindings suppressedEng
  let groups := groupFindings sortedEng
  let groupIndexOf (pf : PipelineFinding) : Nat :=
    let k := AIRLean.Engine.FindingsCore.findingGroupKey pf.toEngineFinding
    match groups.findIdx? (fun g => g.key == k) with
    | some idx => idx + 1
    | none => 0
  let assigned := merged.map fun pf => { pf with group := groupIndexOf pf }
  (assigned, groups)

/-- Emit a schema-valid `findings-v1` JSON document. -/
def PipelineResult.toJson (r : PipelineResult) : Json :=
  let activeConfirmed := countTierActive .confirmed r.findings
  let activeDefinite := countTierActive .definite r.findings
  let activeSuspect := countTierActive .suspect r.findings
  let supCount := countSuppressed r.findings
  Json.mkObj [
    ("schema_version", .str findingsV1SchemaVersion),
    ("schema", .str "airlean-findings"),
    ("recording", .str r.recording),
    ("status", .str r.status.toString),
    ("exit_code", .num r.exitCode),
    ("summary", Json.mkObj [
      ("confirmed", .num activeConfirmed),
      ("definite", .num activeDefinite),
      ("suspect", .num activeSuspect),
      ("suppressed", .num supCount),
      ("total", .num r.findings.length),
      ("groups", .num r.groups.length)
    ]),
    ("findings", .arr (r.findings.map PipelineFinding.toJson).toArray),
    ("groups", .arr (r.groups.map FindingGroup.toJson).toArray),
    ("coverage", r.coverage.toJson),
    ("tool_failures", .arr (r.toolFailures.map .str).toArray),
    ("untrusted", .arr (r.untrusted.map .str).toArray),
    ("notes", .arr (r.notes.map .str).toArray),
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
    if r.findings.isEmpty then
      ["Findings: 0"]
    else
      s!"Findings: {r.findings.length}" ::
      r.findings.map fun f =>
        let sup := if f.suppressed then s!" [suppressed: {f.suppressedReason}]" else ""
        let loc := if !f.src.isEmpty then f.src else s!"line {f.line}"
        s!"  [{f.tier.toString.toUpper}] {f.kind} in {f.kernel} ({loc}): {f.message}{sup}"
  let failLines :=
    if r.toolFailures.isEmpty then []
    else "Tool failures:" :: r.toolFailures.map (s!"  - " ++ ·)
  let untrustedLines :=
    if r.untrusted.isEmpty then []
    else "Untrusted:" :: r.untrusted.map (s!"  - " ++ ·)
  String.intercalate "\n" ([header] ++ findingLines ++ failLines ++ untrustedLines) ++ "\n"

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

private def findExistingPath : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do
    if ← p.pathExists then pure (some p)
    else findExistingPath ps

/-- Locate the standalone `airlean-metal-host` binary (outside Lean's TCB). -/
def locateMetalHost (explicit? : Option String := none) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← fp.pathExists then pure (some fp) else pure none
  | none =>
    let envPath? ← IO.getEnv "AIRLEAN_METAL_HOST"
    let envCandidates : List System.FilePath := match envPath? with
      | some p => if p.isEmpty then [] else [p]
      | none => []
    let appCandidates : List System.FilePath ← try
        match (← IO.appPath).parent with
        | some dir => pure [dir / "airlean-metal-host"]
        | none => pure []
      catch _ => pure []
    let defaultCandidates : List System.FilePath := [
      System.FilePath.mk "out/bin/airlean-metal-host",
      System.FilePath.mk "../out/bin/airlean-metal-host",
      System.FilePath.mk ".build/airlean-metal-host"
    ]
    findExistingPath (envCandidates ++ appCandidates ++ defaultCandidates)

/-- Query `airlean-metal-host --info` via `IO.Process`. -/
def runMetalHostInfo (explicitBin? : Option String := none) : IO (Except String Json) := do
  match ← locateMetalHost explicitBin? with
  | none => pure (.error "airlean-metal-host binary not found")
  | some hostBin =>
    try
      let out ← IO.Process.output { cmd := hostBin.toString, args := #["--info"] }
      let trimmed := out.stdout.trimAscii.toString
      if out.exitCode == 0 && !trimmed.isEmpty then
        match AIRLean.Verdict.JsonLax.parse trimmed with
        | .ok j => pure (.ok j)
        | .error e => pure (.error s!"airlean-metal-host returned invalid JSON: {e}")
      else
        let errMsg :=
          if !out.stderr.trimAscii.toString.isEmpty then out.stderr.trimAscii.toString
          else if !trimmed.isEmpty then trimmed
          else s!"airlean-metal-host exited with code {out.exitCode}"
        pure (.error errMsg)
    catch e =>
      pure (.error s!"failed to execute airlean-metal-host: {e}")

/-- Compile a `.metal` file to LLVM/AIR textual IR (`.ll`) using `xcrun -sdk macosx metal`. -/
def compileMetalToLl (metalPath llOutPath : String) (extraFlags : List String := []) :
    IO (Except String Unit) := do
  try
    let args : Array String :=
      #["-sdk", "macosx", "metal", "-x", "metal", "-S", "-emit-llvm"] ++
      extraFlags.toArray ++ #["-o", llOutPath, "-c", metalPath]
    let out ← IO.Process.output { cmd := "xcrun", args }
    if out.exitCode == 0 then
      pure (.ok ())
    else
      let msg :=
        if !out.stderr.trimAscii.toString.isEmpty then out.stderr.trimAscii.toString
        else s!"xcrun metal exited with status {out.exitCode}"
      pure (.error msg)
  catch e =>
    pure (.error s!"failed to invoke xcrun metal: {e}")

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
      match fn? with
      | none => pure (.error s!"no matching function in metallib '{metallibPath}'")
      | some fn =>
        let bcPath := llOutPath ++ ".bc"
        IO.FS.writeBinFile bcPath fn.bitcode
        let tryDis (cmd : String) (args : Array String) : IO (Except String Unit) := do
          try
            let out ← IO.Process.output { cmd, args }
            if out.exitCode == 0 then pure (Except.ok ())
            else pure (Except.error out.stderr.trimAscii.toString)
          catch e => pure (Except.error (toString e))
        let res1 ← tryDis "xcrun" #["-sdk", "macosx", "metal-opt", "-S", bcPath, "-o", llOutPath]
        let res : Except String Unit ← match res1 with
          | Except.ok () => pure (Except.ok ())
          | Except.error _ =>
            let res2 ← tryDis "llvm-dis" #["-o", llOutPath, bcPath]
            match res2 with
            | Except.ok () => pure (Except.ok ())
            | Except.error e2 =>
              let res3 ← tryDis "/opt/homebrew/opt/llvm/bin/llvm-dis" #["-o", llOutPath, bcPath]
              match res3 with
              | Except.ok () => pure (Except.ok ())
              | Except.error _ => pure (Except.error s!"unable to disassemble metallib bitcode: {e2}")
        try IO.FS.removeFile bcPath catch _ => pure ()
        pure res
  catch e =>
    pure (.error s!"cannot read metallib '{metallibPath}': {e}")

/-- Produce a textual AIR `.ll` file inside `workDir` from a `.ll`, `.metal`, or `.metallib` path. -/
def extractAirFromPath (inputPath workDir : String) (kernel? : Option String := none)
    (extraFlags : List String := []) : IO (Except String String) := do
  let llPath := (System.FilePath.mk workDir / "kernel.ll").toString
  if inputPath.endsWith ".ll" then
    try
      let content ← IO.FS.readFile inputPath
      IO.FS.writeFile llPath content
      pure (.ok llPath)
    catch e =>
      pure (.error s!"cannot read AIR file '{inputPath}': {e}")
  else if inputPath.endsWith ".metallib" then
    match ← disassembleMetallibToLl inputPath llPath kernel? with
    | .ok () => pure (.ok llPath)
    | .error e => pure (.error e)
  else
    match ← compileMetalToLl inputPath llPath extraFlags with
    | .ok () => pure (.ok llPath)
    | .error e => pure (.error e)

/-- Run Stage B directly in-process via `LeanEval.run` (zero subprocess, zero JSON-RPC). -/
def runStageBOnCaseDir (caseDir : System.FilePath) : IO (Except String Json) := do
  let res ← try
      (LeanEval.run caseDir false none none).run
    catch e =>
      pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]).compress)
  match res with
  | .ok j => pure (.ok j)
  | .error raw =>
    match AIRLean.Verdict.JsonLax.parse raw with
    | .ok j => pure (.ok j)
    | .error _ => pure (.error raw)

/-- Run Stage C symbolic search directly in-process via `LeanEval.symb`. -/
def runStageCOnCaseDir (caseDir : System.FilePath) (cadical? : Option String := none) :
    IO (Except String Json) := do
  let cad ← match cadical? with
    | some c => pure c
    | none => LeanEval.cadicalPath
  let res ← try
      (LeanEval.symb caseDir cad false none none).run
    catch e =>
      pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]).compress)
  match res with
  | .ok j => pure (.ok j)
  | .error raw =>
    match AIRLean.Verdict.JsonLax.parse raw with
    | .ok j => pure (.ok j)
    | .error _ => pure (.error raw)

private def parseDim3List (xs : List Nat) (fallback : Nat × Nat × Nat := (1, 1, 1)) :
    Nat × Nat × Nat :=
  match xs with
  | [x] => (max 1 x, 1, 1)
  | [x, y] => (max 1 x, max 1 y, 1)
  | x :: y :: z :: _ => (max 1 x, max 1 y, max 1 z)
  | [] => fallback

private def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 1 else max 1 ((a + b - 1) / b)

private def jsonStrD (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jsonNatD (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match j.getObjVal? k with
  | .ok (.num ⟨m, 0⟩) => if m ≥ 0 then m.toNat else d
  | _ => d

/-- Parse findings emitted by `LeanEval.run` or `LeanEval.symb` into `PipelineFinding` records. -/
def parseEvalFindings (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (source : String := "sem") : List PipelineFinding :=
  let fromFindingsArr : List PipelineFinding :=
    match evalJson.getObjVal? "findings" with
    | .ok (.arr arr) =>
      arr.toList.map fun fj =>
        let rawTier := jsonStrD fj "tier" "definite"
        let kind := jsonStrD fj "kind" "unknown"
        let kernel := let k := jsonStrD fj "kernel"; if k.isEmpty then defaultKernel else k
        let rule := jsonStrD fj "rule"
        let line := jsonNatD fj "line" 0
        let src := jsonStrD fj "src"
        let anchor := jsonStrD fj "air_anchor"
        let msg :=
          let m := jsonStrD fj "message"
          if !m.isEmpty then m else jsonStrD fj "detail" kind
        let pf : PipelineFinding :=
          { tier := normalizeTier rawTier
            kind, kernel, rule, line, src, airAnchor := anchor,
            message := msg, source, seq := seq? }
        pf.withFingerprint
    | _ => []
  if !fromFindingsArr.isEmpty then
    fromFindingsArr
  else
    match evalJson.getObjVal? "fault" with
    | .ok faultObj =>
      let kind := jsonStrD faultObj "kind"
      if kind.isEmpty then []
      else
        let line := jsonNatD faultObj "line" 0
        let msg := jsonStrD evalJson "reason" kind
        let pf : PipelineFinding :=
          { tier := .definite
            kind, kernel := defaultKernel, line, message := msg, source, seq := seq? }
        [pf.withFingerprint]
    | _ => []

/-- Build a self-contained `case.json` directory for a standalone kernel `.ll` file with zero-initialized
    buffers for every buffer argument of `kernel`. -/
def buildSyntheticCaseDir (workDir llPath kernel : String)
    (grid tg : List Nat) (bufSizes : List Nat := [])
    (maxTgs : Nat := 16) (maxSteps : Nat := 100000) (seed : Nat := 1) :
    IO (Except String System.FilePath) := do
  try
    let dir : System.FilePath := workDir
    IO.FS.createDirAll dir
    let airBytes ← IO.FS.readBinFile llPath
    let localLl := dir / "kernel.ll"
    if (System.FilePath.mk llPath).toString != localLl.toString then
      IO.FS.writeBinFile localLl airBytes
    let mod ← match AIRLean.IR.Parse.parseModule airBytes with
      | .ok m => pure m
      | .error e => return .error s!"AIR parse error at line {e.line}: {e.msg}"
    let some ki := mod.kernels.find? (·.name == kernel)
      | return .error s!"kernel '{kernel}' not found in AIR module"
    let (gx, gy, gz) := parseDim3List grid (16, 1, 1)
    let (tx, ty, tz) := parseDim3List tg (min gx 16, 1, 1)
    let tpgX := ceilDiv gx tx
    let tpgY := ceilDiv gy ty
    let tpgZ := ceilDiv gz tz
    let sampled := AIRLean.Engine.Sampling.sampleTgs
      { x := gx, y := gy, z := gz } { x := tx, y := ty, z := tz } maxTgs
    let tgJson : Array Json := sampled.toArray.map fun d =>
      Json.arr #[.num d.x, .num d.y, .num d.z]
    let mut allocs : Array Json := #[]
    let mut bindings : Array Json := #[]
    let mut allocId : Nat := 0
    for ka in ki.args do
      if ka.kind == .buffer && !ka.unused then
        let idx := ka.location.getD allocId
        let sz := match bufSizes[allocId]? with
          | some s => s
          | none =>
            let defaultElems := gx * gy * gz
            max 64 (defaultElems * 4)
        let fname := s!"a{allocId}.bin"
        IO.FS.writeBinFile (dir / fname) (ByteArray.mk (Array.replicate sz 0))
        allocs := allocs.push (Json.mkObj [
          ("id", .num allocId),
          ("name", .str s!"buffer({idx})"),
          ("kind", .str "buffer"),
          ("space", .num 1),
          ("size", .num sz),
          ("file", .str fname),
          ("generated", .arr #[]),
          ("stale", .arr #[])
        ])
        bindings := bindings.push (Json.mkObj [
          ("index", .num idx),
          ("kind", .str "buffer"),
          ("alloc", .num allocId),
          ("offset", .num 0)
        ])
        allocId := allocId + 1
    let ftz := mod.compileOptions.contains "air.compile.denorms_disable"
    let caseObj := Json.mkObj [
      ("format", .num 1),
      ("air", .str "kernel.ll"),
      ("kernel", .str kernel),
      ("dispatch", .str "threads"),
      ("grid", Json.arr #[.num gx, .num gy, .num gz]),
      ("threadgroup_size", Json.arr #[.num tx, .num ty, .num tz]),
      ("threadgroups_per_grid", Json.arr #[.num tpgX, .num tpgY, .num tpgZ]),
      ("threadgroups", .arr tgJson),
      ("tg_threads", .num (if sampled.length >= 2 then 4 else 1)),
      ("seed", .num seed),
      ("max_steps_per_thread", .num maxSteps),
      ("options", Json.mkObj [("ftz", .bool ftz)]),
      ("function_constants", Json.mkObj []),
      ("threadgroup_memory", Json.mkObj []),
      ("allocs", .arr allocs),
      ("bindings", .arr bindings),
      ("findings_only", .bool true)
    ]
    IO.FS.writeFile (dir / "case.json") caseObj.compress
    pure (.ok dir)
  catch e =>
    pure (.error s!"failed to build case directory: {e}")

/-! ## Recording analysis pipeline (`analyzeRecordingIO`) -/

private def readOptionalFile (path : String) : IO (Option String) := do
  let fp : System.FilePath := path
  if ← fp.pathExists then
    try
      let txt ← IO.FS.readFile fp
      pure (some txt)
    catch _ => pure none
  else
    pure none

private def kernelMatchesFilter (opts : PipelineOpts) (kernel : String) : Bool :=
  let incPats := opts.kernelFilter.filter (fun p => !p.isEmpty)
  let skipPats := opts.skipKernel.filter (fun p => !p.isEmpty)
  let passInclude :=
    incPats.isEmpty || incPats.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat kernel)
  let passSkip :=
    !(skipPats.any (fun pat => AIRLean.Rec.Info.matchKernelPattern pat kernel))
  passInclude && passSkip

private def launchViolationToFinding (v : AIRLean.Hazard.TraceExtract.LaunchViolation) :
    PipelineFinding :=
  let t : Tier := match v.tier with
    | .confirmed => .confirmed
    | .definite => .definite
    | _ => .suspect
  let pf : PipelineFinding :=
    { tier := t
      kind := "launch-limit"
      kernel := v.kernel
      rule := v.rule
      message := s!"{v.what}: observed {v.observed} exceeds limit {v.limit}"
      source := "launch"
      seq := some v.seq }
  pf.withFingerprint

private def gpuErrorToFinding (r : AIRLean.Hazard.TraceExtract.GpuErrorRecord) :
    PipelineFinding :=
  let t : Tier := match r.classification.tier with
    | .confirmed => .confirmed
    | .definite => .definite
    | _ => .suspect
  let pf : PipelineFinding :=
    { tier := t
      kind := "gpu-error"
      kernel := r.kernel
      rule := r.classification.errorClass
      message := if r.error.isEmpty then r.classification.errorClass else r.error
      source := "hazard" }
  pf.withFingerprint

private def buildRecordedCaseDir (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch)
    (workDir llPath : String) (opts : PipelineOpts) : IO (Except String System.FilePath) := do
  try
    let dir : System.FilePath := workDir
    IO.FS.createDirAll dir
    let airBytes ← IO.FS.readBinFile llPath
    let localLl := dir / "kernel.ll"
    if (System.FilePath.mk llPath).toString != localLl.toString then
      IO.FS.writeBinFile localLl airBytes
    let mod ← match AIRLean.IR.Parse.parseModule airBytes with
      | .ok m => pure m
      | .error e => return .error s!"AIR parse error at line {e.line}: {e.msg}"
    let (gx, gy, gz) := parseDim3List d.grid.toList (1, 1, 1)
    let (tx, ty, tz) := parseDim3List d.tpt.toList (1, 1, 1)
    let tpgArr := d.threadgroupsPerGrid
    let (tpgX, tpgY, tpgZ) := parseDim3List tpgArr.toList (ceilDiv gx tx, ceilDiv gy ty, ceilDiv gz tz)
    let sampled := AIRLean.Engine.Sampling.sampleTgs
      { x := gx, y := gy, z := gz } { x := tx, y := ty, z := tz } opts.maxTgs
    let tgJson : Array Json := sampled.toArray.map fun tg =>
      Json.arr #[.num tg.x, .num tg.y, .num tg.z]
    let mut allocs : Array Json := #[]
    let mut bindings : Array Json := #[]
    let mut allocId : Nat := 0
    let mut seenIndices : List Nat := []
    let materializeBuffer (idx : Nat) (b : AIRLean.Rec.Binding) (space : Nat)
        (curAllocs : Array Json) (curBindings : Array Json) (curAllocId : Nat) :
        IO (Array Json × Array Json × Nat) := do
      let (rawBytes, wasReadOk) ← match b.data with
        | some src =>
          try
            let bs ← rec.bytes src
            pure (bs, true)
          catch _ =>
            pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
        | none =>
          pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
      let sz := max b.length rawBytes.size
      let padded :=
        if rawBytes.size < sz then
          rawBytes ++ ByteArray.mk (Array.replicate (sz - rawBytes.size) 0)
        else rawBytes
      let fname := s!"a{curAllocId}.bin"
      IO.FS.writeBinFile (dir / fname) padded
      let generatedRanges : Array Json :=
        if wasReadOk && b.valid then
          if rawBytes.size < sz then #[Json.arr #[.num rawBytes.size, .num sz]] else #[]
        else if sz > 0 then #[Json.arr #[.num 0, .num sz]] else #[]
      let allocs' := curAllocs.push (Json.mkObj [
        ("id", .num curAllocId),
        ("name", .str s!"buffer({idx})"),
        ("kind", .str "buffer"),
        ("space", .num space),
        ("size", .num sz),
        ("file", .str fname),
        ("generated", .arr generatedRanges),
        ("stale", .arr #[])
      ])
      let bindings' := curBindings.push (Json.mkObj [
        ("index", .num idx),
        ("kind", .str "buffer"),
        ("alloc", .num curAllocId),
        ("offset", .num b.offset)
      ])
      pure (allocs', bindings', curAllocId + 1)
    let materializeBytes (idx : Nat) (bs : ByteArray) (space : Nat)
        (curAllocs : Array Json) (curBindings : Array Json) (curAllocId : Nat) :
        IO (Array Json × Array Json × Nat) := do
      let fname := s!"a{curAllocId}.bin"
      IO.FS.writeBinFile (dir / fname) bs
      let allocs' := curAllocs.push (Json.mkObj [
        ("id", .num curAllocId),
        ("name", .str s!"bytes({idx})"),
        ("kind", .str "bytes"),
        ("space", .num space),
        ("size", .num bs.size),
        ("file", .str fname),
        ("generated", .arr #[]),
        ("stale", .arr #[])
      ])
      let bindings' := curBindings.push (Json.mkObj [
        ("index", .num idx),
        ("kind", .str "bytes"),
        ("alloc", .num curAllocId),
        ("offset", .num 0)
      ])
      pure (allocs', bindings', curAllocId + 1)
    match mod.kernels.find? (·.name == d.kernel) with
    | some ki =>
      for ka in ki.args do
        if ka.kind != .buffer then continue
        let idx := ka.location.getD 0
        if seenIndices.contains idx then continue
        let idxInt : Int := Int.ofNat idx
        match d.buffers.find? (fun b => b.index == idxInt) with
        | some b =>
          let (a', b', id') ← materializeBuffer idx b (ka.addressSpace.getD 1) allocs bindings allocId
          allocs := a'
          bindings := b'
          allocId := id'
          seenIndices := idx :: seenIndices
        | none =>
          match d.bytesArgs.find? (fun p => p.1 == idxInt) with
          | some (_, bs) =>
            let (a', b', id') ← materializeBytes idx bs (ka.addressSpace.getD 2) allocs bindings allocId
            allocs := a'
            bindings := b'
            allocId := id'
            seenIndices := idx :: seenIndices
          | none =>
            if d.nilBuffers.contains idxInt then
              bindings := bindings.push (Json.mkObj [
                ("index", .num idx),
                ("kind", .str "nil")
              ])
              seenIndices := idx :: seenIndices
    | none =>
      for b in d.buffers do
        if b.index < 0 then continue
        let idx := b.index.toNat
        if seenIndices.contains idx then continue
        let (a', b', id') ← materializeBuffer idx b 1 allocs bindings allocId
        allocs := a'
        bindings := b'
        allocId := id'
        seenIndices := idx :: seenIndices
      for (bi, bs) in d.bytesArgs do
        if bi < 0 then continue
        let idx := bi.toNat
        if seenIndices.contains idx then continue
        let (a', b', id') ← materializeBytes idx bs 2 allocs bindings allocId
        allocs := a'
        bindings := b'
        allocId := id'
        seenIndices := idx :: seenIndices
      for ni in d.nilBuffers do
        if ni < 0 then continue
        let idx := ni.toNat
        if seenIndices.contains idx then continue
        bindings := bindings.push (Json.mkObj [
          ("index", .num idx),
          ("kind", .str "nil")
        ])
        seenIndices := idx :: seenIndices
    let ftz := mod.compileOptions.contains "air.compile.denorms_disable"
    let caseObj := Json.mkObj [
      ("format", .num 1),
      ("air", .str "kernel.ll"),
      ("kernel", .str d.kernel),
      ("dispatch", .str d.dispatchKind),
      ("grid", Json.arr #[.num gx, .num gy, .num gz]),
      ("threadgroup_size", Json.arr #[.num tx, .num ty, .num tz]),
      ("threadgroups_per_grid", Json.arr #[.num tpgX, .num tpgY, .num tpgZ]),
      ("threadgroups", .arr tgJson),
      ("tg_threads", .num (if sampled.length >= 2 then 4 else 1)),
      ("seed", .num opts.seed),
      ("max_steps_per_thread", .num opts.maxStepsPerThread),
      ("options", Json.mkObj [("ftz", .bool ftz)]),
      ("function_constants", Json.mkObj []),
      ("threadgroup_memory", Json.mkObj []),
      ("allocs", .arr allocs),
      ("bindings", .arr bindings),
      ("findings_only", .bool true)
    ]
    IO.FS.writeFile (dir / "case.json") caseObj.compress
    pure (.ok dir)
  catch e =>
    pure (.error s!"failed to materialize recorded case: {e}")

private def analyzeSingleDispatchIO (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch)
    (llRes : Except String String) (workDir : String) (opts : PipelineOpts)
    (totalTgs : Nat) (allExact : Bool) :
    IO (Array PipelineFinding × AIRLean.Coverage.Fact × Array String) := do
  let mut findings : Array PipelineFinding := #[]
  let mut notes : Array String := #[]
  let fact : AIRLean.Coverage.Fact ← match llRes with
    | .error e =>
      let rep : AIRLean.Coverage.Rep := {
        how := "compile", unsupported := "", error := e, ll := false, own := true,
        run := 0, total := totalTgs, timeLimited := false, exact := allExact
      }
      pure { sel := .chosen, rep := some rep, skipped := !allExact, replay := none }
    | .ok llPath =>
      match ← buildRecordedCaseDir rec d workDir llPath opts with
      | .error e =>
        let rep : AIRLean.Coverage.Rep := {
          how := "case", unsupported := "", error := e, ll := true, own := true,
          run := 0, total := totalTgs, timeLimited := false, exact := allExact
        }
        pure { sel := .chosen, rep := some rep, skipped := !allExact, replay := none }
      | .ok caseDir =>
        match ← runStageBOnCaseDir caseDir with
        | .error e =>
          let rep : AIRLean.Coverage.Rep := {
            how := "stageb", unsupported := "", error := e, ll := true, own := true,
            run := 0, total := totalTgs, timeLimited := false, exact := allExact
          }
          pure { sel := .chosen, rep := some rep, skipped := !allExact, replay := none }
        | .ok evJson =>
          let statusStr := jsonStrD evJson "status"
          let stageBFindings := parseEvalFindings evJson d.kernel (some d.seq) "sem"
          for pf in stageBFindings do
            findings := findings.push pf
          let runTgs := match evJson.getObjVal? "threadgroups" with
            | .ok (.arr a) => a.size
            | _ => if statusStr == "ok" then min totalTgs opts.maxTgs else 0
          let unsup := if statusStr == "unsupported" && stageBFindings.isEmpty then
            jsonStrD evJson "reason" "unsupported" else ""
          let errStr := if statusStr == "error" then jsonStrD evJson "reason" "error" else ""
          let rep : AIRLean.Coverage.Rep := {
            how := "stageb", unsupported := unsup, error := errStr, ll := true, own := true,
            run := runTgs, total := totalTgs, timeLimited := false, exact := allExact
          }
          if opts.symbolic then
            match ← runStageCOnCaseDir caseDir opts.cadical with
            | .ok symJson =>
              for pf in parseEvalFindings symJson d.kernel (some d.seq) "symb" do
                findings := findings.push pf
            | .error e =>
              notes := notes.push s!"symbolic check skipped for {d.kernel}: {e}"
          pure { sel := .chosen, rep := some rep, skipped := !allExact, replay := none }
  try IO.FS.removeDirAll workDir catch _ => pure ()
  pure (findings, fact, notes)

/-- Direct in-process Lean 4 recording analysis pipeline.
    1. Validates recording-v2 via `AIRLean.Rec.Validate` & summarizes via `AIRLean.Rec.Info`.
    2. Extracts inter-dispatch hazard traces & launch-limit checks via `AIRLean.Hazard.TraceExtract`
       + `AIRLean.HazardRules` (unless `opts.noHazard`).
    3. Deduplicates AIR compilation/disassembly per unique kernel source/library, then runs
       Stage B directly via `LeanEval.run` (+ optional Stage C `LeanEval.symb`) in parallel across
       CPU cores via `IO.asTask` while preserving deterministic result order.
    4. Optionally queries `airlean-metal-host` when `opts.gpu = true` and `AIRLEAN_NO_GPU != "1"`.
    5. Runs coverage rollup (`AIRLean.Coverage`), canonical fingerprinting/grouping/suppression
       (`AIRLean.Engine.FindingsCore`), and canonical exit code computation. -/
def analyzeRecordingIO (recPath : String) (opts : PipelineOpts := {}) :
    IO (Except String PipelineResult) := do
  let text ← try
      IO.FS.readFile recPath
    catch e =>
      return .error s!"cannot read recording '{recPath}': {e}"
  let metaText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".meta.jsonl") else pure none
  let eventsText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".events.jsonl") else pure none

  -- 1. Validate recording-v2 & compute recording info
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

  -- 2. Inter-dispatch hazards & launch limits
  if !opts.noHazard then
    match eventsText? with
    | some evTxt =>
      match AIRLean.Hazard.TraceExtract.parseTraceJsonl evTxt with
      | .error e =>
        notes := notes.push s!"events trace parse warning: {e}"
      | .ok trace =>
        let launchViols := AIRLean.Hazard.TraceExtract.extractLaunchViolations trace
        let gpuErrs := AIRLean.Hazard.TraceExtract.extractGpuErrors trace
        let remObs := AIRLean.Hazard.TraceExtract.extractRemanence trace
        let ringObs := AIRLean.Hazard.TraceExtract.extractFrameRing trace trace.frameSlots
        let assumptions := AIRLean.Hazard.TraceExtract.buildHazardAssumptions trace
        for v in launchViols do
          rawFindings := rawFindings.push (launchViolationToFinding v)
        for g in gpuErrs do
          rawFindings := rawFindings.push (gpuErrorToFinding g)
        hazardSummary? := some (Json.mkObj [
          ("launch_violations", .num launchViols.length),
          ("gpu_errors", .num gpuErrs.length),
          ("remanence_obligations", .num remObs.length),
          ("frame_ring_obligations", .num ringObs.length),
          ("assumptions", AIRLean.Hazard.TraceExtract.hazardAssumptionsToJson assumptions)
        ])
    | none => pure ()

  -- 3. Stage B (LeanEval.run) + optional Stage C (LeanEval.symb) over recorded dispatches
  let mut covFacts : Array AIRLean.Coverage.Fact := #[]
  let mut perKernelSeen : Std.HashMap String Nat := {}
  let runTmpDir ← IO.FS.createTempDir
  let cacheDir := (runTmpDir / "aircache").toString
  let mut airCache : Std.HashMap String (Except String String) := {}
  let recOpenRes : Except String AIRLean.Rec.Recording ← try
      let r ← AIRLean.Rec.Recording.open recPath
      pure (Except.ok r)
    catch e =>
      pure (Except.error (toString e))
  match recOpenRes with
  | Except.error e =>
    toolFailures := toolFailures.push s!"recording reader failed: {e}"
  | Except.ok rec =>
    let dispatches ← try
        rec.forDispatches #[] fun acc _ _ d => pure (acc.push d)
      catch e =>
        toolFailures := toolFailures.push s!"failed iterating dispatches: {e}"
        pure #[]
    let mut workItems : Array (Nat × AIRLean.Rec.Dispatch × Except String String × String × Nat × Bool) := #[]
    for d in dispatches do
      -- Direct per-dispatch launch-limit check via HazardRules even without events sidecar
      if !opts.noHazard then
        let (gx, gy, gz) := parseDim3List d.grid.toList (1, 1, 1)
        let (tx, ty, tz) := parseDim3List d.tpt.toList (1, 1, 1)
        let directViols := AIRLean.Hazard.TraceExtract.checkLaunchLimits {
          kernel := d.kernel, seq := d.seq, tpt := (tx, ty, tz),
          grid := (gx, gy, gz), dispatchKind := d.dispatchKind
        }
        for v in directViols do
          rawFindings := rawFindings.push (launchViolationToFinding v)
      let seenCount := perKernelSeen.getD d.kernel 0
      let withinCap := match opts.maxPerKernel with
        | none => true
        | some cap => seenCount < cap
      if !kernelMatchesFilter opts d.kernel || !withinCap then
        covFacts := covFacts.push { sel := .filtered, rep := none, skipped := false, replay := none }
        continue
      perKernelSeen := perKernelSeen.insert d.kernel (seenCount + 1)
      let tpgArr := d.threadgroupsPerGrid
      let (tpgX, tpgY, tpgZ) := parseDim3List tpgArr.toList (1, 1, 1)
      let totalTgs := max 1 (tpgX * tpgY * tpgZ)
      let allExact := d.buffers.all (·.valid)
      if !opts.sem then
        covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
        continue
      -- Compile or disassemble AIR once per unique (source / libraryPath+kernel) across the recording
      let llRes : Except String String ← match d.source, d.libraryPath with
        | some srcTxt, _ => do
          let key := "src:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash srcTxt.toUTF8)
          match airCache[key]? with
          | some cached => pure cached
          | none =>
            let itemDir := s!"{cacheDir}/k{airCache.size}"
            try IO.FS.createDirAll itemDir catch _ => pure ()
            let metalPath := s!"{itemDir}/kernel.metal"
            let llPath := s!"{itemDir}/kernel.ll"
            IO.FS.writeFile metalPath srcTxt
            let res ← match ← compileMetalToLl metalPath llPath with
              | .ok () => pure (.ok llPath)
              | .error e => pure (.error e)
            airCache := airCache.insert key res
            pure res
        | none, some libPath =>
          let key := s!"lib:{libPath}:{d.kernel}"
          match airCache[key]? with
          | some cached => pure cached
          | none =>
            let itemDir := s!"{cacheDir}/k{airCache.size}"
            try IO.FS.createDirAll itemDir catch _ => pure ()
            let res ← extractAirFromPath libPath itemDir (some d.kernel)
            airCache := airCache.insert key res
            pure res
        | none, none =>
          pure (.error "no source or library path recorded")
      let factIdx := covFacts.size
      covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
      let workDir := (runTmpDir / s!"pipe-{factIdx}-{d.seq}").toString
      workItems := workItems.push (factIdx, d, llRes, workDir, totalTgs, allExact)

    -- Evaluate independent dispatches in bounded parallel batches (at most 4 concurrent dispatches
    -- x 4 threadgroup workers = 16 threads) so peak RSS stays bounded on large recordings while
    -- preserving deterministic result order.
    if h1 : workItems.size == 1 then
      let (factIdx, d, llRes, workDir, totalTgs, allExact) := workItems[0]'(by
        have heq : workItems.size = 1 := beq_iff_eq.mp h1
        omega)
      let (fs, fact, ns) ← analyzeSingleDispatchIO rec d llRes workDir opts totalTgs allExact
      covFacts := covFacts.set! factIdx fact
      rawFindings := rawFindings ++ fs
      notes := notes ++ ns
    else if workItems.size > 1 then
      let batchSize : Nat := 4
      let mut start : Nat := 0
      while start < workItems.size do
        let stop := min workItems.size (start + batchSize)
        let mut tasks : Array (Nat × Task (Except IO.Error (Array PipelineFinding × AIRLean.Coverage.Fact × Array String))) := #[]
        for idx in [start:stop] do
          if hIdx : idx < workItems.size then
            let (factIdx, d, llRes, workDir, totalTgs, allExact) := workItems[idx]
            let t ← IO.asTask (prio := .dedicated) (analyzeSingleDispatchIO rec d llRes workDir opts totalTgs allExact)
            tasks := tasks.push (factIdx, t)
        for (factIdx, t) in tasks do
          match t.get with
          | .ok (fs, fact, ns) =>
            covFacts := covFacts.set! factIdx fact
            rawFindings := rawFindings ++ fs
            notes := notes ++ ns
          | .error e =>
            toolFailures := toolFailures.push s!"parallel dispatch task failed: {e}"
        start := stop
  try IO.FS.removeDirAll runTmpDir catch _ => pure ()

  -- 4. Optional Stage A GPU host query via `airlean-metal-host`
  let noGpuEnv ← IO.getEnv "AIRLEAN_NO_GPU"
  let gpuReplay? : Option Json ←
    if opts.gpu && noGpuEnv != some "1" then
      match ← runMetalHostInfo opts.hostBin with
      | .ok j => pure (some j)
      | .error msg =>
        notes := notes.push s!"GPU stage unavailable: {msg}"
        pure none
    else
      pure none

  -- 5. Coverage rollup, finding finalization, exit code
  let claims := AIRLean.Coverage.claims opts.sem covFacts.toList
  let coverage := PipelineCoverage.ofClaims claims
  if coverage.launches > 0 && claims.nothing then
    untrusted := untrusted.push "no launches analysed"
  match opts.requireCoverage with
  | some (num, den) =>
    if AIRLean.Coverage.below coverage.full coverage.launches num den then
      untrusted := untrusted.push s!"coverage {coverage.full}/{coverage.launches} below required {num}/{den}"
  | none => pure ()

  let (finalFindings, groups) := finalizeFindings opts.suppressions rawFindings.toList
  let hasActiveFor (srcPred : String → Bool) : Bool :=
    finalFindings.any fun f => srcPred f.source && findingFailsGate opts.failOn f
  let stageAStatus : AIRLean.Verdict.StopReasons.CheckStatus :=
    if !opts.gpu then .notRequested
    else if hasActiveFor (· == "gpu") then .failed
    else if gpuReplay?.isSome then .passed
    else .notRun
  let stageBStatus : AIRLean.Verdict.StopReasons.CheckStatus :=
    if !opts.sem then .notRequested
    else if hasActiveFor (· == "sem") then .failed
    else if coverage.launches == 0 || claims.nothing then .notRun
    else if coverage.sampled > 0 || coverage.timeLimited > 0 ||
            !coverage.notAnalysed.isEmpty || coverage.full < coverage.launches then .incomplete
    else .passed
  let stageCStatus : AIRLean.Verdict.StopReasons.CheckStatus :=
    if !opts.symbolic then .notRequested
    else if hasActiveFor (· == "symb") then .failed
    else if coverage.launches == 0 || claims.nothing then .notRun
    else if notes.any (fun n => n.startsWith "symbolic check skipped") ||
            coverage.sampled > 0 || coverage.timeLimited > 0 ||
            !coverage.notAnalysed.isEmpty || coverage.full < coverage.launches then .incomplete
    else .passed
  let interDispatchStatus : AIRLean.Verdict.StopReasons.CheckStatus :=
    if opts.noHazard then .notRequested
    else if hasActiveFor (fun s => s == "launch" || s == "hazard") then .failed
    else .passed
  let checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {
    stageA := stageAStatus
    stageB := stageBStatus
    stageC := stageCStatus
    stageD := .notRequested
    interDispatch := interDispatchStatus
  }
  if opts.strictComplete then
    for lbl in incompleteStageLabels checks do
      untrusted := untrusted.push s!"strict-complete: {lbl}"

  let toolFailuresL := toolFailures.toList
  let untrustedL := untrusted.toList
  let notesL := notes.toList
  let status := decidePipelineStatus finalFindings opts.failOn toolFailuresL untrustedL
  let exitCode := decidePipelineExit finalFindings opts.failOn toolFailuresL untrustedL
  pure (.ok {
    recording := recPath
    status
    exitCode
    findings := finalFindings
    groups
    coverage
    toolFailures := toolFailuresL
    untrusted := untrustedL
    notes := notesL
    recordingInfo := some recInfo.toJson
    hazardSummary := hazardSummary?
    gpuReplay := gpuReplay?
    checks
  })

end AIRLean.Native.Pipeline
