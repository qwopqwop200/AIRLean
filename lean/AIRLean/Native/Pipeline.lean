import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import Std.Sync.Mutex
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.StopReasons
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Info
import AIRLean.Rec.Recording
import AIRLean.Rec.Signature
import AIRLean.Rec.Trace
import AIRLean.Rec.Observe
import AIRLean.Rec.Case
import AIRLean.Rec.FinderCase
import AIRLean.Rec.Sha256
import AIRLean.Hazard.TraceExtract
import AIRLean.Hazard.TraceParse
import AIRLean.Hazard.HazardAir
import AIRLean.Hazard.HazardBindRead
import AIRLean.Hazard.HazardPairsDefs
import AIRLean.Hazard.HazardConflictDefs
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.RenderPassCheckDefs
import AIRLean.Hazard.RaytraceCheckDefs
import AIRLean.Sem.EvalDriver
import AIRLean.Sem.FastDiv
import AIRLean.Sem.QuadUniformDefs
import AIRLean.Sem.MeshCheckDefs
import AIRLean.Coverage.Rules
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.FindingsCore
import AIRLean.Engine.Sampling
import AIRLean.Report.Formats
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.IR.Devirt
import AIRLean.IR.Metallib
import AIRLean.Native.MetalHost
import AIRLean.Verdict.Guards
import AIRLean.Verdict.Lint
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Trust
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.StageA
import AIRLean.Verdict.StageD
import AIRLean.Verdict.AutoHarness
import AIRLean.Check.ReplayDefs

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

/-- Canonical numeric schema version for emitted `airlean-findings` schema-v1 JSON documents. -/
def findingsV1SchemaVersion : Nat := 1

/-- Normalize a raw tier string into the closed `{confirmed, definite, suspect}` domain. -/
def normalizeTier (s : String) : Tier := Tier.ofString s.trimAscii.toString

/-- Exhaustiveness helper: `normalizeTier` maps into `confirmed | definite | suspect`. -/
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
  showAll : Bool := false
  preview : Bool := false
  diffexec : Bool := false
  diffexecMax : Option Nat := none
  repeats : Nat := 3
  workers : Nat := 8
  quick : Bool := false
  allowEmpty : Bool := false
  appleAir : Bool := false
  shard : Option (Nat × Nat) := none
  targetProfile : Option String := none
  untrusted : Bool := false
  allowGpu : Bool := false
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
  thread : Option Json := none
  otherThread : Option Json := none
  known : List Json := []
  details : Json := Json.mkObj []
  nonce : Option String := none
  dispatchKey : Option String := none
  deriving Inhabited

instance : BEq PipelineFinding where
  beq a b :=
    a.tier == b.tier && a.kind == b.kind && a.kernel == b.kernel && a.rule == b.rule &&
    a.line == b.line && a.src == b.src && a.airAnchor == b.airAnchor && a.message == b.message &&
    a.source == b.source && a.seq == b.seq && a.fingerprint == b.fingerprint &&
    a.suppressed == b.suppressed && a.suppressedReason == b.suppressedReason &&
    a.owner == b.owner && a.group == b.group &&
    a.thread.map Json.compress == b.thread.map Json.compress &&
    a.otherThread.map Json.compress == b.otherThread.map Json.compress &&
    a.known.map Json.compress == b.known.map Json.compress &&
    a.details.compress == b.details.compress &&
    a.nonce == b.nonce && a.dispatchKey == b.dispatchKey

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
  let detBase := match f.details with | .obj kv => Json.obj kv | _ => Json.mkObj []
  let det1 := if (jGet? detBase "source").isNone then detBase.setObjVal! "source" (.str f.source) else detBase
  let det2 := if !f.rule.isEmpty && (jGet? det1 "rule").isNone then det1.setObjVal! "rule" (.str f.rule) else det1
  let det3 := if f.suppressed then
      det2.setObjVal! "suppressed" (.str (if f.suppressedReason.isEmpty then "suppressed" else f.suppressedReason))
    else det2
  Json.mkObj ([
    ("tier", .str f.tier.toString), ("kind", .str f.kind), ("kernel", .str f.kernel),
    ("rule", .str f.rule), ("line", .num f.line), ("src", .str f.src),
    ("air_anchor", .str f.airAnchor), ("message", .str f.message), ("source", .str f.source),
    ("seq", jOptNat f.seq), ("fingerprint", .str fp),
    ("suppressed", if f.suppressed then .str (if f.suppressedReason.isEmpty then "suppressed" else f.suppressedReason) else .null),
    ("suppressed_bool", .bool f.suppressed),
    ("owner", if f.owner.isEmpty then .null else .str f.owner),
    ("group", .num f.group),
    ("details", det3)
  ] ++ jOptField "thread" id f.thread ++ jOptField "other_thread" id f.otherThread ++
    jOptField "nonce" Json.str f.nonce ++ jOptField "dispatch_key" Json.str f.dispatchKey ++
    (if f.known.isEmpty then [] else [("known", .arr f.known.toArray)]))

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
  notAnalysedEntries : List (String × String) := []
  toolFailures : List String := []
  untrusted : List String := []
  notes : List String := []
  recordingInfo : Option Json := none
  hazardSummary : Option Json := none
  gpuReplay : Option Json := none
  checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {}
  shard? : Option (Nat × Nat) := none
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

/-- With no failing findings, any non-empty `toolFailures` exits 4. -/
theorem decidePipelineExit_tool_precedence (findings : List PipelineFinding) (failOn : List Tier)
    (toolFailures untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (htf : toolFailures ≠ []) :
    decidePipelineExit findings failOn toolFailures untrusted = 4 := by
  cases toolFailures with
  | nil => exact absurd rfl htf
  | cons _ _ => simp [decidePipelineExit, decidePipelineStatus, hno, PipelineStatus.toExitCode]

/-- Any unsuppressed finding in `failOn` always exits 1 (even with in-run tool failures). -/
theorem decidePipelineExit_findings_precedence (findings : List PipelineFinding)
    (failOn : List Tier) (toolFailures untrusted : List String) {f : PipelineFinding}
    (hmem : f ∈ findings) (hunsup : f.suppressed = false) (htier : failOn.contains f.tier = true) :
    decidePipelineExit findings failOn toolFailures untrusted = 1 := by
  have hany : findings.any (findingFailsGate failOn) = true :=
    List.any_eq_true.mpr ⟨f, hmem, by simp only [findingFailsGate, hunsup, htier]; rfl⟩
  simp [decidePipelineExit, decidePipelineStatus, hany, PipelineStatus.toExitCode]

/-- With no tool failures or failing findings, non-empty `untrusted` exits 3. -/
theorem decidePipelineExit_untrusted (findings : List PipelineFinding) (failOn : List Tier)
    (untrusted : List String)
    (hno : findings.any (findingFailsGate failOn) = false) (hu : untrusted ≠ []) :
    decidePipelineExit findings failOn [] untrusted = 3 := by
  cases untrusted with
  | nil => exact absurd rfl hu
  | cons _ _ => simp [decidePipelineExit, decidePipelineStatus, hno, PipelineStatus.toExitCode]

/-- With no tool failures, no failing findings, and no untrusted reasons, exit is 0. -/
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

/-- Emit a schema-valid `airlean-findings` schema-v1 JSON document. -/
def PipelineResult.toJson (r : PipelineResult) : Json :=
  let shardField : List (String × Json) := match r.shard? with
    | some (idx, tot) =>
      if tot > 0 && idx ≥ 1 then
        [("shard", Json.mkObj [("index", Json.num idx), ("total", Json.num tot)])]
      else []
    | none => []
  let confirmedCnt := countTierActive .confirmed r.findings
  let definiteCnt := countTierActive .definite r.findings
  let suspectCnt := countTierActive .suspect r.findings
  let suppressedCnt := (r.findings.filter (·.suppressed)).length
  let base := Json.mkObj ([
    ("schema", .str "airlean-findings"),
    ("airlean_version", .str "2.2.0"),
    ("recording", .str r.recording),
    ("status", .str r.status.toString),
    ("exit_code", .num r.exitCode),
    ("summary", Json.mkObj [
      ("confirmed", .num confirmedCnt),
      ("definite", .num definiteCnt),
      ("suspect", .num suspectCnt),
      ("suppressed", .num suppressedCnt),
      ("total", .num r.findings.length),
      ("groups", .num r.groups.length)
    ]),
    ("stats", Json.mkObj [
      ("confirmed", .num confirmedCnt),
      ("definite", .num definiteCnt),
      ("suspect", .num suspectCnt),
      ("suppressed", .num suppressedCnt),
      ("total", .num r.findings.length),
      ("groups", .num r.groups.length),
      ("launches", .num r.coverage.launches),
      ("full", .num r.coverage.full)
    ]),
    ("findings", .arr (r.findings.map PipelineFinding.toJson).toArray),
    ("groups", .arr (r.groups.map FindingGroup.toJson).toArray),
    ("coverage", r.coverage.toJson),
    ("not_analysed", .arr (r.notAnalysedEntries.map fun (k, why) =>
      Json.mkObj [("kernel", .str k), ("reason", .str why)]).toArray),
    ("tool_failures", jStrArr r.toolFailures),
    ("untrusted", jStrArr r.untrusted),
    ("notes", jStrArr r.notes),
    ("recording_info", r.recordingInfo.getD .null),
    ("hazard_summary", r.hazardSummary.getD .null),
    ("gpu_replay", r.gpuReplay.getD .null),
    ("checks", r.checks.toJson)
  ] ++ shardField)
  base.setObjVal! "schema_version" (.num findingsV1SchemaVersion)

/-- Emitted `airlean-findings` JSON always carries integer `"schema_version": 1`. -/
theorem findingsV1_schema_version (r : PipelineResult) :
    (r.toJson).getObjVal? "schema_version" = .ok (.num 1) := by
  unfold PipelineResult.toJson findingsV1SchemaVersion
  simp only [Json.setObjVal!, Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?, Std.TreeMap.Raw.insert,
    Std.TreeMap.Raw.ofList, Std.DTreeMap.Raw.Const.ofList]
  have hwf : ∀ (xs : List (String × Json)),
      ({ inner := Std.DTreeMap.Internal.Impl.Const.ofList xs } :
        Std.DTreeMap.Raw String (fun _ => Json) compare).WF :=
    fun _ => ⟨Std.DTreeMap.Internal.Impl.WF.constInsertMany Std.DTreeMap.Internal.Impl.WF.empty⟩
  rw [Std.DTreeMap.Raw.Const.get?_insert_self (hwf _)]
  rfl

/-- Convert a `PipelineFinding` into `AIRLean.Verdict.Finding` for Lean tier/preview/hw/known gates. -/
def PipelineFinding.toVerdictFinding (f : PipelineFinding) : AIRLean.Verdict.Finding :=
  let baseDet := match f.details with | .obj kv => Json.obj kv | _ => Json.mkObj []
  let det1 := baseDet.setObjVal! "source" (.str f.source)
  let det2 := if !f.rule.isEmpty && (jGet? det1 "rule").isNone then det1.setObjVal! "rule" (.str f.rule) else det1
  let det3 := if !f.owner.isEmpty && (jGet? det2 "owner").isNone then det2.setObjVal! "owner" (.str f.owner) else det2
  { kind := f.kind, tier := f.tier.toString, kernel := f.kernel, message := f.message,
    origin := jStr det3 "dispatch_origin", address := jGet det3 "address",
    thread := f.thread.getD .null, otherThread := f.otherThread.getD .null, details := det3 }

/-- Convert a `PipelineFinding` into a `Verdict.Seal.Claim` for fail-closed seal checking. -/
def PipelineFinding.toSealClaim (f : PipelineFinding) : AIRLean.Verdict.Seal.Claim :=
  { source := f.source, kind := f.kind, tier := f.tier.toString, kernel := f.kernel,
    line := if f.line == 0 then none else some f.line, rule := f.rule,
    observed := jStr f.details "observed",
    hasThread := match f.thread with | some (.arr a) => !a.isEmpty | _ => false,
    nonce := f.nonce, dispatchKey := f.dispatchKey }

/-- Normalize a canonical verdict tier string (`confirmed` / `definite` / `suspect`) without string trimming. -/
private def tierOfCanonical (s : String) : Tier :=
  if s == AIRLean.Verdict.CONFIRMED then .confirmed
  else if s == AIRLean.Verdict.DEFINITE then .definite
  else .suspect

private theorem tier_rank_le_of_canonical {t : Tier} {s : String}
    (hs : s = AIRLean.Verdict.CONFIRMED ∨ s = AIRLean.Verdict.DEFINITE ∨ s = AIRLean.Verdict.SUSPECT)
    (hle : AIRLean.Verdict.rank t.toString ≤ AIRLean.Verdict.rank s) :
    AIRLean.Verdict.rank t.toString ≤ AIRLean.Verdict.rank (tierOfCanonical s).toString := by
  rcases hs with rfl | rfl | rfl <;>
    simpa [tierOfCanonical, Tier.toString, AIRLean.Verdict.CONFIRMED, AIRLean.Verdict.DEFINITE,
      AIRLean.Verdict.SUSPECT] using hle

/-- Run `Verdict.Guards` (`violation`, preview `gate`, `hwGateWith`, `assumptionGateJson`, `known`)
    on a candidate finding. Never promotes a tier; any failed guard demotes to `SUSPECT`. -/
def applyVerdictGate (preview : Bool) (prof? : Option AIRLean.Verdict.HardwareProfile)
    (macos : String) (f : PipelineFinding) : PipelineFinding × Option String :=
  let vf0 := f.toVerdictFinding
  let v1? := AIRLean.Verdict.violation vf0
  let t1 := match v1? with | none => f.tier | some _ => .suspect
  let n1? := v1?.map fun why => s!"{f.kernel} ({f.kind}): demoted to SUSPECT by verdict guard ({why})"
  let vf1 := { vf0 with tier := t1.toString }
  let (wasPrev, t2Str) := AIRLean.Verdict.gate vf1 preview
  let t2 := tierOfCanonical t2Str
  let n2? := if n1?.isNone && wasPrev && t2 != t1 then
      some s!"{f.kernel} ({f.kind}): capped to {t2.toString.toUpper} by preview gate (pass --preview)"
    else n1?
  let vf2 := { vf1 with tier := t2.toString }
  let (hwCap, t3Str) := AIRLean.Verdict.hwGateWith vf2 prof?
  let t3 := tierOfCanonical t3Str
  let n3? := if n2?.isNone && hwCap && t3 != t2 then
      some s!"{f.kernel} ({f.kind}): capped to SUSPECT by hardware profile gate"
    else n2?
  let vf3 := { vf2 with tier := t3.toString }
  let (asCap, t4Str) := AIRLean.Verdict.assumptionGateJson vf3
  let t4 := tierOfCanonical t4Str
  let n4? := if n3?.isNone && asCap && t4 != t3 then
      some s!"{f.kernel} ({f.kind}): capped to SUSPECT by violated trust assumption"
    else n3?
  let knownMatches := (AIRLean.Verdict.known AIRLean.Verdict.knownBugs { vf3 with tier := t4.toString } macos).map
    fun (kb, ver) => Json.mkObj [
      ("id", .str kb.id), ("lib", .str kb.lib), ("title", .str kb.title),
      ("upstream", .str kb.upstream), ("version", jOptStr ver)]
  let det' := match n4? with
    | some why =>
      let b := match f.details with | .obj kv => Json.obj kv | _ => Json.mkObj []
      b.setObjVal! "demoted_reason" (.str why)
    | none => f.details
  ({ f with tier := t4, known := knownMatches, details := det' }, n4?)

private theorem gate_valid_canonical (vf : AIRLean.Verdict.Finding) (t : Tier)
    (ht : vf.tier = t.toString) (preview : Bool) :
    (AIRLean.Verdict.gate vf preview).2 = AIRLean.Verdict.CONFIRMED ∨
    (AIRLean.Verdict.gate vf preview).2 = AIRLean.Verdict.DEFINITE ∨
    (AIRLean.Verdict.gate vf preview).2 = AIRLean.Verdict.SUSPECT := by
  unfold AIRLean.Verdict.gate
  split
  · rw [ht]; cases t <;> simp [Tier.toString, AIRLean.Verdict.CONFIRMED, AIRLean.Verdict.DEFINITE, AIRLean.Verdict.SUSPECT]
  · split
    · unfold AIRLean.Verdict.previewCap
      split
      · rename_i s _ _
        split
        · rename_i hsb
          by_cases h1 : s = AIRLean.Verdict.CONFIRMED
          · exact .inl h1
          by_cases h2 : s = AIRLean.Verdict.DEFINITE
          · exact .inr (.inl h2)
          by_cases h3 : s = AIRLean.Verdict.SUSPECT
          · exact .inr (.inr h3)
          simp [AIRLean.Verdict.rank, h1, h2, h3] at hsb
        · exact .inr (.inr rfl)
      · exact .inr (.inr rfl)
    · rw [ht]; cases t <;> simp [Tier.toString, AIRLean.Verdict.CONFIRMED, AIRLean.Verdict.DEFINITE, AIRLean.Verdict.SUSPECT]

private theorem capCond_tier_rank (cond : Bool) (t : Tier) :
    AIRLean.Verdict.rank t.toString ≤
      AIRLean.Verdict.rank (tierOfCanonical (if cond then (true, AIRLean.Verdict.SUSPECT) else (false, t.toString)).2).toString := by
  cases cond <;> cases t <;> decide

private theorem hwGateWith_tier_rank (vf : AIRLean.Verdict.Finding) (t : Tier)
    (ht : vf.tier = t.toString) (prof? : Option AIRLean.Verdict.HardwareProfile) :
    AIRLean.Verdict.rank t.toString ≤
      AIRLean.Verdict.rank (tierOfCanonical (AIRLean.Verdict.hwGateWith vf prof?).2).toString := by
  unfold AIRLean.Verdict.hwGateWith
  cases prof? with
  | none => rw [ht]; exact capCond_tier_rank _ t
  | some p => rw [ht]; exact capCond_tier_rank _ t

private theorem assumptionGateJson_tier_rank (vf : AIRLean.Verdict.Finding) (t : Tier)
    (ht : vf.tier = t.toString) :
    AIRLean.Verdict.rank t.toString ≤
      AIRLean.Verdict.rank (tierOfCanonical (AIRLean.Verdict.assumptionGateJson vf).2).toString := by
  unfold AIRLean.Verdict.assumptionGateJson
  rw [ht]; exact capCond_tier_rank _ t

/-- Fail-closed invariant: `applyVerdictGate` never promotes a finding's tier. -/
theorem applyVerdictGate_never_promotes (preview : Bool)
    (prof? : Option AIRLean.Verdict.HardwareProfile) (macos : String) (f : PipelineFinding) :
    AIRLean.Verdict.rank f.tier.toString ≤
      AIRLean.Verdict.rank (applyVerdictGate preview prof? macos f).1.tier.toString := by
  unfold applyVerdictGate
  dsimp only
  let t1 : Tier := match AIRLean.Verdict.violation f.toVerdictFinding with | none => f.tier | some _ => .suspect
  have ht1 : AIRLean.Verdict.rank f.tier.toString ≤ AIRLean.Verdict.rank t1.toString := by
    dsimp only [t1]
    cases AIRLean.Verdict.violation f.toVerdictFinding
    · exact Nat.le_refl _
    · dsimp only; cases f.tier <;> decide
  let vf1 : AIRLean.Verdict.Finding := { f.toVerdictFinding with tier := t1.toString }
  let t2 : Tier := tierOfCanonical (AIRLean.Verdict.gate vf1 preview).2
  have ht2 : AIRLean.Verdict.rank t1.toString ≤ AIRLean.Verdict.rank t2.toString :=
    tier_rank_le_of_canonical (gate_valid_canonical vf1 t1 rfl preview) (AIRLean.Verdict.gate_rank vf1 preview)
  let vf2 : AIRLean.Verdict.Finding := { vf1 with tier := t2.toString }
  let t3 : Tier := tierOfCanonical (AIRLean.Verdict.hwGateWith vf2 prof?).2
  have hhw : AIRLean.Verdict.rank t2.toString ≤ AIRLean.Verdict.rank t3.toString :=
    hwGateWith_tier_rank vf2 t2 rfl prof?
  let vf3 : AIRLean.Verdict.Finding := { vf2 with tier := t3.toString }
  have has : AIRLean.Verdict.rank t3.toString ≤
      AIRLean.Verdict.rank (tierOfCanonical (AIRLean.Verdict.assumptionGateJson vf3).2).toString :=
    assumptionGateJson_tier_rank vf3 t3 rfl
  exact Nat.le_trans ht1 (Nat.le_trans ht2 (Nat.le_trans hhw has))

private def enforceSealsAux :
    List AIRLean.Verdict.Seal.Record → List PipelineFinding → List PipelineFinding × List String
  | _, [] => ([], [])
  | recs, f :: fs =>
    if AIRLean.Verdict.Seal.isStrong f.tier.toString then
      match AIRLean.Verdict.Seal.consumeFirst (·.matches f.toSealClaim) recs with
      | some rest =>
        let (fs', notes) := enforceSealsAux rest fs
        (f :: fs', notes)
      | none =>
        let det := match f.details with | .obj kv => Json.obj kv | _ => Json.mkObj []
        let f' : PipelineFinding :=
          { f with tier := .suspect, details := det.setObjVal! "demoted_reason" (.str "unsealed strong finding") }
        let note := s!"{f.kernel} ({f.kind}): unsealed strong finding demoted to SUSPECT"
        let (fs', notes) := enforceSealsAux recs fs
        (f' :: fs', note :: notes)
    else
      let (fs', notes) := enforceSealsAux recs fs
      (f :: fs', notes)

/-- Fail-closed seal enforcement: every `CONFIRMED`/`DEFINITE` finding must consume a matching
    `Verdict.Seal.Record`; unsealed strong findings are demoted to `SUSPECT`. -/
def enforceSeals (records : List AIRLean.Verdict.Seal.Record) (fs : List PipelineFinding) :
    List PipelineFinding × List String :=
  enforceSealsAux records fs

private theorem enforceSealsAux_verify :
    ∀ (recs : List AIRLean.Verdict.Seal.Record) (fs : List PipelineFinding),
      AIRLean.Verdict.Seal.verifySealsAux recs ((enforceSealsAux recs fs).1.map PipelineFinding.toSealClaim) = []
  | _, [] => rfl
  | recs, f :: fs => by
    unfold enforceSealsAux
    by_cases hs : AIRLean.Verdict.Seal.isStrong f.tier.toString = true
    · simp only [hs, ↓reduceIte]
      cases hcf : AIRLean.Verdict.Seal.consumeFirst (·.matches f.toSealClaim) recs with
      | some rest =>
        have hs' : AIRLean.Verdict.Seal.isStrong f.toSealClaim.tier = true := hs
        simp only [List.map_cons, AIRLean.Verdict.Seal.verifySealsAux, hs', ↓reduceIte, hcf]
        exact enforceSealsAux_verify rest fs
      | none =>
        simp only [List.map_cons, AIRLean.Verdict.Seal.verifySealsAux, PipelineFinding.toSealClaim,
          Tier.toString, AIRLean.Verdict.Seal.isStrong, AIRLean.Verdict.Seal.CONFIRMED,
          AIRLean.Verdict.Seal.DEFINITE]
        exact enforceSealsAux_verify recs fs
    · have hsf : AIRLean.Verdict.Seal.isStrong f.tier.toString = false := by
        cases h : AIRLean.Verdict.Seal.isStrong f.tier.toString <;> simp_all
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.map_cons, AIRLean.Verdict.Seal.verifySealsAux,
        PipelineFinding.toSealClaim]
      exact enforceSealsAux_verify recs fs

/-- Fail-closed sealing theorem: after `enforceSeals`, `Verdict.Seal.verifySeals` always succeeds
    with zero unsealed findings. -/
theorem enforceSeals_all_strong_sealed (records : List AIRLean.Verdict.Seal.Record)
    (fs : List PipelineFinding) :
    AIRLean.Verdict.Seal.verifySeals records ((enforceSeals records fs).1.map PipelineFinding.toSealClaim) = [] :=
  enforceSealsAux_verify records fs

/-- Honest stage completion rule for Stage A GPU replay and Stage D differential execution:
    never reports `.passed` unless at least one launch actually executed (`replayed > 0`) and
    zero errors or skipped launches occurred. -/
def decideReplayStageStatus (enabled hasFail : Bool) (replayed total errors : Nat) :
    AIRLean.Verdict.StopReasons.CheckStatus :=
  if !enabled then .notRequested
  else if hasFail then .failed
  else if replayed == 0 then .notRun
  else if errors > 0 || replayed < total then .incomplete
  else .passed

/-- Fail-closed invariant: Stage A / Stage D can never report `.passed` when 0 launches executed. -/
theorem decideReplayStageStatus_zero_never_passed (enabled hasFail : Bool) (total errors : Nat) :
    decideReplayStageStatus enabled hasFail 0 total errors ≠ .passed := by
  cases enabled <;> cases hasFail <;> simp [decideReplayStageStatus]

/-- Honest stage completion rule for Stage B / Stage C evaluation stages:
    never reports `.passed` unless enabled, zero failing findings, at least one launch actually
    evaluated (`ran = true`), and coverage is complete (`incomplete = false`). -/
def decideEvalStageStatus (enabled hasFail ran incomplete : Bool) :
    AIRLean.Verdict.StopReasons.CheckStatus :=
  if !enabled then .notRequested
  else if hasFail then .failed
  else if !ran then .notRun
  else if incomplete then .incomplete
  else .passed

/-- Fail-closed invariant: Stage B / Stage C can never report `.passed` when nothing ran. -/
theorem decideEvalStageStatus_not_ran_never_passed (enabled hasFail incomplete : Bool) :
    decideEvalStageStatus enabled hasFail false incomplete ≠ .passed := by
  cases enabled <;> cases hasFail <;> cases incomplete <;> simp [decideEvalStageStatus]

/-- Fail-closed invariant: Stage B / Stage C can never report `.passed` when coverage is incomplete. -/
theorem decideEvalStageStatus_incomplete_never_passed (enabled hasFail ran : Bool) :
    decideEvalStageStatus enabled hasFail ran true ≠ .passed := by
  cases enabled <;> cases hasFail <;> cases ran <;> simp [decideEvalStageStatus]

/-- Honest stage completion rule for inter-dispatch hazard analysis:
    never reports `.passed` unless enabled, zero failing findings, an `.events.jsonl` trace exists
    and parsed cleanly, AND inter-dispatch ordering was verified. -/
def decideInterDispatchStatus (enabled hasFail hasEvents eventsParseOk orderingChecked : Bool) :
    AIRLean.Verdict.StopReasons.CheckStatus :=
  if !enabled then .notRequested
  else if hasFail then .failed
  else if !hasEvents then .notRun
  else if !eventsParseOk || !orderingChecked then .incomplete
  else .passed

/-- Fail-closed invariant: inter-dispatch hazard stage never reports `.passed` without `.events.jsonl`. -/
theorem decideInterDispatchStatus_no_events_never_passed
    (enabled hasFail eventsParseOk orderingChecked : Bool) :
    decideInterDispatchStatus enabled hasFail false eventsParseOk orderingChecked ≠ .passed := by
  cases enabled <;> cases hasFail <;> simp [decideInterDispatchStatus]

/-- Fail-closed invariant: inter-dispatch hazard stage never reports `.passed` when pair ordering
    was not verified. -/
theorem decideInterDispatchStatus_unverified_never_passed
    (enabled hasFail hasEvents eventsParseOk : Bool) :
    decideInterDispatchStatus enabled hasFail hasEvents eventsParseOk false ≠ .passed := by
  cases enabled <;> cases hasFail <;> cases hasEvents <;> cases eventsParseOk <;>
    simp [decideInterDispatchStatus]

/-- Resolve active `HardwareProfile` from explicit `--target-profile` slug or metal-host info JSON + OS build. -/
def resolveActiveProfile (targetSlug? : Option String) (gpuInfo? : Option Json)
    (hostMacos : String := "") (hostBuild : String := "") :
    Option AIRLean.Verdict.HardwareProfile × String :=
  match targetSlug? with
  | some slug =>
    let norm := slug.trimAscii.toString.toLower
    let prof? := AIRLean.Verdict.testedProfiles.find? fun p => p.id.toLower == norm
    (prof?, (prof?.map (·.macos)).getD hostMacos)
  | none =>
    match gpuInfo? with
    | some j =>
      let fam := jStr j "gpu_family"
      let mac := (jStrNE? j "macos_version").getD hostMacos
      let bld := (jStrNE? j "os_build").getD hostBuild
      let chip := (jStrNE? j "name").getD (jStr j "device")
      let prof? :=
        if !fam.isEmpty && !mac.isEmpty && !bld.isEmpty && !chip.isEmpty then
          AIRLean.Verdict.profileFor fam mac bld chip
        else none
      (prof?, mac)
    | none => (none, hostMacos)

/-- Query macOS `(productVersion, buildVersion)` via `sw_vers` for hardware profile matching. -/
def detectMacosBuildIO : IO (String × String) := do
  let runOne (flag : String) : IO String := do
    try
      let out ← IO.Process.output { cmd := "sw_vers", args := #[flag] }
      pure (if out.exitCode == 0 then out.stdout.trimAscii.toString else "")
    catch _ => pure ""
  pure (← runOne "-productVersion", ← runOne "-buildVersion")

/-- Gate and seal-verify a batch of candidate findings.
    Independent deciders (`airlean-check`, `verdictcheck`, `hazardcheck`, `fuzzcheck`, `leaneval`)
    emit and log their own seals when verifying findings; this function never forges or appends
    seals on behalf of deciders and strictly demotes any unsealed strong finding to `SUSPECT`. -/
def gateAndSealFindings (preview : Bool) (prof? : Option AIRLean.Verdict.HardwareProfile)
    (macos : String) (seals : List AIRLean.Verdict.Seal.Record) (fs : List PipelineFinding) :
    IO (List PipelineFinding × List String) := do
  let mut gated : Array PipelineFinding := #[]
  let mut notes : Array String := #[]
  for f in fs do
    let (f', note?) := applyVerdictGate preview prof? macos f
    gated := gated.push f'
    if let some n := note? then notes := notes.push n
  let (sealed, sealNotes) := enforceSeals seals gated.toList
  pure (sealed, notes.toList ++ sealNotes)

/-- Append seals to `AIRLEAN_SEAL_LOG` strictly AFTER `gateAndSealFindings` has run, so demoted
    findings never leak stale seals. -/
def logVerifiedSealsIO (gatedFindings : List PipelineFinding) (seals : List AIRLean.Verdict.Seal.Record) :
    IO Unit := do
  let mut remaining := seals
  for f in gatedFindings do
    if AIRLean.Verdict.Seal.isStrong f.tier.toString then
      let claim := f.toSealClaim
      match remaining.find? (·.matches claim) with
      | some matched =>
        if let some rest := AIRLean.Verdict.Seal.consumeFirst (·.matches claim) remaining then
          remaining := rest
        AIRLean.Verdict.Seal.appendRecord matched
      | none => pure ()

/-- Render a concise human-readable text report for `PipelineResult`.
    Hides `SUSPECT` findings unless `showAll` is true (`--all`). -/
def renderPipelineText (r : PipelineResult) (showAll : Bool := false) : String :=
  let header :=
    s!"AIRLean Native Pipeline ({r.recording})\n" ++
    s!"Status: {r.status.toString} (exit {r.exitCode})\n" ++
    s!"Coverage: {r.coverage.full}/{r.coverage.launches} full" ++
    (if r.coverage.sampled > 0 then s!", {r.coverage.sampled} sampled" else "") ++
    (if r.coverage.appleReplayed > 0 then s!", {r.coverage.appleReplayed} apple-replayed" else "")
  let visible := if showAll then r.findings else r.findings.filter (·.tier != .suspect)
  let hiddenSuspects := if showAll then 0 else (r.findings.filter (·.tier == .suspect)).length
  let findingLines :=
    if visible.isEmpty then ["Findings: 0"]
    else s!"Findings: {visible.length}" :: visible.map fun f =>
      let sup := if f.suppressed then s!" [suppressed: {f.suppressedReason}]" else ""
      let loc := if !f.src.isEmpty then f.src else s!"line {f.line}"
      s!"  [{f.tier.toString.toUpper}] {f.kind} in {f.kernel} ({loc}): {f.message}{sup}"
  let hiddenNote :=
    if hiddenSuspects > 0 then [s!"({hiddenSuspects} suspect finding(s) hidden; pass --all to show)"] else []
  let bulletSec (hdr : String) (xs : List String) :=
    if xs.isEmpty then [] else hdr :: xs.map ("  - " ++ ·)
  String.intercalate "\n" ([header] ++ findingLines ++ hiddenNote ++
    bulletSec "Tool failures:" r.toolFailures ++ bulletSec "Untrusted:" r.untrusted) ++ "\n"

/-- Format `PipelineResult` into `text`, `json`, `sarif`, `junit`, `github`, `markdown`, `xcode`,
    `html`, or `suppress` directly via `AIRLean.Report.Formats`. -/
def formatPipelineResult (fmt : String) (r : PipelineResult) (cwd? : Option String := none)
    (showAll : Bool := false) : String :=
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
  | _ => renderPipelineText r showAll

/-! ## Pure IO helpers (Metal toolchain, metal-host, case synthesis, in-process Stage B/C) -/

private def isUnsafeSearchRoot (dir : System.FilePath) : Bool :=
  let s := dir.normalize.toString
  s == "/" || s == "/tmp" || s == "/private/tmp" || s == "/var" || s == "/private/var" ||
  s == "/var/tmp" || s == "/private/var/tmp" || s == "/Users"

private def isRegularFile (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok md => pure (md.type == .file)
  | .error _ => pure false

private def findExistingFile : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do if ← isRegularFile p then pure (some p) else findExistingFile ps

private def walkBoundedRel (base : System.FilePath) (segs : List String) : Option System.FilePath :=
  let rec go (cur : System.FilePath) : List String → Option System.FilePath
    | [] => some cur
    | ".." :: rest =>
      if isUnsafeSearchRoot cur then none
      else match cur.parent with
        | none => none
        | some p => if p == cur || isUnsafeSearchRoot p then none else go p rest
    | s :: rest => go (cur / System.FilePath.mk s) rest
  if isUnsafeSearchRoot base then none else go base segs

private def appDirCandidates (subPaths : List (List String)) : IO (List System.FilePath) := do
  let appRes : Except String System.FilePath ←
    try pure (.ok (← IO.appPath))
    catch e => pure (.error (toString e))
  match appRes with
  | .error _ => pure []
  | .ok app =>
    match app.parent with
    | none => pure []
    | some dir =>
      pure <| subPaths.filterMap (walkBoundedRel dir)

/-- Locate the standalone `airlean-metal-host` binary (outside Lean's TCB).
    Searches explicit path, `AIRLEAN_METAL_HOST`, and `IO.appPath`-relative locations BEFORE
    CWD-relative paths so invoking `airlean-bin` from an arbitrary working directory always finds
    its sibling/repo `airlean-metal-host`. -/
def findMetalHostBin (explicit? : Option String := none) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← isRegularFile fp then pure (some fp) else pure none
  | none =>
    let envCands : List System.FilePath := match ← IO.getEnv "AIRLEAN_METAL_HOST" with
      | some p => if p.isEmpty then [] else [System.FilePath.mk p]
      | none => []
    let appCands ← appDirCandidates [
      ["airlean-metal-host"],
      ["..", "bin", "airlean-metal-host"],
      ["..", "..", "..", "..", "out", "bin", "airlean-metal-host"],
      ["..", "..", "..", "out", "bin", "airlean-metal-host"],
      ["..", "..", "out", "bin", "airlean-metal-host"],
      ["..", "out", "bin", "airlean-metal-host"]
    ]
    let cwdCands : List System.FilePath ← do
      let cwdRes : Except String System.FilePath ←
        try pure (.ok (← IO.currentDir))
        catch e => pure (.error (toString e))
      match cwdRes with
      | .error _ => pure []
      | .ok cwd =>
        pure <| ([
          ["out", "bin", "airlean-metal-host"],
          ["..", "out", "bin", "airlean-metal-host"],
          [".build", "airlean-metal-host"]
        ]).filterMap (walkBoundedRel cwd)
    findExistingFile (envCands ++ appCands ++ cwdCands)

/-- Locate the standalone `airlean-metal-host` binary (outside Lean's TCB). -/
def locateMetalHost (explicit? : Option String := none) : IO (Option System.FilePath) :=
  findMetalHostBin explicit?

/-- Query `airlean-metal-host --info` via `IO.Process`. -/
def runMetalHostInfo (explicitBin? : Option String := none) : IO (Except String Json) := do
  let resolved? ← findMetalHostBin explicitBin?
  let effBin? := (resolved?.map (·.toString)) <|> explicitBin?
  match ← AIRLean.Native.MetalHost.runHostJson effBin? #["--info"] ""
      [System.FilePath.mk ".build/airlean-metal-host"] with
  | .error e => pure (.error e)
  | .ok (j, stderr, exitCode) =>
    if exitCode == 0 then pure (.ok j)
    else
      let err := stderr.trimAscii.toString
      pure (.error (if !err.isEmpty then err else s!"airlean-metal-host exited with code {exitCode}"))

private def readValidRcpFile (p : System.FilePath) : IO (Except String ByteArray) := do
  try
    if !(← p.pathExists) then return .error "not found"
    let bs ← IO.FS.readBinFile p
    if bs.size == 1 <<< 23 then pure (.ok bs) else pure (.error "wrong rcp table size")
  catch e => pure (.error (toString e))

/-- Load a cached 8 MiB Apple GPU reciprocal table (`rcp` for fast fp32 `fdiv`) when available.
    Checks `AIRLEAN_RCP`, then `out/cache/rcp` relative to `IO.appPath` and CWD, preferring the
    exact `<chip>_<osBuild>.raw` entry and falling back to any valid 8 MiB `.raw` table in cache. -/
def loadCachedRcpTableIO (chipName osBuild : String) : IO (Option ByteArray) := do
  if let some envP ← IO.getEnv "AIRLEAN_RCP" then
    if !envP.isEmpty then
      if let .ok bs ← readValidRcpFile (System.FilePath.mk envP) then return some bs
  let appDirs ← appDirCandidates [
    ["..", "..", "..", "..", "out", "cache", "rcp"],
    ["..", "..", "..", "out", "cache", "rcp"],
    ["..", "..", "out", "cache", "rcp"],
    ["..", "cache", "rcp"]
  ]
  let dirs := appDirs ++ [System.FilePath.mk "out/cache/rcp", System.FilePath.mk "../out/cache/rcp"]
  let exactName? : Option String :=
    if !chipName.isEmpty && !osBuild.isEmpty then
      some s!"{chipName.replace " " "_"}_{osBuild}.raw"
    else none
  for d in dirs do
    if !(← d.pathExists) then continue
    if let some nm := exactName? then
      if let .ok bs ← readValidRcpFile (d / nm) then return some bs
    let entriesRes : Except String (Array IO.FS.DirEntry) ←
      try pure (.ok (← d.readDir))
      catch e => pure (.error (toString e))
    if let .ok entries := entriesRes then
      for ent in entries do
        if ent.fileName.endsWith ".raw" then
          if let .ok bs ← readValidRcpFile ent.path then return some bs
  pure none

/-- True iff `AIRLEAN_NO_GPU` is set to any non-empty value (matches Python `airlean/` and `interpose.m`). -/
def isNoGpuEnvSet : IO Bool := do
  pure ((← IO.getEnv "AIRLEAN_NO_GPU").any (!·.isEmpty))

private def isSafeSeatbeltPath (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c.toNat ≥ 32 && c.toNat != 127 && c != '"' && c != '\\'

private def hasPathBoundary (pfx p : String) : Bool :=
  p == pfx || p.startsWith (pfx ++ "/")

/-- True iff `p` is a trusted Apple developer toolchain path with exact directory/`.app` boundaries
    (rejects lookalikes such as `/Applications/XcodeEvil` or `/Library/DeveloperEvil`). -/
def isTrustedDeveloperDir (p : String) : Bool :=
  if hasPathBoundary "/Library/Developer/CommandLineTools" p || hasPathBoundary "/System/Library/Developer" p then
    true
  else if p.startsWith "/Applications/Xcode" then
    let afterApps := (p.drop 14).toString
    let bundle := String.ofList (afterApps.toList.takeWhile (· != '/'))
    bundle.endsWith ".app" && bundle.length > 4
  else false

/-- True iff `p` contains a `..` path segment. -/
private def hasDotDotSeg (p : String) : Bool :=
  (p.splitOn "/").contains ".."

/-- True iff `p` lies under Apple system library prefixes (`/System/` or `/usr/lib/`) without `..` traversal. -/
def isAppleCodePath (p : String) : Bool :=
  !hasDotDotSeg p && (p.startsWith "/System/" || p.startsWith "/usr/lib/")

/-- True iff a finding `code` tag names an Apple system library without `..` traversal. -/
def isAppleCodeTag (codeTag : String) : Bool :=
  codeTag.startsWith "lib:" && isAppleCodePath (codeTag.drop 4).toString

private def pathAncestors (p : System.FilePath) : List String := Id.run do
  let mut out : List String := []
  let mut cur : Option System.FilePath := some p
  for _ in [0:64] do
    let some d := cur | break
    let s := d.toString
    if !s.isEmpty && !out.contains s then out := s :: out
    if d.parent == some d then break
    cur := d.parent
  return out

private def validatedDeveloperDirIO : IO (Option String) := do
  match ← IO.getEnv "DEVELOPER_DIR" with
  | none => pure none
  | some dd =>
    if dd.isEmpty then pure none
    else
      try
        let rp := (← IO.FS.realPath dd).toString
        pure (if isSafeSeatbeltPath rp && isTrustedDeveloperDir rp then some rp else none)
      catch e =>
        IO.eprintln s!"airlean: warning: ignoring invalid DEVELOPER_DIR '{dd}': {e}"
        pure none

private def toolchainRootOf (exe : System.FilePath) : System.FilePath := Id.run do
  let mut cur := exe.parent
  for _ in [0:64] do
    let some d := cur | break
    if d.toString.endsWith ".xctoolchain" then return d
    if d.parent == some d then break
    cur := d.parent
  return (exe.parent.bind (·.parent)).bind (·.parent) |>.getD exe

private def findXcrunToolSandboxed (tool : String) (devDir? : Option String) :
    IO (Except String (System.FilePath × System.FilePath)) := do
  let envArgs : Array String := #["-i", "PATH=/usr/bin:/bin"] ++
    (match devDir? with | some dd => #[s!"DEVELOPER_DIR={dd}"] | none => #[]) ++
    #["/usr/bin/xcrun", "-sdk", "macosx", "--find", tool]
  let out ← IO.Process.output { cmd := "/usr/bin/env", args := envArgs }
  if out.exitCode != 0 then
    return .error s!"xcrun --find {tool} failed (exit {out.exitCode}): {out.stderr.trimAscii.toString.take 240}"
  let exe := out.stdout.trimAscii.toString
  if exe.isEmpty then return .error s!"xcrun --find {tool} returned empty path"
  let realExe ← try IO.FS.realPath exe
    catch e => return .error s!"cannot resolve realPath for {tool} '{exe}': {e}"
  let root ← try IO.FS.realPath (toolchainRootOf realExe)
    catch e => return .error s!"cannot resolve toolchain root for '{realExe}': {e}"
  pure (.ok (realExe, root))

private def runToolProcess (cmd : String) (args : Array String) (workDir : String)
    (untrusted : Bool) (timeoutSec : Nat := 60) : IO IO.Process.Output := do
  if !untrusted then
    IO.Process.output { cmd, args }
  else
    let absDir ← IO.FS.realPath workDir
    let dirStr := absDir.toString
    if !isSafeSeatbeltPath dirStr || dirStr == "/" then
      throw (IO.userError s!"unsafe temp directory path for --untrusted sandbox: {dirStr}")
    let devDir? ← validatedDeveloperDirIO
    let mcacheDir := dirStr ++ "/mcache"
    let (effCmd, effArgs, extraReadRoots) ←
      if cmd == "xcrun" && args.size >= 3 && args[0]! == "-sdk" && args[1]! == "macosx" &&
         (args[2]! == "metal" || args[2]! == "metal-opt") then
        let tool := args[2]!
        match ← findXcrunToolSandboxed tool devDir? with
        | .error e => throw (IO.userError e)
        | .ok (realExe, tcRoot) =>
          let exeStr := realExe.toString
          let rootStr := tcRoot.toString
          if !isSafeSeatbeltPath exeStr || !isSafeSeatbeltPath rootStr || rootStr == "/" then
            throw (IO.userError s!"unsafe toolchain path for --untrusted sandbox: {rootStr}")
          let rest := args.extract 3 args.size
          let finalArgs := if tool == "metal" then
              IO.FS.createDirAll mcacheDir *> pure (#[s!"-fmodules-cache-path={mcacheDir}"] ++ rest)
            else pure rest
          pure (exeStr, ← finalArgs, [rootStr])
      else
        let resolved? ← if cmd.contains '/' then
            try some <$> IO.FS.realPath cmd
            catch e =>
              match e with
              | .noFileOrDirectory .. => pure none
              | other => throw other
          else pure none
        let extra := match resolved? with
          | some p =>
            let s := (toolchainRootOf p).toString
            if isSafeSeatbeltPath s && s != "/" && (hasPathBoundary "/opt/homebrew" s || isTrustedDeveloperDir s) then [s]
            else []
          | none => []
        pure (cmd, args, extra)
    let envArgs : Array String := #[
      "-i", "PATH=/usr/bin:/bin:/usr/sbin:/sbin",
      s!"TMPDIR={dirStr}", s!"CLANG_MODULE_CACHE_PATH={mcacheDir}", "AIRLEAN_UNTRUSTED=1"] ++
      (match devDir? with | some dd => #[s!"DEVELOPER_DIR={dd}"] | none => #[])
    let readRoots := (extraReadRoots ++ devDir?.toList).filter fun r => isSafeSeatbeltPath r && r != "/"
    let extraReads := readRoots.map fun r => s!" (subpath \"{r}\")"
    let execToolLits :=
      if effCmd.startsWith "/" && isSafeSeatbeltPath effCmd then s!" (literal \"{effCmd}\")" else ""
    let execRoots := readRoots.map fun r => s!" (subpath \"{r}\")"
    let ancMetaList :=
      ([absDir, System.FilePath.mk "/Library/Developer"] ++ readRoots.map System.FilePath.mk).foldl
        (fun acc p => (pathAncestors p).foldl (fun a s => if isSafeSeatbeltPath s && !a.contains s then s :: a else a) acc) []
    let ancMeta := String.intercalate " " (ancMetaList.map fun a => s!"(literal \"{a}\")")
    let profile :=
      "(version 1)\n(deny default)\n" ++
      s!"(allow process-exec (literal \"/usr/bin/env\") (literal \"/usr/bin/perl\") (subpath \"/bin\"){execToolLits}{String.intercalate "" execRoots})\n" ++
      "(allow process-fork sysctl-read)\n" ++
      "(allow file-map-executable)\n" ++
      s!"(allow file-read-metadata {ancMeta} (subpath \"/usr\") (subpath \"/bin\") (subpath \"/sbin\") " ++
      "(subpath \"/System\") (subpath \"/Library/Developer\") (subpath \"/private/var/select\") " ++
      s!"(subpath \"{dirStr}\"){String.intercalate "" extraReads})\n" ++
      "(allow file-read* (literal \"/\") (subpath \"/usr\") (subpath \"/bin\") (subpath \"/sbin\") " ++
      "(subpath \"/System\") (subpath \"/Library/Developer\") (subpath \"/private/var/select\") " ++
      "(literal \"/dev/null\") (literal \"/dev/random\") (literal \"/dev/urandom\") " ++
      s!"(subpath \"{dirStr}\"){String.intercalate "" extraReads})\n" ++
      "(deny file-read* (subpath \"/usr/local\"))\n" ++
      s!"(allow file-write* (subpath \"{dirStr}\") (literal \"/dev/null\"))\n"
    IO.Process.output {
      cmd := "/usr/bin/sandbox-exec",
      args := #["-p", profile, "/usr/bin/env"] ++ envArgs ++
        #["/usr/bin/perl", "-e", "alarm shift; exec @ARGV or die \"exec failed: $!\\n\"", toString timeoutSec, effCmd] ++ effArgs,
      cwd := some absDir
    }

private def maxUntrustedMetalBytes : Nat := 64 * 1024 * 1024
private def maxUntrustedAirBytes : Nat := 256 * 1024 * 1024

private def checkUntrustedRegularFile (path : String) (cap : Nat) (label : String) : IO (Except String Unit) := do
  let md ← try (System.FilePath.mk path).symlinkMetadata
    catch e => return .error s!"cannot stat {label} '{path}': {e}"
  if md.type != .file then
    return .error s!"refused non-regular {label} '{path}' under --untrusted"
  if md.byteSize.toNat > cap then
    return .error s!"{label} '{path}' has {md.byteSize.toNat} bytes, above the {cap} byte --untrusted cap"
  pure (.ok ())

/-- Compile a `.metal` file to LLVM/AIR textual IR (`.ll`) using `xcrun -sdk macosx metal`.
    When `untrusted` is true, validates regular-file / 64 MiB cap and isolates compilation under
    a strict `(deny default)` `sandbox-exec` profile (no network, reads/writes tightly confined),
    minimal `env -i` with `AIRLEAN_UNTRUSTED=1`, and a 60s timeout. -/
def compileMetalToLl (metalPath llOutPath : String) (extraFlags : List String := [])
    (untrusted : Bool := false) : IO (Except String Unit) := do
  try
    if untrusted then
      match ← checkUntrustedRegularFile metalPath maxUntrustedMetalBytes "Metal source" with
      | .ok () => pure ()
      | .error e => return .error e
    let llOutFp := System.FilePath.mk llOutPath
    let rawOutDir := (llOutFp.parent.getD (System.FilePath.mk ".")).toString
    let (effMetalPath, effLlOutPath, outDir) ← if untrusted then do
        let rpMetal ← IO.FS.realPath metalPath
        let rpOutDir ← IO.FS.realPath rawOutDir
        pure (rpMetal.toString, (rpOutDir / (llOutFp.fileName.getD "kernel.ll")).toString, rpOutDir.toString)
      else pure (metalPath, llOutPath, rawOutDir)
    let args : Array String :=
      #["-sdk", "macosx", "metal", "-x", "metal", "-S", "-emit-llvm"] ++
      extraFlags.toArray ++ #["-o", effLlOutPath, "-c", "--", effMetalPath]
    let out ← runToolProcess "xcrun" args outDir untrusted 60
    if out.exitCode == 0 then pure (.ok ())
    else
      let err := out.stderr.trimAscii.toString
      pure (.error (if !err.isEmpty then err else s!"xcrun metal exited with status {out.exitCode}"))
  catch e => pure (.error s!"failed to invoke xcrun metal: {e}")

/-- Scan only the MTLB function table header (without extracting or hashing bitcode) to select
    the first kernel name (or first function name) for untrusted `findBitcodeRange` validation. -/
private def selectUntrustedMetallibFnName (data : ByteArray) : Except String String := Id.run do
  if data.size < 0x58 then return .error "metallib shorter than 0x58-byte header"
  if !AIRLean.IR.Metallib.hasMagic data then return .error "not a metallib (missing MTLB magic)"
  let flOff := AIRLean.IR.Metallib.readU64LE data 0x18
  let flSize := AIRLean.IR.Metallib.readU64LE data 0x20
  let bcOff := AIRLean.IR.Metallib.readU64LE data 0x48
  if flOff < 0x58 || bcOff < 0x58 then return .error "metallib section offset overlaps 0x58-byte header"
  if flOff + flSize + 4 > data.size then return .error "metallib function table lies past end of file"
  let count := AIRLean.IR.Metallib.readU32LE data flOff
  if count * 4 > flSize then return .error "metallib function count exceeds table size"
  let mut p := flOff + 4
  let flEnd := flOff + flSize + 4
  let mut first? : Option String := none
  for _ in [0:count] do
    if p + 4 > flEnd then return .error "truncated metallib function entry"
    let sz := AIRLean.IR.Metallib.readU32LE data p
    if sz < 4 || p + sz > flEnd then return .error "malformed metallib function entry size"
    let mut q := p + 4
    let entryEnd := p + sz
    let mut name? : Option String := none
    let mut isKernel := false
    while q + 4 ≤ entryEnd do
      if AIRLean.IR.Metallib.tagEq4 data q 0x45 0x4e 0x44 0x54 then break
      if q + 6 > entryEnd then return .error "truncated metallib tag"
      let ln := (AIRLean.IR.Metallib.readU16LE data (q + 4)).toNat
      let valStart := q + 6
      let valEnd := valStart + ln
      if valEnd > entryEnd then return .error "metallib tag extends past entry"
      if AIRLean.IR.Metallib.tagEq4 data q 0x4e 0x41 0x4d 0x45 then
        let some s := AIRLean.IR.Metallib.readCStr? data valStart valEnd
          | return .error "metallib NAME tag contains invalid UTF-8"
        name? := some s
      else if AIRLean.IR.Metallib.tagEq4 data q 0x54 0x59 0x50 0x45 && ln ≥ 1 then
        if data.get! valStart == 2 then isKernel := true
      q := valEnd
    if let some n := name? then
      if isKernel then return .ok n
      if first?.isNone then first? := some n
    p := entryEnd
  match first? with
  | some n => return .ok n
  | none => return .error "no matching function in metallib"

/-- Disassemble a `.metallib` (or its sliced embedded bitcode) to `.ll` via `xcrun` / `llvm-dis`.
    When `untrusted` is true, enforces regular-file check, 256 MiB input cap, strict
    `Rec.Metallib.findBitcodeRange` validation BEFORE any full `parseMetallib` extraction/hashing
    (`bcOff >= 0x58`, no table overlap, no duplicate names), and `Rec.Metallib.disassembleBitcode`
    (deny-default `sandbox-exec`, 256 MiB output cap, scrubbed env, timeout). -/
def disassembleMetallibToLl (metallibPath llOutPath : String) (kernel? : Option String := none)
    (untrusted : Bool := false) : IO (Except String Unit) := do
  try
    if untrusted then
      match ← checkUntrustedRegularFile metallibPath maxUntrustedAirBytes "metallib" with
      | .ok () => pure ()
      | .error e => return .error e
    let bytes ← IO.FS.readBinFile metallibPath
    if untrusted then
      let targetFn ← match kernel? with
        | some k => pure k
        | none =>
          match selectUntrustedMetallibFnName bytes with
          | .ok n => pure n
          | .error e => return .error s!"metallib validation failed: {e}"
      let (bcOff, bcSz) ← match AIRLean.Rec.Metallib.findBitcodeRange bytes targetFn with
        | .ok r => pure r
        | .error e => return .error s!"metallib validation failed: {e}"
      let bc := bytes.extract bcOff (bcOff + bcSz)
      if bc.size < 4 then return .error s!"bitcode for '{targetFn}' is too short"
      let okMagic := AIRLean.IR.Metallib.tagEq4 bc 0 0xde 0xc0 0x17 0x0b ||
        AIRLean.IR.Metallib.tagEq4 bc 0 0x42 0x43 0xc0 0xde
      if !okMagic then return .error s!"unexpected bitcode magic for '{targetFn}'"
      match ← AIRLean.Rec.Metallib.disassembleBitcode bc (untrusted := true) with
      | .error e => return .error s!"unable to disassemble metallib bitcode: {e}"
      | .ok llBytes =>
        IO.FS.writeBinFile llOutPath llBytes
        pure (.ok ())
    else
      match AIRLean.IR.Metallib.parseMetallib bytes with
      | .error e => pure (.error s!"metallib parse failed: {e}")
      | .ok mlib =>
        let fn? : Option AIRLean.IR.Metallib.MetallibFn := match kernel? with
          | some k => mlib.functions.find? (fun f : AIRLean.IR.Metallib.MetallibFn => f.name == k)
          | none => (mlib.functions.find? (fun f : AIRLean.IR.Metallib.MetallibFn => f.kind == .kernel)) <|> mlib.functions.head?
        let some fn := fn? | return .error s!"no matching function in metallib '{metallibPath}'"
        let bcPath := llOutPath ++ ".bc"
        let outDir := ((System.FilePath.mk llOutPath).parent.getD (System.FilePath.mk ".")).toString
        IO.FS.writeBinFile bcPath fn.bitcode
        let deadlineMs := (← IO.monoMsNow) + 60000
        let tryDis (cmd : String) (args : Array String) : IO (Except String Unit) := do
          let nowMs ← IO.monoMsNow
          if nowMs >= deadlineMs then return .error "disassembly deadline exceeded"
          let remSec := max 1 ((deadlineMs - nowMs + 999) / 1000)
          try
            let out ← runToolProcess cmd args outDir false remSec
            pure (if out.exitCode == 0 then .ok () else .error out.stderr.trimAscii.toString)
          catch e => pure (.error (toString e))
        let candidates : List (String × Array String) := [
          ("xcrun", #["-sdk", "macosx", "metal-opt", "-S", bcPath, "-o", llOutPath]),
          ("llvm-dis", #["-o", llOutPath, bcPath]),
          ("/opt/homebrew/opt/llvm/bin/llvm-dis", #["-o", llOutPath, bcPath])
        ]
        let mut res : Except String Unit := .error ""
        let mut errs : Array String := #[]
        for (cmd, args) in candidates do
          match ← tryDis cmd args with
          | .ok () => res := .ok (); break
          | .error e => errs := errs.push s!"{cmd}: {e}"
        if !res.isOk then
          res := .error s!"unable to disassemble metallib bitcode: {String.intercalate "; " errs.toList}"
        try IO.FS.removeFile bcPath catch _ => pure ()
        pure res
  catch e => pure (.error s!"cannot read metallib '{metallibPath}': {e}")

/-- Produce a textual AIR `.ll` file inside `workDir` from a `.ll`, `.metal`, or `.metallib` path. -/
def extractAirFromPath (inputPath workDir : String) (kernel? : Option String := none)
    (extraFlags : List String := []) (untrusted : Bool := false) : IO (Except String String) := do
  let llPath := (System.FilePath.mk workDir / "kernel.ll").toString
  if inputPath.endsWith ".ll" then
    try
      if untrusted then
        match ← checkUntrustedRegularFile inputPath maxUntrustedAirBytes "AIR file" with
        | .ok () => pure ()
        | .error e => return .error e
      IO.FS.writeFile llPath (← IO.FS.readFile inputPath)
      pure (.ok llPath)
    catch e => pure (.error s!"cannot read AIR file '{inputPath}': {e}")
  else if inputPath.endsWith ".metallib" then
    (·.map fun _ => llPath) <$> disassembleMetallibToLl inputPath llPath kernel? untrusted
  else
    (·.map fun _ => llPath) <$> compileMetalToLl inputPath llPath extraFlags untrusted

private def runStageOnCaseDir (act : ExceptT String IO Json) : IO (Except String Json) := do
  let res ← try act.run catch e =>
    pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]).compress)
  match res with
  | .ok j => pure (.ok j)
  | .error raw =>
    pure <| match AIRLean.Verdict.JsonLax.parse raw with
      | .ok j => .ok j | .error _ => .error raw

/-- Run Stage B / Stage D directly in-memory via `LeanEval.runInMemory` (zero disk I/O). -/
private def runStageBInMemory (caseJson : Json) (filesMap : Std.HashMap String ByteArray)
    (mod : AIRLean.IR.Module) (airSha256 : String) (setupInfo : Json := .null)
    (rcp? : Option ByteArray := none) (evalCache? : Option LeanEval.EvalCache := none) :
    IO (Except String (Json × Std.HashMap Nat (ByteArray × ByteArray))) := do
  let res ← try (LeanEval.runInMemory caseJson filesMap mod airSha256 setupInfo rcp? none (cache? := evalCache?)).run catch e =>
    pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]).compress)
  match res with
  | .ok pair => pure (.ok pair)
  | .error raw =>
    pure <| match AIRLean.Verdict.JsonLax.parse raw with
      | .ok j => .ok (j, {})
      | .error _ => .error raw

/-- Run Stage B directly in-process via `LeanEval.run` (zero subprocess, zero JSON-RPC). -/
def runStageBOnCaseDir (caseDir : System.FilePath) (rcp? : Option ByteArray := none) : IO (Except String Json) :=
  runStageOnCaseDir (LeanEval.run caseDir false rcp? none)

/-- Run Stage C symbolic search directly in-process via `AIRLean.Symb.Search.checkAllThreads`
    or `LeanEval.symb` with `emitSeal := false` so verified seals are only written post-gate by
    `logVerifiedSealsIO`. -/
def runStageCOnCaseDir (caseDir : System.FilePath) (cadical? : Option String := none) :
    IO (Except String Json) := do
  let cad ← cadical?.getDM LeanEval.cadicalPath
  runStageOnCaseDir do
    let c ← LeanEval.load caseDir none none
    let key := (c.case.getObjVal? "symb").toOption.getD (Json.mkObj [])
    if (key.getObjVal? "sizes").isOk then
      LeanEval.symb caseDir cad false none none (emitSeal := false)
    else
      let inp ← LeanEval.symbInput caseDir c cad
      let o := AIRLean.Symb.Search.SOpts.ofJson key
      pure (LeanEval.withSetup c (← AIRLean.Symb.Search.checkAllThreads inp o false (emitSeal := false)))

private def parseDim3List (xs : List Nat) (fallback : Nat × Nat × Nat := (1, 1, 1)) :
    Nat × Nat × Nat :=
  match xs with
  | [x] => (max 1 x, 1, 1)
  | [x, y] => (max 1 x, max 1 y, 1)
  | x :: y :: z :: _ => (max 1 x, max 1 y, max 1 z)
  | [] => fallback

private def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 1 else max 1 ((a + b - 1) / b)

private def buildEvalMessage (kind rule : String) (fact extra : Json) (explicit? : Option String) : String :=
  match explicit? with
  | some m => m
  | none =>
    let alloc := jStr fact "alloc" (jStr extra "alloc")
    let off? := jGet? fact "offset"
    let bytes? := jGet? fact "bytes"
    let size? := jGet? fact "size"
    match kind, off?, bytes?, size? with
    | "oob-read", some o, some b, some sz | "oob-write", some o, some b, some sz =>
      let who := if alloc.isEmpty then "buffer" else alloc
      s!"{kind} on {who} at offset {o.compress} ({b.compress}B, size {sz.compress}B)"
    | "race", _, _, _ =>
      let race := jGet extra "race"
      let ak := jStr race "access_kind" "data"
      let who := jStr race "alloc" alloc
      let ol := jNat race "other_line" 0
      if !who.isEmpty && ol > 0 then s!"{ak} race on {who} (other access at line {ol})"
      else if !who.isEmpty then s!"{ak} race on {who}"
      else if !rule.isEmpty then rule else kind
    | _, _, _, _ =>
      let use := jStr fact "use"
      let note := jStr extra "note"
      if !use.isEmpty then s!"{kind}: {use}"
      else if !note.isEmpty then s!"{kind}: {note}"
      else if !rule.isEmpty then s!"{kind} ({rule})"
      else kind

/-- Normalize one `LeanEval.run` finding JSON object so `AIRLean.Check.Replay.claimOf` receives
    `address`, `other_line`, `align`, `use_line`, `scope_simdgroups`, `launch_simdgroups`,
    `texture`, `coord`, `lod`, and `slice` in the fields it expects. -/
def enrichFindingForAirCheck (fj : Json) : Json :=
  let nested? := match jGet? fj "finding" with | some inner@(.obj _) => some inner | _ => none
  let core := nested?.getD fj
  let fact := jGet core "fact"
  let extra := jGet core "extra"
  let race := jGet extra "race"
  let copyIfMissing (dst src : Json) (k : String) : Json :=
    match jGet? dst k, jGet? src k with
    | none, some v => if v != .null then dst.setObjVal! k v else dst
    | _, _ => dst
  let fact1 := (["use_line", "align", "scope_simdgroups", "launch_simdgroups",
      "texture", "coord", "lod", "slice", "other_line"]).foldl (fun acc k => copyIfMissing acc extra k) fact
  let fact2 := copyIfMissing fact1 race "other_line"
  let fact3 := match jGet? extra "texture" <|> jGet? fact "texture" with
    | some texObj@(.obj _) =>
      let f0 := match jGet? texObj "index" with
        | some idx@(.num _) => fact2.setObjVal! "texture" idx
        | _ => fact2
      (["coord", "lod", "slice"]).foldl (fun acc k => copyIfMissing acc texObj k) f0
    | _ => fact2
  let core1 := core.setObjVal! "fact" fact3
  match jStrNE? core1 "address", jStrNE? race "alloc" <|> jStrNE? fact3 "alloc" <|> jStrNE? extra "alloc" with
  | none, some a => core1.setObjVal! "address" (.str a)
  | _, _ => core1

/-- Independently replay a Stage B witness finding via `AIRLean.Check.Replay.replay` (`airlean-check`).
    Returns `(true, msg)` only when `claimOf` succeeds and the concrete witness replayer returns
    `.confirmed` across all required fills of unknown bytes. -/
def replayStageBWitness (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch) (rawLine : Json)
    (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (findingJson : Json) (lim : AIRLean.Check.Replay.Limits := {})
    (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) : Bool × String :=
  match AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) with
  | .error why => (false, s!"claim rejected: {why}")
  | .ok claim =>
    let mach := AIRLean.Check.Machine.concrete mod ftz? nax naxCoopVerified naxConvVerified
    let rec go : List String → Bool × String
      | [] => (true, "verified")
      | fl :: rest =>
        let (o, gen) := AIRLean.Check.Replay.replay mach mod fl d rawLine bytesOf claim lim
        match o with
        | .confirmed msg => if gen then go rest else (true, msg)
        | .refuted msg => (false, s!"refuted ({fl}): {msg}")
        | .unsupported msg => (false, s!"unsupported ({fl}): {msg}")
    go AIRLean.Check.Replay.fills

/-- Soundness theorem: `replayStageBWitness` returns `true` only when `AIRLean.Check.Replay.claimOf`
    accepts the finding and `AIRLean.Check.Replay.replay` independently confirms it under `"zero"`. -/
theorem replayStageBWitness_sound (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch)
    (rawLine : Json) (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (findingJson : Json) (lim : AIRLean.Check.Replay.Limits) (msg : String)
    (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (h : replayStageBWitness mod d rawLine bytesOf findingJson lim ftz? nax naxCoopVerified naxConvVerified = (true, msg)) :
    ∃ claim msg0 gen0,
      AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) = .ok claim ∧
      AIRLean.Check.Replay.replay
        (AIRLean.Check.Machine.concrete mod ftz? nax naxCoopVerified naxConvVerified)
        mod "zero" d rawLine bytesOf claim lim = (.confirmed msg0, gen0) := by
  unfold replayStageBWitness at h
  cases hc : AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) with
  | error why => simp [hc] at h
  | ok claim =>
    simp only [hc, AIRLean.Check.Replay.fills, replayStageBWitness.go] at h
    cases hr : AIRLean.Check.Replay.replay
      (AIRLean.Check.Machine.concrete mod ftz? nax naxCoopVerified naxConvVerified)
      mod "zero" d rawLine bytesOf claim lim with
    | mk out gen =>
      rw [hr] at h
      cases out with
      | confirmed m0 => exact ⟨claim, m0, gen, rfl, hr⟩
      | refuted m0 => simp at h
      | unsupported m0 => simp at h

/-- Parse one raw finding JSON object emitted by `LeanEval.run` or `LeanEval.symb` into a
    `PipelineFinding` (never fabricates any seal). -/
private def parseOneEvalFinding (defaultKernel : String) (seq? : Option Nat) (source : String)
    (codeTag : String) (fj : Json) (dispatchOrigin : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none) : PipelineFinding :=
  let apple := isAppleCodeTag codeTag
  let nested? := match jGet? fj "finding" with | some inner@(.obj _) => some inner | _ => none
  let core := nested?.getD fj
  let fact := jGet core "fact"
  let extra := jGet core "extra"
  let race := jGet extra "race"
  let kind := (jStrNE? core "kind" <|> jStrNE? fj "kind").getD "unknown"
  let tier := normalizeTier ((jStrNE? fj "tier" <|> jStrNE? core "tier").getD "definite")
  let kernel := (jStrNE? core "kernel" <|> jStrNE? fj "kernel").getD defaultKernel
  let rule := (jStrNE? core "rule" <|> jStrNE? fact "rule" <|> jStrNE? fj "rule").getD ""
  let line := jNat core "line" (jNat fj "line" 0)
  let thread? := match jGet? core "thread" <|> jGet? fj "thread" with
    | some .null | none => none | some t => some t
  let otherThread? := match jGet? core "other_thread" <|> jGet? fj "other_thread" with
    | some .null | none => none | some t => some t
  let explicitMsg? := jStrNE? fj "message" <|> jStrNE? core "message" <|> jStrNE? fj "msg" <|> jStrNE? core "detail"
  let msg := buildEvalMessage kind rule fact extra explicitMsg?
  let pickField (k : String) : Option (String × Json) :=
    match jGet? fact k <|> jGet? extra k <|> jGet? race k with
    | some .null | none => none | some v => some (k, v)
  let factKvs : List (String × Json) :=
    (["alloc", "size", "offset", "bytes", "use", "scope_simdgroups", "launch_simdgroups",
      "texture", "coord", "lod", "slice", "align", "other_line", "use_line"]).filterMap pickField
  let addrKv : List (String × Json) :=
    match jStrNE? race "alloc" <|> jStrNE? fact "alloc" <|> jStrNE? extra "alloc" with
    | some a => [("address", .str a)] | none => []
  let symbKvs : List (String × Json) :=
    if source == "symb" then
      (match jGet? fj "witness_tg" with | some wtg => if wtg != .null then [("witness_tg", wtg)] else [] | none => []) ++
      (match jStrNE? fj "symbcheck" <|> jStrNE? fj "msg" with | some sc => [("symb_condition", .str sc)] | none => [])
    else []
  let trustRec := AIRLean.Verdict.Trust.forFindingWith source kind rule (rule == "symbolic-sizes")
  let detKvs : List (String × Json) :=
    [("source", .str source), ("trust", trustRec.toJson)] ++
    (if !rule.isEmpty then [("rule", .str rule)] else []) ++
    (if !codeTag.isEmpty then [("code", .str codeTag)] else []) ++
    (if !dispatchOrigin.isEmpty then [("dispatch_origin", .str dispatchOrigin)] else []) ++
    (if apple then [("apple_code", .bool true)] else []) ++
    (if rule == "dead-object" then [("dead", .bool true)] else []) ++
    factKvs ++ addrKv ++ symbKvs
  ({ tier, kind, kernel, rule, line, src := jStr core "src",
     airAnchor := jStr core "air_anchor", message := msg, source, seq := seq?,
     thread := thread?, otherThread := otherThread?, details := Json.mkObj detKvs,
     nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding }).withFingerprint

/-- Parse findings emitted by `LeanEval.run` or `LeanEval.symb` into `PipelineFinding` records.
    Private to `Pipeline.lean`: callers must always verify findings via
    `verifyStageBFindingsWithAirCheck` or `verifyStageCFindingsWithSealsIO` + `gateAndSealFindings`. -/
private def parseEvalFindings (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (source : String := "sem") (codeTag : String := "")
    (dispatchOrigin : String := "") (nonce? : Option String := none)
    (dispatchKey? : Option String := none) : List PipelineFinding :=
  let rawItems := jArr evalJson "findings"
  if !rawItems.isEmpty then
    rawItems.map (parseOneEvalFinding defaultKernel seq? source codeTag · dispatchOrigin nonce? dispatchKey?)
  else match jGet? evalJson "fault" with
    | some faultObj =>
      let kind := jStr faultObj "kind"
      if kind.isEmpty then []
      else
        let tr := AIRLean.Verdict.Trust.forFindingWith source kind ""
        [({ tier := .suspect, kind, kernel := defaultKernel, line := jNat faultObj "line" 0,
            message := jStr evalJson "reason" kind, source, seq := seq?,
            details := Json.mkObj ([("source", .str source), ("trust", tr.toJson)] ++
              (if dispatchOrigin.isEmpty then [] else [("dispatch_origin", .str dispatchOrigin)])),
            nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding }).withFingerprint]
    | none => []

/-- Replay a Stage B witness with optional Apple GPU reciprocal table fallback (`rcp?`).
    Tries exact replay without `rcp?` first so kernels that do not depend on fast `fdiv` never
    incur a measured-table tag; returns `(confirmed, msg, usedRcp)`. -/
def replayStageBWitnessWithRcp (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch) (rawLine : Json)
    (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (findingJson : Json) (lim : AIRLean.Check.Replay.Limits := {})
    (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (rcp? : Option ByteArray := none) : Bool × String × Bool :=
  let (ok0, msg0) := replayStageBWitness mod d rawLine bytesOf findingJson lim ftz? nax naxCoopVerified naxConvVerified
  if ok0 then (true, msg0, false)
  else match rcp? with
    | none => (false, msg0, false)
    | some t =>
      match AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) with
      | .error why => (false, s!"claim rejected: {why}", false)
      | .ok claim =>
        let m0 := AIRLean.Check.Machine.concrete mod ftz? nax naxCoopVerified naxConvVerified
        let mach := { m0 with ops := AIRLean.Sem.FastDiv.ops t m0.ops, measuredRcp := true }
        let rec go : List String → Bool × String × Bool
          | [] => (true, "verified", true)
          | fl :: rest =>
            let (o, gen) := AIRLean.Check.Replay.replay mach mod fl d rawLine bytesOf claim lim
            match o with
            | .confirmed msg => if gen then go rest else (true, msg, true)
            | .refuted msg => (false, s!"refuted ({fl}): {msg}", true)
            | .unsupported msg => (false, s!"unsupported ({fl}): {msg}", true)
        go AIRLean.Check.Replay.fills

/-- Independently verify Stage B `LeanEval.run` findings with `AIRLean.Check.Replay.replay`
    (`airlean-check`). Only findings confirmed by independent witness replay receive an
    `airlean-check` seal (logged post-gate via `logVerifiedSealsIO`). -/
def verifyStageBFindingsWithAirCheck (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch)
    (rawLine : Json) (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (rcp? : Option ByteArray := none) :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record × List String) := do
  let rawItems := jArr evalJson "findings"
  if rawItems.isEmpty then
    return (parseEvalFindings evalJson defaultKernel seq? "sem" codeTag d.origin nonce? dispatchKey?, [], [])
  let mut fs : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  for fj in rawItems do
    let pf0 := parseOneEvalFinding defaultKernel seq? "sem" codeTag fj d.origin nonce? dispatchKey?
    let mut pf := pf0
    if pf.tier == .definite then
      let (ok, why, usedRcp) := match rcp? with
        | none =>
          let (ok0, why0) := replayStageBWitness mod d rawLine bytesOf fj {} ftz? nax naxCoopVerified naxConvVerified
          (ok0, why0, false)
        | some _ =>
          replayStageBWitnessWithRcp mod d rawLine bytesOf fj {} ftz? nax naxCoopVerified naxConvVerified rcp?
      if ok then
        if usedRcp then
          let det := match pf.details with | .obj kv => Json.obj kv | _ => Json.mkObj []
          pf := { pf with details := det.setObjVal! "math_tables" (.bool true) }
        let optLine := if pf.line > 0 then some pf.line else none
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "airlean-check", source := "sem", kind := pf.kind,
          tier := AIRLean.Verdict.Seal.DEFINITE, kernel := pf.kernel,
          line := optLine, rule := pf.rule, nonce := nonce?, dispatchKey := dispatchKey?
        }
        seals := seals.push srec
      else
        notes := notes.push s!"{pf.kernel} line {pf.line} ({pf.kind}): airlean-check did not confirm ({why})"
    fs := fs.push pf
  pure (fs.toList, seals.toList, notes.toList)

/-- True iff `symbcheck` emitted a proved `"valid ..."` verdict (never accepts `"error"`/`"unknown"`/`"invalid"`). -/
def isProvedSymbCheck (s : String) : Bool := s.startsWith "valid "

/-- Parse Stage C (`LeanEval.symb`) findings and emit `leaneval` `symb` seals only for
    DEFINITE findings backed by a concrete `witness_tg`, a `"valid ..."` `symbcheck` result,
    and `symbcheck_path == "air"`. Seals are logged post-gate by `logVerifiedSealsIO`. -/
def verifyStageCFindingsWithSealsIO (symJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (codeTag : String := "")
    (dispatchOrigin : String := "") (dispatchKey? : Option String := none)
    (runNonce? : Option String := none) :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record) := do
  let nonce? ← match runNonce? with
    | some n => pure (some n)
    | none => AIRLean.Verdict.Seal.envNonEmpty "AIRLEAN_SEAL_NONCE"
  let rawItems := jArr symJson "findings"
  if rawItems.isEmpty then
    return (parseEvalFindings symJson defaultKernel seq? "symb" codeTag dispatchOrigin nonce? dispatchKey?, [])
  let mut fs : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  for fj in rawItems do
    let pf := parseOneEvalFinding defaultKernel seq? "symb" codeTag fj dispatchOrigin nonce? dispatchKey?
    fs := fs.push pf
    let hasWitness := (jGet? fj "witness_tg").any (· != .null)
    let provedAir := (jStrNE? fj "symbcheck").any isProvedSymbCheck &&
      (jStrNE? fj "symbcheck_path").any (· == "air")
    if pf.tier == .definite && pf.line > 0 && hasWitness && provedAir then
      let srec : AIRLean.Verdict.Seal.Record := {
        decider := "leaneval", source := "symb", kind := pf.kind,
        tier := AIRLean.Verdict.Seal.DEFINITE, kernel := pf.kernel, line := some pf.line,
        nonce := nonce?, dispatchKey := dispatchKey?
      }
      seals := seals.push srec
  pure (fs.toList, seals.toList)

private def synthTexType (typeName : String) : Nat :=
  let s := typeName.trimAscii.toString.toLower
  if s.contains "texture1d_array" then 1
  else if s.contains "texture1d" then 0
  else if s.contains "texture2d_ms_array" || s.contains "depth2d_ms_array" then 8
  else if s.contains "texture2d_ms" || s.contains "depth2d_ms" then 4
  else if s.contains "texture2d_array" || s.contains "depth2d_array" then 3
  else if s.contains "texturecube_array" || s.contains "depthcube_array" then 6
  else if s.contains "texturecube" || s.contains "depthcube" then 5
  else if s.contains "texture3d" then 7
  else if s.contains "texture_buffer" then 9
  else if s.contains "depth2d" then 2
  else 2

private def synthTexSampleCount (mtype : Nat) : Nat :=
  if mtype == 4 || mtype == 8 then 4 else 1

private def synthTexFormatAndBpp (typeName : String) : Nat × Nat :=
  let s := typeName.trimAscii.toString.toLower
  if s.contains "depth" then (252, 4)
  else
    let inner := match s.splitOn "<" with
      | _ :: rest :: _ => String.ofList (rest.toList.takeWhile fun c => c != ',' && c != '>')
      | _ => ""
    let elem := inner.trimAscii.toString
    if elem == "half" then (115, 8)
    else if elem == "uint" || elem == "uint32_t" then (123, 16)
    else if elem == "int" || elem == "int32_t" then (124, 16)
    else if elem == "ushort" || elem == "uint16_t" then (113, 8)
    else if elem == "short" || elem == "int16_t" then (114, 8)
    else if elem == "uchar" || elem == "uint8_t" then (73, 4)
    else if elem == "char" || elem == "int8_t" then (74, 4)
    else (125, 16)

private def synthTexDims (mtype : Nat) (sampleGrid : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (sx, sy, sz) := sampleGrid
  let w := max 16 sx
  let h := if mtype == 0 || mtype == 1 || mtype == 9 then 1 else max 16 sy
  let d := if mtype == 7 then max 4 sz else 1
  (w, h, d)

private def isWritableTexArg (ka : AIRLean.IR.KernelArg) : Bool :=
  ka.access == some "write" || ka.access == some "read_write"

/-- Byte size of the synthetic backing buffer allocated for a texture arg in `buildSyntheticCaseDir` (0 if none). -/
def synthTexBackingBytes (ka : AIRLean.IR.KernelArg) (sampleGrid : Nat × Nat × Nat) : Nat :=
  if ka.kind != .texture || ka.unused then 0
  else
    let mtype := synthTexType ka.typeName
    if isWritableTexArg ka || mtype != 2 then 0
    else
      let (_, bpp) := synthTexFormatAndBpp ka.typeName
      let (w, h, _) := synthTexDims mtype sampleGrid
      h * (w * bpp)

/-- Effective active threadgroup dimensions `(effTx, effTy, effTz)`:
    under `dispatchKind == "threads"`, clamped per-axis to `(min gx tx, min gy ty, min gz tz)`;
    under `"threadgroups"` (or render/mesh), uses `(tx, ty, tz)`. -/
def effectiveThreadgroupDims (dispatchKind : String) (grid tpt : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (gx, gy, gz) := grid
  let (tx, ty, tz) := tpt
  if dispatchKind == "threads" then (min gx tx, min gy ty, min gz tz) else (tx, ty, tz)

/-- Build a synthetic `AIRLean.Rec.Dispatch` + raw line + `bytesOf` for independent `airlean-check`
    witness replay of standalone `airlean kernel` and `airlean fuzz` runs. -/
def buildSyntheticDispatchForAirCheck (mod : AIRLean.IR.Module) (kernel : String)
    (grid tpt : List Nat) (bufData : List (Nat × ByteArray)) (exact : Bool := true)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj [])
    (dispatchKind : String := "threads") :
    AIRLean.Rec.Dispatch × Json × (AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes) :=
  let (gx, gy, gz) := parseDim3List grid (16, 1, 1)
  let (tx, ty, tz) := parseDim3List tpt (min gx 16, 1, 1)
  let sampleGrid := if dispatchKind == "threadgroups" then (gx * tx, gy * ty, gz * tz) else (gx, gy, gz)
  let bufs : Array AIRLean.Rec.Binding :=
    (bufData.map fun (idx, bs) => {
      index := Int.ofNat idx, length := bs.size, offset := 0,
      bufferId := s!"synth_b{idx}", allocLength := some bs.size,
      valid := exact, data := some (.bytes bs)
    }).toArray
  let (texEntries, texResources, texResData) : Array Json × Array AIRLean.Rec.Binding × List (String × ByteArray) :=
    match mod.kernels.find? (·.name == kernel) with
    | none => (#[], #[], [])
    | some ki =>
      ki.args.foldl (fun (ts, rs, rd) ka =>
        if ka.kind != .texture || ka.unused then (ts, rs, rd)
        else
          let idx := ka.location.getD ts.size
          let mtype := synthTexType ka.typeName
          let (fmt, bpp) := synthTexFormatAndBpp ka.typeName
          let (w, h, depth) := synthTexDims mtype sampleGrid
          let writable := isWritableTexArg ka
          let baseFields : List (String × Json) := [
            ("index", .num idx), ("type", .num mtype), ("pixel_format", .num fmt),
            ("width", .num w), ("height", .num h), ("depth", .num depth),
            ("mipmap_levels", .num 1), ("array_length", .num 1),
            ("sample_count", .num (synthTexSampleCount mtype))]
          if !writable && mtype == 2 then
            let bpr := w * bpp
            let sz := h * bpr
            let bid := s!"synth_tex{idx}"
            let zeros := ByteArray.mk (Array.replicate sz 0)
            let te := Json.mkObj (baseFields ++ [
              ("buffer", .str bid), ("buffer_offset", .num 0), ("bytes_per_row", .num bpr)])
            let rb : AIRLean.Rec.Binding := {
              index := -1, length := sz, offset := 0, bufferId := bid,
              allocLength := some sz, valid := exact, data := some (.bytes zeros),
              resident := some "texture" }
            (ts.push te, rs.push rb, (bid, zeros) :: rd)
          else
            (ts.push (Json.mkObj baseFields), rs, rd)) (#[], #[], [])
  let d : AIRLean.Rec.Dispatch := {
    pid := 0, epoch := 0, seq := 0, kernel, libraryKind := "source",
    libraryPath := none, source := none, dispatchKind,
    grid := #[gx, gy, gz], tpt := #[tx, ty, tz], commandBuffer := 0,
    origin := "synthetic", buffers := bufs, resources := texResources,
    bytesArgs := #[], fixupTargets := #[], indirectArgs := none
  }
  let rawLine := Json.mkObj ([
    ("kernel", .str kernel),
    ("dispatch_kind", .str dispatchKind),
    ("function_constants", fcJson),
    ("threadgroup_memory", tgMemJson)
  ] ++ (if texEntries.isEmpty then [] else [("textures", .arr texEntries)]))
  let bytesOf (b : AIRLean.Rec.Binding) : AIRLean.Check.Replay.Bytes :=
    if b.index >= 0 then
      match bufData.lookup b.index.toNat with
      | some bs => { data := some bs, before := none, exact }
      | none => { data := none, before := none, exact }
    else
      match texResData.lookup b.bufferId with
      | some bs => { data := some bs, before := none, exact }
      | none => { data := none, before := none, exact }
  (d, rawLine, bytesOf)

/-- Run Lean static AIR lints (`AIRLean.Verdict.Lint`, `AIRLean.Sem.QuadUniform`,
    `AIRLean.Sem.MeshCheck`) on a parsed module and return findings plus matching
    `verdictcheck` `lint` seals for definite findings. -/
def lintModuleWithSeals (mod : AIRLean.IR.Module) (kernel? : Option String := none)
    (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (tgX : Nat := 1) (tgY : Nat := 1) (tgZ : Nat := 1)
    (extraQuadKernel? : Option String := none)
    (allowDefiniteMesh : Bool := true)
    (runMesh : Bool := true) :
    List PipelineFinding × List AIRLean.Verdict.Seal.Record :=
  let totalThreads := tgX * tgY * tgZ
  let apple := isAppleCodeTag codeTag
  let extraCodeKvs : List (String × Json) :=
    (if codeTag.isEmpty then [] else [("code", Json.str codeTag)]) ++
    (if apple then [("apple_code", Json.bool true)] else [])
  let rawCas : List AIRLean.Verdict.Lint.CasFinding := AIRLean.Verdict.Lint.findings mod
  let matchedCas : List AIRLean.Verdict.Lint.CasFinding := match kernel? with
    | some k => rawCas.filter fun (cf : AIRLean.Verdict.Lint.CasFinding) => cf.function == k
    | none => rawCas
  let casPairs : List (PipelineFinding × Option AIRLean.Verdict.Seal.Record) := matchedCas.map fun cf =>
    let kname := cf.function
    let pred := AIRLean.Verdict.Lint.predName cf.pred
    let tr := AIRLean.Verdict.Trust.forFindingWith "lint" "float-cas-compare" "float-cas-compare"
    let det := Json.mkObj ([
      ("source", Json.str "lint"), ("rule", Json.str "float-cas-compare"),
      ("cmpxchg_line", Json.num cf.cmpxchgLine), ("predicate", Json.str pred),
      ("trust", tr.toJson)
    ] ++ extraCodeKvs)
    let pf : PipelineFinding := ({
      tier := .definite, kind := "float-cas-compare", kernel := kname,
      rule := "float-cas-compare", line := cf.line,
      message := s!"float32 atomic CAS loop compared via fcmp {pred} (cmpxchg at line {cf.cmpxchgLine})",
      source := "lint", seq := seq?, details := det,
      nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
    }).withFingerprint
    let srec : AIRLean.Verdict.Seal.Record := {
      decider := "verdictcheck", source := "lint", kind := "float-cas-compare",
      tier := AIRLean.Verdict.Seal.DEFINITE, kernel := kname, line := some cf.line,
      nonce := nonce?, dispatchKey := dispatchKey?
    }
    (pf, some srec)
  let rawQuad : List AIRLean.Sem.QuadUniform.QuadFinding := AIRLean.Sem.QuadUniform.findings mod
  let matchedQuad : List AIRLean.Sem.QuadUniform.QuadFinding := match kernel? with
    | some k => rawQuad.filter fun qf => qf.function == k || extraQuadKernel?.any (qf.function == ·)
    | none => rawQuad
  let quadPairs : List (PipelineFinding × Option AIRLean.Verdict.Seal.Record) := matchedQuad.map fun qf =>
    let tr := AIRLean.Verdict.Trust.forFindingWith "lint" qf.kind qf.rule
    let det := Json.mkObj ([
      ("source", Json.str "lint"), ("rule", Json.str qf.rule),
      ("callee", Json.str qf.callee), ("trust", tr.toJson)
    ] ++ jOptField "discard_line" (fun n => Json.num n) qf.discardLine ++ extraCodeKvs)
    let tier : Tier := if qf.definite then .definite else .suspect
    let pf : PipelineFinding := ({
      tier, kind := qf.kind, kernel := qf.function,
      rule := qf.rule, line := qf.line, message := qf.message,
      source := "lint", seq := seq?, details := det,
      nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
    }).withFingerprint
    let srec? : Option AIRLean.Verdict.Seal.Record :=
      if qf.definite && qf.line > 0 then
        some {
          decider := "verdictcheck", source := "lint", kind := qf.kind,
          tier := AIRLean.Verdict.Seal.DEFINITE, kernel := qf.function,
          line := some qf.line, rule := qf.rule, nonce := nonce?, dispatchKey := dispatchKey?
        }
      else none
    (pf, srec?)
  let rawMesh : List AIRLean.Sem.MeshCheck.MeshFinding :=
    if runMesh then AIRLean.Sem.MeshCheck.findings mod tgX tgY tgZ else []
  let matchedMesh : List AIRLean.Sem.MeshCheck.MeshFinding := match kernel? with
    | some k => rawMesh.filter fun mf => mf.function == k
    | none => rawMesh
  let meshPairs : List (PipelineFinding × Option AIRLean.Verdict.Seal.Record) := matchedMesh.map fun mf =>
    let tr := AIRLean.Verdict.Trust.forFindingWith "lint" mf.kind mf.rule
    let det := Json.mkObj ([
      ("source", Json.str "lint"), ("rule", Json.str mf.rule),
      ("callee", Json.str mf.callee), ("limit", Json.num mf.limit),
      ("total_threads", Json.num totalThreads), ("trust", tr.toJson)
    ] ++ jOptField "index_val" (fun n => Json.num n) mf.indexVal ++ extraCodeKvs)
    let tier : Tier := if allowDefiniteMesh then .definite else .suspect
    let pf : PipelineFinding := ({
      tier, kind := mf.kind, kernel := mf.function,
      rule := mf.rule, line := mf.line, message := mf.message,
      source := "lint", seq := seq?, details := det,
      nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
    }).withFingerprint
    let srec? : Option AIRLean.Verdict.Seal.Record :=
      if allowDefiniteMesh && mf.line > 0 then
        some {
          decider := "verdictcheck", source := "lint", kind := mf.kind,
          tier := AIRLean.Verdict.Seal.DEFINITE, kernel := mf.function,
          line := some mf.line, rule := mf.rule, nonce := nonce?, dispatchKey := dispatchKey?
        }
      else none
    (pf, srec?)
  let allPairs := casPairs ++ quadPairs ++ meshPairs
  (allPairs.map Prod.fst, allPairs.filterMap Prod.snd)

/-- Run static AIR lints and return findings and seals (seals are logged post-gate via `logVerifiedSealsIO`). -/
def lintModuleWithSealsIO (mod : AIRLean.IR.Module) (kernel? : Option String := none)
    (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (tgX : Nat := 1) (tgY : Nat := 1) (tgZ : Nat := 1)
    (extraQuadKernel? : Option String := none)
    (allowDefiniteMesh : Bool := true)
    (runMesh : Bool := true) :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record) :=
  pure (lintModuleWithSeals mod kernel? seq? codeTag nonce? dispatchKey? tgX tgY tgZ extraQuadKernel? allowDefiniteMesh runMesh)

private def mkAllocJson (allocId idx space sz : Nat) (kind fname : String)
    (generated : Array Json := #[]) : Json :=
  Json.mkObj [
    ("id", .num allocId), ("name", .str s!"{kind}({idx})"), ("kind", .str kind),
    ("space", .num space), ("size", .num sz), ("file", .str fname),
    ("generated", .arr generated), ("stale", .arr #[])
  ]

private def mkBindingJson (idx allocId offset : Nat) (kind : String) : Json :=
  Json.mkObj [("index", .num idx), ("kind", .str kind), ("alloc", .num allocId), ("offset", .num offset)]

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

private def mkCaseOptionsJson (mod : AIRLean.IR.Module)
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) : Json :=
  Json.mkObj [
    ("ftz", .bool (mod.compileOptions.contains "air.compile.denorms_disable")),
    ("nax", .bool nax),
    ("nax_coop_verified", .bool (nax && naxCoopVerified)),
    ("nax_conv2d_verified", .bool (nax && naxConvVerified))
  ]

private def writeCaseJson (dir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel dispatchKind : String) (grid tg tpg : Nat × Nat × Nat)
    (maxTgs seed maxSteps : Nat) (allocs bindings : Array Json)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj [])
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (textureArgs : Array Json := #[]) : IO Unit := do
  let sampleGrid := if dispatchKind == "threadgroups" then
      (grid.1 * tg.1, grid.2.1 * tg.2.1, grid.2.2 * tg.2.2)
    else grid
  let sampled := AIRLean.Engine.Sampling.sampleTgs
    { x := sampleGrid.1, y := sampleGrid.2.1, z := sampleGrid.2.2 } { x := tg.1, y := tg.2.1, z := tg.2.2 } maxTgs
  let tgJson : Array Json := sampled.toArray.map fun d => Json.arr #[.num d.x, .num d.y, .num d.z]
  let d3 (t : Nat × Nat × Nat) : Json := Json.arr #[.num t.1, .num t.2.1, .num t.2.2]
  let caseObj := Json.mkObj ([
    ("format", .num 1), ("air", .str "kernel.ll"), ("kernel", .str kernel),
    ("dispatch", .str dispatchKind), ("grid", d3 grid), ("threadgroup_size", d3 tg),
    ("threadgroups_per_grid", d3 tpg), ("threadgroups", .arr tgJson),
    ("tg_threads", .num (if sampled.length >= 2 then 4 else 1)),
    ("seed", .num seed), ("max_steps_per_thread", .num maxSteps),
    ("options", mkCaseOptionsJson mod nax naxCoopVerified naxConvVerified),
    ("function_constants", fcJson), ("threadgroup_memory", tgMemJson),
    ("allocs", .arr allocs), ("bindings", .arr bindings), ("findings_only", .bool true)
  ] ++ (if textureArgs.isEmpty then [] else [("texture_args", .arr textureArgs)]))
  IO.FS.writeFile (dir / "case.json") caseObj.compress

private def identTokens (s : String) : List String :=
  let rec go (cur : List Char) : List Char → List String
    | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | c :: rest =>
      if c.isAlphanum || c == '_' then go (c :: cur) rest
      else if cur.isEmpty then go [] rest
      else String.ofList cur.reverse :: go [] rest
  go [] s.toList

private def parseVecElemBytes? (s : String) : Option Nat :=
  match s.splitOn "vec<" with
  | _ :: rest :: _ =>
    let inside := String.ofList (rest.toList.takeWhile (· != '>'))
    match inside.splitOn "," with
    | [elemS, nS] =>
      let elem := (elemS.trimAscii.toString.replace "metal::" "").trimAscii.toString
      let n? := nS.trimAscii.toString.toNat?
      let laneSz? := match elem with
        | "double" | "long" | "ulong" | "int64_t" | "uint64_t" => some 8
        | "float" | "int" | "uint" | "int32_t" | "uint32_t" => some 4
        | "half" | "bfloat" | "short" | "ushort" | "int16_t" | "uint16_t" => some 2
        | "char" | "uchar" | "bool" | "int8_t" | "uint8_t" => some 1
        | _ => none
      match laneSz?, n? with
      | some lsz, some n =>
        let lanes := if n == 3 then 4 else n
        if lanes > 0 && lanes ≤ 16 then some (max 4 (lsz * lanes)) else none
      | _, _ => none
    | _ => none
  | _ => none

/-- Conservative element byte size for a Metal kernel buffer argument (checks matrix/wide types,
    `vec<T, N>`, and 32-byte vectors before 24/16/12/8-byte types and exact word-boundary scalars,
    so arbitrary struct names like `point_t` never falsely match `"int"`). -/
def elemBytesForArg (ka : AIRLean.IR.KernelArg) : Nat :=
  match ka.typeSize with
  | some sz => if sz > 0 then max 4 sz else 8
  | none =>
    let s := ka.typeName.trimAscii.toString.toLower
    if s.isEmpty then 8
    else match parseVecElemBytes? s with
    | some sz => sz
    | none =>
      let toks := identTokens s
      let hasW (w : String) := toks.contains w
      if hasW "simdgroup_float8x8" then 256
      else if hasW "simdgroup_half8x8" || hasW "simdgroup_bfloat8x8" || hasW "double4x4" || hasW "double4x3" then 128
      else if hasW "double3x3" || hasW "double3x4" then 96
      else if hasW "float4x4" || hasW "float4x3" ||
          hasW "double2x4" || hasW "double4x2" || hasW "double2x3" || hasW "double3x2" then 64
      else if hasW "float3x3" || hasW "float3x4" then 48
      else if hasW "half4x4" || hasW "bfloat4x4" || hasW "half4x3" || hasW "bfloat4x3" ||
          hasW "float2x4" || hasW "float4x2" || hasW "float2x3" || hasW "float3x2" ||
          hasW "double2x2" || hasW "double4" || hasW "double3" ||
          hasW "long4" || hasW "long3" || hasW "ulong4" || hasW "ulong3" ||
          hasW "int64x4" || hasW "int64x3" || hasW "uint64x4" || hasW "uint64x3" ||
          hasW "int64_t4" || hasW "int64_t3" || hasW "uint64_t4" || hasW "uint64_t3" then 32
      else if hasW "half3x3" || hasW "bfloat3x3" || hasW "half3x4" || hasW "bfloat3x4" then 24
      else if hasW "float2x2" || hasW "half2x4" || hasW "half4x2" || hasW "half2x3" ||
          hasW "bfloat2x4" || hasW "bfloat4x2" || hasW "bfloat2x3" ||
          hasW "double2" || hasW "float4" || hasW "float3" ||
          hasW "int4" || hasW "int3" || hasW "uint4" || hasW "uint3" ||
          hasW "long2" || hasW "ulong2" || hasW "int64x2" || hasW "uint64x2" ||
          hasW "int64_t2" || hasW "uint64_t2" then 16
      else if hasW "half3x2" || hasW "bfloat3x2" then 12
      else if hasW "half2x2" || hasW "bfloat2x2" ||
          hasW "intptr_t" || hasW "uintptr_t" || hasW "ptrdiff_t" || hasW "size_t" ||
          hasW "double" || hasW "long" || hasW "ulong" || hasW "int64" || hasW "uint64" ||
          hasW "int64_t" || hasW "uint64_t" ||
          hasW "float2" || hasW "int2" || hasW "uint2" ||
          hasW "half4" || hasW "half3" || hasW "bfloat4" || hasW "bfloat3" ||
          hasW "short4" || hasW "short3" || hasW "ushort4" || hasW "ushort3" then 8
      else if hasW "float" || hasW "int" || hasW "uint" || hasW "int32_t" || hasW "uint32_t" ||
          hasW "half" || hasW "bfloat" || hasW "short" || hasW "ushort" ||
          hasW "int16_t" || hasW "uint16_t" || hasW "char" || hasW "uchar" ||
          hasW "int8_t" || hasW "uint8_t" || hasW "bool" then 4
      else 8

/-- Build a self-contained `case.json` + `launch.json` + `dispatch.json` directory for a standalone
    kernel `.ll` file with zero-initialized buffers for every buffer argument of `kernel`, forwarding
    optional `function_constants`, `threadgroup_memory`, `dispatchKind`, and profile `nax` flags. -/
def buildSyntheticCaseDir (workDir llPath kernel : String)
    (grid tg : List Nat) (bufSizes : List Nat := [])
    (maxTgs : Nat := 16) (maxSteps : Nat := 100000) (seed : Nat := 1)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj [])
    (dispatchKind : String := "threads")
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (exactBuffers : Bool := false) :
    IO (Except String System.FilePath) := do
  try
    let (dir, mod) ← match ← prepareCaseAir workDir llPath with
      | .ok p => pure p | .error e => return .error e
    let some ki := mod.kernels.find? (·.name == kernel)
      | return .error s!"kernel '{kernel}' not found in AIR module"
    let (gx, gy, gz) := parseDim3List grid (16, 1, 1)
    let (tx, ty, tz) := parseDim3List tg (min gx 16, 1, 1)
    let tpg := if dispatchKind == "threadgroups" then (gx, gy, gz)
      else (ceilDiv gx tx, ceilDiv gy ty, ceilDiv gz tz)
    let sampleGrid := if dispatchKind == "threadgroups" then (gx * tx, gy * ty, gz * tz) else (gx, gy, gz)
    let totalThreads := if dispatchKind == "threadgroups" then gx * tx * gy * ty * gz * tz else gx * gy * gz
    let mut allocs : Array Json := #[]
    let mut bindings : Array Json := #[]
    let mut dispBufs : Array Json := #[]
    let mut dispResources : Array Json := #[]
    let mut dispTexs : Array Json := #[]
    let mut caseTexArgs : Array Json := #[]
    let mut snapshots : Array Json := #[]
    let mut allocId : Nat := 0
    for ka in ki.args do
      if ka.kind == .buffer && !ka.unused then
        let idx := ka.location.getD allocId
        let sz := (bufSizes[allocId]?).getD (max 64 (totalThreads * elemBytesForArg ka))
        let fname := s!"a{allocId}.bin"
        IO.FS.writeBinFile (dir / fname) (ByteArray.mk (Array.replicate sz 0))
        let genRuns : Array Json := if !exactBuffers && sz > 0 then #[Json.arr #[.num 0, .num sz]] else #[]
        allocs := allocs.push (mkAllocJson allocId idx (ka.addressSpace.getD 1) sz "buffer" fname genRuns)
        bindings := bindings.push (mkBindingJson idx allocId 0 "buffer")
        dispBufs := dispBufs.push (Json.mkObj [
          ("index", .num idx), ("length", .num sz), ("offset", .num 0),
          ("buffer_id", .str s!"synth_b{idx}"), ("alloc_length", .num sz),
          ("data_valid", .bool exactBuffers)])
        snapshots := snapshots.push (Json.arr #[.str "buffers", .num allocId, .str "data", .str fname])
        allocId := allocId + 1
    for ka in ki.args do
      if ka.kind == .texture then
        let idx := ka.location.getD dispTexs.size
        let tname := s!"texture({idx}) '{ka.name}'"
        if ka.unused then
          caseTexArgs := caseTexArgs.push (Json.mkObj [
            ("arg", .num ka.index), ("index", .num idx), ("name", .str tname),
            ("bound", .bool false), ("described", .bool false)])
        else
          let mtype := synthTexType ka.typeName
          let scount := synthTexSampleCount mtype
          let (fmt, bpp) := synthTexFormatAndBpp ka.typeName
          let (w, h, depth) := synthTexDims mtype sampleGrid
          let writable := isWritableTexArg ka
          let baseDispFields : List (String × Json) := [
            ("index", .num idx), ("type", .num mtype), ("pixel_format", .num fmt),
            ("width", .num w), ("height", .num h), ("depth", .num depth),
            ("mipmap_levels", .num 1), ("array_length", .num 1), ("sample_count", .num scount)]
          let baseCaseFields : List (String × Json) := [
            ("arg", .num ka.index), ("name", .str tname), ("bound", .bool true), ("described", .bool true),
            ("type", .num mtype), ("pixel_format", .num fmt),
            ("width", .num w), ("height", .num h), ("depth", .num depth),
            ("mipmap_levels", .num 1), ("array_length", .num 1), ("sample_count", .num scount)]
          if !writable && mtype == 2 then
            let bpr := w * bpp
            let sz := h * bpr
            let bid := s!"synth_tex{idx}"
            let fname := s!"a{allocId}.bin"
            IO.FS.writeBinFile (dir / fname) (ByteArray.mk (Array.replicate sz 0))
            let genRuns : Array Json := if sz > 0 then #[Json.arr #[.num 0, .num sz]] else #[]
            allocs := allocs.push (Json.mkObj [
              ("id", .num allocId), ("name", .str s!"resource {bid}"), ("kind", .str "buffer"),
              ("space", .num 1), ("size", .num sz), ("file", .str fname),
              ("generated", .arr genRuns), ("stale", .arr #[]), ("resource", .bool true)])
            let resIdx := dispResources.size
            dispResources := dispResources.push (Json.mkObj [
              ("index", .num (-1 : Int)), ("length", .num sz), ("offset", .num 0),
              ("buffer_id", .str bid), ("alloc_length", .num sz),
              ("data_valid", .bool false), ("resident", .str "texture")])
            snapshots := snapshots.push (Json.arr #[.str "resources", .num resIdx, .str "data", .str fname])
            dispTexs := dispTexs.push (Json.mkObj (baseDispFields ++ [
              ("buffer", .str bid), ("buffer_offset", .num 0), ("bytes_per_row", .num bpr)]))
            caseTexArgs := caseTexArgs.push (Json.mkObj (baseCaseFields ++ [
              ("back", Json.mkObj [("alloc", .num allocId), ("offset", .num 0), ("bytes_per_row", .num bpr)])]))
            allocId := allocId + 1
          else
            dispTexs := dispTexs.push (Json.mkObj baseDispFields)
            caseTexArgs := caseTexArgs.push (Json.mkObj (baseCaseFields ++ [("back", .null)]))
    writeCaseJson dir mod kernel dispatchKind (gx, gy, gz) (tx, ty, tz)
      tpg maxTgs seed maxSteps allocs bindings fcJson tgMemJson nax naxCoopVerified naxConvVerified caseTexArgs
    let sampled := AIRLean.Engine.Sampling.sampleTgs
      { x := sampleGrid.1, y := sampleGrid.2.1, z := sampleGrid.2.2 } { x := tx, y := ty, z := tz } maxTgs
    let tgJson : Array Json := sampled.toArray.map fun dim => Json.arr #[.num dim.x, .num dim.y, .num dim.z]
    let d3 (t : Nat × Nat × Nat) : Json := Json.arr #[.num t.1, .num t.2.1, .num t.2.2]
    let dispJson := Json.mkObj ([
      ("kernel", .str kernel), ("library_kind", .str "source"), ("origin", .str "synthetic"),
      ("dispatch_kind", .str dispatchKind), ("grid", d3 (gx, gy, gz)),
      ("threads_per_threadgroup", d3 (tx, ty, tz)), ("buffers", .arr dispBufs),
      ("resources", .arr dispResources), ("bytes_args", .arr #[]), ("pointer_fixups", .arr #[]),
      ("function_constants", fcJson), ("threadgroup_memory", tgMemJson)
    ] ++ (if dispTexs.isEmpty then [] else [("textures", .arr dispTexs)]))
    IO.FS.writeFile (dir / "dispatch.json") (dispJson.compress ++ "\n")
    let launchJson := Json.mkObj [
      ("air", .str "kernel.ll"), ("kernel", .str kernel), ("dispatch", .str "dispatch.json"),
      ("snapshots", .arr snapshots), ("threadgroups", .arr tgJson), ("seed", .num seed),
      ("max_steps_per_thread", .num maxSteps),
      ("options", mkCaseOptionsJson mod nax naxCoopVerified naxConvVerified),
      ("max_buffer_bytes", .num (1 <<< 30)), ("sparse_from", .num AIRLean.Rec.Case.sparseFrom),
      ("case", Json.mkObj [("findings_only", .bool true),
        ("tg_threads", .num (if sampled.length >= 2 then 4 else 1))])]
    IO.FS.writeFile (dir / "launch.json") launchJson.compress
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

private def launchViolationToFindingWithSeal (v : AIRLean.Hazard.TraceExtract.LaunchViolation)
    (nonce? : Option String := none) (dispatchKey? : Option String := none) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let tier := hazardTierToTier v.tier
  let tptArr := match v.tpt with
    | some (x, y, z) => Json.arr #[.num x, .num y, .num z]
    | none => Json.arr #[.num v.observed, .num 1, .num 1]
  let gridArr := match v.grid with
    | some (x, y, z) => Json.arr #[.num x, .num y, .num z]
    | none => Json.arr #[.num v.observed, .num 1, .num 1]
  let (source, det, seal?) :=
    if v.rule == "grid-axis-wrap" then
      let gInts := match v.grid with | some (x, y, z) => [Int.ofNat x, Int.ofNat y, Int.ofNat z] | none => [Int.ofNat v.observed, 1, 1]
      let tInts := match v.tpt with | some (x, y, z) => [Int.ofNat x, Int.ofNat y, Int.ofNat z] | none => [1, 1, 1]
      let losses := AIRLean.Verdict.gridLosses gInts tInts (v.dispatchKind == "threads")
      let (execTgs, launchTgs) := losses.headD (0, 0)
      let tr := AIRLean.Verdict.Trust.forFindingWith "launch" "launch-limit" "grid-axis-wrap"
      let det := Json.mkObj [
        ("source", .str "launch"), ("rule", .str "grid-axis-wrap"), ("kind", .str v.dispatchKind),
        ("grid", gridArr), ("tpt", tptArr), ("trust", tr.toJson),
        ("threadgroups_executed", .num execTgs), ("threadgroups_launched", .num launchTgs)]
      let s? : Option AIRLean.Verdict.Seal.Record := if tier == .definite && !losses.isEmpty then
          some { decider := "verdictcheck", source := "launch", kind := "launch-limit",
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel := v.kernel, rule := "grid-axis-wrap",
                 nonce := nonce?, dispatchKey := dispatchKey? }
        else none
      ("launch", det, s?)
    else
      let tr := AIRLean.Verdict.Trust.forFindingWith "hazard-launch" "launch-limit" v.rule
      let det := Json.mkObj ([
        ("source", .str "hazard-launch"), ("rule", .str v.rule), ("what", .str v.what),
        ("tpt", tptArr), ("max_threads", .num v.maxThreads), ("trust", tr.toJson),
        ("static", .num v.staticTg), ("dynamic", .num v.dynamicTg), ("tg_limit", .num v.limit)])
      let s? : Option AIRLean.Verdict.Seal.Record := if tier == .definite then
          some { decider := "hazardcheck", source := "hazard-launch", kind := "launch-limit",
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel := v.kernel, rule := v.rule,
                 nonce := nonce?, dispatchKey := dispatchKey? }
        else none
      ("hazard-launch", det, s?)
  let pf : PipelineFinding := ({
    tier, kind := "launch-limit", kernel := v.kernel, rule := v.rule,
    message := s!"{v.what}: observed {v.observed} exceeds limit {v.limit}",
    source, seq := some v.seq, details := det, nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
  }).withFingerprint
  (pf, seal?)

private def gpuErrorToFindingWithSeal (r : AIRLean.Hazard.TraceExtract.GpuErrorRecord)
    (nonce? : Option String := none) (dispatchKey? : Option String := none) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let tier := hazardTierToTier r.classification.tier
  let tr := AIRLean.Verdict.Trust.forFindingWith "hazard-gpu-error" "gpu-error" r.classification.errorClass
  let det := Json.mkObj [
    ("source", .str "hazard-gpu-error"), ("rule", .str r.classification.errorClass),
    ("error_code", jOptNat r.classification.code), ("later_ops", .num r.classification.laterOps),
    ("domain", .str r.classification.domain), ("trust", tr.toJson)]
  let pf : PipelineFinding := ({
    tier, kind := "gpu-error", kernel := r.kernel,
    rule := r.classification.errorClass,
    message := if r.error.isEmpty then r.classification.errorClass else r.error,
    source := "hazard-gpu-error", details := det,
    nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
  }).withFingerprint
  let seal? : Option AIRLean.Verdict.Seal.Record := if AIRLean.Verdict.Seal.isStrong tier.toString then
      some { decider := "hazardcheck", source := "hazard-gpu-error", kind := "gpu-error",
             tier := tier.toString, kernel := r.kernel, rule := r.classification.errorClass,
             nonce := nonce?, dispatchKey := dispatchKey? }
    else none
  (pf, seal?)

private def renderFindingToFindingWithSeal (rf : AIRLean.Hazard.RenderPassCheck.RenderFinding)
    (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let apple := isAppleCodeTag codeTag
  let tr := AIRLean.Verdict.Trust.forFindingWith "hazard-render" rf.kind rf.rule
  let det := Json.mkObj ([
    ("source", .str "hazard-render"), ("rule", .str rf.rule),
    ("cb", .num rf.cb), ("enc", .num rf.enc),
    ("resource_uid", .num rf.resourceUid), ("trust", tr.toJson)
  ] ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
    ++ (if apple then [("apple_code", .bool true)] else []))
  let pf : PipelineFinding := ({
    tier := .definite, kind := rf.kind, kernel := rf.kernel, rule := rf.rule,
    message := rf.message, source := "hazard-render", seq := rf.seq, details := det,
    nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
  }).withFingerprint
  let seal? : Option AIRLean.Verdict.Seal.Record := if rf.resourceUid > 0 then
      some { decider := "hazardcheck", source := "hazard-render", kind := rf.kind,
             tier := AIRLean.Verdict.Seal.DEFINITE, kernel := rf.kernel, rule := rf.rule,
             nonce := nonce?, dispatchKey := dispatchKey? }
    else none
  (pf, seal?)

private def rtFindingToFindingWithSeal (rf : AIRLean.Hazard.RaytraceCheck.RtFinding)
    (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let apple := isAppleCodeTag codeTag
  let tr := AIRLean.Verdict.Trust.forFindingWith "hazard-rt" rf.kind rf.rule
  let det := Json.mkObj ([
    ("source", .str "hazard-rt"), ("rule", .str rf.rule),
    ("cb", .num rf.cb), ("enc", .num rf.enc), ("op_n", .num rf.opN), ("other_n", .num rf.otherN),
    ("resource_uid", .num rf.resourceUid), ("trust", tr.toJson)
  ] ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
    ++ (if apple then [("apple_code", .bool true)] else []))
  let pf : PipelineFinding := ({
    tier := .definite, kind := rf.kind, kernel := rf.kernel, rule := rf.rule,
    message := rf.message, source := "hazard-rt", seq := rf.seq, details := det,
    nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
  }).withFingerprint
  let seal? : Option AIRLean.Verdict.Seal.Record := if rf.resourceUid > 0 then
      some { decider := "hazardcheck", source := "hazard-rt", kind := rf.kind,
             tier := AIRLean.Verdict.Seal.DEFINITE, kernel := rf.kernel, rule := rf.rule,
             nonce := nonce?, dispatchKey := dispatchKey? }
    else none
  (pf, seal?)

private def dispatchRaceToFindingWithSeal
    (tier : AIRLean.HazardRules.Tier) (rel : AIRLean.HazardRules.Rel)
    (verdict : AIRLean.CmdOrder.Verdict) (v : AIRLean.HazardConflict.Verdict)
    (opA opB : Nat) (seqA? seqB? : Option Nat) (kernelA kernelB : String)
    (bufUid : Nat) (codeTagA codeTagB : String)
    (isAlias : Bool := false) (heapUid? : Option Nat := none)
    (nonce? : Option String := none) (dispatchKey? : Option String := none) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let dirs := (v.wit.map (AIRLean.HazardConflict.dirName ∘ Prod.fst)).eraseDups
  let hasRaw := dirs.contains "RAW"
  let rule := if hasRaw then "dispatch-race" else "dispatch-race-war-waw"
  let relStr := AIRLean.Hazard.TraceParse.relS rel ++
    (if verdict == .serialized then "-serialized" else "")
  let pfTier := hazardTierToTier tier
  let apple := isAppleCodeTag codeTagA || isAppleCodeTag codeTagB
  let kMain := if !kernelB.isEmpty then kernelB else if !kernelA.isEmpty then kernelA else s!"op#{opB}"
  let kOther := if !kernelA.isEmpty then kernelA else s!"op#{opA}"
  let tr := AIRLean.Verdict.Trust.forFindingWith "hazard" "dispatch-race" rule
  let bytesJson := AIRLean.HazardConflict.rangesJson v.bytes
  let dirPart := if dirs.isEmpty then (if v.what.isEmpty then "access" else v.what) else String.intercalate "/" dirs
  let aliasPart := if isAlias then " (aliased heap)" else ""
  let reasonPart := if v.reason.isEmpty then "" else s!": {v.reason}"
  let msg := s!"inter-dispatch {dirPart} race ({relStr}{aliasPart}) between {kOther} (op {opA}) and {kMain} (op {opB}) on buffer uid {bufUid}{reasonPart}"
  let det := Json.mkObj ([
    ("source", .str "hazard"), ("rule", .str rule), ("relation", .str relStr),
    ("directions", jStrArr dirs), ("bytes", bytesJson),
    ("op_a", .num opA), ("op_b", .num opB),
    ("seq_a", jOptNat seqA?), ("seq_b", jOptNat seqB?),
    ("kernel_a", .str kOther), ("kernel_b", .str kMain),
    ("buffer_uid", .num bufUid), ("what", .str v.what), ("trust", tr.toJson)
  ] ++ (if v.reason.isEmpty then [] else [("reason", .str v.reason)])
    ++ (if isAlias then [("alias", .bool true)] else [])
    ++ jOptField "heap_uid" (fun n => Json.num n) heapUid?
    ++ (if apple then [("apple_code", .bool true)] else []))
  let pf : PipelineFinding := ({
    tier := pfTier, kind := "dispatch-race", kernel := kMain, rule,
    message := msg, source := "hazard", seq := seqB? <|> seqA?, details := det,
    nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
  }).withFingerprint
  let seal? : Option AIRLean.Verdict.Seal.Record :=
    if AIRLean.Verdict.Seal.isStrong pfTier.toString then
      some { decider := "hazardcheck", source := "hazard", kind := "dispatch-race",
             tier := pfTier.toString, kernel := pf.kernel, rule,
             nonce := nonce?, dispatchKey := dispatchKey? }
    else none
  (pf, seal?)

private def materializeSrcCached (rec : AIRLean.Rec.Recording)
    (blobCache : Std.HashMap (String × Nat × Nat) ByteArray) :
    Option AIRLean.Rec.Src →
    IO (Except String (Option AIRLean.Rec.Src) × Std.HashMap (String × Nat × Nat) ByteArray)
  | none => pure (.ok none, blobCache)
  | some (.bytes bs) => pure (.ok (some (.bytes bs)), blobCache)
  | some (.blob id lo n) => do
    let k := (id, lo, n)
    match blobCache[k]? with
    | some bs => pure (.ok (some (.bytes bs)), blobCache)
    | none =>
      try
        let bs ← rec.bytes (.blob id lo n)
        pure (.ok (some (.bytes bs)), blobCache.insert k bs)
      catch e => pure (.error s!"snapshot read failed: {e}", blobCache)
  | some src => do
    try pure (.ok (some (.bytes (← rec.bytes src))), blobCache)
    catch e => pure (.error s!"snapshot read failed: {e}", blobCache)

private def materializeBindingCached (rec : AIRLean.Rec.Recording)
    (blobCache : Std.HashMap (String × Nat × Nat) ByteArray) (b : AIRLean.Rec.Binding) :
    IO (AIRLean.Rec.Binding × List String × Std.HashMap (String × Nat × Nat) ByteArray) := do
  let mut errs : List String := []
  let (dataRes, cache1) ← materializeSrcCached rec blobCache b.data
  let (data', dataOk) := match dataRes with
    | .ok v => (v, true)
    | .error e => (none, false)
  if let .error e := dataRes then errs := errs ++ [s!"buffer({b.index}) data: {e}"]
  let (beforeRes, cache2) ← materializeSrcCached rec cache1 b.before
  let (before', beforeOk) := match beforeRes with
    | .ok v => (v, true)
    | .error e => (none, false)
  if let .error e := beforeRes then errs := errs ++ [s!"buffer({b.index}) before: {e}"]
  pure ({ b with data := data', before := before', valid := b.valid && dataOk && beforeOk }, errs, cache2)

private def materializeBinding (rec : AIRLean.Rec.Recording) (b : AIRLean.Rec.Binding) :
    IO (AIRLean.Rec.Binding × List String) := do
  let (bm, errs, _) ← materializeBindingCached rec {} b
  pure (bm, errs)

private def materializeDispatch (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch) :
    IO (AIRLean.Rec.Dispatch × List String) := do
  let mut bufs : Array AIRLean.Rec.Binding := #[]
  let mut ress : Array AIRLean.Rec.Binding := #[]
  let mut errs : List String := []
  let mut blobCache : Std.HashMap (String × Nat × Nat) ByteArray := {}
  for b in d.buffers do
    let (bm, es, c') ← materializeBindingCached rec blobCache b
    blobCache := c'
    bufs := bufs.push bm; errs := errs ++ es
  for r in d.resources do
    let (rm, es, c') ← materializeBindingCached rec blobCache r
    blobCache := c'
    ress := ress.push rm; errs := errs ++ es
  pure ({ d with buffers := bufs, resources := ress }, errs)

private def stripObjKeys (j : Json) (keys : List String) : Json :=
  match j with
  | .obj kv => .obj (keys.foldl (fun m k => m.erase k) kv)
  | other => other

/-- Parsed AIR cached per content-addressed source/metallib key so `parseModule` runs ONCE. -/
private structure CachedAir where
  llPath : String
  airSha256 : String
  airBytes : ByteArray
  fullMod : AIRLean.IR.Module

/-- Prune a parsed `Module` in memory to the call graph reachable from `kernel` + `staticInits`,
    matching `IR.Kernel.build` without re-lexing or re-parsing. -/
private def pruneModuleForKernel (fullMod : AIRLean.IR.Module) (kernel : String) : AIRLean.IR.Module := Id.run do
  if (fullMod.function? kernel).isNone then return fullMod
  let mut fnMap : Std.HashMap String AIRLean.IR.Function := {}
  for f in fullMod.functions do fnMap := fnMap.insert f.name f
  let mut globMap : Std.HashMap String AIRLean.IR.GlobalVar := {}
  for g in fullMod.globals do globMap := globMap.insert g.name g
  let mut todo : Array String := #[kernel] ++ fullMod.staticInits.toArray
  if let some g := globMap["llvm.global_ctors"]? then
    todo := todo ++ (AIRLean.IR.Kernel.globalRefs g).toArray
  let mut seen : Std.HashSet String := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some f := fnMap[n]? then
      todo := todo ++ (AIRLean.IR.Kernel.fnRefs f).toArray
    else if let some g := globMap[n]? then
      todo := todo ++ (AIRLean.IR.Kernel.globalRefs g).toArray
  let namedByGlobals : Std.HashSet String :=
    fullMod.globals.foldl (fun s g => (AIRLean.IR.Kernel.globalRefs g).foldl (·.insert ·) s) {}
  let fns := fullMod.functions.filterMap fun f =>
    if seen.contains f.name then some f
    else if namedByGlobals.contains f.name then some { f with blocks := #[] }
    else none
  let ks := fullMod.kernels.filter (·.name == kernel)
  return { fullMod with functions := fns, kernels := if ks.isEmpty then fullMod.kernels else ks }

/-- Pure in-memory Stage B / Stage D case built by `buildRecordedCaseInMemory` (zero disk I/O). -/
private structure InMemoryCase where
  caseJson : Json
  filesMap : Std.HashMap String ByteArray
  setupInfo : Json
  kernelMod : AIRLean.IR.Module
  airSha256 : String
  tgThreads : Nat
  tgJson : Array Json

/-- Pre-materialized render pipeline stages (`vertex`, `fragment`, `object`, `mesh`, `index_buffer`)
    safe to pass across `IO.asTask` workers without touching shared `Recording` state. -/
private structure MaterializedRender where
  vertBufs : Array AIRLean.Rec.Binding := #[]
  vertBytes : Array (Int × ByteArray) := #[]
  fragBufs : Array AIRLean.Rec.Binding := #[]
  fragBytes : Array (Int × ByteArray) := #[]
  objBufs : Array AIRLean.Rec.Binding := #[]
  objBytes : Array (Int × ByteArray) := #[]
  meshBufs : Array AIRLean.Rec.Binding := #[]
  meshBytes : Array (Int × ByteArray) := #[]
  indexBuf? : Option AIRLean.Rec.Binding := none
  renderJson : Json := .null
  allExact : Bool := true

/-- Build a faithful Stage B/D case strictly in memory (zero disk I/O) from a pre-materialized
    dispatch and `CachedAir`, calling `Case.setup` + `FinderCase.seedGaps` + `FinderCase.finderOf`
    once and reusing `EvalDriver`'s content-addressed `prepCache`. -/
private def buildRecordedCaseInMemory (rawJson : Json) (dMat : AIRLean.Rec.Dispatch)
    (cached : CachedAir) (kernel : String) (opts : PipelineOpts) (tgThreads : Nat := 1)
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false)
    (allTgs : Bool := false) (uninit : Bool := false)
    (matRender? : Option MaterializedRender := none) :
    Except String InMemoryCase := do
  let kernelMod := pruneModuleForKernel cached.fullMod kernel
  let (gx, gy, gz) := parseDim3List dMat.grid.toList (1, 1, 1)
  let (tx, ty, tz) := parseDim3List dMat.tpt.toList (1, 1, 1)
  let (tpgX, tpgY, tpgZ) := parseDim3List dMat.threadgroupsPerGrid.toList (1, 1, 1)
  let tgJson : Array Json :=
    if allTgs then Id.run do
      let mut out : Array Json := #[]
      for z in [0:tpgZ] do
        for y in [0:tpgY] do
          for x in [0:tpgX] do
            out := out.push (Json.arr #[.num x, .num y, .num z])
      return out
    else
      let sampleGrid := if dMat.isThreadgroupGrid then (gx * tx, gy * ty, gz * tz) else (gx, gy, gz)
      let sampled := AIRLean.Engine.Sampling.sampleTgs
        { x := sampleGrid.1, y := sampleGrid.2.1, z := sampleGrid.2.2 } { x := tx, y := ty, z := tz } opts.maxTgs
      sampled.toArray.map fun dim => Json.arr #[.num dim.x, .num dim.y, .num dim.z]
  let optsObj := mkCaseOptionsJson kernelMod nax naxCoopVerified naxConvVerified
  let runJson := Json.mkObj [
    ("air", .str "kernel.ll"),
    ("threadgroups", .arr tgJson),
    ("seed", .num opts.seed),
    ("max_steps_per_thread", .num opts.maxStepsPerThread),
    ("options", optsObj),
    ("max_buffer_bytes", .num (1 <<< 30)),
    ("sparse_from", .num AIRLean.Rec.Case.sparseFrom)
  ]
  let setup ← (AIRLean.Rec.Case.setup kernelMod kernel dMat rawJson (Int.ofNat opts.seed) (1 <<< 30) (sparse := true)).mapError
    (s!"unsupported: " ++ ·)
  let setup := AIRLean.Rec.FinderCase.seedGaps setup #[]
  let (caseJson, files, setupInfo) ← (AIRLean.Rec.FinderCase.finderOf kernelMod kernel dMat rawJson setup runJson uninit).mapError
    (s!"unsupported: " ++ ·)
  let effTgThreads := if tgJson.size >= 2 then max 1 tgThreads else 1
  let mergedOpts := match jGet caseJson "options" with
    | .obj kv =>
      let m := kv.insert "ftz" (.bool (kernelMod.compileOptions.contains "air.compile.denorms_disable"))
      let m := m.insert "nax" (.bool nax)
      let m := m.insert "nax_coop_verified" (.bool (nax && naxCoopVerified))
      Json.obj (m.insert "nax_conv2d_verified" (.bool (nax && naxConvVerified)))
    | _ => optsObj
  let caseFinal0 := ((caseJson.setObjVal! "findings_only" (.bool true)).setObjVal!
    "tg_threads" (.num effTgThreads)).setObjVal! "options" mergedOpts
  let filesMap0 := files.foldl (fun m (k, v) => m.insert k v) ({} : Std.HashMap String ByteArray)
  let (caseFinal, filesMap) :=
    let explicitTaint := jBool rawJson "vertex_id_tainted" || jBool (jGet rawJson "render") "vertex_id_tainted"
    match matRender?.bind (·.indexBuf?) with
    | some ib =>
      match ib.data with
      | some (.bytes bs) =>
        let fm := filesMap0.insert "ib.bin" bs
        let cf0 := match jGet? caseFinal0 "index_buffer" with
          | some ibObj@(.obj _) =>
            let ibObj' := ((stripObjKeys ibObj ["blob", "data_blob"]).setObjVal! "file" (.str "ib.bin")).setObjVal!
              "data_valid" (.bool ib.valid)
            caseFinal0.setObjVal! "index_buffer" ibObj'
          | _ =>
            let ibObj' := Json.mkObj [
              ("file", .str "ib.bin"), ("length", .num ib.length),
              ("offset", .num ib.offset), ("data_valid", .bool ib.valid)]
            caseFinal0.setObjVal! "index_buffer" ibObj'
        let cf := cf0.setObjVal! "vertex_id_tainted" (.bool (explicitTaint || !ib.valid))
        (cf, fm)
      | _ =>
        let cf0 := match jGet? caseFinal0 "index_buffer" with
          | some ibObj@(.obj _) =>
            caseFinal0.setObjVal! "index_buffer"
              ((stripObjKeys ibObj ["blob", "data_blob"]).setObjVal! "data_valid" (.bool false))
          | _ => caseFinal0
        let cf := cf0.setObjVal! "vertex_id_tainted" (.bool true)
        (cf, filesMap0)
    | none => (caseFinal0, filesMap0)
  pure { caseJson := caseFinal, filesMap, setupInfo, kernelMod, airSha256 := cached.airSha256,
         tgThreads := effTgThreads, tgJson }

/-- Materialize a disk `caseDir` lazily ONLY when Stage C symbolic execution (`--symbolic`) needs
    `case.json` / `launch.json` / `dispatch.json` / snapshot files on disk. -/
private def materializeCaseDirForSymb (workDir : String) (cached : CachedAir)
    (imc : InMemoryCase) (rawJson : Json) (dMat : AIRLean.Rec.Dispatch) (opts : PipelineOpts)
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) :
    IO (Except String System.FilePath) := do
  try
    let dir : System.FilePath := workDir
    IO.FS.createDirAll dir
    IO.FS.writeBinFile (dir / "kernel.ll") cached.airBytes
    for (fname, bytes) in imc.filesMap.toList do
      IO.FS.writeBinFile (dir / fname) bytes
    IO.FS.writeFile (dir / "case.json") imc.caseJson.compress
    IO.FS.writeFile (dir / "setup.json") imc.setupInfo.compress
    let mut snapshots : Array Json := #[]
    for (b, i) in dMat.buffers.toList.zipIdx do
      if let some (.bytes bs) := b.data then
        let fn := s!"snap_b{i}_d.bin"
        IO.FS.writeBinFile (dir / fn) bs
        snapshots := snapshots.push (Json.arr #[.str "buffers", .num i, .str "data", .str fn])
      if let some (.bytes bs) := b.before then
        let fn := s!"snap_b{i}_p.bin"
        IO.FS.writeBinFile (dir / fn) bs
        snapshots := snapshots.push (Json.arr #[.str "buffers", .num i, .str "data_before", .str fn])
    for (r, i) in dMat.resources.toList.zipIdx do
      if let some (.bytes bs) := r.data then
        let fn := s!"snap_r{i}_d.bin"
        IO.FS.writeBinFile (dir / fn) bs
        snapshots := snapshots.push (Json.arr #[.str "resources", .num i, .str "data", .str fn])
      if let some (.bytes bs) := r.before then
        let fn := s!"snap_r{i}_p.bin"
        IO.FS.writeBinFile (dir / fn) bs
        snapshots := snapshots.push (Json.arr #[.str "resources", .num i, .str "data_before", .str fn])
    let cleanArr (k : String) : Json :=
      Json.arr ((jArr rawJson k).map (stripObjKeys · ["data", "data_before", "blob"])).toArray
    let dispBase := stripObjKeys rawJson ["source_blob"]
    let disp1 := match dMat.source with | some s => dispBase.setObjVal! "source" (.str s) | none => dispBase
    let disp2 := disp1.setObjVal! "buffers" (cleanArr "buffers")
    let disp3 := if (jGet? disp2 "resources").isSome then disp2.setObjVal! "resources" (cleanArr "resources") else disp2
    IO.FS.writeFile (dir / "dispatch.json") (disp3.compress ++ "\n")
    let optsObj := mkCaseOptionsJson imc.kernelMod nax naxCoopVerified naxConvVerified
    let launchJson := Json.mkObj [
      ("air", .str "kernel.ll"), ("kernel", .str dMat.kernel), ("dispatch", .str "dispatch.json"),
      ("snapshots", .arr snapshots), ("threadgroups", .arr imc.tgJson), ("seed", .num opts.seed),
      ("max_steps_per_thread", .num opts.maxStepsPerThread),
      ("options", optsObj),
      ("max_buffer_bytes", .num (1 <<< 30)), ("sparse_from", .num AIRLean.Rec.Case.sparseFrom),
      ("case", Json.mkObj [("findings_only", .bool true), ("tg_threads", .num imc.tgThreads)])]
    IO.FS.writeFile (dir / "launch.json") launchJson.compress
    pure (.ok dir)
  catch e => pure (.error s!"failed to materialize symbolic case directory: {e}")

private def parseAndMatBindingsIO (rec : AIRLean.Rec.Recording) (label : String) (arr : List Json) :
    IO (Array AIRLean.Rec.Binding × List String × Bool) := do
  let mut out : Array AIRLean.Rec.Binding := #[]
  let mut errs : List String := []
  let mut exact := true
  let mut blobCache : Std.HashMap (String × Nat × Nat) ByteArray := {}
  for bj in arr do
    match AIRLean.Rec.parseBinding label rec.store.isSome bj with
    | .error e =>
      exact := false
      errs := errs ++ [e]
    | .ok b =>
      let (bm, es, c') ← materializeBindingCached rec blobCache b
      blobCache := c'
      if !es.isEmpty || !bm.valid || bm.data.isNone || (bm.offset > 0 && bm.before.isNone) then
        exact := false
      out := out.push bm
      errs := errs ++ es
  pure (out, errs, exact)

private def parseStageBytesArgs (arr : List Json) : Array (Int × ByteArray) × Bool := Id.run do
  let mut out : Array (Int × ByteArray) := #[]
  let mut ok := true
  for b in arr do
    match jInt? b "index", jStr? b "data" with
    | some idx, some b64 =>
      match AIRLean.Rec.Codec.base64 b64 with
      | .ok bs => out := out.push (idx, bs)
      | .error _ => ok := false
    | _, _ => ok := false
  return (out, ok)

private def materializeRenderFnJsonIO (rec : AIRLean.Rec.Recording) (fnJson : Json)
    (recPath? : Option String) (untrusted : Bool) : IO (Json × List String × Bool) := do
  match fnJson with
  | .obj _ =>
    let mut j := fnJson
    let mut errs : List String := []
    let mut ok := true
    if let some v := jGet? j "source_blob" then
      match AIRLean.Rec.blobId "render stage function" v, rec.store with
      | .ok bid, some store =>
        let rdRes : Except String ByteArray ←
          try pure (.ok (← store.read bid 0 (← store.size bid)))
          catch e => pure (.error (toString e))
        match rdRes with
        | .ok bs =>
          match String.fromUTF8? bs with
          | some s => j := (stripObjKeys j ["source_blob"]).setObjVal! "source" (.str s)
          | none => ok := false; errs := errs ++ ["render stage source_blob is not valid UTF-8"]
        | .error e => ok := false; errs := errs ++ [s!"render stage source_blob read failed: {e}"]
      | .error e, _ => ok := false; errs := errs ++ [e]
      | .ok _, none => ok := false; errs := errs ++ ["render stage source_blob requires blob store"]
    if (jStrNE? j "source").isNone then
      if let some lp := jStrNE? j "library_path" then
        let resolved := recPath?.elim (System.FilePath.mk lp) (AIRLean.Rec.resolveLibraryPath lp)
        if untrusted then
          match recPath? with
          | none => ok := false; errs := errs ++ [s!"{lp} refused under --untrusted"]
          | some rp =>
            let libsDir := (System.FilePath.mk rp).parent.getD (System.FilePath.mk ".") / "libs"
            match ← AIRLean.Rec.confineLibsPath libsDir resolved lp with
            | .ok safeLib => j := j.setObjVal! "metallib" (.str safeLib.toString)
            | .error msg => ok := false; errs := errs ++ [msg]
        else
          j := j.setObjVal! "metallib" (.str resolved.toString)
    pure (j, errs, ok)
  | other => pure (other, [], true)

private def materializeRenderIO (rec : AIRLean.Rec.Recording) (rawJson : Json)
    (recPath? : Option String) (untrusted : Bool) : IO (Option MaterializedRender × List String) := do
  match jGet? rawJson "render" with
  | some rObj@(.obj _) =>
    let (vBufs, e1, ok1) ← parseAndMatBindingsIO rec "vertex_buffers" (jArr rObj "vertex_buffers")
    let (fBufs, e2, ok2) ← parseAndMatBindingsIO rec "fragment_buffers" (jArr rObj "fragment_buffers")
    let (oBufs, e3, ok3) ← parseAndMatBindingsIO rec "object_buffers" (jArr rObj "object_buffers")
    let (mBufs, e4, ok4) ← parseAndMatBindingsIO rec "mesh_buffers" (jArr rObj "mesh_buffers")
    let (vBytes, bOk1) := parseStageBytesArgs (jArr rObj "vertex_bytes")
    let (fBytes, bOk2) := parseStageBytesArgs (jArr rObj "fragment_bytes")
    let (oBytes, bOk3) := parseStageBytesArgs (jArr rObj "object_bytes")
    let (mBytes, bOk4) := parseStageBytesArgs (jArr rObj "mesh_bytes")
    let (idxBuf?, eIdx, okIdx) ← match jGet? rObj "index_buffer" with
      | some ib@(.obj _) =>
        match AIRLean.Rec.parseBinding "index_buffer" rec.store.isSome ib with
        | .error e => pure (none, [e], false)
        | .ok b =>
          let (bm, es) ← materializeBinding rec b
          let ok := es.isEmpty && bm.valid && bm.data.isSome && (bm.offset == 0 || bm.before.isSome)
          pure (some bm, es, ok)
      | _ => pure (none, [], true)
    let mut rJson := rObj
    let mut fnErrs : List String := []
    let mut fnOk := true
    for k in ["vertex_function", "fragment_function", "object_function", "mesh_function"] do
      if let some fv := jGet? rJson k then
        if fv != .null then
          let (fv', es, ok) ← materializeRenderFnJsonIO rec fv recPath? untrusted
          rJson := rJson.setObjVal! k fv'
          fnErrs := fnErrs ++ es
          fnOk := fnOk && ok
    let allExact := ok1 && ok2 && ok3 && ok4 && bOk1 && bOk2 && bOk3 && bOk4 && okIdx && fnOk
    pure (some {
      vertBufs := vBufs, vertBytes := vBytes, fragBufs := fBufs, fragBytes := fBytes,
      objBufs := oBufs, objBytes := oBytes, meshBufs := mBufs, meshBytes := mBytes,
      indexBuf? := idxBuf?, renderJson := rJson, allExact
    }, e1 ++ e2 ++ e3 ++ e4 ++ eIdx ++ fnErrs)
  | _ => pure (none, [])

private def srcDedupKey? : Option AIRLean.Rec.Src → Option String
  | none => some "none"
  | some (.blob id lo n) => some s!"blob:{id}:{lo}:{n}"
  | some (.bytes bs) => some s!"bytes:{bs.size}:{AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash bs)}"
  | some (.gpuLine ..) => none

/-- Compute an exact content-addressed dedup key for a dispatch in O(1) for blob-backed snapshots
    (without reading blob bytes from disk). Returns `none` when dedup is unsafe (e.g. `.gpuLine`
    sources, indirect dispatches, custom IFT tables, or unavailable AIR). -/
private def computeDedupKey (rawJson : Json) (d : AIRLean.Rec.Dispatch)
    (llRes? : Option (Except String CachedAir))
    (fragLlRes? : Option (Except String CachedAir))
    (objLlRes? : Option (Except String CachedAir)) : Option String := Id.run do
  if !d.iftTables.isEmpty || d.indirectArgs.isSome || d.dispatchKind == "indirect" then return none
  let mainSha : String := match llRes? with
    | some (.ok c) => c.airSha256
    | none => ""
    | some (.error _) => ""
  if let some (.error _) := llRes? then return none
  let fragSha : String := match fragLlRes? with
    | some (.ok c) => c.airSha256
    | none => ""
    | some (.error _) => ""
  if let some (.error _) := fragLlRes? then return none
  let objSha : String := match objLlRes? with
    | some (.ok c) => c.airSha256
    | none => ""
    | some (.error _) => ""
  if let some (.error _) := objLlRes? then return none
  let renderObj := jGet rawJson "render"
  let isRenderStage := jStr rawJson "stage" == "render" || d.dispatchKind == "render"
  let fragKernel := (jStrNE? (jGet renderObj "fragment_function") "kernel").getD ""
  let drawKind := jStr renderObj "draw_kind"
  let hasObjectFn := match jGet? renderObj "object_function" with
    | some .null | none => false
    | some _ => true
  let srcTag : String := match d.source with
    | some s => "src:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash s.toUTF8)
    | none => "src:none"
  let libTag : String := match d.libraryPath with
    | some p => "lib:" ++ p
    | none => "lib:none"
  let mut idOrd : Std.HashMap String Nat := {}
  let mut nextOrd : Nat := 0
  let mut parts : Array String := #[
    d.kernel, mainSha, srcTag, libTag, fragKernel, fragSha, objSha,
    toString isRenderStage, drawKind, toString hasObjectFn,
    d.dispatchKind, reprStr d.grid, reprStr d.tpt, reprStr d.threadgroupsPerGrid,
    (jGet rawJson "function_constants").compress,
    (jGet rawJson "threadgroup_memory").compress,
    (jGet rawJson "imageblock_size").compress,
    (jGet rawJson "function_tables").compress,
    (jGet rawJson "compile_options").compress,
    (jGet rawJson "linked_blob").compress,
    (jGet rawJson "linked_functions").compress,
    d.origin, reprStr d.nilBuffers, reprStr d.tables,
    (Json.arr (jArr rawJson "samplers").toArray).compress
  ]
  if renderObj != .null then
    parts := parts.push ("render:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash renderObj.compress.toUTF8))
  for rk in ["draw_kind", "vertex_start", "base_vertex", "base_instance", "index_type", "index_buffer", "vertex_id_tainted"] do
    if let some rv := jGet? rawJson rk then
      if rv != .null then
        parts := parts.push s!"rtop:{rk}:{AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash rv.compress.toUTF8)}"
  for (bi, bs) in d.bytesArgs do
    parts := parts.push s!"bytes:{bi}:{bs.size}:{AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash bs)}"
  for st in d.bytesArgStrides do
    parts := parts.push s!"stride:{reprStr st}"
  for b in d.buffers do
    let some dk := srcDedupKey? b.data | return none
    let some bk := srcDedupKey? b.before | return none
    let ord ← if b.bufferId.isEmpty then pure 0 else
      match idOrd[b.bufferId]? with
      | some o => pure o
      | none => nextOrd := nextOrd + 1; idOrd := idOrd.insert b.bufferId nextOrd; pure nextOrd
    parts := parts.push s!"buf:{b.index}:{b.length}:{b.offset}:{reprStr b.allocLength}:{reprStr b.logicalLength}:{reprStr b.gpuAddress}:{b.valid}:{b.snapGpu}:{reprStr b.unordered}:{ord}:{reprStr b.extent}:{reprStr b.extentSrc}:{dk}:{bk}"
  for r in d.resources do
    let some dk := srcDedupKey? r.data | return none
    let some bk := srcDedupKey? r.before | return none
    let ord ← if r.bufferId.isEmpty then pure 0 else
      match idOrd[r.bufferId]? with
      | some o => pure o
      | none => nextOrd := nextOrd + 1; idOrd := idOrd.insert r.bufferId nextOrd; pure nextOrd
    parts := parts.push s!"res:{r.index}:{r.length}:{r.offset}:{reprStr r.allocLength}:{reprStr r.logicalLength}:{reprStr r.gpuAddress}:{r.valid}:{r.snapGpu}:{reprStr r.unordered}:{reprStr r.resident}:{ord}:{reprStr r.extent}:{reprStr r.extentSrc}:{dk}:{bk}"
  for tex in jArr rawJson "textures" do
    let bufStr := jStr tex "buffer"
    let texBufOrd ← if bufStr.isEmpty then pure 0 else
      match idOrd[bufStr]? with
      | some o => pure o
      | none => return none
    parts := parts.push s!"tex:{texBufOrd}:{(stripObjKeys tex ["buffer"]).compress}"
  for fx? in d.fixups do
    match fx? with
    | none => return none
    | some fx =>
      let bOrd ← if fx.buffer.isEmpty then pure 0 else
        match idOrd[fx.buffer]? with
        | some o => pure o
        | none => return none
      let tOrd ← match idOrd[fx.target]? with
        | some o => pure o
        | none => return none
      parts := parts.push s!"fx:{fx.inBytes}:{fx.inResource}:{fx.index}:{bOrd}:{fx.offset}:{tOrd}:{fx.targetOffset}"
  for tf in d.texFixups do
    let bOrd ← if tf.buffer.isEmpty then pure 0 else
      match idOrd[tf.buffer]? with
      | some o => pure o
      | none => return none
    let texBufStr := jStr tf.tex "buffer"
    let texBufOrd ← if texBufStr.isEmpty then pure 0 else
      match idOrd[texBufStr]? with
      | some o => pure o
      | none => return none
    parts := parts.push s!"tfx:{tf.inBytes}:{tf.inResource}:{tf.index}:{bOrd}:{tf.offset}:{tf.rid}:{texBufOrd}:{(stripObjKeys tf.tex ["buffer"]).compress}"
  let joined := String.intercalate "\x1f" parts.toList
  return some (AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash joined.toUTF8))

/-- Extract safe Metal compiler CLI flags from recorded `compile_options`, returning `(flags, allOk)`.
    Validates macro names (`[A-Za-z_][A-Za-z0-9_]*`, no leading digits), macro values (no control chars),
    and normalizes language versions to `-std=macos-metalX.Y` (1.x/2.x) or `-std=metalX.Y` (3.x+).
    `allOk` is `false` when any option is dropped. -/
def compileOptionsToFlagsChecked (co? : Option AIRLean.Native.MetalHost.CompileOptionsSpec) :
    List String × Bool :=
  match co? with
  | none => ([], true)
  | some co =>
    let fmFlags := match co.fastMath with
      | some false => ["-fno-fast-math"]
      | some true => ["-ffast-math"]
      | none => []
    let (stdFlags, stdOk) := match co.languageVersion with
      | none => ([], true)
      | some v =>
        match AIRLean.Native.MetalHost.normalizeLanguageVersion? v with
        | some norm => ([s!"-std={norm}"], true)
        | none => ([], false)
    let piFlags := if co.preserveInvariance == some true then ["-fpreserve-invariance"] else []
    let (macroFlags, macroOk) := co.preprocessorMacros.foldl (fun (acc, ok) (k, v) =>
      if !AIRLean.Native.MetalHost.isValidMacroName k then (acc, false)
      else match v with
        | .bool b => (acc ++ [s!"-D{k}={if b then 1 else 0}"], ok)
        | .num n => (acc ++ [s!"-D{k}={n}"], ok)
        | .str s =>
          if AIRLean.Native.MetalHost.isValidMacroValStr s then (acc ++ [s!"-D{k}={s}"], ok)
          else (acc, false)
        | _ => (acc, false)) ([], true)
    (fmFlags ++ stdFlags ++ piFlags ++ macroFlags, stdOk && macroOk)

/-- Extract safe Metal compiler CLI flags from recorded `compile_options`. -/
def compileOptionsToFlags (co? : Option AIRLean.Native.MetalHost.CompileOptionsSpec) : List String :=
  (compileOptionsToFlagsChecked co?).1

/-- Structured outcome of a real Stage A GPU replay (`airlean-metal-host --replay` / `--serve`). -/
structure StageAReplayOutcome where
  replayed : Bool := false
  ok : Bool := false
  status : String := ""
  device : String := ""
  gpuFamily : String := ""
  validationHits : Nat := 0
  nondetHit : Bool := false
  error? : Option String := none
  findings : List PipelineFinding := []
  seals : List AIRLean.Verdict.Seal.Record := []
  gpuDumps : Array (List (Nat × ByteArray)) := #[]
  deriving Inhabited

/-- Execute a real Metal GPU replay via `airlean-metal-host --replay` (or persistent `ServePool`
    when `servePool? = some pool`) with shader validation, optional repeat nondeterminism checking,
    and optional output buffer dumping for Stage D. Only GPU RPCs hold `gpuLock?`.
    Seals are returned in memory and logged post-gate via `logVerifiedSealsIO`. -/
def runStageAReplayIO (spec : AIRLean.Native.MetalHost.ReplaySpec)
    (exactInputs : Bool) (atomics? : Option Bool := none) (hasFixups : Bool := false)
    (seq? : Option Nat := none) (codeTag : String := "")
    (repeats : Nat := 1) (dumpBaseDir? : Option String := none)
    (hostBin? : Option String := none)
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (servePool? : Option AIRLean.Native.MetalHost.ServePool := none)
    (gpuLock? : Option Std.BaseMutex := none)
    (extraKernels : List (String × Option String) := []) : IO StageAReplayOutcome := do
  let apple := isAppleCodeTag codeTag
  let renderExtraKernels : List (String × Option String) := match spec.render with
    | some rObj =>
      (["vertex_function", "fragment_function", "object_function", "mesh_function"]).filterMap fun k =>
        let fnObj := jGet rObj k
        (jStrNE? fnObj "kernel").map fun kn =>
          let ct? :=
            if (jStrNE? fnObj "source").isSome || (jGet? fnObj "source_blob").isSome then some ""
            else ((jStrNE? fnObj "metallib") <|> (jStrNE? fnObj "library_path")).map ("lib:" ++ ·)
          (kn, ct?)
    | none => []
  let allStageEntries : List (String × String) :=
    let rawEntries : List (String × String) :=
      (if spec.kernel.isEmpty then [] else [(spec.kernel, codeTag)]) ++
      (extraKernels ++ renderExtraKernels).filterMap fun (k, ct?) =>
        if k.isEmpty then none else some (k, ct?.getD codeTag)
    rawEntries.eraseDups
  let distinctStageKernels : List String := (allStageEntries.map Prod.fst).eraseDups
  let allStageTags : List String := (allStageEntries.map Prod.snd).eraseDups
  let extraCands := [System.FilePath.mk ".build/airlean-metal-host"]
  let withGpuLock {α : Type} (act : IO α) : IO α :=
    match gpuLock? with
    | none => act
    | some mu => do
      mu.lock
      try act finally mu.unlock
  let effHostBin? ← match servePool? with
    | some _ => pure hostBin?
    | none =>
      let found? ← findMetalHostBin hostBin?
      pure ((found?.map (·.toString)) <|> hostBin?)
  let valSpec : AIRLean.Native.MetalHost.ReplaySpec :=
    { spec with shaderValidation := true, repeats := 1, nondetRepeats := 1 }
  let valResE ← withGpuLock <| match servePool? with
    | some pool => pool.replayVal valSpec
    | none => AIRLean.Native.MetalHost.runReplay valSpec effHostBin? extraCands
  match valResE with
  | .error e =>
    pure { replayed := false, ok := false, status := "error", error? := some e }
  | .ok valRes =>
    let diags := AIRLean.Native.MetalHost.parseShaderValidationDiagnostics valRes.shaderValidationStderr
    let reports := AIRLean.Verdict.parseValidation diags
    let rawJoined := String.intercalate "\n" diags
    let mut fs : Array PipelineFinding := #[]
    let mut ss : Array AIRLean.Verdict.Seal.Record := #[]
    for rep in reports do
      let kind := AIRLean.Verdict.findingKind rep.op
      let mayFormPtrs : Option Bool := if hasFixups then some true else none
      let matchingStageTags : List String :=
        ((allStageEntries.filter fun (k, _) => AIRLean.Verdict.about rep k).map Prod.snd).eraseDups
      let ambiguousRenderAttr : Bool :=
        spec.render.isSome &&
        ((rep.function.isNone && (distinctStageKernels.length > 1 || allStageTags.length > 1)) ||
         (rep.function.isSome && matchingStageTags.length > 1))
      let (effKernel, effCodeTag) : String × String :=
        if ambiguousRenderAttr then (spec.kernel, "")
        else if AIRLean.Verdict.about rep spec.kernel then (spec.kernel, codeTag)
        else
          match extraKernels.find? fun (k, _) => !k.isEmpty && AIRLean.Verdict.about rep k with
          | some (k, ct?) => (k, ct?.getD codeTag)
          | none =>
            match renderExtraKernels.find? fun (k, _) => !k.isEmpty && AIRLean.Verdict.about rep k with
            | some (k, ct?) => (k, ct?.getD codeTag)
            | none => (spec.kernel, codeTag)
      let effApple := isAppleCodeTag effCodeTag
      let tierStr := AIRLean.Verdict.validationTier exactInputs false (!ambiguousRenderAttr) mayFormPtrs effKernel rep
      let tier := normalizeTier tierStr
      let offPart := rep.offset.elim "" fun o => s!" at offset {o}"
      let addrPart := rep.address.elim "" fun a => s!" at GPU address {a}"
      let framePart := rep.frame.elim "" fun fr => s!" ({fr})"
      let msg := s!"Metal Shader Validation: invalid {rep.op} in {rep.space} address space{offPart}{addrPart}{framePart}"
      let tr := AIRLean.Verdict.Trust.forFindingWith "gpu-validation" kind kind
      let det := Json.mkObj ([
        ("source", .str "gpu-validation"), ("rule", .str kind),
        ("inputs_exact", .bool exactInputs), ("trust", tr.toJson),
        ("raw", .str (if rawJoined.isEmpty then valRes.shaderValidationStderr else rawJoined)),
        ("space", .str rep.space)
      ] ++ jOptField "offset" (fun n => Json.num n) rep.offset
        ++ jOptField "address" Json.str rep.address
        ++ jOptField "frame" Json.str rep.frame
        ++ (if effCodeTag.isEmpty then [] else [("code", .str effCodeTag)])
        ++ (if effApple then [("apple_code", .bool true)] else [])
        ++ (if ambiguousRenderAttr then [("demoted_reason", .str "ambiguous render-stage attribution across multiple render stages or differing code tags")] else []))
      let pf : PipelineFinding := ({
        tier, kind, kernel := effKernel, rule := kind, line := 0,
        message := msg, source := "gpu-validation", seq := seq?, details := det,
        nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
      }).withFingerprint
      fs := fs.push pf
      if tier == .confirmed then
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "verdictcheck", source := "gpu-validation", kind,
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := effKernel,
          nonce := nonce?, dispatchKey := dispatchKey?
        }
        ss := ss.push srec
    let valErr? : Option String :=
      if valRes.ok || !reports.isEmpty then none
      else valRes.error <|> some s!"GPU replay status: {valRes.status}"
    let valOkHonest := valRes.ok || (!reports.isEmpty && exactInputs)
    let skipPlain := !valRes.ok && valRes.status == "unsupported" && reports.isEmpty
    let nPlain := if skipPlain then 0 else max (if dumpBaseDir?.isSome then 1 else 0) (if repeats >= 2 then repeats else 0)
    let mut plainOk := true
    let mut runDigests : Array (List (Nat × String)) := #[]
    let mut gpuDumps : Array (List (Nat × ByteArray)) := #[]
    let mut plainErr? : Option String := none
    if nPlain > 0 then
      match servePool?, dumpBaseDir? with
      | some pool, none =>
        -- Collapse all nondeterminism repeats into a SINGLE warm `--serve` roundtrip.
        let pSpec : AIRLean.Native.MetalHost.ReplaySpec :=
          { spec with shaderValidation := false, repeats := 1, nondetRepeats := nPlain }
        match ← withGpuLock (pool.replayPlain pSpec) with
        | .error e => plainOk := false; plainErr? := plainErr? <|> some e
        | .ok pRes =>
          if !pRes.ok then
            plainOk := false
            plainErr? := plainErr? <|> pRes.error <|> some s!"GPU plain replay status: {pRes.status}"
          else if !pRes.repeatOutputs.isEmpty then
            for oneRun in pRes.repeatOutputs do
              runDigests := runDigests.push (oneRun.map fun o => (o.index, o.sha256))
          else
            runDigests := runDigests.push (pRes.outputs.map fun o => (o.index, o.sha256))
      | _, _ =>
        for rIdx in [0:nPlain] do
          let bufsWithDump := match dumpBaseDir? with
            | none => spec.buffers
            | some baseDir => spec.buffers.map fun b =>
              { b with dumpPath := some s!"{baseDir}/gpu_r{rIdx}_b{b.index}.bin" }
          let pSpec : AIRLean.Native.MetalHost.ReplaySpec :=
            { spec with shaderValidation := false, repeats := 1, nondetRepeats := 1, buffers := bufsWithDump }
          let pResE ← withGpuLock <| match servePool? with
            | some pool => pool.replayPlain pSpec
            | none => AIRLean.Native.MetalHost.runReplay pSpec effHostBin? extraCands
          match pResE with
          | .error e => plainOk := false; plainErr? := plainErr? <|> some e
          | .ok pRes =>
            if !pRes.ok then
              plainOk := false
              plainErr? := plainErr? <|> pRes.error <|> some s!"GPU plain replay status: {pRes.status}"
            else
              runDigests := runDigests.push (pRes.outputs.map fun o => (o.index, o.sha256))
              if dumpBaseDir?.isSome then
                let mut oneDump : List (Nat × ByteArray) := []
                for o in pRes.outputs do
                  if let some dp := o.dumpPath then
                    try
                      let bs ← IO.FS.readBinFile dp
                      oneDump := oneDump ++ [(o.index, bs)]
                    catch e =>
                      plainOk := false
                      plainErr? := plainErr? <|> some s!"failed reading GPU dump {dp}: {e}"
                gpuDumps := gpuDumps.push oneDump
    let mut nondetHit := false
    if nPlain >= 2 && plainOk && runDigests.size >= 2 then
      let base := runDigests[0]!
      let mut diffBufs : List Nat := []
      for (idx, h0) in base do
        let differs := (runDigests.toList.drop 1).any fun d =>
          match d.lookup idx with | some h => h != h0 | none => false
        if differs && !diffBufs.contains idx then diffBufs := diffBufs ++ [idx]
      if !diffBufs.isEmpty then
        nondetHit := true
        match AIRLean.Verdict.nondetTier exactInputs plainOk atomics? true hasFixups (!reports.isEmpty) with
        | some tStr =>
          let tier := normalizeTier tStr
          let tr := AIRLean.Verdict.Trust.forFindingWith "gpu-nondeterminism" "race" "gpu-nondeterminism"
          let det := Json.mkObj ([
            ("source", .str "gpu-nondeterminism"), ("rule", .str "gpu-nondeterminism"),
            ("inputs_exact", .bool exactInputs), ("buffers", jNatArr diffBufs),
            ("repeats", .num nPlain), ("trust", tr.toJson)
          ] ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
            ++ (if apple then [("apple_code", .bool true)] else []))
          let pf : PipelineFinding := ({
            tier, kind := "race", kernel := spec.kernel, rule := "gpu-nondeterminism",
            message := s!"repeated identical GPU replays ({nPlain}x) produced differing outputs in buffer(s) {diffBufs}",
            source := "gpu-nondeterminism", seq := seq?, details := det,
            nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
          }).withFingerprint
          fs := fs.push pf
          if tier == .confirmed then
            let srec : AIRLean.Verdict.Seal.Record := {
              decider := "verdictcheck", source := "gpu-nondeterminism", kind := "race",
              tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := spec.kernel,
              nonce := nonce?, dispatchKey := dispatchKey?
            }
            ss := ss.push srec
        | none => pure ()
    pure {
      replayed := !skipPlain,
      ok := valErr?.isNone && valOkHonest && (nPlain == 0 || plainOk),
      status := valRes.status,
      device := valRes.device, gpuFamily := valRes.gpuFamily,
      validationHits := reports.length, nondetHit,
      error? := valErr? <|> plainErr?,
      findings := fs.toList, seals := ss.toList, gpuDumps
    }

/-- Pure predicate: whether every bound buffer, resident `useResource:` resource, and pointer
    fixup of recorded dispatch `d` can be replayed faithfully on the GPU without missing snapshots,
    missing `data_before` bytes before a nonzero offset, unsnapshotted tail bytes, aliased buffer
    views, `logical_length`, nil buffers, non-resident resources, negative bytes args, bytes
    attribute strides, function tables, indirect args, unsupported origins, or unresolved pointer
    fixups. -/
def recordedReplayInputsExact (d : AIRLean.Rec.Dispatch) : Bool :=
  let bufsOk := d.buffers.toList.all fun b =>
    b.index ≥ 0 && b.valid && b.data.isSome && (b.offset == 0 || b.before.isSome) &&
      b.logicalLength.isNone &&
      (match b.data with
       | some (.bytes bs) => b.length ≤ bs.size && b.allocLength.all (· ≤ b.offset + bs.size)
       | _ => true) &&
      (match b.before with
       | some (.bytes bf) => b.offset ≤ bf.size
       | _ => b.offset == 0)
  let resOk := d.resources.toList.all fun r =>
    r.resident != some "none" && r.valid && r.data.isSome && (r.offset == 0 || r.before.isSome) &&
      r.logicalLength.isNone && !r.bufferId.isEmpty &&
      (match r.data with
       | some (.bytes bs) => r.length ≤ bs.size && r.allocLength.all (· ≤ r.offset + bs.size)
       | _ => true) &&
      (match r.before with
       | some (.bytes bf) => r.offset ≤ bf.size
       | _ => r.offset == 0)
  let boundIds : List String := d.buffers.toList.filterMap fun b =>
    if b.index < 0 || b.bufferId.isEmpty then none else some b.bufferId
  let resIds : List String := d.resources.toList.filterMap fun r =>
    if r.bufferId.isEmpty || r.resident == some "none" then none else some r.bufferId
  let allIds := boundIds ++ resIds
  let noAliases := boundIds.eraseDups.length == boundIds.length &&
    resIds.eraseDups.length == resIds.length &&
    resIds.all (!boundIds.contains ·)
  let dispatchOk := d.nilBuffers.isEmpty && d.tables.isNone && d.indirectArgs.isNone &&
    d.bytesArgs.toList.all (·.1 ≥ 0) &&
    d.bytesArgStrides.toList.all (·.isNone) && !d.origin.contains "unsupported"
  let fixupsOk := d.fixups.toList.all fun
    | none => false
    | some fx =>
      let holderOk :=
        if fx.inResource then !fx.buffer.isEmpty && resIds.contains fx.buffer
        else fx.index ≥ 0
      holderOk && fx.offset ≥ 0 && fx.targetOffset ≥ 0 && allIds.contains fx.target
  bufsOk && resOk && noAliases && dispatchOk && fixupsOk && d.texFixups.isEmpty

/-- Fail-closed Stage A exactness theorem: any bound buffer with invalid or missing snapshot data
    forces `recordedReplayInputsExact d = false` (preventing false-positive Stage A `CONFIRMED`). -/
theorem recordedReplayInputsExact_false_if_invalid (d : AIRLean.Rec.Dispatch)
    (b : AIRLean.Rec.Binding) (hmem : b ∈ d.buffers.toList) (_hidx : ¬(b.index < 0))
    (hbad : b.valid = false ∨ b.data = none) :
    recordedReplayInputsExact d = false := by
  unfold recordedReplayInputsExact
  dsimp only
  have hfalse : (d.buffers.toList.all fun x =>
      x.index ≥ 0 && x.valid && x.data.isSome && (x.offset == 0 || x.before.isSome) &&
        x.logicalLength.isNone &&
        (match x.data with
         | some (.bytes bs) => x.length ≤ bs.size && x.allocLength.all (· ≤ x.offset + bs.size)
         | _ => true) &&
        (match x.before with
         | some (.bytes bf) => x.offset ≤ bf.size
         | _ => x.offset == 0)) = false := by
    cases hall : (d.buffers.toList.all fun x =>
        x.index ≥ 0 && x.valid && x.data.isSome && (x.offset == 0 || x.before.isSome) &&
          x.logicalLength.isNone &&
          (match x.data with
           | some (.bytes bs) => x.length ≤ bs.size && x.allocLength.all (· ≤ x.offset + bs.size)
           | _ => true) &&
          (match x.before with
           | some (.bytes bf) => x.offset ≤ bf.size
           | _ => x.offset == 0)) with
    | false => rfl
    | true =>
      have hb := List.all_eq_true.mp hall b hmem
      simp only [Bool.and_eq_true] at hb
      rcases hbad with hv | hd
      · simp [hv] at hb
      · simp [hd] at hb
  rw [hfalse]
  rfl

private def hasNonEmptyJsonField (j : Json) (k : String) : Bool :=
  match jGet? j k with
  | some (.arr a) => !a.isEmpty
  | some (.str s) => !s.isEmpty
  | some (.obj m) => !m.isEmpty
  | _ => false

/-- True iff a recorded dispatch requires linked visible functions or visible function tables
    that standalone `airlean-metal-host --replay` cannot reconstruct. -/
private def hasUnreplayableLinkedFunctions (rawJson : Json) (dMat : AIRLean.Rec.Dispatch) : Bool :=
  dMat.tables.isSome ||
  hasNonEmptyJsonField rawJson "function_tables" ||
  hasNonEmptyJsonField rawJson "linked_blob" ||
  hasNonEmptyJsonField rawJson "linked_functions" ||
  dMat.origin.contains "linked-functions"

/-- True iff a Stage A Metal error string indicates missing linked visible functions at
    compute pipeline creation time. -/
private def isLinkedFunctionReplayError (err : String) : Bool :=
  err.contains "unresolved visible function reference" ||
  err.contains "visible function not loaded"

private def isSupportedRenderDrawKind (dk : String) : Bool :=
  ["primitives", "draw", "non_indexed", "indexed", "mesh_threadgroups", "mesh", "mesh_threads"].contains dk

private def renderPassHasLoadActionLoad (renderObj : Json) : Bool :=
  let passObj := jGet renderObj "pass"
  let attLoads (a : Json) : Bool := jNat a "load_action" (jNat a "loadAction" 0) == 1
  (jArr passObj "color_attachments").any attLoads ||
    attLoads (jGet passObj "depth_attachment") ||
    attLoads (jGet passObj "stencil_attachment")

private def writeReplayBindingsToDir (dir : System.FilePath) (pfx : String)
    (bs : Array AIRLean.Rec.Binding) :
    IO (Array AIRLean.Native.MetalHost.ReplayBufferSpec × Bool) := do
  let mut out : Array AIRLean.Native.MetalHost.ReplayBufferSpec := #[]
  let mut allOk := true
  for b in bs do
    if b.index < 0 then allOk := false; continue
    let idx := b.index.toNat
    let (rawBytes, gotData) := match b.data with
      | some (.bytes data) => (data, true)
      | _ => (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
    if !gotData || !b.valid || rawBytes.size < b.length || b.logicalLength.isSome ||
        !b.allocLength.all (· ≤ b.offset + rawBytes.size) then
      allOk := false
    let len := if b.length > 0 then b.length else rawBytes.size
    let padded := if rawBytes.size < len then rawBytes ++ ByteArray.mk (Array.replicate (len - rawBytes.size) 0) else rawBytes
    let fpath := (dir / s!"{pfx}_b{idx}.bin").toString
    IO.FS.writeBinFile fpath padded
    let beforeFile? ← if b.offset > 0 then
        match b.before with
        | some (.bytes bfBytes) =>
          if bfBytes.size < b.offset then allOk := false
          let bfPath := (dir / s!"{pfx}_before_b{idx}.bin").toString
          IO.FS.writeBinFile bfPath bfBytes
          pure (some bfPath)
        | _ => allOk := false; pure none
      else pure none
    out := out.push {
      index := idx, length := len, allocLength := b.allocLength,
      file := some fpath, beforeFile := beforeFile?, offset := b.offset
    }
  pure (out, allOk)

private def resolveUncompressedBlobSlice? (store? : Option AIRLean.Rec.Store)
    (realPath? : Option String)
    (src? : Option AIRLean.Rec.Src) : Option (String × Nat × Nat) :=
  match store?, realPath?, src? with
  | some st, some rp, some (.blob id lo n) =>
    match st.index[id]? with
    | some e =>
      match AIRLean.Rec.checkBlobRec id st.path e with
      | .ok () =>
        if e.kind == 0 && e.codec == 0 && e.sn == e.n && n > 0 && lo + n ≤ e.sn then
          some (rp, e.ofs + lo, n)
        else none
      | .error _ => none
    | none => none
  | _, _, _ => none

/-- Materialize a `MetalHost.ReplaySpec` from a pre-materialized dispatch (no shared `Recording`
    state, safe to call concurrently from `IO.asTask`). Supports bindless `useResource:` resources,
    textures & texture fixups, zero-copy `.blobs` slices, and `stage: "render"` (`primitives`/`indexed`/`mesh_*`) draws;
    cleanly returns `.error "skip: ..."` for `tile` or unsupported render draw kinds. -/
def buildRecordedReplaySpecMat (rawJson : Json) (dMat : AIRLean.Rec.Dispatch) (replayDir : String)
    (recPath? : Option String := none) (untrusted : Bool := false)
    (matRender? : Option MaterializedRender := none)
    (origDisp? : Option AIRLean.Rec.Dispatch := none)
    (blobStore? : Option AIRLean.Rec.Store := none) :
    IO (Except String (AIRLean.Native.MetalHost.ReplaySpec × Bool × Bool)) := do
  if dMat.dispatchKind == "tile" then
    return .error "skip: Stage A GPU replay is not supported for tile dispatches"
  let isRender := jStr rawJson "stage" == "render" || dMat.dispatchKind == "render"
  let (src?, lib?) ← match dMat.source, dMat.libraryPath with
    | some s, _ => pure (some s, none)
    | none, some p =>
      if p.endsWith ".metallib" then
        let resolved := recPath?.elim (System.FilePath.mk p) (AIRLean.Rec.resolveLibraryPath p)
        if untrusted then
          let some rp := recPath?
            | return .error s!"{p} refused under --untrusted without recording path"
          let libsDir := (System.FilePath.mk rp).parent.getD (System.FilePath.mk ".") / "libs"
          match ← AIRLean.Rec.confineLibsPath libsDir resolved p with
          | .error msg => return .error msg
          | .ok safeLib => pure (none, some safeLib.toString)
        else
          pure (none, some resolved.toString)
      else pure (none, none)
    | none, none => pure (none, none)
  if src?.isNone && lib?.isNone then
    return .error "recorded launch has neither MSL source nor .metallib path for GPU replay"
  if hasUnreplayableLinkedFunctions rawJson dMat then
    return .error "kernel requires linked visible functions"
  if isRender then
    let rObj := match matRender? with | some mr => mr.renderJson | none => jGet rawJson "render"
    if !(rObj matches .obj _) then
      return .error "skip: render dispatch missing render metadata"
    let dk := jStr rObj "draw_kind" "primitives"
    if !isSupportedRenderDrawKind dk then
      return .error s!"skip: Stage A GPU replay is not supported for render draw_kind '{dk}'"
  let blobRealPath? : Option String ← match blobStore? with
    | some st =>
      match ← (IO.FS.realPath st.path).toBaseIO with
      | .ok rp => pure (some rp.toString)
      | .error _ => pure none
    | none => pure none
  let dir : System.FilePath := replayDir
  let mut dirCreated := false
  let mut bufs : Array AIRLean.Native.MetalHost.ReplayBufferSpec := #[]
  let mut idToHolder : Std.HashMap String (String × Nat) := {}
  let mut readOk := true
  let mut hasAlias := false
  for hBi : bi in [0:dMat.buffers.size] do
    let b : AIRLean.Rec.Binding := dMat.buffers[bi]'(hBi.2.1)
    let origB? : Option AIRLean.Rec.Binding := origDisp?.bind fun od => od.buffers[bi]?
    if b.index < 0 then readOk := false; continue
    let idx := b.index.toNat
    if !b.bufferId.isEmpty then
      if idToHolder.contains b.bufferId then hasAlias := true
      else idToHolder := idToHolder.insert b.bufferId ("buffer", idx)
    let zcBufData? := match b.data with
      | some (.bytes bs) =>
        match resolveUncompressedBlobSlice? blobStore? blobRealPath? (origB?.bind (·.data)) with
        | some (bp, bo, bl) => if bl == bs.size then some (bp, bo, bl) else none
        | none => none
      | _ => none
    let (file?, blobPath?, blobOff, blobLen?, dataSize, gotData) ←
      match zcBufData? with
      | some (bp, bo, bl) =>
        pure (none, some bp, bo, some bl, bl, true)
      | none =>
        let (rawBytes, got) := match b.data with
          | some (.bytes bs) => (bs, true)
          | _ => (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
        let len := if b.length > 0 then b.length else rawBytes.size
        let padded := if rawBytes.size < len then rawBytes ++ ByteArray.mk (Array.replicate (len - rawBytes.size) 0) else rawBytes
        if !dirCreated then IO.FS.createDirAll dir; dirCreated := true
        let fpath := (dir / s!"in_b{idx}.bin").toString
        IO.FS.writeBinFile fpath padded
        pure (some fpath, none, 0, none, rawBytes.size, got)
    if !gotData || !b.valid || dataSize < b.length || b.logicalLength.isSome ||
        !b.allocLength.all (· ≤ b.offset + dataSize) then
      readOk := false
    let len := if b.length > 0 then b.length else dataSize
    let (beforeFile?, beforeBlobPath?, beforeBlobOff, beforeBlobLen?) ← if b.offset > 0 then
        let zcBufBefore? := match b.before with
          | some (.bytes bs) =>
            match resolveUncompressedBlobSlice? blobStore? blobRealPath? (origB?.bind (·.before)) with
            | some (bp, bo, bl) => if bl == bs.size then some (bp, bo, bl) else none
            | none => none
          | _ => none
        match zcBufBefore? with
        | some (bp, bo, bl) =>
          if bl < b.offset then readOk := false
          pure (none, some bp, bo, some bl)
        | none =>
          match b.before with
          | some (.bytes bfBytes) =>
            if bfBytes.size < b.offset then readOk := false
            if !dirCreated then IO.FS.createDirAll dir; dirCreated := true
            let bfPath := (dir / s!"before_b{idx}.bin").toString
            IO.FS.writeBinFile bfPath bfBytes
            pure (some bfPath, none, 0, none)
          | _ => readOk := false; pure (none, none, 0, none)
      else pure (none, none, 0, none)
    bufs := bufs.push {
      index := idx, length := len, allocLength := b.allocLength,
      file := file?, beforeFile := beforeFile?, offset := b.offset,
      blobPath := blobPath?, blobOffset := blobOff, blobLength := blobLen?,
      beforeBlobPath := beforeBlobPath?, beforeBlobOffset := beforeBlobOff, beforeBlobLength := beforeBlobLen?
    }
  let mut resSpecs : Array AIRLean.Native.MetalHost.ReplayResourceSpec := #[]
  for hRi : ri in [0:dMat.resources.size] do
    let r : AIRLean.Rec.Binding := dMat.resources[ri]'(hRi.2.1)
    let origR? : Option AIRLean.Rec.Binding := origDisp?.bind fun od => od.resources[ri]?
    if r.resident == some "none" then
      readOk := false
      continue
    if !r.bufferId.isEmpty && idToHolder.contains r.bufferId then
      hasAlias := true
      continue
    let resId := resSpecs.size
    if !r.bufferId.isEmpty then
      idToHolder := idToHolder.insert r.bufferId ("resource", resId)
    let zcResData? := match r.data with
      | some (.bytes bs) =>
        match resolveUncompressedBlobSlice? blobStore? blobRealPath? (origR?.bind (·.data)) with
        | some (bp, bo, bl) => if bl == bs.size then some (bp, bo, bl) else none
        | none => none
      | _ => none
    let (file?, blobPath?, blobOff, blobLen?, dataSize, gotData) ←
      match zcResData? with
      | some (bp, bo, bl) =>
        pure (none, some bp, bo, some bl, bl, true)
      | none =>
        let (rawBytes, got) := match r.data with
          | some (.bytes bs) => (bs, true)
          | _ => (ByteArray.mk (Array.replicate (min r.length 65536) 0), false)
        let len := if r.length > 0 then r.length else rawBytes.size
        let padded := if rawBytes.size < len then rawBytes ++ ByteArray.mk (Array.replicate (len - rawBytes.size) 0) else rawBytes
        if !dirCreated then IO.FS.createDirAll dir; dirCreated := true
        let rpath := (dir / s!"in_r{resId}.bin").toString
        IO.FS.writeBinFile rpath padded
        pure (some rpath, none, 0, none, rawBytes.size, got)
    if !gotData || !r.valid || dataSize < r.length || r.logicalLength.isSome ||
        !r.allocLength.all (· ≤ r.offset + dataSize) then
      readOk := false
    let len := if r.length > 0 then r.length else dataSize
    let (beforeFile?, beforeBlobPath?, beforeBlobOff, beforeBlobLen?) ← if r.offset > 0 then
        let zcResBefore? := match r.before with
          | some (.bytes bs) =>
            match resolveUncompressedBlobSlice? blobStore? blobRealPath? (origR?.bind (·.before)) with
            | some (bp, bo, bl) => if bl == bs.size then some (bp, bo, bl) else none
            | none => none
          | _ => none
        match zcResBefore? with
        | some (bp, bo, bl) =>
          if bl < r.offset then readOk := false
          pure (none, some bp, bo, some bl)
        | none =>
          match r.before with
          | some (.bytes bfBytes) =>
            if bfBytes.size < r.offset then readOk := false
            if !dirCreated then IO.FS.createDirAll dir; dirCreated := true
            let bfPath := (dir / s!"before_r{resId}.bin").toString
            IO.FS.writeBinFile bfPath bfBytes
            pure (some bfPath, none, 0, none)
          | _ => readOk := false; pure (none, none, 0, none)
      else pure (none, none, 0, none)
    resSpecs := resSpecs.push {
      id := resId, length := len, allocLength := r.allocLength, offset := r.offset,
      file := file?, beforeFile := beforeFile?, usage := 3,
      blobPath := blobPath?, blobOffset := blobOff, blobLength := blobLen?,
      beforeBlobPath := beforeBlobPath?, beforeBlobOffset := beforeBlobOff, beforeBlobLength := beforeBlobLen?
    }
  let bytesSpecs : List AIRLean.Native.MetalHost.ReplayBytesSpec :=
    dMat.bytesArgs.toList.filterMap fun (bi, bs) =>
      if bi < 0 then none
      else some { index := bi.toNat, dataB64 := AIRLean.Verdict.AutoHarness.base64Encode bs }
  let mut fixupSpecs : Array AIRLean.Native.MetalHost.ReplayFixupSpec := #[]
  let mut fixupsResolved := true
  for fx? in dMat.fixups do
    match fx? with
    | none => fixupsResolved := false
    | some fx =>
      if fx.offset < 0 || fx.targetOffset < 0 then
        fixupsResolved := false
      else
        let holder? : Option (String × Nat) :=
          if fx.inResource then
            match idToHolder[fx.buffer]? with
            | some ("resource", hid) => some ("resource", hid)
            | some ("buffer", bidx) => some ("buffer", bidx)
            | _ => none
          else if fx.index < 0 then none
          else some (if fx.inBytes then "bytes" else "buffer", fx.index.toNat)
        match holder?, idToHolder[fx.target]? with
        | some (hk, hIdx), some ("buffer", tgtIdx) =>
          fixupSpecs := fixupSpecs.push {
            holderKind := hk, index := hIdx, offset := fx.offset.toNat,
            targetIndex := tgtIdx, targetOffset := fx.targetOffset.toNat,
            targetKind := some "buffer"
          }
        | some (hk, hIdx), some ("resource", tgtId) =>
          fixupSpecs := fixupSpecs.push {
            holderKind := hk, index := hIdx, offset := fx.offset.toNat,
            targetIndex := tgtId, targetOffset := fx.targetOffset.toNat,
            targetKind := some "resource", targetId := some tgtId
          }
        | _, _ => fixupsResolved := false
  if !fixupsResolved then
    return .error "unresolved pointer fixups prevent safe GPU replay"
  let mut texSpecs : Array AIRLean.Native.MetalHost.ReplayTextureSpec := #[]
  for t in jArr rawJson "textures" do
    let tid := texSpecs.size
    let backing? := (jStrNE? t "buffer").bind fun bid => idToHolder[bid]?
    texSpecs := texSpecs.push {
      id := tid, index := jNat? t "index",
      textureType := jNat t "type" 2,
      pixelFormat := jNat t "pixel_format" 70,
      width := max 1 (jNat t "width" 16),
      height := max 1 (jNat t "height" 16),
      depth := max 1 (jNat t "depth" 1),
      mipmapLevels := max 1 (jNat t "mipmap_levels" 1),
      arrayLength := max 1 (jNat t "array_length" 1),
      bufferId := backing?.map (·.2),
      bufferKind := backing?.map (·.1)
    }
  let mut texFixupSpecs : Array AIRLean.Native.MetalHost.ReplayTextureFixupSpec := #[]
  if !dMat.texFixups.isEmpty then readOk := false
  for tf in dMat.texFixups do
    if tf.offset < 0 then continue
    let holder? : Option (String × Nat) :=
      if tf.inResource then idToHolder[tf.buffer]?
      else if tf.index < 0 then none
      else some (if tf.inBytes then "bytes" else "buffer", tf.index.toNat)
    if let some (hk, hIdx) := holder? then
      let tid := texSpecs.size
      let backing? := (jStrNE? tf.tex "buffer").bind fun bid => idToHolder[bid]?
      texSpecs := texSpecs.push {
        id := tid, index := none,
        textureType := jNat tf.tex "type" 2,
        pixelFormat := jNat tf.tex "pixel_format" 70,
        width := max 1 (jNat tf.tex "width" 16),
        height := max 1 (jNat tf.tex "height" 16),
        depth := max 1 (jNat tf.tex "depth" 1),
        mipmapLevels := max 1 (jNat tf.tex "mipmap_levels" 1),
        arrayLength := max 1 (jNat tf.tex "array_length" 1),
        bufferId := backing?.map (·.2),
        bufferKind := backing?.map (·.1)
      }
      texFixupSpecs := texFixupSpecs.push {
        holderKind := hk, index := hIdx, offset := tf.offset.toNat, targetId := tid
      }
  let mut renderSpec? : Option Json := none
  let mut renderExact := true
  if isRender then
    if !dirCreated then IO.FS.createDirAll dir; dirCreated := true
    let mr := matRender?.getD { renderJson := jGet rawJson "render", allExact := false }
    let rObj := mr.renderJson
    let dk := jStr rObj "draw_kind" "primitives"
    let (vSpecs, vOk) ← writeReplayBindingsToDir dir "rv" mr.vertBufs
    let (fSpecs, fOk) ← writeReplayBindingsToDir dir "rf" mr.fragBufs
    let (oSpecs, oOk) ← writeReplayBindingsToDir dir "ro" mr.objBufs
    let (mSpecs, mOk) ← writeReplayBindingsToDir dir "rm" mr.meshBufs
    let mkBytesJson (xs : Array (Int × ByteArray)) : Json :=
      Json.arr <| xs.filterMap fun (bi, bs) =>
        if bi < 0 then none
        else some (AIRLean.Native.MetalHost.ReplayBytesSpec.toJson
          { index := bi.toNat, dataB64 := AIRLean.Verdict.AutoHarness.base64Encode bs })
    let (idxJson?, idxOk) ← match mr.indexBuf? with
      | none => pure (none, dk != "indexed")
      | some ib =>
        let (rawBytes, gotData) := match ib.data with
          | some (.bytes bs) => (bs, true)
          | _ => (ByteArray.mk (Array.replicate (min ib.length 65536) 0), false)
        let ok0 := gotData && ib.valid && rawBytes.size >= ib.length && ib.logicalLength.isNone &&
          ib.allocLength.all (· ≤ ib.offset + rawBytes.size)
        let len := if ib.length > 0 then ib.length else rawBytes.size
        let padded := if rawBytes.size < len then rawBytes ++ ByteArray.mk (Array.replicate (len - rawBytes.size) 0) else rawBytes
        let fpath := (dir / "r_idx.bin").toString
        IO.FS.writeBinFile fpath padded
        let (beforeFile?, bfOk) ← if ib.offset > 0 then
            match ib.before with
            | some (.bytes bfBytes) =>
              let bfPath := (dir / "r_idx_before.bin").toString
              IO.FS.writeBinFile bfPath bfBytes
              pure (some bfPath, decide (bfBytes.size ≥ ib.offset))
            | _ => pure (none, false)
          else pure (none, true)
        let ij := Json.mkObj ([
          ("length", .num len), ("offset", .num ib.offset), ("file", .str fpath)
        ] ++ jOptField "alloc_length" (fun n => Json.num n) ib.allocLength
          ++ jOptField "before_file" Json.str beforeFile?)
        pure (some ij, ok0 && bfOk)
    let mut rFinal := rObj
      |>.setObjVal! "vertex_buffers" (Json.arr (vSpecs.map AIRLean.Native.MetalHost.ReplayBufferSpec.toJson))
      |>.setObjVal! "vertex_bytes" (mkBytesJson mr.vertBytes)
      |>.setObjVal! "fragment_buffers" (Json.arr (fSpecs.map AIRLean.Native.MetalHost.ReplayBufferSpec.toJson))
      |>.setObjVal! "fragment_bytes" (mkBytesJson mr.fragBytes)
      |>.setObjVal! "object_buffers" (Json.arr (oSpecs.map AIRLean.Native.MetalHost.ReplayBufferSpec.toJson))
      |>.setObjVal! "object_bytes" (mkBytesJson mr.objBytes)
      |>.setObjVal! "mesh_buffers" (Json.arr (mSpecs.map AIRLean.Native.MetalHost.ReplayBufferSpec.toJson))
      |>.setObjVal! "mesh_bytes" (mkBytesJson mr.meshBytes)
    if let some ij := idxJson? then
      rFinal := rFinal.setObjVal! "index_buffer" ij
    renderSpec? := some rFinal
    let hasRenderTex := jBool rObj "has_textures" false
    let hasLoadActLoad := renderPassHasLoadActionLoad rObj
    renderExact := mr.allExact && vOk && fOk && oOk && mOk && idxOk && !hasRenderTex && !hasLoadActLoad
  let hasFixups := !dMat.fixups.isEmpty || !(jArr rawJson "pointer_fixups").isEmpty || !dMat.texFixups.isEmpty
  let (fcs, fcsOk) := AIRLean.Native.MetalHost.functionConstantsOfJsonMap (jGet rawJson "function_constants")
  let (tgMem, tgMemOk) := AIRLean.Native.MetalHost.tgMemOfJsonMap (jGet rawJson "threadgroup_memory")
  let (compileOpts?, optsOk) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap (jGet rawJson "compile_options")
  let (_, flagsOk) := compileOptionsToFlagsChecked compileOpts?
  let noTexOrSamp := (jArr rawJson "textures").isEmpty && (jArr rawJson "samplers").isEmpty && dMat.texFixups.isEmpty
  let exactInputs := recordedReplayInputsExact dMat && readOk && !hasAlias && fcsOk && tgMemOk &&
    optsOk && flagsOk && noTexOrSamp && renderExact
  let grid := parseDim3List dMat.grid.toList (1, 1, 1)
  let tg := parseDim3List dMat.tpt.toList (1, 1, 1)
  pure (.ok ({
    metallib := lib?, source := src?, compileOptions := compileOpts?, kernel := dMat.kernel,
    dispatchKind := if isRender then "render" else dMat.dispatchKind,
    grid, threadgroup := tg,
    buffers := bufs.toList, bytesArgs := bytesSpecs,
    pointerFixups := fixupSpecs.toList,
    resources := resSpecs.toList,
    textures := texSpecs.toList,
    textureFixups := texFixupSpecs.toList,
    threadgroupMemory := tgMem, functionConstants := fcs,
    repeats := 1, shaderValidation := true,
    render := renderSpec?
  }, exactInputs, hasFixups))

/-- Materialize a `MetalHost.ReplaySpec` from a recorded dispatch so Stage A can replay it on the GPU. -/
def buildRecordedReplaySpec (rec : AIRLean.Rec.Recording) (rawJson : Json)
    (d : AIRLean.Rec.Dispatch) (replayDir : String) :
    IO (Except String (AIRLean.Native.MetalHost.ReplaySpec × Bool × Bool)) := do
  let (dMat, errs) ← materializeDispatch rec d
  if !errs.isEmpty then
    match ← buildRecordedReplaySpecMat rawJson dMat replayDir with
    | .ok (spec, _, hasFx) => pure (.ok (spec, false, hasFx))
    | .error e => pure (.error e)
  else
    buildRecordedReplaySpecMat rawJson dMat replayDir

/-- Run Stage D (`--diffexec`) differential comparison between GPU output dumps and the Lean
    AIR reference interpreter (`LeanEval.runInMemory` when `inMem?` is provided, else disk
    `LeanEval.run`, + `AIRLean.Verdict.StageD`). Checks byte-range overlap `[off, off + len)`
    per `buffer_id` so disjoint arena slices (e.g. `llama.cpp`) are not falsely marked aliased.
    Returns `(findings, seals, incompleteReason?)`; callers must not mark Stage D `.passed` when
    `incompleteReason?` is `some _`. -/
def runStageDDiffExecIO (caseDir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel : String) (totalTgs : Nat) (gpuDumps : Array (List (Nat × ByteArray)))
    (fixupCount : Nat := 0) (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (exactInputs : Bool := true)
    (inMem? : Option (Json × Std.HashMap String ByteArray × String × Json × Std.HashMap Nat String × Option ByteArray) := none)
    (evalCache? : Option LeanEval.EvalCache := none) :
    IO (Except String (List PipelineFinding × List AIRLean.Verdict.Seal.Record × Option String)) := do
  if gpuDumps.isEmpty then return .error "Stage D requires GPU output buffer dumps"
  try
    let (dxCase, dispBufIds, dxJson, inMemViews?) ← match inMem? with
      | some (caseJson, filesMap, airSha256, setupInfo, dBufIds, rcp?) =>
        let dxCase := (caseJson.setObjVal! "diffexec" (Json.mkObj [])).setObjVal! "findings_only" (.bool false)
        match ← runStageBInMemory dxCase filesMap mod airSha256 setupInfo rcp? evalCache? with
        | .error e => return .error s!"Stage D reference interpreter error: {e}"
        | .ok (dxJson, dxViews) => pure (dxCase, dBufIds, dxJson, some dxViews)
      | none =>
        let caseTxt ← IO.FS.readFile (caseDir / "case.json")
        let caseJson ← match Json.parse caseTxt with
          | .ok j => pure j | .error e => return .error s!"Stage D case.json parse failed: {e}"
        let mut dBufIds : Std.HashMap Nat String := {}
        let dispPath := caseDir / "dispatch.json"
        if ← dispPath.pathExists then
          let dispTxt ← IO.FS.readFile dispPath
          if let .ok dj := Json.parse dispTxt then
            for db in jArr dj "buffers" do
              if let (some bi, some bid) := (jNat? db "index", jStrNE? db "buffer_id") then
                dBufIds := dBufIds.insert bi bid
        let dxCase := (caseJson.setObjVal! "diffexec" (Json.mkObj [])).setObjVal! "findings_only" (.bool false)
        IO.FS.writeFile (caseDir / "case.json") dxCase.compress
        let launchPath := caseDir / "launch.json"
        if ← launchPath.pathExists then
          let lTxt ← IO.FS.readFile launchPath
          if let .ok lj := Json.parse lTxt then
            let cObj := ((jGet lj "case").setObjVal! "diffexec" (Json.mkObj [])).setObjVal! "findings_only" (.bool false)
            IO.FS.writeFile launchPath (lj.setObjVal! "case" cObj).compress
        match ← runStageBOnCaseDir caseDir with
        | .error e => return .error s!"Stage D reference interpreter error: {e}"
        | .ok dxJson => pure (dxCase, dBufIds, dxJson, none)
    if jStr dxJson "status" != "ok" then
      return .error s!"Stage D reference interpreter: {jStr dxJson "reason" (jStr dxJson "status" "failed")}"
    let mut viewsMap : Std.HashMap Nat AIRLean.Verdict.StageD.View := {}
    let mut bindings : List AIRLean.Verdict.StageD.Binding := []
    let mut indices : List Nat := []
    let mut seenBufRanges : Std.HashMap String (List (Nat × Nat)) := {}
    let mut hasAliasedViews := false
    let mut hasApproxBytes := false
    for b in jArr dxCase "bindings" do
      if jStr b "kind" != "buffer" then continue
      let some bIdx := jNat? b "index" | continue
      let some allocId := jNat? b "alloc" | continue
      let off := jNat b "offset" 0
      let whole := jBool b "whole" true
      let sliceOff := if whole then off else 0
      let pair? ← match inMemViews? with
        | some vm => pure (vm.get? allocId)
        | none =>
          let dataPath := caseDir / s!"dx{allocId}.data"
          let clsPath := caseDir / s!"dx{allocId}.cls"
          if (← dataPath.pathExists) && (← clsPath.pathExists) then
            pure (some (← IO.FS.readBinFile dataPath, ← IO.FS.readBinFile clsPath))
          else pure none
      if let some (fullData, fullCls) := pair? then
        let rawLen := (jNat? b "length").getD 0
        let len := if rawLen > 0 then rawLen else fullData.size - min sliceOff fullData.size
        let hi := min fullData.size (sliceOff + len)
        let clsSlice := fullCls.extract sliceOff hi
        if clsSlice.data.any (· == 2) then hasApproxBytes := true
        let view : AIRLean.Verdict.StageD.View :=
          { data := fullData.extract sliceOff hi, cls := clsSlice }
        viewsMap := viewsMap.insert bIdx view
        let bid := dispBufIds.getD bIdx s!"alloc:{allocId}"
        let bLo := off
        let bHi := off + view.data.size
        let prevRanges := seenBufRanges.getD bid []
        if prevRanges.any fun (pLo, pHi) => bLo < pHi && pLo < bHi then
          hasAliasedViews := true
        seenBufRanges := seenBufRanges.insert bid ((bLo, bHi) :: prevRanges)
        bindings := bindings ++ [{ index := bIdx, offset := off, bufferId := bid }]
        if !indices.contains bIdx then indices := indices ++ [bIdx]
    if indices.isEmpty then
      return .error "stage D: no comparable buffer views"
    let dxObj := jGet dxJson "dx"
    let runFs : List AIRLean.Verdict.StageD.RunFinding := (jArr dxJson "findings").map fun fj =>
      let extra := jGet fj "extra"
      let race := jGet extra "race"
      { kind := jStr fj "kind", tier := jStr fj "tier" "suspect",
        benign := jBool race "benign", elementAligned := jNat extra "elem_aligned" 0,
        align := jNat extra "align" 0 }
    let facts : AIRLean.Verdict.StageD.RunFacts := {
      branch := jNat? dxObj "branch", dst := jNat? dxObj "dst",
      nonterminating := jBool dxJson "stopped_nonterminating",
      findings := runFs, tgsRun := (jArr dxJson "threadgroups").length,
      rounded := jNat dxObj "rounded" 0, roundFailed := jNat dxObj "round_failed" 0 > 0
    }
    let gpuFns : Array (Nat → Option ByteArray) := gpuDumps.map fun dump => fun idx => dump.lookup idx
    let code := AIRLean.Verdict.StageD.Code.ofModule mod kernel
    let launch : AIRLean.Verdict.StageD.Launch := {
      code, bindings, tgTotal := totalTgs, fixups := fixupCount, gpu := gpuFns,
      tol := { spread := 4.0, ulps := 4.0, rel := 1.0e-5 }
    }
    let run : AIRLean.Verdict.StageD.Run := { views := fun i => viewsMap.get? i, facts, indices }
    let cl := AIRLean.Verdict.StageD.classify launch run
    let (needTaint, _) := AIRLean.Verdict.StageD.tainted launch run cl
    let baseCs := AIRLean.Verdict.StageD.caps code fixupCount facts false
    let cs := if exactInputs then baseCs else baseCs ++ ["inexact replay inputs"]
    let apple := isAppleCodeTag codeTag
    let mut outFs : Array PipelineFinding := #[]
    let mut outSs : Array AIRLean.Verdict.Seal.Record := #[]
    for (bIdx, elems) in cl.exact do
      let fks := if (cl.kinds.lookup bIdx).isNone && code.bytes.contains bIdx then
          (code.bindingStoreKinds.lookup bIdx).map (·.floatKinds) |>.getD []
        else []
      let bCs := if !fks.isEmpty && (run.views bIdx).any (fun v => elems.any fun (e0, e1, _) =>
          e1 == e0 + 1 && AIRLean.Verdict.StageD.hasUnalignedMixedNan v (AIRLean.Verdict.StageD.gpu0 launch bIdx) fks e0) then
          cs ++ ["mixed-dtype device char* binding: unaligned NaN-payload ambiguity"]
        else cs
      let fnd := AIRLean.Verdict.StageD.found launch run bCs false bIdx false (cl.kinds.lookup bIdx) elems []
      let tier := normalizeTier fnd.tier
      let rule := fnd.rule.getD "gpu-interp-mismatch"
      let sigs := fnd.sigs.filterMap id
      let elemJs : Array Json := (elems.zip fnd.sigs).toArray.map fun ((e0, e1, w), sg?) =>
        Json.mkObj ([("start", .num e0), ("end", .num e1), ("whole", .bool w)] ++
          jOptField "signature" .str sg?)
      let tr := AIRLean.Verdict.Trust.forFindingWith "diffexec" "gpu-interp-mismatch" rule
      let det := Json.mkObj ([
        ("source", .str "diffexec"), ("rule", .str rule), ("path", .str "exact"),
        ("caps", jStrArr bCs), ("buffer_index", .num bIdx), ("n_elements", .num elems.length),
        ("elements", .arr elemJs), ("trust", tr.toJson)
      ] ++ (if sigs.isEmpty then [] else [("signature", jStrArr sigs)])
        ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
        ++ (if apple then [("apple_code", .bool true)] else []))
      let pf : PipelineFinding := ({
        tier, kind := "gpu-interp-mismatch", kernel, rule,
        message := s!"Stage D mismatch in buffer({bIdx}): {elems.length} element(s) differ between GPU and AIR interpreter",
        source := "diffexec", seq := seq?, details := det,
        nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
      }).withFingerprint
      outFs := outFs.push pf
      if tier == .confirmed then
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "verdictcheck", source := "diffexec", kind := "gpu-interp-mismatch",
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel, rule,
          nonce := nonce?, dispatchKey := dispatchKey?
        }
        outSs := outSs.push srec
    let gapReasons : List String :=
      (if hasAliasedViews then ["aliased buffer views skipped"] else []) ++
      (if needTaint || facts.branch.isSome || facts.dst.isSome then ["tainted control/address bytes"] else []) ++
      (if hasApproxBytes then ["approx float bytes not compared"] else []) ++
      (if facts.nonterminating then ["interpreter stopped nonterminating"] else []) ++
      (if facts.tgsRun < totalTgs then [s!"sampled {facts.tgsRun}/{totalTgs} threadgroups"] else []) ++
      (if !indices.isEmpty && cl.order.length < indices.length then
        [s!"only {cl.order.length}/{indices.length} buffer(s) compared"] else []) ++
      (if !indices.isEmpty && cl.exactBytes == 0 then ["zero exact bytes compared"] else []) ++
      (if cl.nondetBytes > 0 then [s!"{cl.nondetBytes} nondeterministic byte(s)"] else []) ++
      (if !exactInputs then ["inexact replay inputs"] else [])
    let incomplete? := if gapReasons.isEmpty then none else some (String.intercalate "; " gapReasons)
    pure (.ok (outFs.toList, outSs.toList, incomplete?))
  catch e => pure (.error s!"Stage D failed: {e}")

private def mkBytesOf (dMat : AIRLean.Rec.Dispatch)
    (matRender? : Option MaterializedRender := none) :
    AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes :=
  let bufsMat := dMat.buffers.toList
  let resMat := dMat.resources.toList
  let idxBuf? := matRender?.bind (·.indexBuf?)
  fun b =>
    let matchBuf? := if b.index >= 0 then
        bufsMat.find? fun x => x.index == b.index && x.bufferId == b.bufferId && x.offset == b.offset && x.length == b.length
      else none
    let matchRes? := matchBuf? <|>
      resMat.find? fun x => x.bufferId == b.bufferId && x.offset == b.offset && x.index == b.index && x.length == b.length
    let matchIdx? := matchRes? <|>
      idxBuf?.bind fun ib =>
        if ib.index == b.index && ib.bufferId == b.bufferId && ib.offset == b.offset && ib.length == b.length then
          some ib
        else none
    let matchFallback? := matchIdx? <|>
      (if b.index >= 0 then bufsMat.find? fun x => x.index == b.index && x.bufferId == b.bufferId && x.offset == b.offset
       else none)
    match matchFallback? with
    | some m =>
      let bd := match m.data with | some (.bytes bs) => some bs | _ => none
      let bb := match m.before with | some (.bytes bs) => some bs | _ => none
      { data := bd, before := bb, exact := m.valid }
    | none => { data := none, before := none, exact := b.valid }

private def mkSyntheticStageJson (rawJson : Json) (kernel dispatchKind : String)
    (grid tpt : Array Nat) (bufsJson bytesJson : List Json)
    (fcJsonOverride? : Option Json := none) : Json :=
  let d3 (xs : Array Nat) : Json :=
    let (a, b, c) := parseDim3List xs.toList (1, 1, 1)
    Json.arr #[.num a, .num b, .num c]
  let fcVal := match fcJsonOverride? with
    | some j@(.obj m) => if m.isEmpty then jGet rawJson "function_constants" else j
    | _ => jGet rawJson "function_constants"
  Json.mkObj [
    ("kernel", .str kernel),
    ("dispatch_kind", .str dispatchKind),
    ("grid", d3 grid),
    ("threads_per_threadgroup", d3 tpt),
    ("buffers", .arr bufsJson.toArray),
    ("bytes_args", .arr bytesJson.toArray),
    ("resources", jGet rawJson "resources"),
    ("pointer_fixups", .arr #[]),
    ("function_constants", fcVal),
    ("threadgroup_memory", jGet rawJson "threadgroup_memory")
  ]

private def syncStageBindingsWithResources (dMat : AIRLean.Rec.Dispatch)
    (stageBufs : Array AIRLean.Rec.Binding) : Array AIRLean.Rec.Binding :=
  stageBufs.map fun b =>
    if b.bufferId.isEmpty then b
    else
      match dMat.resources.find? fun r => r.bufferId == b.bufferId && r.offset == b.offset with
      | some r =>
        if b.snapGpu && b.data.isNone && r.data.isSome then
          { b with data := r.data, before := r.before, valid := r.valid, unordered := r.unordered }
        else if !r.valid && b.valid then
          { b with valid := false }
        else b
      | none => b

private structure SecondaryStageBOut where
  findings : Array PipelineFinding := #[]
  seals : Array AIRLean.Verdict.Seal.Record := #[]
  notes : Array String := #[]
  toolErrors : Array String := #[]
  notAnalysed : Array (String × String) := #[]
  incomplete : Bool := false

private def runSecondaryStageBIO (stageLabel : String) (rawJson : Json) (dSynth : AIRLean.Rec.Dispatch)
    (cached : CachedAir) (opts : PipelineOpts) (tgThreads : Nat)
    (nax naxCoopVerified naxConvVerified : Bool) (rcp? : Option ByteArray)
    (seq? : Option Nat) (codeTag : String) (runNonce? dispKey? : Option String)
    (evalCache? : Option LeanEval.EvalCache := none) :
    IO SecondaryStageBOut := do
  match buildRecordedCaseInMemory rawJson dSynth cached dSynth.kernel opts tgThreads nax naxCoopVerified naxConvVerified with
  | .error e =>
    let isUnsup := e.startsWith "unsupported: "
    let cleanWhy := if isUnsup then (e.drop 13).toString else e
    pure {
      notes := #[s!"{stageLabel} Stage B skipped for {dSynth.kernel}: {e}"],
      toolErrors := if isUnsup then #[] else #[s!"{stageLabel} Stage B case build failed for {dSynth.kernel}: {e}"],
      notAnalysed := #[(dSynth.kernel, s!"{stageLabel}: {cleanWhy}")],
      incomplete := true
    }
  | .ok imc =>
    match ← runStageBInMemory imc.caseJson imc.filesMap imc.kernelMod imc.airSha256 imc.setupInfo rcp? evalCache? with
    | .error e =>
      pure {
        notes := #[s!"{stageLabel} Stage B error for {dSynth.kernel}: {e}"],
        toolErrors := #[s!"{stageLabel} Stage B error for {dSynth.kernel}: {e}"],
        notAnalysed := #[(dSynth.kernel, s!"{stageLabel}: {e}")],
        incomplete := true
      }
    | .ok (evJson, _) =>
      let (fs, ss, ns) ← verifyStageBFindingsWithAirCheck imc.kernelMod dSynth rawJson (mkBytesOf dSynth)
        evJson dSynth.kernel seq? codeTag runNonce? dispKey? none nax naxCoopVerified naxConvVerified rcp?
      let statusStr := jStr evJson "status"
      let timedOut := jBool evJson "timed_out" false
      let stopped := match jGet? evJson "stopped" with | some .null | none => false | some _ => true
      let stoppedNonTerm := jBool evJson "stopped_nonterminating" false
      let generated := jBool evJson "generated" false
      let incomplete := statusStr != "ok" || timedOut || stopped || stoppedNonTerm || generated
      let mut outNotes := ns.toArray
      let mut outErrs : Array String := #[]
      let mut outNA : Array (String × String) := #[]
      if incomplete then
        let why :=
          if statusStr == "unsupported" then jStr evJson "reason" "unsupported"
          else if statusStr != "ok" then jStr evJson "reason" (if statusStr.isEmpty then "error" else statusStr)
          else if timedOut then "timed out"
          else if stoppedNonTerm then "stopped (non-terminating)"
          else if stopped then "stopped"
          else "incomplete inputs (generated/tainted)"
        if statusStr != "ok" && statusStr != "unsupported" then
          outErrs := outErrs.push s!"{stageLabel} Stage B error for {dSynth.kernel}: {why}"
        outNotes := outNotes.push s!"{stageLabel} Stage B incomplete for {dSynth.kernel}: {why}"
        outNA := outNA.push (dSynth.kernel, s!"{stageLabel}: {why}")
      pure {
        findings := fs.toArray, seals := ss.toArray, notes := outNotes,
        toolErrors := outErrs, notAnalysed := outNA, incomplete
      }

private def parseVftTables (rawJson : Json) : Option (List AIRLean.IR.Devirt.Table) := Id.run do
  let ts := jArr rawJson "function_tables"
  if ts.isEmpty then return none
  let mut out : List AIRLean.IR.Devirt.Table := []
  for t in ts do
    if jBool t "unknown" false then return none
    let some idx := jNat? t "index" | return none
    let entries : List (Option String) := match jGet? t "entries" with
      | some (.arr es) => es.toList.map fun | .str s => some s | _ => none
      | _ => []
    out := out ++ [{ index := idx, entries }]
  return some out

private def ensureOriginTag (origin tag : String) : String :=
  if (origin.splitOn tag).length > 1 then origin
  else if origin.isEmpty then tag else origin ++ " " ++ tag

private def parseAirBytesToCached (llPath : String) (airBytes : ByteArray) : Except String CachedAir := do
  let mod ← match AIRLean.IR.Parse.parseModule airBytes with
    | .ok m => pure m
    | .error e => throw s!"AIR parse error at line {e.line}: {e.msg}"
  pure { llPath, airSha256 := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash airBytes), airBytes, fullMod := mod }

private def buildInputBytesForBid (dMat : AIRLean.Rec.Dispatch) (bid : String) :
    Option (ByteArray × ByteArray) := Id.run do
  let bs := (dMat.buffers ++ dMat.resources).filter (·.bufferId == bid)
  let sz := bs.foldl (fun m b => max m (max (b.allocLength.getD 0) (b.offset + b.length))) 0
  if sz == 0 || sz > (64 * 1024 * 1024) then return none
  let mut data := Array.replicate sz (0 : UInt8)
  let mut valid := Array.replicate sz (0 : UInt8)
  let mut anyValid := false
  for b in bs do
    if !b.valid then continue
    if let some (.bytes pref) := b.before then
      let n := min pref.size sz
      for i in [0:n] do
        data := data.set! i pref[i]!
        valid := valid.set! i 1
      if n > 0 then anyValid := true
    if let some (.bytes bsData) := b.data then
      let lo := b.offset
      let n := min bsData.size (if lo < sz then sz - lo else 0)
      for i in [0:n] do
        data := data.set! (lo + i) bsData[i]!
        valid := valid.set! (lo + i) 1
      if n > 0 then anyValid := true
  if !anyValid then return none
  return some (ByteArray.mk data, ByteArray.mk valid)

private def shiftByteArray (off : Nat) (bs : ByteArray) : ByteArray :=
  if off == 0 || bs.isEmpty then bs
  else ByteArray.mk (Array.replicate off (0 : UInt8) ++ bs.data)

private def sliceByteArrayOpt (bs? : Option ByteArray) (off span : Nat) : Option ByteArray :=
  bs?.map fun bs =>
    if off ≥ bs.size then ByteArray.empty
    else bs.extract off (min bs.size (off + span))

private def sliceSide (s : AIRLean.HazardConflict.Side) (off span : Nat) : AIRLean.HazardConflict.Side :=
  { s with
    r := sliceByteArrayOpt s.r off span,
    w := sliceByteArrayOpt s.w off span,
    x := sliceByteArrayOpt s.x off span,
    final := s.final.map fun (d, st) =>
      let hi := min (min d.size st.size) (off + span)
      if off ≥ hi then (ByteArray.empty, ByteArray.empty) else (d.extract off hi, st.extract off hi),
    input := s.input.map fun (d, v) =>
      let hi := min (min d.size v.size) (off + span)
      if off ≥ hi then (ByteArray.empty, ByteArray.empty) else (d.extract off hi, v.extract off hi) }

private def fillMaskFromIvs (ivs : List (Nat × Nat)) (cap : Nat := 64 * 1024 * 1024) :
    Option (Option ByteArray) := Id.run do
  let maxHi := ivs.foldl (fun m (_, hi) => max m hi) 0
  if maxHi == 0 then return some none
  if maxHi > cap then return none
  let mut arr := Array.replicate maxHi (0 : UInt8)
  for (lo, hi) in ivs do
    let hi' := min hi maxHi
    for i in [lo:hi'] do arr := arr.set! i 1
  return some (some (ByteArray.mk arr))

private def blitSideOf (to : AIRLean.Hazard.TraceExtract.TraceOp) (uid : Nat) :
    Option AIRLean.HazardConflict.Side := do
  let rIvs := (to.reads.filter (·.1 == uid)).flatMap Prod.snd
  let wIvs := (to.writes.filter (·.1 == uid)).flatMap Prod.snd
  let rMask ← fillMaskFromIvs rIvs
  let wMask ← fillMaskFromIvs wIvs
  pure {
    complete := true,
    tgs := (1, 1),
    mayWrite := some (!wIvs.isEmpty),
    r := rMask,
    w := wMask,
    x := none,
    final := none,
    input := none
  }

private def computeDispatchAccessSidesIO (runTmpDir : System.FilePath) (rawJson : Json)
    (dMat : AIRLean.Rec.Dispatch) (cached : CachedAir) (totalTgs : Nat) (opts : PipelineOpts)
    (nax naxCoopVerified naxConvVerified : Bool) (rcp? : Option ByteArray)
    (evalCache? : Option LeanEval.EvalCache := none) :
    IO (Std.HashMap String AIRLean.HazardConflict.Side × Option String) := do
  if totalTgs > 1024 then
    return ({}, some s!"too many threadgroups ({totalTgs} > 1024) for on-demand access analysis")
  match buildRecordedCaseInMemory rawJson dMat cached dMat.kernel opts 1 nax naxCoopVerified naxConvVerified true true with
  | .error e => return ({}, some e)
  | .ok imc =>
    let accCaseJson := ((imc.caseJson.setObjVal! "access" (Json.mkObj [("time_limit_ms", .num 5000)])).setObjVal!
      "no_memory" (.bool true)).setObjVal! "findings_only" (.bool false)
    let accDir := runTmpDir / s!"hzacc-{dMat.pid}-{dMat.epoch}-{dMat.seq}"
    let mkRes : Except String Unit ←
      try IO.FS.createDirAll accDir; pure (.ok ())
      catch e => pure (.error (toString e))
    match mkRes with
    | .error e => return ({}, some s!"cannot create access dir: {e}")
    | .ok () =>
      let res : Except String (Std.HashMap String AIRLean.HazardConflict.Side × Option String) ← try
        match ← (LeanEval.loadInMemory accCaseJson imc.filesMap imc.kernelMod imc.airSha256 imc.setupInfo rcp? none (cache? := evalCache?)).run with
        | .error e => pure (.error s!"access load failed: {e}")
        | .ok c =>
          match ← (LeanEval.finder c accDir).run with
          | .error e => pure (.error s!"access eval failed: {e}")
          | .ok (.error why) => pure (.error s!"access finder fallback: {why}")
          | .ok (.ok (evJson, _, ranTgs)) =>
            let timedOut := jBool evJson "timed_out" false
            let stopped := match jGet? evJson "stopped" with | some .null | none => false | some _ => true
            let stoppedNonTerm := jBool evJson "stopped_nonterminating" false
            let complete := ranTgs.size == totalTgs && !timedOut && !stopped && !stoppedNonTerm
            let incErr? : Option String :=
              if complete then none
              else if timedOut then some "access analysis timed out"
              else if stoppedNonTerm then some "access analysis stopped (nonterminating)"
              else if stopped then some "access analysis stopped"
              else some s!"access analysis incomplete ({ranTgs.size}/{totalTgs} threadgroups)"
            let readOptBin (p : System.FilePath) : IO (Option ByteArray) := do
              if ← p.pathExists then some <$> IO.FS.readBinFile p else pure none
            let trackedSet : Std.HashSet Nat :=
              (jArr evJson "access").foldl (init := {}) fun s row =>
                match row with
                | .arr a => match a[0]?.bind asNat? with | some k => s.insert k | none => s
                | _ => s
            let mut out : Std.HashMap String AIRLean.HazardConflict.Side := {}
            let allocInfos := jArr imc.setupInfo "allocs"
            for (ai, k) in allocInfos.zipIdx do
              if jGet ai "view" != .null then continue
              if !trackedSet.contains k then continue
              let some bid := jStrNE? ai "store" | continue
              let sbase := jNat ai "sbase" 0
              let r? := (← readOptBin (accDir / s!"hz{k}r.bin")).map (shiftByteArray sbase)
              let w? := (← readOptBin (accDir / s!"hz{k}w.bin")).map (shiftByteArray sbase)
              let x? := (← readOptBin (accDir / s!"hz{k}x.bin")).map (shiftByteArray sbase)
              let fin? ← match ← readOptBin (accDir / s!"hz{k}d.bin"), ← readOptBin (accDir / s!"hz{k}s.bin") with
                | some dBs, some sBs =>
                  if dBs.size == sBs.size then pure (some (shiftByteArray sbase dBs, shiftByteArray sbase sBs))
                  else pure none
                | _, _ => pure none
              let inp? := buildInputBytesForBid dMat bid
              let side : AIRLean.HazardConflict.Side := {
                complete,
                error := incErr?.getD "",
                tgs := (ranTgs.size, totalTgs),
                r := r?, w := w?, x := x?, final := fin?, input := inp?
              }
              out := out.insert bid side
            pure (.ok (out, incErr?))
      catch e => pure (.error s!"access run failed: {e}")
      try IO.FS.removeDirAll accDir catch _ => pure ()
      match res with
      | .ok (m, incErr?) => pure (m, incErr?)
      | .error e => pure ({}, some e)

private structure DispatchRunOut where
  findings : Array PipelineFinding := #[]
  seals : Array AIRLean.Verdict.Seal.Record := #[]
  fact : AIRLean.Coverage.Fact
  notes : Array String := #[]
  toolErrors : Array String := #[]
  stageAReplayed : Bool := false
  stageAErr : Bool := false
  stageAValHits : Nat := 0
  stageADevice : String := ""
  stageAGpuFamily : String := ""
  stageCRan : Bool := false
  stageCErr : Bool := false
  stageDCompared : Bool := false
  stageDErr : Bool := false
  notAnalysedEntry? : Option (String × String) := none
  extraNotAnalysed : Array (String × String) := #[]
  cleanForDedup : Bool := false
  airInfo? : Option AIRLean.HazardBind.Air := none

private structure DispatchWorkItem where
  factIdx : Nat
  rawJson : Json
  disp : AIRLean.Rec.Dispatch
  llRes? : Option (Except String CachedAir)
  workDir : String
  runDiffThis : Bool
  totalTgs : Nat
  dispOptsExact : Bool
  codeTagOverride? : Option String
  gpuRefused? : Option String
  fragLlRes? : Option (Except String CachedAir) := none
  fragCodeTag? : Option String := none
  objLlRes? : Option (Except String CachedAir) := none
  objCodeTag? : Option String := none
  iftAirRes? : Option (Except String CachedAir) := none
  dedupKey? : Option String := none

private def analyzeSingleDispatchIO (rawJson : Json) (dMat : AIRLean.Rec.Dispatch)
    (matErrs : List String)
    (llRes? : Option (Except String CachedAir)) (workDir : String) (opts : PipelineOpts)
    (gpuEnabled : Bool) (runDiffexec : Bool) (totalTgs : Nat) (allExact : Bool)
    (runNonce? : Option String) (nax : Bool) (naxCoopVerified : Bool) (naxConvVerified : Bool)
    (recPath? : Option String := none) (codeTagOverride? : Option String := none)
    (gpuRefused? : Option String := none)
    (fragLlRes? : Option (Except String CachedAir) := none)
    (fragCodeTag? : Option String := none)
    (matRender? : Option MaterializedRender := none)
    (objLlRes? : Option (Except String CachedAir) := none)
    (objCodeTag? : Option String := none)
    (iftAirRes? : Option (Except String CachedAir) := none)
    (iftEntries : Array (String × Array AIRLean.Rec.Binding × List Json) := #[])
    (tgThreads : Nat := 1)
    (rcp? : Option ByteArray := none)
    (servePool? : Option AIRLean.Native.MetalHost.ServePool := none)
    (gpuLock? : Option Std.BaseMutex := none)
    (origDisp? : Option AIRLean.Rec.Dispatch := none)
    (blobStore? : Option AIRLean.Rec.Store := none)
    (effectiveDiffexec : Bool := false)
    (evalCache? : Option LeanEval.EvalCache := none) :
    IO DispatchRunOut := do
  let mut findings : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  let mut toolErrors : Array String := matErrs.toArray
  let mut inMemCase? : Option InMemoryCase := none
  let mut mainCached? : Option CachedAir := none
  let mut atomics? : Option Bool := none
  let mut airInfo? : Option AIRLean.HazardBind.Air := none
  let mut stageCRan := false; let mut stageCErr := false
  let codeTag := codeTagOverride?.getD (match dMat.libraryPath with | some p => "lib:" ++ p | none => "")
  let dispKey? : Option String := some s!"{dMat.pid}:{dMat.epoch}:{dMat.seq}"
  let fixupCount := (jArr rawJson "pointer_fixups").length
  let rawHasZero (xs : Array Nat) : Bool := !xs.isEmpty && xs.any (· == 0)
  let isZeroLaunch := rawHasZero dMat.grid || rawHasZero dMat.tpt
  let renderObj := jGet rawJson "render"
  let isRenderStage := jStr rawJson "stage" == "render" || dMat.dispatchKind == "render"
  let fragKernel? : Option String := jStrNE? (jGet renderObj "fragment_function") "kernel"
  let objKernel? : Option String := jStrNE? (jGet renderObj "object_function") "kernel"
  let drawKind := jStr renderObj "draw_kind"
  let hasObjectFn := match jGet? renderObj "object_function" with
    | some .null | none => false
    | some _ => true
  let grid3 := parseDim3List dMat.grid.toList (1, 1, 1)
  let tpt3 := parseDim3List dMat.tpt.toList (1, 1, 1)
  let effKind := if drawKind == "mesh_threads" && !hasObjectFn then "threads" else dMat.dispatchKind
  let (effTx, effTy, effTz) := effectiveThreadgroupDims effKind grid3 tpt3
  let extraQuad? : Option String :=
    if fragLlRes?.isSome then none
    else if isRenderStage || fragKernel?.isSome then fragKernel? else none
  let mkFact (how unsup err : String) (ll : Bool) (run : Nat) (replay : Option String)
      (timeLimited : Bool := false) (exactOk : Bool := allExact) :
      AIRLean.Coverage.Fact :=
    let rep? : Option AIRLean.Coverage.Rep :=
      if opts.sem then
        some { how, unsupported := unsup, error := err, ll, own := true,
               run, total := totalTgs, timeLimited, exact := exactOk }
      else none
    { sel := .chosen, skipped := !exactOk, replay, rep := rep? }
  let (how, unsup, err, llOk, runTgs, timeLimB, exactB) ← match llRes? with
    | none => pure ("", "", "", false, 0, false, allExact)
    | some (.error e) =>
      if e.startsWith "unsupported: Apple code: " then
        pure ("Apple code", (e.drop 25).toString, "", false, 0, false, allExact)
      else if e.startsWith "unsupported: " then pure ("compile", (e.drop 13).toString, "", false, 0, false, allExact)
      else
        toolErrors := toolErrors.push s!"compile failed for {dMat.kernel}: {e}"
        pure ("compile", "", e, false, 0, false, allExact)
    | some (.ok cached) =>
      mainCached? := some cached
      let fcsJson := AIRLean.HazardAir.normFcs (jGet? rawJson "function_constants")
      airInfo? := AIRLean.HazardBindRead.airOfAnswer (AIRLean.HazardAir.answerModule dMat.kernel fcsJson (.ok cached.fullMod))
      match buildRecordedCaseInMemory rawJson dMat cached dMat.kernel opts tgThreads nax naxCoopVerified naxConvVerified false false matRender? with
      | .error e =>
        if !isZeroLaunch && (isRenderStage || fragKernel?.isSome) then
          let (lintFs, lintSeals) ← lintModuleWithSealsIO cached.fullMod (some dMat.kernel) (some dMat.seq) codeTag runNonce? dispKey? effTx effTy effTz extraQuad? (!hasObjectFn)
          findings := findings ++ lintFs.toArray
          seals := seals ++ lintSeals.toArray
        if e.startsWith "unsupported: " then pure ("case", (e.drop 13).toString, "", true, 0, false, allExact)
        else
          toolErrors := toolErrors.push s!"case build failed for {dMat.kernel}: {e}"
          pure ("case", "", e, true, 0, false, allExact)
      | .ok imc =>
        inMemCase? := some imc
        atomics? := (AIRLean.Verdict.StageD.Code.ofModule imc.kernelMod dMat.kernel).atomics
        if !isZeroLaunch then
          let (lintFs, lintSeals) ← lintModuleWithSealsIO cached.fullMod (some dMat.kernel) (some dMat.seq) codeTag runNonce? dispKey? effTx effTy effTz extraQuad? (!hasObjectFn)
          findings := findings ++ lintFs.toArray
          seals := seals ++ lintSeals.toArray
        let (howB, uB, erB, rtB, tlB, exB) ← if !opts.sem then pure ("", "", "", 0, false, allExact)
          else match ← runStageBInMemory imc.caseJson imc.filesMap imc.kernelMod imc.airSha256 imc.setupInfo rcp? evalCache? with
            | .error e =>
              toolErrors := toolErrors.push s!"Stage B error for {dMat.kernel}: {e}"
              pure ("stageb", "", e, 0, false, allExact)
            | .ok (evJson, _) =>
              let statusStr := jStr evJson "status"
              let (stageBFindings, stageBSeals, checkNotes) ←
                verifyStageBFindingsWithAirCheck imc.kernelMod dMat rawJson (mkBytesOf dMat matRender?) evJson dMat.kernel (some dMat.seq) codeTag
                  runNonce? dispKey? none nax naxCoopVerified naxConvVerified rcp?
              findings := findings ++ stageBFindings.toArray
              seals := seals ++ stageBSeals.toArray
              notes := notes ++ checkNotes.toArray
              let rtRaw := (jArr? evJson "threadgroups").elim 0 (·.length)
              let timedOut := jBool evJson "timed_out" false
              let stopped := match jGet? evJson "stopped" with | some .null | none => false | some _ => true
              let stoppedNonTerm := jBool evJson "stopped_nonterminating" false
              let generated := jBool evJson "generated" false
              let isTimeLim := timedOut || stopped || stoppedNonTerm
              let rt := if isTimeLim && totalTgs > 0 then min rtRaw (totalTgs - 1) else rtRaw
              let exOk := allExact && !generated && !stopped && !stoppedNonTerm
              let u := if statusStr == "unsupported" && stageBFindings.isEmpty then jStr evJson "reason" "unsupported" else ""
              let er := if statusStr != "ok" && u.isEmpty then jStr evJson "reason" statusStr else ""
              if !er.isEmpty then
                toolErrors := toolErrors.push s!"Stage B error for {dMat.kernel}: {er}"
              pure ("stageb", u, er, rt, isTimeLim, exOk)
        if opts.symbolic then
          match ← materializeCaseDirForSymb workDir cached imc rawJson dMat opts nax naxCoopVerified naxConvVerified with
          | .error e =>
            stageCErr := true
            toolErrors := toolErrors.push s!"Stage C case materialization error for {dMat.kernel}: {e}"
          | .ok caseDir =>
            match ← runStageCOnCaseDir caseDir opts.cadical with
            | .ok symJson =>
              stageCRan := true
              let (symFs, symSeals) ← verifyStageCFindingsWithSealsIO symJson dMat.kernel (some dMat.seq) codeTag dMat.origin dispKey? runNonce?
              findings := findings ++ symFs.toArray
              seals := seals ++ symSeals.toArray
              let symStatus := jStr symJson "status"
              let symVerdict := jStr symJson "verdict"
              if symStatus != "ok" then
                stageCErr := true
                toolErrors := toolErrors.push s!"Stage C error for {dMat.kernel}: {jStr symJson "reason" (if symStatus.isEmpty then "failed" else symStatus)}"
              else if symVerdict == "incomplete" then
                stageCErr := true
                notes := notes.push s!"Stage C incomplete for {dMat.kernel}"
            | .error e =>
              stageCErr := true
              toolErrors := toolErrors.push s!"Stage C error for {dMat.kernel}: {e}"
              notes := notes.push s!"symbolic check skipped for {dMat.kernel}: {e}"
        pure (howB, uB, erB, true, rtB, tlB, exB)
  let mut secondaryIncomplete := false
  let mut secondaryUnsup := ""
  let mut secondaryErr := ""
  let mut extraNotAnalysed : Array (String × String) := #[]
  -- Gap 3: Render fragment_function lints + Stage B evaluation
  if !isZeroLaunch then
    if let some fragKernel := fragKernel? then
      let fCodeTag := fragCodeTag?.getD codeTag
      let fragCached? : Option CachedAir := match fragLlRes? with
        | some (.ok fc) => some fc
        | some (.error _) => none
        | none => mainCached?.bind fun mc => if (mc.fullMod.function? fragKernel).isSome then some mc else none
      match fragLlRes? with
      | some (.ok fc) =>
        let (fragFs, fragSeals) ← lintModuleWithSealsIO fc.fullMod (some fragKernel) (some dMat.seq) fCodeTag runNonce? dispKey? effTx effTy effTz none false false
        findings := findings ++ fragFs.toArray
        seals := seals ++ fragSeals.toArray
      | some (.error fe) =>
        if !fe.startsWith "unsupported: Apple code: " then
          notes := notes.push s!"fragment AIR unavailable for {fragKernel}: {fe}"
      | none => pure ()
      if opts.sem then
        match fragCached?, matRender? with
        | some fc, some mr =>
          let fragBufsSynced := syncStageBindingsWithResources dMat mr.fragBufs
          let fragResources := dMat.resources.filter fun r =>
            !fragBufsSynced.any fun b => !b.bufferId.isEmpty && b.bufferId == r.bufferId
          let fragDisp : AIRLean.Rec.Dispatch := {
            dMat with
            kernel := fragKernel, dispatchKind := "render", drawKind := some "primitives",
            grid := #[1, 1, 1], tpt := #[1, 1, 1],
            buffers := fragBufsSynced, bytesArgs := mr.fragBytes, bytesArgStrides := #[],
            resources := fragResources, nilBuffers := #[], tables := none, indirectArgs := none,
            fixups := #[], fixupTargets := #[], texFixups := [], iftTables := []
          }
          let fragFc? := jGet? (jGet renderObj "fragment_function") "function_constants"
          let fragRaw := mkSyntheticStageJson rawJson fragKernel "render" #[1, 1, 1] #[1, 1, 1]
            (jArr renderObj "fragment_buffers") (jArr renderObj "fragment_bytes") fragFc?
          let sOut ← runSecondaryStageBIO "fragment" fragRaw fragDisp fc opts tgThreads
            nax naxCoopVerified naxConvVerified rcp? (some dMat.seq) fCodeTag runNonce? dispKey? evalCache?
          findings := findings ++ sOut.findings; seals := seals ++ sOut.seals
          notes := notes ++ sOut.notes; toolErrors := toolErrors ++ sOut.toolErrors
          extraNotAnalysed := extraNotAnalysed ++ sOut.notAnalysed
          if sOut.incomplete then
            secondaryIncomplete := true
            if !sOut.toolErrors.isEmpty && secondaryErr.isEmpty then
              secondaryErr := sOut.toolErrors[0]!
            else if secondaryUnsup.isEmpty then
              secondaryUnsup := (sOut.notAnalysed[0]?.map Prod.snd).getD "fragment: Stage B incomplete"
        | _, _ =>
          secondaryIncomplete := true
          let why := match fragLlRes? with
            | some (.error fe) => s!"fragment: {fe}"
            | _ => "fragment: AIR or render metadata unavailable"
          if secondaryUnsup.isEmpty then secondaryUnsup := why
          extraNotAnalysed := extraNotAnalysed.push (fragKernel, why)
  -- Gap 3: Render object_function Stage B evaluation (mesh pipelines)
  if !isZeroLaunch && opts.sem then
    if let some objKernel := objKernel? then
      let oCodeTag := objCodeTag?.getD codeTag
      let objCached? : Option CachedAir := match objLlRes? with
        | some (.ok oc) => some oc
        | some (.error _) => none
        | none => mainCached?.bind fun mc => if (mc.fullMod.function? objKernel).isSome then some mc else none
      match objCached?, matRender? with
      | some oc, some mr =>
        let objKind := if drawKind == "mesh_threads" then "threads" else "threadgroups"
        let objGrid := match jGet? renderObj "mesh_grid" with
          | some (.arr xs) =>
            let ns := xs.filterMap asNat?
            if ns.isEmpty then dMat.grid else ns
          | _ => dMat.grid
        let objTpt := match jGet? renderObj "object_tpt" with
          | some (.arr xs) =>
            let ns := xs.filterMap asNat?
            if ns.isEmpty then dMat.tpt else ns
          | _ => dMat.tpt
        let objBufsSynced := syncStageBindingsWithResources dMat mr.objBufs
        let objResources := dMat.resources.filter fun r =>
          !objBufsSynced.any fun b => !b.bufferId.isEmpty && b.bufferId == r.bufferId
        let objDisp : AIRLean.Rec.Dispatch := {
          dMat with
          kernel := objKernel, dispatchKind := objKind, drawKind := none,
          grid := objGrid, tpt := objTpt,
          buffers := objBufsSynced, bytesArgs := mr.objBytes, bytesArgStrides := #[],
          resources := objResources, nilBuffers := #[], tables := none, indirectArgs := none,
          fixups := #[], fixupTargets := #[], texFixups := [], iftTables := []
        }
        let objFc? := jGet? (jGet renderObj "object_function") "function_constants"
        let objRaw := mkSyntheticStageJson rawJson objKernel objKind objGrid objTpt
          (jArr renderObj "object_buffers") (jArr renderObj "object_bytes") objFc?
        let sOut ← runSecondaryStageBIO "object" objRaw objDisp oc opts tgThreads
          nax naxCoopVerified naxConvVerified rcp? (some dMat.seq) oCodeTag runNonce? dispKey? evalCache?
        findings := findings ++ sOut.findings; seals := seals ++ sOut.seals
        notes := notes ++ sOut.notes; toolErrors := toolErrors ++ sOut.toolErrors
        extraNotAnalysed := extraNotAnalysed ++ sOut.notAnalysed
        if sOut.incomplete then
          secondaryIncomplete := true
          if !sOut.toolErrors.isEmpty && secondaryErr.isEmpty then
            secondaryErr := sOut.toolErrors[0]!
          else if secondaryUnsup.isEmpty then
            secondaryUnsup := (sOut.notAnalysed[0]?.map Prod.snd).getD "object: Stage B incomplete"
      | _, _ =>
        secondaryIncomplete := true
        let why := match objLlRes? with
          | some (.error oe) => s!"object: {oe}"
          | _ => "object: AIR or render metadata unavailable"
        if secondaryUnsup.isEmpty then secondaryUnsup := why
        extraNotAnalysed := extraNotAnalysed.push (objKernel, why)
  -- Gap 4: Custom [[intersection]] function table (IFT) bodies Stage B evaluation
  if !isZeroLaunch && opts.sem && !iftEntries.isEmpty then
    let resolvedIft : Except String CachedAir := match iftAirRes? with
      | some (.error ie) => .error ie
      | some (.ok ic) => .ok ic
      | none => match mainCached? with
        | some mc => .ok mc
        | none => .error "AIR unavailable for intersection function table"
    match resolvedIft with
    | .ok ic =>
      for (iftFnName, iftBufs, iftBufsJson) in iftEntries do
        if (ic.fullMod.function? iftFnName).isSome && (ic.fullMod.kernels.find? (·.name == iftFnName)).isSome then
          let iftDisp : AIRLean.Rec.Dispatch := {
            dMat with
            kernel := iftFnName, dispatchKind := "threads", drawKind := none,
            grid := #[1, 1, 1], tpt := #[1, 1, 1],
            buffers := iftBufs, bytesArgs := #[], bytesArgStrides := #[],
            nilBuffers := #[], tables := none, indirectArgs := none,
            fixups := #[], fixupTargets := #[], texFixups := [], iftTables := [],
            origin := dMat.origin.replace "function-table(unsupported)" "function-table"
          }
          let iftRaw := mkSyntheticStageJson rawJson iftFnName "threads" #[1, 1, 1] #[1, 1, 1] iftBufsJson []
          let sOut ← runSecondaryStageBIO "ift" iftRaw iftDisp ic opts tgThreads
            nax naxCoopVerified naxConvVerified rcp? (some dMat.seq) codeTag runNonce? dispKey? evalCache?
          findings := findings ++ sOut.findings; seals := seals ++ sOut.seals
          notes := notes ++ sOut.notes; toolErrors := toolErrors ++ sOut.toolErrors
          extraNotAnalysed := extraNotAnalysed ++ sOut.notAnalysed
          if sOut.incomplete then
            secondaryIncomplete := true
            if !sOut.toolErrors.isEmpty && secondaryErr.isEmpty then
              secondaryErr := sOut.toolErrors[0]!
            else if secondaryUnsup.isEmpty then
              secondaryUnsup := (sOut.notAnalysed[0]?.map Prod.snd).getD "ift: Stage B incomplete"
        else
          secondaryIncomplete := true
          let why := s!"ift: function '{iftFnName}' not found in AIR"
          if secondaryUnsup.isEmpty then secondaryUnsup := why
          extraNotAnalysed := extraNotAnalysed.push (iftFnName, why)
    | .error ie =>
      secondaryIncomplete := true
      let why := s!"ift: {ie}"
      if secondaryUnsup.isEmpty then secondaryUnsup := why
      extraNotAnalysed := extraNotAnalysed.push (dMat.kernel, why)
  let mut stageAReplayed := false; let mut stageAErr := gpuEnabled && !matErrs.isEmpty; let mut stageAValHits := 0
  let mut stageALinkedSkip := false
  let mut stageADevice := ""; let mut stageAGpuFamily := ""
  let mut gpuDumps : Array (List (Nat × ByteArray)) := #[]
  let mut replayCov? : Option String := none
  let mut stageDExact := allExact
  if gpuEnabled then
    match gpuRefused? with
    | some refMsg =>
      stageAErr := true
      stageDExact := false
      replayCov? := some refMsg
      notes := notes.push s!"Stage A replay refused for {dMat.kernel}: {refMsg}"
    | none =>
      let replayDir := workDir ++ "/gpu-replay"
      match ← buildRecordedReplaySpecMat rawJson dMat replayDir recPath? opts.untrusted matRender? origDisp? blobStore? with
      | .error e =>
        stageAErr := true
        stageDExact := false
        let cleanReason := if e.startsWith "skip: " then (e.drop 6).toString else e
        replayCov? := some cleanReason
        if e == "kernel requires linked visible functions" then
          stageALinkedSkip := true
          notes := notes.push s!"Stage A skipped for {dMat.kernel}: {cleanReason}"
        else
          notes := notes.push s!"Stage A replay skipped for {dMat.kernel}: {cleanReason}"
      | .ok (rSpec, replayExact, hasFixups) =>
        stageDExact := allExact && replayExact
        let dumpBase? := if runDiffexec then some (replayDir ++ "/dumps") else none
        let mut dumpBaseEff? := dumpBase?
        if let some db := dumpBase? then
          try IO.FS.createDirAll db
          catch e =>
            dumpBaseEff? := none
            stageAErr := true
            toolErrors := toolErrors.push s!"cannot create Stage D dump directory '{db}': {e}"
            notes := notes.push s!"Stage D dump directory creation failed for {dMat.kernel}: {e}"
        let stageFnTag (fnObj : Json) (override? : Option String) : Option String :=
          override? <|>
          (if (jStrNE? fnObj "source").isSome || (jGet? fnObj "source_blob").isSome then some ""
           else match jStrNE? fnObj "metallib" with
             | some mp => some ("lib:" ++ mp)
             | none => (jStrNE? fnObj "library_path").map fun lp =>
                 let resolved := recPath?.elim lp fun rp => (AIRLean.Rec.resolveLibraryPath lp rp).toString
                 "lib:" ++ resolved)
        let rAttrObj := match matRender? with | some mr => mr.renderJson | none => renderObj
        let vertObj := jGet rAttrObj "vertex_function"
        let fragObj := jGet rAttrObj "fragment_function"
        let objObj := jGet rAttrObj "object_function"
        let meshObj := jGet rAttrObj "mesh_function"
        let stageAExtraKernels : List (String × Option String) :=
          ((jStrNE? vertObj "kernel").map fun k => (k, stageFnTag vertObj none)).toList ++
          ((jStrNE? fragObj "kernel").map fun k => (k, stageFnTag fragObj fragCodeTag?)).toList ++
          ((jStrNE? objObj "kernel").map fun k => (k, stageFnTag objObj objCodeTag?)).toList ++
          ((jStrNE? meshObj "kernel").map fun k => (k, stageFnTag meshObj none)).toList
        let aOut ← runStageAReplayIO rSpec stageDExact atomics? (hasFixups || fixupCount > 0)
          (some dMat.seq) codeTag opts.repeats dumpBaseEff? opts.hostBin runNonce? dispKey? servePool? gpuLock?
          stageAExtraKernels
        let linkedSkip := match aOut.error? with
          | some ae => isLinkedFunctionReplayError ae
          | none => false
        let unsupportedSkip := aOut.status == "unsupported"
        stageAReplayed := if linkedSkip || unsupportedSkip then false else aOut.replayed
        stageAErr := stageAErr || !aOut.ok || aOut.error?.isSome || unsupportedSkip
        stageAValHits := aOut.validationHits
        stageADevice := aOut.device
        stageAGpuFamily := aOut.gpuFamily
        gpuDumps := aOut.gpuDumps
        findings := findings ++ aOut.findings.toArray
        seals := seals ++ aOut.seals.toArray
        if unsupportedSkip then
          notes := notes.push s!"Stage A replay unsupported for {dMat.kernel}: {aOut.error?.getD "unsupported stage"}"
        else if let some ae := aOut.error? then
          if linkedSkip then
            stageALinkedSkip := true
            notes := notes.push s!"Stage A skipped for {dMat.kernel}: kernel requires linked visible functions"
          else
            toolErrors := toolErrors.push s!"Stage A replay error for {dMat.kernel}: {ae}"
            notes := notes.push s!"Stage A replay error for {dMat.kernel}: {ae}"
        else if !aOut.ok then
          notes := notes.push s!"Stage A replay incomplete for {dMat.kernel}: validation failed with inexact inputs (findings demoted to SUSPECT)"
        replayCov? :=
          if aOut.ok then none
          else if linkedSkip then some "kernel requires linked visible functions"
          else some (aOut.error?.getD "not replayed")
  let mut stageDCompared := false; let mut stageDErr := runDiffexec && gpuEnabled && (!matErrs.isEmpty || gpuRefused?.isSome)
  if runDiffexec && gpuEnabled && gpuRefused?.isNone then
    match inMemCase? with
    | none =>
      stageDErr := true
      toolErrors := toolErrors.push s!"Stage D skipped for {dMat.kernel}: no AIR case available"
      notes := notes.push s!"Stage D skipped for {dMat.kernel}: no AIR case available"
    | some imc =>
      if gpuDumps.isEmpty then
        stageDErr := true
        toolErrors := toolErrors.push s!"Stage D skipped for {dMat.kernel}: GPU replay produced no output dumps"
        notes := notes.push s!"Stage D skipped for {dMat.kernel}: GPU replay produced no output dumps"
      else
        let dispBufIds : Std.HashMap Nat String := dMat.buffers.foldl (init := {}) fun m b =>
          if b.index ≥ 0 && !b.bufferId.isEmpty then m.insert b.index.toNat b.bufferId else m
        match ← runStageDDiffExecIO (System.FilePath.mk workDir) imc.kernelMod dMat.kernel totalTgs gpuDumps fixupCount
            (some dMat.seq) codeTag runNonce? dispKey? stageDExact
            (some (imc.caseJson, imc.filesMap, imc.airSha256, imc.setupInfo, dispBufIds, rcp?)) evalCache? with
        | .ok (dFs, dSs, incomplete?) =>
          stageDCompared := true
          findings := findings ++ dFs.toArray
          seals := seals ++ dSs.toArray
          if let some incWhy := incomplete? then
            stageDErr := true
            notes := notes.push s!"Stage D incomplete for {dMat.kernel}: {incWhy}"
        | .error e =>
          stageDErr := true
          toolErrors := toolErrors.push s!"Stage D error for {dMat.kernel}: {e}"
          notes := notes.push s!"Stage D error for {dMat.kernel}: {e}"
  let effUnsup := if !unsup.isEmpty then unsup else secondaryUnsup
  let effErr := if !err.isEmpty then err else secondaryErr
  let effTimeLim := timeLimB || (secondaryIncomplete && effUnsup.isEmpty && effErr.isEmpty)
  let effExact := exactB && !secondaryIncomplete
  let notAnalysedEntry? : Option (String × String) :=
    if !effUnsup.isEmpty then some (dMat.kernel, effUnsup)
    else if !effErr.isEmpty then some (dMat.kernel, effErr)
    else if stageALinkedSkip then some (dMat.kernel, "kernel requires linked visible functions")
    else none
  let cleanForDedup := findings.isEmpty && toolErrors.isEmpty && effUnsup.isEmpty && effErr.isEmpty &&
    effExact && !secondaryIncomplete &&
    (!opts.sem || (llOk && runTgs ≥ totalTgs && !effTimeLim)) &&
    (!gpuEnabled || (stageAReplayed && !stageAErr)) &&
    (!opts.symbolic || (stageCRan && !stageCErr)) &&
    (!effectiveDiffexec || (runDiffexec && stageDCompared && !stageDErr))
  try IO.FS.removeDirAll workDir catch _ => pure ()
  pure {
    findings, seals, fact := mkFact how effUnsup effErr llOk runTgs replayCov? effTimeLim effExact, notes, toolErrors,
    stageAReplayed, stageAErr, stageAValHits, stageADevice, stageAGpuFamily,
    stageCRan, stageCErr, stageDCompared, stageDErr, notAnalysedEntry?, extraNotAnalysed, cleanForDedup, airInfo?
  }

private structure AirBuildJob where
  key : String
  build : String → IO (Except String String)

private structure PendingDispatch where
  factIdx : Nat
  rawJson : Json
  disp : AIRLean.Rec.Dispatch
  runDiffThis : Bool
  totalTgs : Nat
  dispOptsExact : Bool
  codeTagOverride? : Option String
  gpuRefused? : Option String
  needAir : Bool
  mainAirSpec : Option (Except String String) := none
  linkedAirSpecs : List (Except String String) := []
  fragAirSpec : Option (Except String String) := none
  fragCodeTag? : Option String := none
  objAirSpec : Option (Except String String) := none
  objCodeTag? : Option String := none

private def runAirJobIO (cacheDir : String) (idx : Nat) (job : AirBuildJob) :
    IO (Except String CachedAir) := do
  let itemDir := s!"{cacheDir}/k{idx}"
  try IO.FS.createDirAll itemDir
  catch e =>
    return .error s!"cannot create AIR cache directory '{itemDir}': {e}"
  match ← job.build itemDir with
  | .error e => pure (.error e)
  | .ok llPath =>
    let rdRes : Except String ByteArray ←
      try pure (.ok (← IO.FS.readBinFile llPath))
      catch e => pure (.error s!"failed reading AIR '{llPath}': {e}")
    match rdRes with
    | .error e => pure (.error e)
    | .ok airBytes => pure (parseAirBytesToCached llPath airBytes)

private def propagateViolatedAObs (f : PipelineFinding) : PipelineFinding :=
  match f.details with
  | .obj kv =>
    let det := Json.obj kv
    let trust := jGet det "trust"
    let assumpList := jStrList trust "assumptions"
    if !assumpList.contains "A-OBS" then f
    else
      let curStates := (jArr trust "assumption_states").filter fun entry => jStr entry "id" != "A-OBS"
      let updated := curStates ++ [Json.mkObj [("id", .str "A-OBS"), ("triggered", .str "violated")]]
      let trust' := (match trust with | .obj tkv => Json.obj tkv | _ => Json.mkObj []).setObjVal! "assumption_states" (.arr updated.toArray)
      { f with details := det.setObjVal! "trust" trust' }
  | _ => f

private def analyzeRecordingCoreIO (recPath : String) (opts : PipelineOpts)
    (runTmpDir : System.FilePath) : IO (Except String PipelineResult) := do
  if opts.untrusted then
    match ← AIRLean.Rec.checkUntrustedRecFile recPath "recording" with
    | .ok () => pure ()
    | .error e => return .error e
    if opts.includeSidecars then
      match ← AIRLean.Rec.checkUntrustedOptRecFile (recPath ++ ".meta.jsonl") "recording meta sidecar" with
      | .ok _ => pure ()
      | .error e => return .error e
      match ← AIRLean.Rec.checkUntrustedOptRecFile (recPath ++ ".events.jsonl") "recording events sidecar" with
      | .ok _ => pure ()
      | .error e => return .error e
  let text ← try IO.FS.readFile recPath catch e => return .error s!"cannot read recording '{recPath}': {e}"
  let metaText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".meta.jsonl") else pure none
  let eventsText? ← if opts.includeSidecars then readOptionalFile (recPath ++ ".events.jsonl") else pure none
  let valRep := AIRLean.Rec.Validate.validateJsonl text .dispatch
  let recInfo := AIRLean.Rec.Info.computeInfoFromJsonl text metaText? eventsText?
  let envNonce? ← AIRLean.Verdict.Seal.envNonEmpty "AIRLEAN_SEAL_NONCE"
  let runNonce? : Option String := envNonce? <|> some s!"run-{← IO.monoMsNow}"
  let effectiveGpu := if opts.untrusted && !opts.allowGpu then false else opts.gpu
  let effectiveDiffexec := if opts.untrusted && !opts.allowGpu then false else opts.diffexec
  let mut toolFailures : Array String := #[]
  let mut untrusted : Array String := #[]
  let mut notes : Array String := #[]
  let mut rawFindings : Array PipelineFinding := #[]
  let mut emittedSeals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut seenLaunchViols : Std.HashSet (Nat × Nat × String) := {}
  let mut hazardSummary? : Option Json := none
  let hasEvents := eventsText?.isSome
  let mut eventsParseOk := false
  let mut orderingChecked := false
  if !valRep.isValid then
    for iss in valRep.errors.take 10 do
      toolFailures := toolFailures.push s!"recording validation line {iss.line}: {iss.message}"
  if !valRep.gaps.isEmpty then
    notes := notes.push s!"recording has {valRep.gaps.length} sequence gap(s)"
  let noGpuSet ← isNoGpuEnvSet
  let gpuInfo? : Option Json ←
    if (effectiveGpu || effectiveDiffexec) && !noGpuSet then
      match ← runMetalHostInfo opts.hostBin with
      | .ok j => pure (if jBool j "available" true && jBool j "ok" true then some j else none)
      | .error msg => notes := notes.push s!"GPU stage unavailable: {msg}"; pure none
    else pure none
  let (hostMacos, hostBuild) ← detectMacosBuildIO
  let (activeProfile?, macosVer) := resolveActiveProfile opts.targetProfile gpuInfo? hostMacos hostBuild
  let nax := activeProfile?.any (·.tensorNax)
  let naxCoopVerified := activeProfile?.any (·.naxCoopTensorLayoutVerified)
  let naxConvVerified := activeProfile?.any (·.naxConv2dLayoutVerified)
  let gpuEnabled := (effectiveGpu || effectiveDiffexec) && gpuInfo?.isSome
  let mut covFacts : Array AIRLean.Coverage.Fact := #[]
  let mut perKernelSeen : Std.HashMap String Nat := {}
  let mut stageATotal := 0; let mut stageAReplayed := 0; let mut stageAErrors := 0; let mut stageAValHits := 0
  let mut stageCTotal := 0; let mut stageCRan := 0; let mut stageCErrors := 0
  let mut stageDTotal := 0; let mut stageDCompared := 0; let mut stageDErrors := 0
  let mut gpuDeviceName := gpuInfo?.elim "" (jStr · "name")
  let mut gpuFamilyName := gpuInfo?.elim "" (jStr · "gpu_family")
  let rcp? ← loadCachedRcpTableIO gpuDeviceName hostBuild
  let evalCache ← LeanEval.EvalCache.new
  let cacheDir := (runTmpDir / "aircache").toString
  let mut airCache : Std.HashMap String (Except String CachedAir) := {}
  let mut kernelBySeq : List (Nat × String) := []
  let mut codeTagBySeq : List (Nat × String) := []
  let mut notAnalysedEntries : Array (String × String) := #[]
  let mut recGapsEmpty : Bool := false
  let mut lineByKey : Std.HashMap AIRLean.HazardBindRead.Key AIRLean.HazardBind.Line := {}
  let mut airInfoByKey : Std.HashMap AIRLean.HazardBindRead.Key (Option AIRLean.HazardBind.Air) := {}
  let mut dispByKey : Std.HashMap AIRLean.HazardBindRead.Key (Json × AIRLean.Rec.Dispatch × Option CachedAir × Nat × String) := {}
  let mut recOpt? : Option AIRLean.Rec.Recording := none
  let mut icbKeys : Std.HashSet AIRLean.HazardBindRead.Key := {}
  let recOpenRes : Except String AIRLean.Rec.Recording ←
    try Except.ok <$> AIRLean.Rec.Recording.open recPath (untrusted := opts.untrusted)
    catch e => pure (.error (toString e))
  match recOpenRes with
  | .error e => toolFailures := toolFailures.push s!"recording reader failed: {e}"
  | .ok rec =>
    recOpt? := some rec
    let parseErrsRef ← IO.mkRef (#[] : Array String)
    let dispatches ← try rec.forDispatches #[] fun acc _ rawBytes d => do
        let rawJson ← match AIRLean.Rec.parseLine rawBytes with
          | .ok j => pure j
          | .error pe =>
            parseErrsRef.modify (·.push s!"dispatch seq {d.seq}: JSON parse failed: {pe}")
            pure (Json.mkObj [])
        pure (acc.push (rawJson, d))
      catch e => toolFailures := toolFailures.push s!"failed iterating dispatches: {e}"; pure #[]
    let parseErrs ← parseErrsRef.get
    toolFailures := toolFailures ++ parseErrs
    let recNotes ← rec.notes.get
    for rn in recNotes do
      notes := notes.push rn
      if rn.contains "--untrusted" || rn.contains "refused" || rn.contains "lies outside" then
        untrusted := untrusted.push rn
    let recGaps ← try rec.gaps
      catch e =>
        toolFailures := toolFailures.push s!"failed reading recording gaps: {e}"
        pure #[({ kind := "gap-check-error", detail := toString e } : AIRLean.Rec.Gap)]
    recGapsEmpty := recGaps.isEmpty
    kernelBySeq := dispatches.toList.map fun (_, d) => (d.seq, d.kernel)
    codeTagBySeq := dispatches.toList.map fun (rawJson, d) =>
      let tag := match d.libraryPath with
        | some p => "lib:" ++ p
        | none =>
          match jStrNE? (jGet (jGet rawJson "render") "fragment_function") "library_path" with
          | some p => "lib:" ++ p
          | none => ""
      (d.seq, tag)
    let mut dupKeys : Std.HashSet AIRLean.HazardBindRead.Key := {}
    for (rawJson, d) in dispatches do
      let k := d.key
      if (d.origin.splitOn " icb(").length > 1 then icbKeys := icbKeys.insert k
      if dupKeys.contains k then continue
      if lineByKey.contains k then
        lineByKey := lineByKey.erase k
        dupKeys := dupKeys.insert k
      else
        lineByKey := lineByKey.insert k (AIRLean.HazardBindRead.lineOf d rawJson)
    let mut pendingDispatches : Array PendingDispatch := #[]
    let mut airJobs : Array AirBuildJob := #[]
    let mut airJobKeys : Std.HashSet String := {}
    let mut dispIdx : Nat := 0
    let mut sigTab : AIRLean.Rec.SigTab := {}
    for (rawJson, dOrig) in dispatches do
      let curIdx := dispIdx; dispIdx := dispIdx + 1
      let d := dOrig
      let inShard := match opts.shard with
        | some (i, n) => n > 0 && i ≥ 1 && i ≤ n && curIdx % n == i - 1
        | none => true
      if !inShard then
        covFacts := covFacts.push { sel := .filtered, rep := none, skipped := false, replay := none }
        continue
      if !opts.noHazard then
        let grid3 := parseDim3List d.grid.toList (1, 1, 1)
        let tpt3 := parseDim3List d.tpt.toList (1, 1, 1)
        let directViols := AIRLean.Hazard.TraceExtract.checkLaunchLimits {
          kernel := d.kernel, seq := d.seq, tpt := tpt3, grid := grid3, dispatchKind := d.dispatchKind
        }
        for v in directViols do
          let key := (v.seq, v.opN, v.rule)
          if !seenLaunchViols.contains key then
            seenLaunchViols := seenLaunchViols.insert key
            let (pf, s?) := launchViolationToFindingWithSeal v runNonce? (some s!"{d.pid}:{d.epoch}:{d.seq}")
            rawFindings := rawFindings.push pf
            if let some s := s? then emittedSeals := emittedSeals.push s
      let seenCount := perKernelSeen.getD d.kernel 0
      if !kernelMatchesFilter opts d.kernel || !(opts.maxPerKernel.elim true (seenCount < ·)) then
        covFacts := covFacts.push { sel := .filtered, rep := none, skipped := false, replay := none }
        continue
      perKernelSeen := perKernelSeen.insert d.kernel (seenCount + 1)
      let (tpgX, tpgY, tpgZ) := parseDim3List d.threadgroupsPerGrid.toList (1, 1, 1)
      let totalTgs := max 1 (tpgX * tpgY * tpgZ)
      let compileOptsJson := jGet rawJson "compile_options"
      let (compileOpts?, optsOk) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap compileOptsJson
      let (compileFlags, flagsOk) := compileOptionsToFlagsChecked compileOpts?
      let noTexOrSamp := (jArr rawJson "textures").isEmpty && (jArr rawJson "samplers").isEmpty && d.texFixups.isEmpty
      let dispOptsExact := optsOk && flagsOk && noTexOrSamp
      let mut codeTagOverride? : Option String := none
      let mut gpuRefused? : Option String := none
      let mut safeLib? : Option System.FilePath := none
      if d.source.isNone then
        if let some libPath := d.libraryPath then
          let resolvedLib := AIRLean.Rec.resolveLibraryPath libPath recPath
          let libsDir := (System.FilePath.mk recPath).parent.getD (System.FilePath.mk ".") / "libs"
          if opts.untrusted && !(isAppleCodePath libPath && !opts.appleAir && !gpuEnabled) then
            match ← AIRLean.Rec.confineLibsPath libsDir resolvedLib libPath with
            | .error msg =>
              if !untrusted.contains msg then untrusted := untrusted.push msg
              gpuRefused? := some msg
            | .ok safeLib =>
              safeLib? := some safeLib
              codeTagOverride? := some ("lib:" ++ safeLib.toString)
          else
            codeTagOverride? := some ("lib:" ++ resolvedLib.toString)
            safeLib? := some resolvedLib
      if !opts.sem && !opts.symbolic && !gpuEnabled && opts.noHazard then
        let preExact := recordedReplayInputsExact d && dispOptsExact
        covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !preExact, replay := none }
        continue
      let needAir := opts.sem || opts.symbolic || effectiveDiffexec || !opts.noHazard
      let mainOptsTag := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash compileOptsJson.compress.toUTF8)
      let queueAirJob (key : String) (build : String → IO (Except String String))
          (jobs : Array AirBuildJob) (seen : Std.HashSet String) :
          Array AirBuildJob × Std.HashSet String :=
        if seen.contains key then (jobs, seen)
        else (jobs.push { key, build }, seen.insert key)
      let mainAirSpec : Option (Except String String) :=
        if !needAir then none
        else match d.source, d.libraryPath with
          | some srcTxt, _ =>
            let keyHash := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (srcTxt ++ "\x00" ++ compileOptsJson.compress).toUTF8)
            some (.ok ("src:" ++ keyHash))
          | none, some libPath =>
            if isAppleCodePath libPath && !opts.appleAir then
              some (.error "unsupported: Apple code: Apple system library skipped (pass --apple-air to inspect)")
            else
              match gpuRefused?, safeLib? with
              | some msg, _ => some (.error s!"unsupported: {msg}")
              | none, some safeLib => some (.ok s!"lib:{safeLib.toString}:{d.kernel}:{mainOptsTag}")
              | none, none => some (.error "unsupported: library path unresolved")
          | none, none => some (.error "unsupported: no source or library path recorded")
      if needAir then
        match d.source, d.libraryPath with
        | some srcTxt, _ =>
          let keyHash := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (srcTxt ++ "\x00" ++ compileOptsJson.compress).toUTF8)
          let (j', s') := queueAirJob ("src:" ++ keyHash)
            (fun itemDir => do
              let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
              try IO.FS.writeFile mp srcTxt
              catch e => return .error s!"failed writing Metal source '{mp}': {e}"
              (·.map fun _ => lp) <$> compileMetalToLl mp lp compileFlags opts.untrusted) airJobs airJobKeys
          airJobs := j'; airJobKeys := s'
        | none, some libPath =>
          if !(isAppleCodePath libPath && !opts.appleAir) then
            if let (none, some safeLib) := (gpuRefused?, safeLib?) then
              let libStr := safeLib.toString
              let (j', s') := queueAirJob s!"lib:{libStr}:{d.kernel}:{mainOptsTag}"
                (fun itemDir => extractAirFromPath libStr itemDir (some d.kernel) compileFlags opts.untrusted) airJobs airJobKeys
              airJobs := j'; airJobKeys := s'
        | none, none => pure ()
      -- Gap 4: Queue linked_blob / linked_functions AIR jobs for VFT devirtualization and IFT bodies
      let hasVft := d.tables.isSome || !(jArr rawJson "function_tables").isEmpty
      let hasIft := !d.iftTables.isEmpty
      let mut linkedAirSpecs : List (Except String String) := []
      if needAir && (hasVft || hasIft) then
        let expandedRes : Except String (Json × AIRLean.Rec.SigTab) ←
          try pure (.ok (← AIRLean.Rec.withLinked rec.store s!"dispatch seq {d.seq}" sigTab rawJson))
          catch e => pure (.error (toString e))
        match expandedRes with
        | .error e => notes := notes.push s!"linked_functions expansion failed for {d.kernel}: {e}"
        | .ok (expJson, sigTab') =>
          sigTab := sigTab'
          let lfArr := jArr expJson "linked_functions"
          for lf in lfArr do
            let lfKernel := (jStrNE? lf "kernel" <|> jStrNE? lf "name").getD ""
            let lfCoJson := match jGet? lf "compile_options" with | some v@(.obj _) => v | _ => compileOptsJson
            let (lfCo?, _) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap lfCoJson
            let (lfFlags, _) := compileOptionsToFlagsChecked lfCo?
            match jStrNE? lf "source", jStrNE? lf "library_path" with
            | some lSrc, _ =>
              let kh := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (lSrc ++ "\x00" ++ lfCoJson.compress).toUTF8)
              let key := "src:" ++ kh
              let (j', s') := queueAirJob key
                (fun itemDir => do
                  let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
                  try IO.FS.writeFile mp lSrc
                  catch e => return .error s!"failed writing Metal source '{mp}': {e}"
                  (·.map fun _ => lp) <$> compileMetalToLl mp lp lfFlags opts.untrusted) airJobs airJobKeys
              airJobs := j'; airJobKeys := s'
              linkedAirSpecs := linkedAirSpecs ++ [.ok key]
            | none, some lp =>
              if isAppleCodePath lp && !opts.appleAir then
                linkedAirSpecs := linkedAirSpecs ++ [.error "Apple system linked library skipped"]
              else
                let resolved := AIRLean.Rec.resolveLibraryPath lp recPath
                let libsDir := (System.FilePath.mk recPath).parent.getD (System.FilePath.mk ".") / "libs"
                let safeRes ← if opts.untrusted then AIRLean.Rec.confineLibsPath libsDir resolved lp else pure (.ok resolved)
                match safeRes with
                | .error msg => linkedAirSpecs := linkedAirSpecs ++ [.error msg]
                | .ok safeLib =>
                  let libStr := safeLib.toString
                  let lfOptsTag := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash lfCoJson.compress.toUTF8)
                  let key := s!"lib:{libStr}:{lfKernel}:{lfOptsTag}"
                  let (j', s') := queueAirJob key
                    (fun itemDir => extractAirFromPath libStr itemDir (if lfKernel.isEmpty then none else some lfKernel) lfFlags opts.untrusted) airJobs airJobKeys
                  airJobs := j'; airJobKeys := s'
                  linkedAirSpecs := linkedAirSpecs ++ [.ok key]
            | none, none => pure ()
      -- Helper to queue separate stage AIR job (fragment_function / object_function)
      let queueStageAirIO (stageLabel : String) (fnObj : Json) (fnKernel : String)
          (jobs : Array AirBuildJob) (seen : Std.HashSet String) :
          IO (Option (Except String String) × Option String × Array AirBuildJob × Std.HashSet String × Array String × Array String) := do
        let mut sNotes : Array String := #[]
        let mut sUntrusted : Array String := #[]
        let ownSource? : Option String ←
          match jStrNE? fnObj "source" with
          | some s => pure (some s)
          | none =>
            match jGet? fnObj "source_blob" with
            | some v =>
              match AIRLean.Rec.blobId s!"dispatch seq {d.seq} {stageLabel}" v, rec.store with
              | .ok bid, some store =>
                let rdRes : Except String ByteArray ←
                  try pure (.ok (← store.read bid 0 (← store.size bid)))
                  catch e => pure (.error (toString e))
                match rdRes with
                | .ok bs =>
                  match String.fromUTF8? bs with
                  | some t => pure (some t)
                  | none =>
                    sNotes := sNotes.push s!"{stageLabel} source_blob for {d.kernel} is not valid UTF-8"
                    pure none
                | .error e =>
                  sNotes := sNotes.push s!"{stageLabel} source_blob read failed for {d.kernel}: {e}"
                  pure none
              | .error msg, _ =>
                sNotes := sNotes.push s!"invalid {stageLabel} source_blob for {d.kernel}: {msg}"
                pure none
              | .ok _, none =>
                sNotes := sNotes.push s!"{stageLabel} source_blob for {d.kernel} requires blob store"
                pure none
            | none => pure none
        let ownLibPath? := jStrNE? fnObj "library_path"
        let stageCoJson := match jGet? fnObj "compile_options" with | some v@(.obj _) => v | _ => compileOptsJson
        let stageOptsDiffer := stageCoJson.compress != compileOptsJson.compress
        let effSource? := ownSource? <|> (if ownLibPath?.isNone then d.source else none)
        let needSeparateSource :=
          (ownSource?.isSome && (ownSource? != d.source || stageOptsDiffer)) ||
          (ownSource?.isNone && ownLibPath?.isNone && d.source.isSome && stageOptsDiffer)
        let needSeparateOwnLib := ownSource?.isNone && ownLibPath?.isSome && ownLibPath? != d.libraryPath
        let needSeparateSharedLib := ownSource?.isNone && d.source.isNone && fnKernel != d.kernel
        if needSeparateSource then
          match effSource? with
          | some fSrc =>
            let (stageCo?, _) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap stageCoJson
            let (stageFlags, _) := compileOptionsToFlagsChecked stageCo?
            let keyHash := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (fSrc ++ "\x00" ++ stageCoJson.compress).toUTF8)
            let key := "src:" ++ keyHash
            let (j', s') := queueAirJob key
              (fun itemDir => do
                let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
                try IO.FS.writeFile mp fSrc
                catch e => return .error s!"failed writing Metal source '{mp}': {e}"
                (·.map fun _ => lp) <$> compileMetalToLl mp lp stageFlags opts.untrusted) jobs seen
            pure (some (.ok key), some "", j', s', sNotes, sUntrusted)
          | none => pure (none, none, jobs, seen, sNotes, sUntrusted)
        else if needSeparateOwnLib || needSeparateSharedLib then
          let targetLib? := ownLibPath? <|> d.libraryPath
          match targetLib? with
          | none => pure (some (.error s!"unsupported: {stageLabel} library path unresolved"), none, jobs, seen, sNotes, sUntrusted)
          | some stageLibPath =>
            if isAppleCodePath stageLibPath && !opts.appleAir then
              pure (some (.error "unsupported: Apple code: Apple system library skipped (pass --apple-air to inspect)"),
                some ("lib:" ++ stageLibPath), jobs, seen, sNotes, sUntrusted)
            else
              let resolvedLib := AIRLean.Rec.resolveLibraryPath stageLibPath recPath
              let libsDir := (System.FilePath.mk recPath).parent.getD (System.FilePath.mk ".") / "libs"
              let (safeStageLib?, stageRefused?) ←
                if opts.untrusted then
                  match ← AIRLean.Rec.confineLibsPath libsDir resolvedLib stageLibPath with
                  | .error msg =>
                    sUntrusted := sUntrusted.push msg
                    pure (none, some msg)
                  | .ok safeLib => pure (some safeLib, none)
                else pure (some resolvedLib, none)
              match stageRefused?, safeStageLib? with
              | some msg, _ => pure (some (.error s!"unsupported: {msg}"), none, jobs, seen, sNotes, sUntrusted)
              | none, some safeLib =>
                let stageCoJson := match jGet? fnObj "compile_options" with | some v@(.obj _) => v | _ => compileOptsJson
                let (stageCo?, _) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap stageCoJson
                let (stageFlags, _) := compileOptionsToFlagsChecked stageCo?
                let libStr := safeLib.toString
                let stageOptsTag := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash stageCoJson.compress.toUTF8)
                let key := s!"lib:{libStr}:{fnKernel}:{stageOptsTag}"
                let (j', s') := queueAirJob key
                  (fun itemDir => extractAirFromPath libStr itemDir (some fnKernel) stageFlags opts.untrusted) jobs seen
                pure (some (.ok key), some ("lib:" ++ libStr), j', s', sNotes, sUntrusted)
              | none, none => pure (some (.error s!"unsupported: {stageLabel} library path unresolved"), none, jobs, seen, sNotes, sUntrusted)
        else pure (none, none, jobs, seen, sNotes, sUntrusted)
      let renderObj := jGet rawJson "render"
      let fragObj := jGet renderObj "fragment_function"
      let mut fragAirSpec : Option (Except String String) := none
      let mut fragCodeTag? : Option String := none
      if needAir then
        if let some fragKernel := jStrNE? fragObj "kernel" then
          let (fs?, fct?, j', s', sn, su) ← queueStageAirIO "fragment_function" fragObj fragKernel airJobs airJobKeys
          fragAirSpec := fs?; fragCodeTag? := fct?; airJobs := j'; airJobKeys := s'; notes := notes ++ sn
          for msg in su do if !untrusted.contains msg then untrusted := untrusted.push msg
      let objObj := jGet renderObj "object_function"
      let mut objAirSpec : Option (Except String String) := none
      let mut objCodeTag? : Option String := none
      if needAir then
        if let some objKernel := jStrNE? objObj "kernel" then
          let (os?, oct?, j', s', sn, su) ← queueStageAirIO "object_function" objObj objKernel airJobs airJobKeys
          objAirSpec := os?; objCodeTag? := oct?; airJobs := j'; airJobKeys := s'; notes := notes ++ sn
          for msg in su do if !untrusted.contains msg then untrusted := untrusted.push msg
      let factIdx := covFacts.size
      let preExact := recordedReplayInputsExact d && dispOptsExact
      covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !preExact, replay := none }
      pendingDispatches := pendingDispatches.push {
        factIdx, rawJson, disp := d, runDiffThis := false, totalTgs, dispOptsExact, codeTagOverride?, gpuRefused?,
        needAir, mainAirSpec, linkedAirSpecs, fragAirSpec, fragCodeTag?, objAirSpec, objCodeTag?
      }
    -- Phase 2: Execute all unique AIR extraction + parseModule jobs in parallel via work-stealing
    if !airJobs.isEmpty then
      let numAirWorkers := min (max 1 opts.workers) airJobs.size
      if numAirWorkers ≤ 1 then
        for idx in [0:airJobs.size] do
          if hIdx : idx < airJobs.size then
            let job := airJobs[idx]
            let res ← runAirJobIO cacheDir idx job
            airCache := airCache.insert job.key res
      else
        let nextAirIdx ← Std.Mutex.new (0 : Nat)
        let mut airTasks : Array (Task (Except IO.Error (Array (Nat × Except String CachedAir)))) := #[]
        for _ in [0:numAirWorkers] do
          let t ← IO.asTask (prio := .dedicated) do
            let mut localRes : Array (Nat × Except String CachedAir) := #[]
            for _ in [0:airJobs.size] do
              let idx ← nextAirIdx.atomically do
                let cur ← get
                if cur < airJobs.size then set (cur + 1)
                pure cur
              if hIdx : idx < airJobs.size then
                let res ← runAirJobIO cacheDir idx airJobs[idx]
                localRes := localRes.push (idx, res)
              else
                break
            pure localRes
          airTasks := airTasks.push t
        let mut slots : Array (Option (Except String CachedAir)) := Array.replicate airJobs.size none
        for t in airTasks do
          match t.get with
          | .ok arr =>
            for (idx, res) in arr do
              if idx < slots.size then slots := slots.set! idx (some res)
          | .error e =>
            toolFailures := toolFailures.push s!"parallel AIR extraction task failed: {e}"
        for idx in [0:airJobs.size] do
          if hIdx : idx < airJobs.size then
            let job := airJobs[idx]
            let res := match slots[idx]? with
              | some (some r) => r
              | _ => .error "parallel AIR extraction produced no result"
            airCache := airCache.insert job.key res
    -- Phase 3: Resolve cached AIR, VFT/IFT merges, hazard binding modes, and build workItems in deterministic order
    let resolveAirSpec (cache : Std.HashMap String (Except String CachedAir)) :
        Option (Except String String) → Option (Except String CachedAir)
      | none => none
      | some (.error msg) => some (.error msg)
      | some (.ok key) => some (cache[key]?.getD (.error s!"missing cached AIR for key '{key}'"))
    let mut workItems : Array DispatchWorkItem := #[]
    for pd in pendingDispatches do
      let rawJson := pd.rawJson
      let mut d := pd.disp
      let mut llRes? := resolveAirSpec airCache pd.mainAirSpec
      let mut iftAirRes? : Option (Except String CachedAir) := none
      let hasVft := d.tables.isSome || !(jArr rawJson "function_tables").isEmpty
      let hasIft := !d.iftTables.isEmpty
      let mut linkedLls : List String := []
      let mut linkedAirErr? : Option String := none
      if pd.needAir && !pd.linkedAirSpecs.isEmpty then
        for spec in pd.linkedAirSpecs do
          match spec with
          | .error le =>
            if linkedAirErr?.isNone then linkedAirErr? := some le
            notes := notes.push s!"linked function AIR note for {d.kernel}: {le}"
          | .ok key =>
            match airCache[key]? with
            | some (.ok c) =>
              match String.fromUTF8? c.airBytes with
              | some s => linkedLls := linkedLls ++ [s]
              | none =>
                if linkedAirErr?.isNone then linkedAirErr? := some "linked AIR not UTF-8"
                notes := notes.push s!"linked function AIR note for {d.kernel}: linked AIR not UTF-8"
            | some (.error le) =>
              if linkedAirErr?.isNone then linkedAirErr? := some le
              notes := notes.push s!"linked function AIR note for {d.kernel}: {le}"
            | none =>
              if linkedAirErr?.isNone then linkedAirErr? := some "missing cached linked AIR"
              notes := notes.push s!"linked function AIR note for {d.kernel}: missing cached linked AIR"
      -- Gap 4a: VFT Devirtualization (before parsing Module)
      if pd.needAir && hasVft then
        let tableChanged := match d.tables with
          | some ts => ts.any fun t => rec.md.tableChanged.contains (d.pid, d.epoch, d.seq, t)
          | none => true
        match llRes?, parseVftTables rawJson with
        | some (.ok mainCached), some vftTables =>
          if tableChanged then
            d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
          else
            match String.fromUTF8? mainCached.airBytes with
            | none =>
              d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
            | some mainTxt =>
              match AIRLean.IR.Devirt.mergeLinkedAirChecked mainTxt linkedLls with
              | .error msg =>
                notes := notes.push s!"VFT linked AIR merge failed for {d.kernel}: {msg}"
                d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
              | .ok mergedTxt =>
                let devirtKey := "devirt:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash
                  ((mergedTxt ++ "\x00" ++ d.kernel ++ "\x00" ++ (jGet rawJson "function_tables").compress).toUTF8))
                match airCache[devirtKey]? with
                | some (.ok dc) =>
                  llRes? := some (.ok dc)
                  d := { d with origin := d.origin.replace "function-table(unsupported)" "function-table" }
                | some (.error _) =>
                  d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
                | none =>
                  let dvRes : Except String CachedAir := do
                    let (dvTxt, _, called) ← AIRLean.IR.Devirt.devirtualize mergedTxt d.kernel vftTables
                    AIRLean.IR.Devirt.checkCalled dvTxt called
                    parseAirBytesToCached mainCached.llPath dvTxt.toUTF8
                  airCache := airCache.insert devirtKey dvRes
                  match dvRes with
                  | .ok dc =>
                    llRes? := some (.ok dc)
                    d := { d with origin := d.origin.replace "function-table(unsupported)" "function-table" }
                  | .error e =>
                    notes := notes.push s!"VFT devirtualization skipped for {d.kernel}: {e}"
                    d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
        | _, _ =>
          d := { d with origin := ensureOriginTag d.origin "function-table(unsupported)" }
      -- Gap 4b: Merge linked AIR for custom [[intersection]] IFT bodies
      if pd.needAir && hasIft then
        if !linkedLls.isEmpty then
          if let some (.ok mainCached) := llRes? then
            match String.fromUTF8? mainCached.airBytes with
            | none =>
              let msg := s!"IFT linked AIR merge failed for {d.kernel}: main AIR is not UTF-8"
              notes := notes.push msg
              iftAirRes? := some (.error "main AIR is not UTF-8")
            | some mainTxt =>
              match AIRLean.IR.Devirt.mergeLinkedAirChecked mainTxt linkedLls with
              | .error msg =>
                notes := notes.push s!"IFT linked AIR merge failed for {d.kernel}: {msg}"
                iftAirRes? := some (.error s!"linked AIR merge failed: {msg}")
              | .ok mergedIft =>
                let iftKey := "ift:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash mergedIft.toUTF8)
                match airCache[iftKey]? with
                | some res =>
                  if let .error e := res then
                    notes := notes.push s!"IFT linked AIR parse failed for {d.kernel}: {e}"
                  iftAirRes? := some res
                | none =>
                  let res := parseAirBytesToCached mainCached.llPath mergedIft.toUTF8
                  airCache := airCache.insert iftKey res
                  if let .error e := res then
                    notes := notes.push s!"IFT linked AIR parse failed for {d.kernel}: {e}"
                  iftAirRes? := some res
        else if let some le := linkedAirErr? then
          iftAirRes? := some (.error s!"linked function AIR unavailable: {le}")
      -- Collect AIR binding modes & dispatch metadata for Gap 5 inter-dispatch ordering (even for deduped followers!)
      let effTag := pd.codeTagOverride?.getD (match d.libraryPath with | some p => "lib:" ++ p | none => "")
      if let some (.ok cMain) := llRes? then
        let fcsJson := AIRLean.HazardAir.normFcs (jGet? rawJson "function_constants")
        let ai? := AIRLean.HazardBindRead.airOfAnswer (AIRLean.HazardAir.answerModule d.kernel fcsJson (.ok cMain.fullMod))
        airInfoByKey := airInfoByKey.insert d.key ai?
        dispByKey := dispByKey.insert d.key (rawJson, d, some cMain, pd.totalTgs, effTag)
      else
        dispByKey := dispByKey.insert d.key (rawJson, d, none, pd.totalTgs, effTag)
      let fragLlRes? := resolveAirSpec airCache pd.fragAirSpec
      let objLlRes? := resolveAirSpec airCache pd.objAirSpec
      if opts.sem || opts.symbolic || gpuEnabled then
        let dedupKey? := computeDedupKey rawJson d llRes? fragLlRes? objLlRes?
        workItems := workItems.push {
          factIdx := pd.factIdx, rawJson, disp := d, llRes?,
          workDir := (runTmpDir / s!"pipe-{pd.factIdx}-{d.seq}").toString,
          runDiffThis := false, totalTgs := pd.totalTgs, dispOptsExact := pd.dispOptsExact,
          codeTagOverride? := pd.codeTagOverride?, gpuRefused? := pd.gpuRefused?,
          fragLlRes?, fragCodeTag? := pd.fragCodeTag?, objLlRes?, objCodeTag? := pd.objCodeTag?,
          iftAirRes?, dedupKey?
        }
    -- Exact-input content-addressed dedup: disabled under --strict-complete or --require-coverage
    let dedupEnabled := !opts.strictComplete && opts.requireCoverage.isNone
    let mut reps : Array DispatchWorkItem := #[]
    let mut followersByKey : Std.HashMap String (Array DispatchWorkItem) := {}
    if dedupEnabled then
      let mut seenKeys : Std.HashSet String := {}
      for item in workItems do
        match item.dedupKey? with
        | some k =>
          if seenKeys.contains k then
            followersByKey := followersByKey.insert k ((followersByKey.getD k #[]).push item)
          else
            seenKeys := seenKeys.insert k
            reps := reps.push item
        | none => reps := reps.push item
    else
      reps := workItems
    -- Plan `--diffexec-max` on deduplicated representatives so duplicate dispatches do not starve later unique ones
    let mut diffPlanned : Nat := 0
    if effectiveDiffexec then
      let mut repsPlanned : Array DispatchWorkItem := #[]
      for item in reps do
        let runDiffThis := opts.diffexecMax.elim true (diffPlanned < ·)
        if runDiffThis then diffPlanned := diffPlanned + 1
        else notes := notes.push s!"Stage D skipped for {item.disp.kernel}: --diffexec-max reached"
        repsPlanned := repsPlanned.push { item with runDiffThis }
      reps := repsPlanned
    let gpuLock ← Std.BaseMutex.new
    let servePool? : Option AIRLean.Native.MetalHost.ServePool ←
      if gpuEnabled then
        match ← findMetalHostBin opts.hostBin with
        | some hostBin =>
          let spRes : Except String AIRLean.Native.MetalHost.ServePool ←
            try pure (.ok (← AIRLean.Native.MetalHost.ServePool.new (some hostBin.toString)))
            catch e => pure (.error (toString e))
          match spRes with
          | .ok pool => pure (some pool)
          | .error e =>
            notes := notes.push s!"persistent metal-host serve pool unavailable, falling back to one-shot: {e}"
            pure none
        | none => pure none
      else pure none
    let materializeIftEntriesIO (rawJson : Json) (d : AIRLean.Rec.Dispatch) :
        IO (Array (String × Array AIRLean.Rec.Binding × List Json) × List String) := do
      if d.iftTables.isEmpty then return (#[], [])
      let mut out : Array (String × Array AIRLean.Rec.Binding × List Json) := #[]
      let mut errs : List String := []
      let mut seenFns : Std.HashSet String := {}
      for tObj in jArr rawJson "intersection_function_tables" do
        let entries := match jGet? tObj "entries" with
          | some (.arr es) => es.toList.filterMap fun | Json.str s => if s.isEmpty then none else some s | _ => none
          | _ => []
        let bufsJson := jArr tObj "buffers"
        if entries.isEmpty then continue
        let (matBufs, es, _) ← parseAndMatBindingsIO rec "ift_buffers" bufsJson
        errs := errs ++ es
        for fnName in entries do
          if !seenFns.contains fnName then
            seenFns := seenFns.insert fnName
            out := out.push (fnName, matBufs, bufsJson)
      pure (out, errs)
    let runBatchItemsIO (items : Array DispatchWorkItem) :
        IO (Array (DispatchWorkItem × DispatchRunOut) × Array String) := do
      let mut outs : Array (DispatchWorkItem × DispatchRunOut) := #[]
      let mut errs : Array String := #[]
      if items.isEmpty then return (outs, errs)
      let batchSize := max 1 opts.workers
      let tgThreads :=
        if batchSize > 1 && items.size ≥ batchSize then 1
        else max 1 (min opts.workers (opts.workers / max 1 items.size))
      if h1 : items.size == 1 then
        let item := items[0]'(by have := beq_iff_eq.mp h1; omega)
        let (dMat, matErrs) ← materializeDispatch rec item.disp
        let (matRender?, rErrs) ← materializeRenderIO rec item.rawJson (some recPath) opts.untrusted
        let (iftEntries, iErrs) ← materializeIftEntriesIO item.rawJson item.disp
        let allMatErrs := matErrs ++ rErrs ++ iErrs
        let allExact := recordedReplayInputsExact dMat && allMatErrs.isEmpty && item.dispOptsExact &&
          (matRender?.elim true (·.allExact))
        let o ← analyzeSingleDispatchIO item.rawJson dMat allMatErrs item.llRes? item.workDir opts gpuEnabled
          item.runDiffThis item.totalTgs allExact runNonce? nax naxCoopVerified naxConvVerified (some recPath)
          item.codeTagOverride? item.gpuRefused? item.fragLlRes? item.fragCodeTag? matRender?
          item.objLlRes? item.objCodeTag? item.iftAirRes? iftEntries tgThreads rcp? servePool? (some gpuLock)
          (some item.disp) rec.store effectiveDiffexec (some evalCache)
        outs := outs.push (item, o)
      else
        let numWorkers := min batchSize items.size
        if numWorkers ≤ 1 then
          for idx in [0:items.size] do
            if hIdx : idx < items.size then
              let item := items[idx]
              let (dMat, matErrs) ← materializeDispatch rec item.disp
              let (matRender?, rErrs) ← materializeRenderIO rec item.rawJson (some recPath) opts.untrusted
              let (iftEntries, iErrs) ← materializeIftEntriesIO item.rawJson item.disp
              let allMatErrs := matErrs ++ rErrs ++ iErrs
              let allExact := recordedReplayInputsExact dMat && allMatErrs.isEmpty && item.dispOptsExact &&
                (matRender?.elim true (·.allExact))
              let o ← analyzeSingleDispatchIO item.rawJson dMat allMatErrs item.llRes? item.workDir opts gpuEnabled
                item.runDiffThis item.totalTgs allExact runNonce? nax naxCoopVerified naxConvVerified (some recPath)
                item.codeTagOverride? item.gpuRefused? item.fragLlRes? item.fragCodeTag? matRender?
                item.objLlRes? item.objCodeTag? item.iftAirRes? iftEntries tgThreads rcp? servePool? (some gpuLock)
                (some item.disp) rec.store effectiveDiffexec (some evalCache)
              outs := outs.push (item, o)
        else
          let recLock ← Std.BaseMutex.new
          let nextIdx ← Std.Mutex.new (0 : Nat)
          let mut workerTasks : Array (Task (Except IO.Error (Array (Nat × DispatchWorkItem × DispatchRunOut)))) := #[]
          for _ in [0:numWorkers] do
            let t ← IO.asTask (prio := .dedicated) do
              let mut localOuts : Array (Nat × DispatchWorkItem × DispatchRunOut) := #[]
              for _ in [0:items.size] do
                let idx ← nextIdx.atomically do
                  let cur ← get
                  if cur < items.size then set (cur + 1)
                  pure cur
                if hIdx : idx < items.size then
                  let item := items[idx]
                  let (dMat, matErrs, matRender?, rErrs, iftEntries, iErrs) ← do
                    recLock.lock
                    try
                      let (dMat, matErrs) ← materializeDispatch rec item.disp
                      let (matRender?, rErrs) ← materializeRenderIO rec item.rawJson (some recPath) opts.untrusted
                      let (iftEntries, iErrs) ← materializeIftEntriesIO item.rawJson item.disp
                      pure (dMat, matErrs, matRender?, rErrs, iftEntries, iErrs)
                    finally
                      recLock.unlock
                  let allMatErrs := matErrs ++ rErrs ++ iErrs
                  let allExact := recordedReplayInputsExact dMat && allMatErrs.isEmpty && item.dispOptsExact &&
                    (matRender?.elim true (·.allExact))
                  let o ← analyzeSingleDispatchIO item.rawJson dMat allMatErrs item.llRes? item.workDir opts gpuEnabled
                    item.runDiffThis item.totalTgs allExact runNonce? nax naxCoopVerified naxConvVerified (some recPath)
                    item.codeTagOverride? item.gpuRefused? item.fragLlRes? item.fragCodeTag? matRender?
                    item.objLlRes? item.objCodeTag? item.iftAirRes? iftEntries tgThreads rcp? servePool? (some gpuLock)
                    (some item.disp) rec.store effectiveDiffexec (some evalCache)
                  localOuts := localOuts.push (idx, item, o)
                else
                  break
              pure localOuts
            workerTasks := workerTasks.push t
          let mut orderedSlots : Array (Option (DispatchWorkItem × DispatchRunOut)) := Array.replicate items.size none
          for t in workerTasks do
            match t.get with
            | .ok arr =>
              for (idx, item, o) in arr do
                if idx < orderedSlots.size then orderedSlots := orderedSlots.set! idx (some (item, o))
            | .error e => errs := errs.push s!"parallel dispatch task failed: {e}"
          for slot? in orderedSlots do
            if let some pair := slot? then outs := outs.push pair
      pure (outs, errs)
    let (repOuts, repErrs, fallbackOuts, fallbackErrs, scheduledFallback) ←
      try
        let (rOuts, rErrs) ← runBatchItemsIO reps
        let mut cleanRepFacts : Std.HashMap String AIRLean.Coverage.Fact := {}
        let mut fallbackItems : Array DispatchWorkItem := #[]
        for (item, o) in rOuts do
          if let some k := item.dedupKey? then
            if o.cleanForDedup then
              cleanRepFacts := cleanRepFacts.insert k o.fact
        for item in reps do
          if let some k := item.dedupKey? then
            if let some fls := followersByKey[k]? then
              match cleanRepFacts[k]? with
              | some repFact =>
                for f in fls do
                  let rep' := repFact.rep.map fun r => { r with own := false }
                  covFacts := covFacts.set! f.factIdx { repFact with rep := rep' }
              | none =>
                fallbackItems := fallbackItems ++ fls
        fallbackItems := fallbackItems.qsort (fun a b => a.factIdx < b.factIdx)
        if effectiveDiffexec && !fallbackItems.isEmpty then
          let mut fbPlanned : Array DispatchWorkItem := #[]
          for item in fallbackItems do
            let runDiffThis := opts.diffexecMax.elim true (diffPlanned < ·)
            if runDiffThis then diffPlanned := diffPlanned + 1
            else notes := notes.push s!"Stage D skipped for {item.disp.kernel}: --diffexec-max reached"
            fbPlanned := fbPlanned.push { item with runDiffThis }
          fallbackItems := fbPlanned
        let (fOuts, fErrs) ← runBatchItemsIO fallbackItems
        pure (rOuts, rErrs, fOuts, fErrs, fallbackItems)
      finally
        if let some pool := servePool? then pool.close
    toolFailures := toolFailures ++ repErrs ++ fallbackErrs
    let scheduledItems := reps ++ scheduledFallback
    for item in scheduledItems do
      if effectiveGpu || item.runDiffThis then stageATotal := stageATotal + 1
      if opts.symbolic then stageCTotal := stageCTotal + 1
      if effectiveDiffexec then stageDTotal := stageDTotal + 1
    let completedOuts := repOuts ++ fallbackOuts
    let droppedCount := scheduledItems.size - completedOuts.size
    if droppedCount > 0 && repErrs.isEmpty && fallbackErrs.isEmpty then
      toolFailures := toolFailures.push s!"parallel dispatch worker dropped {droppedCount} item(s)"
    if droppedCount > 0 || !repErrs.isEmpty || !fallbackErrs.isEmpty then
      let errBump := max 1 droppedCount
      if effectiveGpu || effectiveDiffexec then stageAErrors := stageAErrors + errBump
      if opts.symbolic then stageCErrors := stageCErrors + errBump
      if effectiveDiffexec then stageDErrors := stageDErrors + errBump
    for (item, o) in completedOuts do
      covFacts := covFacts.set! item.factIdx o.fact
      if let some entry := o.notAnalysedEntry? then
        notAnalysedEntries := notAnalysedEntries.push entry
      notAnalysedEntries := notAnalysedEntries ++ o.extraNotAnalysed
      rawFindings := rawFindings ++ o.findings
      emittedSeals := emittedSeals ++ o.seals
      notes := notes ++ o.notes
      toolFailures := toolFailures ++ o.toolErrors
      if o.stageAReplayed then stageAReplayed := stageAReplayed + 1
      if o.stageAErr then stageAErrors := stageAErrors + 1
      stageAValHits := stageAValHits + o.stageAValHits
      if !o.stageADevice.isEmpty then gpuDeviceName := o.stageADevice
      if !o.stageAGpuFamily.isEmpty then gpuFamilyName := o.stageAGpuFamily
      if o.stageCRan then stageCRan := stageCRan + 1
      if o.stageCErr then stageCErrors := stageCErrors + 1
      if o.stageDCompared then stageDCompared := stageDCompared + 1
      if o.stageDErr then stageDErrors := stageDErrors + 1
  if !opts.noHazard then
    if let some evTxt := eventsText? then
      match AIRLean.Hazard.TraceExtract.parseTraceJsonl evTxt with
      | .error e =>
        toolFailures := toolFailures.push s!"events trace parse error: {e}"
        notes := notes.push s!"events trace parse error: {e}"
      | .ok trace =>
        eventsParseOk := true
        -- Gap 5 + Gap 1: Multi-op inter-dispatch ordering & alias-race verification (Metal 3 & Metal 4)
        let mut allImagesChecked := false
        let mut noUnresolvedSuspect := true
        let mut dispatchRaceCount : Nat := 0
        if trace.ops.length ≥ 1 then
          let imgNotesRef ← IO.mkRef (#[] : Array String)
          let imgsRes : Except String (Array (AIRLean.Rec.Image × AIRLean.Rec.ImageRead)) ←
            try pure (.ok (← AIRLean.Rec.readImages recPath imgNotesRef))
            catch e => pure (.error (toString e))
          for inote in ← imgNotesRef.get do notes := notes.push inote
          match imgsRes with
          | .error e =>
            notes := notes.push s!"inter-dispatch ordering skipped: {e}"
          | .ok images =>
            if !images.isEmpty then
              allImagesChecked := true
              let traceOpByN : Std.HashMap Nat AIRLean.Hazard.TraceExtract.TraceOp :=
                trace.ops.foldl (fun m op => m.insert op.n op) {}
              let mut accessCache : Std.HashMap AIRLean.HazardBindRead.Key (Std.HashMap String AIRLean.HazardConflict.Side × Option String) := {}
              let getOpSideIO (pid epoch : Nat) (opRow : AIRLean.Rec.OpRow) (uid : Nat)
                  (accCache : Std.HashMap AIRLean.HazardBindRead.Key (Std.HashMap String AIRLean.HazardConflict.Side × Option String)) :
                  IO (Option AIRLean.HazardConflict.Side × Std.HashMap AIRLean.HazardBindRead.Key (Std.HashMap String AIRLean.HazardConflict.Side × Option String)) := do
                if !opRow.dispatch then
                  match traceOpByN[opRow.n]? with
                  | some top => pure (blitSideOf top uid, accCache)
                  | none => pure (none, accCache)
                else
                  match opRow.seq, opRow.bid? uid with
                  | some q, some bidJ =>
                    let bid := match bidJ with | .str s => s | .num n => toString n | _ => ""
                    let key := (pid, epoch, q)
                    let lookupKey := if dispByKey.contains key then key else (0, 0, q)
                    match accCache[lookupKey]? with
                    | some (sideMap, err?) =>
                      match sideMap[bid]? with
                      | some s => pure (some s, accCache)
                      | none =>
                        let e := err?.getD s!"buffer {bid} not present in access-analysis allocs"
                        pure (some { complete := false, error := e }, accCache)
                    | none =>
                      if opts.quick && accCache.size ≥ 16 then
                        let errS := "--quick cap (16 unique dispatches) reached for on-demand hazard access analysis"
                        pure (some { complete := false, error := errS }, accCache)
                      else
                      match dispByKey[lookupKey]?, recOpt? with
                      | some (rJson, dRaw, some cached, tTgs, _), some rec =>
                        let (dMat, matErrs) ← materializeDispatch rec dRaw
                        if !matErrs.isEmpty then
                          let errS := String.intercalate "; " matErrs
                          let acc' := accCache.insert lookupKey ({}, some errS)
                          pure (some { complete := false, error := errS }, acc')
                        else
                          let (sideMap, err?) ← computeDispatchAccessSidesIO runTmpDir rJson dMat cached tTgs opts
                            nax naxCoopVerified naxConvVerified rcp? (some evalCache)
                          let acc' := accCache.insert lookupKey (sideMap, err?)
                          match sideMap[bid]? with
                          | some s => pure (some s, acc')
                          | none =>
                            let e := err?.getD s!"buffer {bid} not present in access-analysis allocs"
                            pure (some { complete := false, error := e }, acc')
                      | _, _ => pure (none, accCache)
                  | _, _ => pure (none, accCache)
              let pairCap := 4096
              let pairBudget := 200000
              for ((pid, epoch), im) in images do
                if !im.lost.isEmpty then
                  allImagesChecked := false
                  notes := notes.push s!"inter-dispatch ordering incomplete for pid {pid} epoch {epoch}: lost event runs"
                  continue
                let ops := AIRLean.HazardBindRead.opsOfAcc im.acc
                let linesImg := AIRLean.HazardBindRead.imageLines lineByKey pid epoch
                let airsImg : Std.HashMap AIRLean.HazardBindRead.Key (Option AIRLean.HazardBind.Air) :=
                  if airInfoByKey.toList.any (·.1.1 != 0) then airInfoByKey
                  else airInfoByKey.fold (init := {}) fun acc (_, _, s) a => acc.insert (pid, epoch, s) a
                let icbOpNs : List Nat := im.acc.opRows.toList.filterMap fun op =>
                  match op.dispatch, op.seq with
                  | true, some s => if icbKeys.contains (pid, epoch, s) || icbKeys.contains (0, 0, s) then some op.n else none
                  | _, _ => none
                let tj := im.acc.json
                let baseReq := Json.mkObj [("trace", tj), ("pairs", Json.mkObj [])]
                let (filledReq, _, _) := AIRLean.HazardBindRead.fill baseReq ops linesImg airsImg pid epoch
                let filledTrace := jGet filledReq "trace"
                let cxJson := Json.mkObj ((["blits", "mtl4", "efault", "opaque"].map fun k => (k, tj.getObjValD k)) ++
                  [("icb", toJson icbOpNs)])
                let parsedRes : Except String _ := do
                  let (tOrd, mw) ← AIRLean.Hazard.TraceParse.parseTrace filledTrace
                  let branges ← AIRLean.Hazard.TraceParse.bufRangesOf filledTrace
                  let cx ← AIRLean.Hazard.TraceParse.ctxOf cxJson
                  let modes ← AIRLean.Hazard.TraceParse.qrows (jGet filledReq "pairs") "modes" fun r =>
                    do pure ((← AIRLean.Rec.natAt r 0, ← AIRLean.Rec.natAt r 1), ← AIRLean.Rec.natAt r 2)
                  let fws ← AIRLean.Hazard.TraceParse.qrows filledReq "fence_ops" fun r =>
                    do pure (← AIRLean.Rec.natAt r 0, ← AIRLean.Rec.natAt r 1)
                  pure (tOrd, mw, branges, cx, ({ mode := Std.HashMap.ofList modes, fword := Std.HashMap.ofList fws } : AIRLean.HazardPairs.Obs))
                match parsedRes with
                | .error e =>
                  allImagesChecked := false
                  notes := notes.push s!"inter-dispatch trace parse failed for pid {pid} epoch {epoch}: {e}"
                | .ok (tOrd, mw, branges, cx, obs) =>
                  let kCtx := AIRLean.HazardPairs.ctx tOrd mw pairCap pairBudget
                  let st := AIRLean.HazardPairs.pairsWith kCtx obs
                  let (aps, apsTruncated) := AIRLean.HeapAlias.aliasPairsChecked tOrd mw obs branges pairCap pairBudget
                  let multiOpMetaOk :=
                    tOrd.ops.length ≤ 1 ||
                    (tOrd.ops.all (fun o => im.acc.encs.contains o.enc && im.acc.cbs.contains o.cb) &&
                     im.acc.opRows.all (fun o => !o.dispatch || o.seq.any (fun q => linesImg.contains (pid, epoch, q))))
                  if !kCtx.ok || !multiOpMetaOk || st.n > pairCap || st.spent ≥ pairBudget || apsTruncated then
                    allImagesChecked := false
                  let byN : Std.HashMap Nat AIRLean.CmdOrder.Op := Std.HashMap.ofList (tOrd.ops.map fun o => (o.n, o))
                  let opRowByN : Std.HashMap Nat AIRLean.Rec.OpRow := Std.HashMap.ofList (im.acc.opRows.toList.map fun o => (o.n, o))
                  let lookupMeta (opRow : AIRLean.Rec.OpRow) : String × String :=
                    match opRow.seq with
                    | some q =>
                      match dispByKey[(pid, epoch, q)]? <|> dispByKey[(0, 0, q)]? with
                      | some (_, dRaw, _, _, ct) => (dRaw.kernel, ct)
                      | none => ((kernelBySeq.lookup q).getD "", (codeTagBySeq.lookup q).getD "")
                    | none => (if opRow.dispatch then "" else "blit", "")
                  for (na, nb, u, vRes) in st.out.reverse do
                    match vRes, byN[na]?, byN[nb]?, opRowByN[na]?, opRowByN[nb]? with
                    | .error _, _, _, _, _ => allImagesChecked := false
                    | .ok .ordered, _, _, _, _ => pure ()
                    | .ok _, some oa, some ob, some ra, some rb =>
                      let (sA?, acc1) ← getOpSideIO pid epoch ra u accessCache
                      let (sB?, acc2) ← getOpSideIO pid epoch rb u acc1
                      accessCache := acc2
                      match AIRLean.HazardConflict.conflict sA? sB? true with
                      | .inl _ => noUnresolvedSuspect := false
                      | .inr cv =>
                        if cv.tier != .none then
                          let ws : List AIRLean.HazardRules.Byte :=
                            match AIRLean.HazardConflict.known? sA?, AIRLean.HazardConflict.known? sB? with
                            | some sa, some sb => cv.wit.map fun (_, i) => AIRLean.HazardConflict.byteAt sa sb i
                            | _, _ => []
                          match AIRLean.HazardRules.raceTier tOrd kCtx.ix kCtx.gt kCtx.gf cx ws oa ob u with
                          | .error _ => allImagesChecked := false
                          | .ok (v, rel, tier) =>
                            if tier != .none then
                              if tier == .suspect then noUnresolvedSuspect := false
                              let (kA, ctA) := lookupMeta ra
                              let (kB, ctB) := lookupMeta rb
                              let (pf, s?) := dispatchRaceToFindingWithSeal tier rel v cv na nb ra.seq rb.seq kA kB u ctA ctB
                                false none runNonce? (some s!"hazard:{pid}:{epoch}:{na}:{nb}:{u}")
                              rawFindings := rawFindings.push pf
                              if let some s := s? then emittedSeals := emittedSeals.push s
                              dispatchRaceCount := dispatchRaceCount + 1
                    | _, _, _, _, _ => allImagesChecked := false
                  for ap in aps do
                    match ap.verdict, byN[ap.na]?, byN[ap.nb]?, opRowByN[ap.na]?, opRowByN[ap.nb]? with
                    | .error _, _, _, _, _ => allImagesChecked := false
                    | .ok .ordered, _, _, _, _ => pure ()
                    | .ok _, some oa, some ob, some ra, some rb =>
                      let (sA0?, acc1) ← getOpSideIO pid epoch ra ap.ov.u1 accessCache
                      let (sB0?, acc2) ← getOpSideIO pid epoch rb ap.ov.u2 acc1
                      accessCache := acc2
                      let sA? := sA0?.map (sliceSide · ap.ov.offA ap.ov.span)
                      let sB? := sB0?.map (sliceSide · ap.ov.offB ap.ov.span)
                      match AIRLean.HazardConflict.conflict sA? sB? true with
                      | .inl _ => noUnresolvedSuspect := false
                      | .inr cv =>
                        if cv.tier != .none then
                          let ws : List AIRLean.HazardRules.Byte :=
                            match AIRLean.HazardConflict.known? sA?, AIRLean.HazardConflict.known? sB? with
                            | some sa, some sb => cv.wit.map fun (_, i) => AIRLean.HazardConflict.byteAt sa sb i
                            | _, _ => []
                          match AIRLean.HeapAlias.aliasRaceTier tOrd kCtx.ix kCtx.gt kCtx.gf cx ap.ov ws oa ob with
                          | .error _ => allImagesChecked := false
                          | .ok (v, rel, tier) =>
                            if tier != .none then
                              if tier == .suspect then noUnresolvedSuspect := false
                              let (kA, ctA) := lookupMeta ra
                              let (kB, ctB) := lookupMeta rb
                              let (pf, s?) := dispatchRaceToFindingWithSeal tier rel v cv ap.na ap.nb ra.seq rb.seq kA kB ap.ov.u1 ctA ctB
                                true (some ap.ov.heapUid) runNonce? (some s!"hazard-alias:{pid}:{epoch}:{ap.na}:{ap.nb}:{ap.ov.u1}:{ap.ov.u2}")
                              rawFindings := rawFindings.push pf
                              if let some s := s? then emittedSeals := emittedSeals.push s
                              dispatchRaceCount := dispatchRaceCount + 1
                    | _, _, _, _, _ => allImagesChecked := false
        orderingChecked := trace.ops.length ≥ 1 && valRep.gaps.isEmpty && recGapsEmpty &&
          opts.shard.isNone && trace.opaquePasses.isEmpty && allImagesChecked && noUnresolvedSuspect
        if !orderingChecked then
          if trace.ops.isEmpty then
            notes := notes.push "inter-dispatch ordering incomplete: events trace contains 0 operations"
          else if !trace.opaquePasses.isEmpty then
            notes := notes.push s!"inter-dispatch ordering incomplete: {trace.opaquePasses.length} opaque pass(es) in events trace"
          else if !allImagesChecked then
            notes := notes.push "inter-dispatch ordering incomplete: some process image(s) or candidate pairs exceeded bounds or had missing events"
          else if !noUnresolvedSuspect then
            notes := notes.push "inter-dispatch ordering incomplete: unresolved SUSPECT candidate race(s) remain"
        let launchViols := AIRLean.Hazard.TraceExtract.extractLaunchViolations trace
        let gpuErrs := AIRLean.Hazard.TraceExtract.extractGpuErrors trace kernelBySeq
        let renderHazards := AIRLean.Hazard.TraceExtract.extractRenderPassHazards trace kernelBySeq
        let rtHazards := AIRLean.Hazard.TraceExtract.extractRaytraceHazards trace kernelBySeq
        let remObs := AIRLean.Hazard.TraceExtract.extractRemanence trace
        let ringObs := AIRLean.Hazard.TraceExtract.extractFrameRing trace trace.frameSlots
        let assumptions := AIRLean.Hazard.TraceExtract.buildHazardAssumptions trace
        let resolveCodeTag (seq? : Option Nat) : String :=
          match seq? with
          | some s => (codeTagBySeq.lookup s).getD ""
          | none => ""
        for v in launchViols do
          let key := (v.seq, v.opN, v.rule)
          if !seenLaunchViols.contains key then
            seenLaunchViols := seenLaunchViols.insert key
            let (pf, s?) := launchViolationToFindingWithSeal v runNonce? (some s!"hazard:{v.seq}:{v.rule}")
            rawFindings := rawFindings.push pf
            if let some s := s? then emittedSeals := emittedSeals.push s
        for ge in gpuErrs do
          let (pf, s?) := gpuErrorToFindingWithSeal ge runNonce? (some s!"gpu-error:{ge.classification.cb}")
          rawFindings := rawFindings.push pf
          if let some s := s? then emittedSeals := emittedSeals.push s
        for rh in renderHazards do
          let (pf, s?) := renderFindingToFindingWithSeal rh (resolveCodeTag rh.seq) runNonce? (some s!"render:{rh.cb}:{rh.enc}:{rh.rule}:{rh.resourceUid}")
          rawFindings := rawFindings.push pf
          if let some s := s? then emittedSeals := emittedSeals.push s
        for rth in rtHazards do
          let (pf, s?) := rtFindingToFindingWithSeal rth (resolveCodeTag rth.seq) runNonce? (some s!"rt:{rth.cb}:{rth.enc}:{rth.opN}:{rth.rule}:{rth.resourceUid}")
          rawFindings := rawFindings.push pf
          if let some s := s? then emittedSeals := emittedSeals.push s
        hazardSummary? := some (Json.mkObj [
          ("launch_violations", .num launchViols.length), ("gpu_errors", .num gpuErrs.length),
          ("dispatch_races", .num dispatchRaceCount),
          ("render_pass_hazards", .num renderHazards.length), ("raytrace_hazards", .num rtHazards.length),
          ("remanence_obligations", .num remObs.length), ("frame_ring_obligations", .num ringObs.length),
          ("ordering_checked", .bool orderingChecked),
          ("has_guard_efault", .bool assumptions.hasGuardEfault),
          ("assumptions", AIRLean.Hazard.TraceExtract.hazardAssumptionsToJson assumptions)
        ])
  let hasGuardEfault := hazardSummary?.any fun hs => jBool hs "has_guard_efault" false
  let rawFindingsAssump :=
    if hasGuardEfault then rawFindings.map propagateViolatedAObs else rawFindings
  let (gatedFindings, gateNotes) ←
    gateAndSealFindings opts.preview activeProfile? macosVer emittedSeals.toList rawFindingsAssump.toList
  logVerifiedSealsIO gatedFindings emittedSeals.toList
  notes := notes ++ gateNotes.toArray
  let claims := AIRLean.Coverage.claims opts.sem covFacts.toList
  let coverage := PipelineCoverage.ofClaims claims
  if coverage.launches == 0 && !opts.allowEmpty then
    untrusted := untrusted.push "no launches analysed"
  else if coverage.launches > 0 && opts.sem && claims.nothing then
    untrusted := untrusted.push "no launches analysed"
  if let some (num, den) := opts.requireCoverage then
    if AIRLean.Coverage.below coverage.full coverage.launches num den then
      untrusted := untrusted.push s!"coverage {coverage.full}/{coverage.launches} below required {num}/{den}"
  let (finalFindings, groups) := finalizeFindings opts.suppressions gatedFindings
  let hasHazardSuspect := finalFindings.any fun f =>
    !f.suppressed && f.source == "hazard" && f.tier == .suspect
  let hasHazardStrong := finalFindings.any fun f =>
    !f.suppressed && f.source == "hazard" && (f.tier == .definite || f.tier == .confirmed)
  if hasHazardSuspect && !hasHazardStrong then
    if orderingChecked then
      notes := notes.push "inter-dispatch ordering incomplete: hazard finding(s) capped to SUSPECT (pass GPU or --target-profile)"
    orderingChecked := false
    hazardSummary? := hazardSummary?.map fun hs =>
      match hs with
      | .obj _ => hs.setObjVal! "ordering_checked" (.bool false)
      | other => other
  let hasActiveFor (srcPred : String → Bool) : Bool :=
    finalFindings.any fun f => srcPred f.source && findingFailsGate opts.failOn f
  let covIncomplete := coverage.sampled > 0 || coverage.timeLimited > 0 ||
    !coverage.notAnalysed.isEmpty || coverage.full + coverage.represented < coverage.launches
  let checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {
    stageA := decideReplayStageStatus effectiveGpu
      (hasActiveFor fun s => s == "gpu" || s == "gpu-validation" || s == "gpu-nondeterminism")
      stageAReplayed stageATotal stageAErrors,
    stageB := decideEvalStageStatus opts.sem (hasActiveFor (fun s => s == "sem" || s == "lint"))
      (coverage.launches > 0 && !claims.nothing) covIncomplete,
    stageC := decideReplayStageStatus opts.symbolic (hasActiveFor (· == "symb"))
      stageCRan stageCTotal stageCErrors,
    stageD := decideReplayStageStatus effectiveDiffexec
      (hasActiveFor (· == "diffexec")) stageDCompared stageDTotal stageDErrors,
    interDispatch := decideInterDispatchStatus (!opts.noHazard)
      (hasActiveFor (fun s => s == "launch" || s == "hazard" || s == "hazard-launch" ||
        s == "hazard-gpu-error" || s == "hazard-render" || s == "hazard-rt"))
      hasEvents eventsParseOk orderingChecked
  }
  let gpuReplaySummary? : Option Json :=
    if !effectiveGpu && !effectiveDiffexec then none
    else some (Json.mkObj [
      ("device", .str gpuDeviceName), ("gpu_family", .str gpuFamilyName),
      ("replayed", .num stageAReplayed), ("total", .num stageATotal),
      ("errors", .num stageAErrors), ("shader_validation_hits", .num stageAValHits),
      ("diffexec_compared", .num stageDCompared), ("diffexec_errors", .num stageDErrors)
    ])
  if opts.strictComplete then
    for lbl in incompleteStageLabels checks do untrusted := untrusted.push s!"strict-complete: {lbl}"
  let toolFailuresL := toolFailures.toList
  let untrustedL := untrusted.toList
  pure (.ok {
    recording := recPath,
    status := decidePipelineStatus finalFindings opts.failOn toolFailuresL untrustedL,
    exitCode := decidePipelineExit finalFindings opts.failOn toolFailuresL untrustedL,
    findings := finalFindings, groups, coverage, notAnalysedEntries := notAnalysedEntries.toList,
    toolFailures := toolFailuresL,
    untrusted := untrustedL, notes := notes.toList,
    recordingInfo := some recInfo.toJson, hazardSummary := hazardSummary?,
    gpuReplay := gpuReplaySummary?, checks, shard? := opts.shard
  })

/-- Direct in-process Lean 4 recording analysis pipeline. -/
def analyzeRecordingIO (recPath : String) (opts : PipelineOpts := {}) :
    IO (Except String PipelineResult) := do
  let runTmpDir ← IO.FS.createTempDir
  try analyzeRecordingCoreIO recPath opts runTmpDir
  finally try IO.FS.removeDirAll runTmpDir catch _ => pure ()

end AIRLean.Native.Pipeline
