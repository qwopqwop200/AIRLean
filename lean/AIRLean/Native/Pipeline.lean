import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.StopReasons
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Info
import AIRLean.Rec.Recording
import AIRLean.Rec.Case
import AIRLean.Rec.FinderCase
import AIRLean.Rec.Sha256
import AIRLean.Hazard.TraceExtract
import AIRLean.Hazard.RenderPassCheckDefs
import AIRLean.Hazard.RaytraceCheckDefs
import AIRLean.Sem.EvalDriver
import AIRLean.Sem.QuadUniformDefs
import AIRLean.Sem.MeshCheckDefs
import AIRLean.Coverage.Rules
import AIRLean.Engine.ShardMerge
import AIRLean.Engine.FindingsCore
import AIRLean.Engine.Sampling
import AIRLean.Report.Formats
import AIRLean.IR.Parse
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
  workers : Nat := 4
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
    ("airlean_version", .str "2.1.0"),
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

/-- Run Stage B directly in-process via `LeanEval.run` (zero subprocess, zero JSON-RPC). -/
def runStageBOnCaseDir (caseDir : System.FilePath) : IO (Except String Json) :=
  runStageOnCaseDir (LeanEval.run caseDir false none none)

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

/-- Independently verify Stage B `LeanEval.run` findings with `AIRLean.Check.Replay.replay`
    (`airlean-check`). Only findings confirmed by independent witness replay receive an
    `airlean-check` seal (logged post-gate via `logVerifiedSealsIO`). -/
def verifyStageBFindingsWithAirCheck (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch)
    (rawLine : Json) (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record × List String) := do
  let rawItems := jArr evalJson "findings"
  if rawItems.isEmpty then
    return (parseEvalFindings evalJson defaultKernel seq? "sem" codeTag d.origin nonce? dispatchKey?, [], [])
  let mut fs : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  for fj in rawItems do
    let pf := parseOneEvalFinding defaultKernel seq? "sem" codeTag fj d.origin nonce? dispatchKey?
    fs := fs.push pf
    if pf.tier == .definite then
      let (ok, why) := replayStageBWitness mod d rawLine bytesOf fj {} ftz? nax naxCoopVerified naxConvVerified
      if ok then
        let optLine := if pf.line > 0 then some pf.line else none
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "airlean-check", source := "sem", kind := pf.kind,
          tier := AIRLean.Verdict.Seal.DEFINITE, kernel := pf.kernel,
          line := optLine, rule := pf.rule, nonce := nonce?, dispatchKey := dispatchKey?
        }
        seals := seals.push srec
      else
        notes := notes.push s!"{pf.kernel} line {pf.line} ({pf.kind}): airlean-check did not confirm ({why})"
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
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) :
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
        allocs := allocs.push (mkAllocJson allocId idx (ka.addressSpace.getD 1) sz "buffer" fname)
        bindings := bindings.push (mkBindingJson idx allocId 0 "buffer")
        dispBufs := dispBufs.push (Json.mkObj [
          ("index", .num idx), ("length", .num sz), ("offset", .num 0),
          ("buffer_id", .str s!"synth_b{idx}"), ("alloc_length", .num sz),
          ("data_valid", .bool true)])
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
            allocs := allocs.push (Json.mkObj [
              ("id", .num allocId), ("name", .str s!"resource {bid}"), ("kind", .str "buffer"),
              ("space", .num 1), ("size", .num sz), ("file", .str fname),
              ("generated", .arr #[]), ("stale", .arr #[]), ("resource", .bool true)])
            let resIdx := dispResources.size
            dispResources := dispResources.push (Json.mkObj [
              ("index", .num (-1 : Int)), ("length", .num sz), ("offset", .num 0),
              ("buffer_id", .str bid), ("alloc_length", .num sz),
              ("data_valid", .bool true), ("resident", .str "texture")])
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

private def materializeSrc (rec : AIRLean.Rec.Recording) :
    Option AIRLean.Rec.Src → IO (Except String (Option AIRLean.Rec.Src))
  | none => pure (.ok none)
  | some (.bytes bs) => pure (.ok (some (.bytes bs)))
  | some src => do
    try pure (.ok (some (.bytes (← rec.bytes src))))
    catch e => pure (.error s!"snapshot read failed: {e}")

private def materializeBinding (rec : AIRLean.Rec.Recording) (b : AIRLean.Rec.Binding) :
    IO (AIRLean.Rec.Binding × List String) := do
  let mut errs : List String := []
  let (data', dataOk) ← match ← materializeSrc rec b.data with
    | .ok v => pure (v, true)
    | .error e => errs := errs ++ [s!"buffer({b.index}) data: {e}"]; pure (none, false)
  let (before', beforeOk) ← match ← materializeSrc rec b.before with
    | .ok v => pure (v, true)
    | .error e => errs := errs ++ [s!"buffer({b.index}) before: {e}"]; pure (none, false)
  pure ({ b with data := data', before := before', valid := b.valid && dataOk && beforeOk }, errs)

private def materializeDispatch (rec : AIRLean.Rec.Recording) (d : AIRLean.Rec.Dispatch) :
    IO (AIRLean.Rec.Dispatch × List String) := do
  let mut bufs : Array AIRLean.Rec.Binding := #[]
  let mut ress : Array AIRLean.Rec.Binding := #[]
  let mut errs : List String := []
  for b in d.buffers do
    let (bm, es) ← materializeBinding rec b
    bufs := bufs.push bm; errs := errs ++ es
  for r in d.resources do
    let (rm, es) ← materializeBinding rec r
    ress := ress.push rm; errs := errs ++ es
  pure ({ d with buffers := bufs, resources := ress }, errs)

private def stripObjKeys (j : Json) (keys : List String) : Json :=
  match j with
  | .obj kv => .obj (keys.foldl (fun m k => m.erase k) kv)
  | other => other

/-- Build a faithful Stage B/C case directory from a pre-materialized dispatch using
    `AIRLean.Rec.Case.setup` and `AIRLean.Rec.FinderCase.finderOf`, preserving `function_constants`,
    `threadgroup_memory`, `pointer_fixups`, `data_before`, `extent`, `logical_length`, `textures`,
    and buffer views. Also writes `dispatch.json` + `launch.json` + materialized snapshot files. -/
private def buildRecordedCaseDir (rawJson : Json) (dMat : AIRLean.Rec.Dispatch)
    (workDir llPath : String) (opts : PipelineOpts)
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) :
    IO (Except String (System.FilePath × AIRLean.IR.Module)) := do
  try
    let (dir, mod) ← match ← prepareCaseAir workDir llPath with
      | .ok p => pure p | .error e => return .error e
    let bufsMat := dMat.buffers
    let resMat := dMat.resources
    let (gx, gy, gz) := parseDim3List dMat.grid.toList (1, 1, 1)
    let (tx, ty, tz) := parseDim3List dMat.tpt.toList (1, 1, 1)
    let sampleGrid := if dMat.dispatchKind == "threadgroups" then (gx * tx, gy * ty, gz * tz) else (gx, gy, gz)
    let sampled := AIRLean.Engine.Sampling.sampleTgs
      { x := sampleGrid.1, y := sampleGrid.2.1, z := sampleGrid.2.2 } { x := tx, y := ty, z := tz } opts.maxTgs
    let tgJson : Array Json := sampled.toArray.map fun dim => Json.arr #[.num dim.x, .num dim.y, .num dim.z]
    let optsObj := mkCaseOptionsJson mod nax naxCoopVerified naxConvVerified
    let runJson := Json.mkObj [
      ("air", .str "kernel.ll"),
      ("threadgroups", .arr tgJson),
      ("seed", .num opts.seed),
      ("max_steps_per_thread", .num opts.maxStepsPerThread),
      ("options", optsObj),
      ("max_buffer_bytes", .num (1 <<< 30)),
      ("sparse_from", .num AIRLean.Rec.Case.sparseFrom)
    ]
    match AIRLean.Rec.Case.setup mod dMat.kernel dMat rawJson (Int.ofNat opts.seed) (1 <<< 30) (sparse := true) with
    | .error why => pure (.error s!"unsupported: {why}")
    | .ok setup =>
      match AIRLean.Rec.FinderCase.finderOf mod dMat.kernel dMat rawJson setup runJson false with
      | .error why => pure (.error s!"unsupported: {why}")
      | .ok (caseJson, files, setupInfo) =>
        let tgThreads := if sampled.length >= 2 then 4 else 1
        let mergedOpts := match jGet caseJson "options" with
          | .obj kv =>
            let m := kv.insert "ftz" (.bool (mod.compileOptions.contains "air.compile.denorms_disable"))
            let m := m.insert "nax" (.bool nax)
            let m := m.insert "nax_coop_verified" (.bool (nax && naxCoopVerified))
            Json.obj (m.insert "nax_conv2d_verified" (.bool (nax && naxConvVerified)))
          | _ => optsObj
        let caseFinal := ((caseJson.setObjVal! "findings_only" (.bool true)).setObjVal!
          "tg_threads" (.num tgThreads)).setObjVal! "options" mergedOpts
        for (fname, bytes) in files do IO.FS.writeBinFile (dir / fname) bytes
        IO.FS.writeFile (dir / "case.json") caseFinal.compress
        IO.FS.writeFile (dir / "setup.json") setupInfo.compress
        let mut snapshots : Array Json := #[]
        for (b, i) in bufsMat.toList.zipIdx do
          if let some (.bytes bs) := b.data then
            let fn := s!"snap_b{i}_d.bin"
            IO.FS.writeBinFile (dir / fn) bs
            snapshots := snapshots.push (Json.arr #[.str "buffers", .num i, .str "data", .str fn])
          if let some (.bytes bs) := b.before then
            let fn := s!"snap_b{i}_p.bin"
            IO.FS.writeBinFile (dir / fn) bs
            snapshots := snapshots.push (Json.arr #[.str "buffers", .num i, .str "data_before", .str fn])
        for (r, i) in resMat.toList.zipIdx do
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
        let launchJson := Json.mkObj [
          ("air", .str "kernel.ll"), ("kernel", .str dMat.kernel), ("dispatch", .str "dispatch.json"),
          ("snapshots", .arr snapshots), ("threadgroups", .arr tgJson), ("seed", .num opts.seed),
          ("max_steps_per_thread", .num opts.maxStepsPerThread),
          ("options", optsObj),
          ("max_buffer_bytes", .num (1 <<< 30)), ("sparse_from", .num AIRLean.Rec.Case.sparseFrom),
          ("case", Json.mkObj [("findings_only", .bool true), ("tg_threads", .num tgThreads)])]
        IO.FS.writeFile (dir / "launch.json") launchJson.compress
        pure (.ok (dir, mod))
  catch e => pure (.error s!"failed to materialize recorded case: {e}")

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

/-- Structured outcome of a real Stage A GPU replay (`airlean-metal-host --replay`). -/
structure StageAReplayOutcome where
  replayed : Bool := false
  ok : Bool := false
  device : String := ""
  gpuFamily : String := ""
  validationHits : Nat := 0
  nondetHit : Bool := false
  error? : Option String := none
  findings : List PipelineFinding := []
  seals : List AIRLean.Verdict.Seal.Record := []
  gpuDumps : Array (List (Nat × ByteArray)) := #[]
  deriving Inhabited

/-- Execute a real Metal GPU replay via `airlean-metal-host --replay` with shader validation,
    optional repeat nondeterminism checking, and optional output buffer dumping for Stage D.
    Seals are returned in memory and logged post-gate via `logVerifiedSealsIO`. -/
def runStageAReplayIO (spec : AIRLean.Native.MetalHost.ReplaySpec)
    (exactInputs : Bool) (atomics? : Option Bool := none) (hasFixups : Bool := false)
    (seq? : Option Nat := none) (codeTag : String := "")
    (repeats : Nat := 1) (dumpBaseDir? : Option String := none)
    (hostBin? : Option String := none)
    (nonce? : Option String := none) (dispatchKey? : Option String := none) : IO StageAReplayOutcome := do
  let apple := isAppleCodeTag codeTag
  let extraCands := [System.FilePath.mk ".build/airlean-metal-host"]
  let valSpec : AIRLean.Native.MetalHost.ReplaySpec := { spec with shaderValidation := true, repeats := 1 }
  match ← AIRLean.Native.MetalHost.runReplay valSpec hostBin? extraCands with
  | .error e =>
    pure { replayed := false, ok := false, error? := some e }
  | .ok valRes =>
    let diags := AIRLean.Native.MetalHost.parseShaderValidationDiagnostics valRes.shaderValidationStderr
    let reports := AIRLean.Verdict.parseValidation diags
    let rawJoined := String.intercalate "\n" diags
    let mut fs : Array PipelineFinding := #[]
    let mut ss : Array AIRLean.Verdict.Seal.Record := #[]
    for rep in reports do
      let kind := AIRLean.Verdict.findingKind rep.op
      let mayFormPtrs : Option Bool := if hasFixups then some true else none
      let tierStr := AIRLean.Verdict.validationTier exactInputs false true mayFormPtrs spec.kernel rep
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
        ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
        ++ (if apple then [("apple_code", .bool true)] else []))
      let pf : PipelineFinding := ({
        tier, kind, kernel := spec.kernel, rule := kind, line := 0,
        message := msg, source := "gpu-validation", seq := seq?, details := det,
        nonce := nonce?, dispatchKey := dispatchKey? : PipelineFinding
      }).withFingerprint
      fs := fs.push pf
      if tier == .confirmed then
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "verdictcheck", source := "gpu-validation", kind,
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := spec.kernel,
          nonce := nonce?, dispatchKey := dispatchKey?
        }
        ss := ss.push srec
    let valErr? : Option String :=
      if valRes.ok || !reports.isEmpty then none
      else valRes.error <|> some s!"GPU replay status: {valRes.status}"
    let valOkHonest := valRes.ok || (!reports.isEmpty && exactInputs)
    let nPlain := max (if dumpBaseDir?.isSome then 1 else 0) (if repeats >= 2 then repeats else 0)
    let mut plainOk := true
    let mut runDigests : Array (List (Nat × String)) := #[]
    let mut gpuDumps : Array (List (Nat × ByteArray)) := #[]
    let mut plainErr? : Option String := none
    for rIdx in [0:nPlain] do
      let bufsWithDump := match dumpBaseDir? with
        | none => spec.buffers
        | some baseDir => spec.buffers.map fun b =>
          { b with dumpPath := some s!"{baseDir}/gpu_r{rIdx}_b{b.index}.bin" }
      let pSpec : AIRLean.Native.MetalHost.ReplaySpec :=
        { spec with shaderValidation := false, repeats := 1, buffers := bufsWithDump }
      match ← AIRLean.Native.MetalHost.runReplay pSpec hostBin? extraCands with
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
      replayed := true,
      ok := valErr?.isNone && valOkHonest && (nPlain == 0 || plainOk),
      device := valRes.device, gpuFamily := valRes.gpuFamily,
      validationHits := reports.length, nondetHit,
      error? := valErr? <|> plainErr?,
      findings := fs.toList, seals := ss.toList, gpuDumps
    }

/-- Pure predicate: whether every bound buffer and pointer fixup of recorded dispatch `d` can be
    replayed faithfully on the GPU without missing snapshots, missing `data_before` bytes before
    a nonzero offset, unsnapshotted tail bytes, aliased buffer views, `logical_length`, nil buffers,
    resources, negative bytes args, bytes attribute strides, function tables, indirect args,
    unsupported origins, or unresolved pointer fixups. -/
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
  let boundIds : List String := d.buffers.toList.filterMap fun b =>
    if b.index < 0 || b.bufferId.isEmpty then none else some b.bufferId
  let noAliases := boundIds.eraseDups.length == boundIds.length
  let dispatchOk := d.nilBuffers.isEmpty && d.tables.isNone && d.indirectArgs.isNone &&
    d.resources.isEmpty && d.bytesArgs.toList.all (·.1 ≥ 0) &&
    d.bytesArgStrides.toList.all (·.isNone) && !d.origin.contains "unsupported"
  let fixupsOk := d.fixups.toList.all fun
    | none => false
    | some fx => !fx.inResource && fx.index ≥ 0 && fx.offset ≥ 0 && fx.targetOffset ≥ 0 &&
        boundIds.contains fx.target
  bufsOk && noAliases && dispatchOk && fixupsOk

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

/-- Materialize a `MetalHost.ReplaySpec` from a pre-materialized dispatch (no shared `Recording`
    state, safe to call concurrently from `IO.asTask`). -/
def buildRecordedReplaySpecMat (rawJson : Json) (dMat : AIRLean.Rec.Dispatch) (replayDir : String)
    (recPath? : Option String := none) (untrusted : Bool := false) :
    IO (Except String (AIRLean.Native.MetalHost.ReplaySpec × Bool × Bool)) := do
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
  let dir : System.FilePath := replayDir
  IO.FS.createDirAll dir
  let mut bufs : Array AIRLean.Native.MetalHost.ReplayBufferSpec := #[]
  let mut idToIdx : Std.HashMap String Nat := {}
  let mut readOk := true
  let mut hasAlias := false
  for b in dMat.buffers do
    if b.index < 0 then readOk := false; continue
    let idx := b.index.toNat
    if !b.bufferId.isEmpty then
      if idToIdx.contains b.bufferId then hasAlias := true
      else idToIdx := idToIdx.insert b.bufferId idx
    let (rawBytes, gotData) := match b.data with
      | some (.bytes bs) => (bs, true)
      | _ => (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
    if !gotData || !b.valid || rawBytes.size < b.length || b.logicalLength.isSome ||
        !b.allocLength.all (· ≤ b.offset + rawBytes.size) then
      readOk := false
    let len := if b.length > 0 then b.length else rawBytes.size
    let padded := if rawBytes.size < len then rawBytes ++ ByteArray.mk (Array.replicate (len - rawBytes.size) 0) else rawBytes
    let fpath := (dir / s!"in_b{idx}.bin").toString
    IO.FS.writeBinFile fpath padded
    let beforeFile? ← if b.offset > 0 then
        match b.before with
        | some (.bytes bfBytes) =>
          if bfBytes.size < b.offset then readOk := false
          let bfPath := (dir / s!"before_b{idx}.bin").toString
          IO.FS.writeBinFile bfPath bfBytes
          pure (some bfPath)
        | _ => readOk := false; pure none
      else pure none
    bufs := bufs.push {
      index := idx, length := len, allocLength := b.allocLength,
      file := some fpath, beforeFile := beforeFile?, offset := b.offset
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
      if fx.inResource || fx.index < 0 || fx.offset < 0 || fx.targetOffset < 0 then
        fixupsResolved := false
      else match idToIdx[fx.target]? with
        | some tgtIdx =>
          fixupSpecs := fixupSpecs.push {
            holderKind := if fx.inBytes then "bytes" else "buffer",
            index := fx.index.toNat, offset := fx.offset.toNat,
            targetIndex := tgtIdx, targetOffset := fx.targetOffset.toNat
          }
        | none => fixupsResolved := false
  if !fixupsResolved then
    return .error "unresolved pointer fixups prevent safe GPU replay"
  let hasFixups := !dMat.fixups.isEmpty || !(jArr rawJson "pointer_fixups").isEmpty
  let (fcs, fcsOk) := AIRLean.Native.MetalHost.functionConstantsOfJsonMap (jGet rawJson "function_constants")
  let (tgMem, tgMemOk) := AIRLean.Native.MetalHost.tgMemOfJsonMap (jGet rawJson "threadgroup_memory")
  let (compileOpts?, optsOk) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap (jGet rawJson "compile_options")
  let (_, flagsOk) := compileOptionsToFlagsChecked compileOpts?
  let noTexOrSamp := (jArr rawJson "textures").isEmpty && (jArr rawJson "samplers").isEmpty
  let exactInputs := recordedReplayInputsExact dMat && readOk && !hasAlias && fcsOk && tgMemOk && optsOk && flagsOk && noTexOrSamp
  let grid := parseDim3List dMat.grid.toList (1, 1, 1)
  let tg := parseDim3List dMat.tpt.toList (1, 1, 1)
  pure (.ok ({
    metallib := lib?, source := src?, compileOptions := compileOpts?, kernel := dMat.kernel,
    dispatchKind := dMat.dispatchKind, grid, threadgroup := tg,
    buffers := bufs.toList, bytesArgs := bytesSpecs,
    pointerFixups := fixupSpecs.toList,
    threadgroupMemory := tgMem, functionConstants := fcs,
    repeats := 1, shaderValidation := true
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
    AIR reference interpreter (`LeanEval.run` with `"diffexec": {}` + `AIRLean.Verdict.StageD`).
    Returns `(findings, seals, incompleteReason?)`; callers must not mark Stage D `.passed` when
    `incompleteReason?` is `some _`. -/
def runStageDDiffExecIO (caseDir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel : String) (totalTgs : Nat) (gpuDumps : Array (List (Nat × ByteArray)))
    (fixupCount : Nat := 0) (seq? : Option Nat := none) (codeTag : String := "")
    (nonce? : Option String := none) (dispatchKey? : Option String := none)
    (exactInputs : Bool := true) :
    IO (Except String (List PipelineFinding × List AIRLean.Verdict.Seal.Record × Option String)) := do
  if gpuDumps.isEmpty then return .error "Stage D requires GPU output buffer dumps"
  try
    let caseTxt ← IO.FS.readFile (caseDir / "case.json")
    let caseJson ← match Json.parse caseTxt with
      | .ok j => pure j | .error e => return .error s!"Stage D case.json parse failed: {e}"
    let mut dispBufIds : Std.HashMap Nat String := {}
    let dispPath := caseDir / "dispatch.json"
    if ← dispPath.pathExists then
      let dispTxt ← IO.FS.readFile dispPath
      if let .ok dj := Json.parse dispTxt then
        for db in jArr dj "buffers" do
          if let (some bi, some bid) := (jNat? db "index", jStrNE? db "buffer_id") then
            dispBufIds := dispBufIds.insert bi bid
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
    | .ok dxJson =>
      if jStr dxJson "status" != "ok" then
        return .error s!"Stage D reference interpreter: {jStr dxJson "reason" (jStr dxJson "status" "failed")}"
      let mut viewsMap : Std.HashMap Nat AIRLean.Verdict.StageD.View := {}
      let mut bindings : List AIRLean.Verdict.StageD.Binding := []
      let mut indices : List Nat := []
      let mut seenBufIds : Std.HashSet String := {}
      let mut hasAliasedViews := false
      let mut hasApproxBytes := false
      for b in jArr dxCase "bindings" do
        if jStr b "kind" != "buffer" then continue
        let some bIdx := jNat? b "index" | continue
        let some allocId := jNat? b "alloc" | continue
        let off := jNat b "offset" 0
        let whole := jBool b "whole" true
        let sliceOff := if whole then off else 0
        let dataPath := caseDir / s!"dx{allocId}.data"
        let clsPath := caseDir / s!"dx{allocId}.cls"
        if (← dataPath.pathExists) && (← clsPath.pathExists) then
          let fullData ← IO.FS.readBinFile dataPath
          let fullCls ← IO.FS.readBinFile clsPath
          let rawLen := (jNat? b "length").getD 0
          let len := if rawLen > 0 then rawLen else fullData.size - min sliceOff fullData.size
          let hi := min fullData.size (sliceOff + len)
          let clsSlice := fullCls.extract sliceOff hi
          if clsSlice.data.any (· == 2) then hasApproxBytes := true
          let view : AIRLean.Verdict.StageD.View :=
            { data := fullData.extract sliceOff hi, cls := clsSlice }
          viewsMap := viewsMap.insert bIdx view
          let bid := dispBufIds.getD bIdx s!"alloc:{allocId}"
          if seenBufIds.contains bid then hasAliasedViews := true
          else seenBufIds := seenBufIds.insert bid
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
        rounded := jNat dxObj "rounded" 0, roundFailed := jBool dxObj "round_failed"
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

private structure DispatchWorkItem where
  factIdx : Nat
  rawJson : Json
  disp : AIRLean.Rec.Dispatch
  llRes? : Option (Except String String)
  workDir : String
  runDiffThis : Bool
  totalTgs : Nat
  dispOptsExact : Bool
  codeTagOverride? : Option String
  gpuRefused? : Option String
  fragLlRes? : Option (Except String String) := none
  fragCodeTag? : Option String := none

private def analyzeSingleDispatchIO (rawJson : Json) (dMat : AIRLean.Rec.Dispatch)
    (matErrs : List String)
    (llRes? : Option (Except String String)) (workDir : String) (opts : PipelineOpts)
    (gpuEnabled : Bool) (runDiffexec : Bool) (totalTgs : Nat) (allExact : Bool)
    (runNonce? : Option String) (nax : Bool) (naxCoopVerified : Bool) (naxConvVerified : Bool)
    (recPath? : Option String := none) (codeTagOverride? : Option String := none)
    (gpuRefused? : Option String := none)
    (fragLlRes? : Option (Except String String) := none)
    (fragCodeTag? : Option String := none) :
    IO DispatchRunOut := do
  let mut findings : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  let mut toolErrors : Array String := matErrs.toArray
  let mut caseDir? : Option (System.FilePath × AIRLean.IR.Module) := none
  let mut atomics? : Option Bool := none
  let mut stageCRan := false; let mut stageCErr := false
  let codeTag := codeTagOverride?.getD (match dMat.libraryPath with | some p => "lib:" ++ p | none => "")
  let dispKey? : Option String := some s!"{dMat.pid}:{dMat.epoch}:{dMat.seq}"
  let fixupCount := (jArr rawJson "pointer_fixups").length
  let rawHasZero (xs : Array Nat) : Bool := !xs.isEmpty && xs.any (· == 0)
  let isZeroLaunch := rawHasZero dMat.grid || rawHasZero dMat.tpt
  let renderObj := jGet rawJson "render"
  let isRenderStage := jStr rawJson "stage" == "render" || dMat.dispatchKind == "render"
  let fragKernel? : Option String :=
    jStrNE? (jGet renderObj "fragment_function") "kernel"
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
    | some (.ok llPath) =>
      match ← buildRecordedCaseDir rawJson dMat workDir llPath opts nax naxCoopVerified naxConvVerified with
      | .error e =>
        if !isZeroLaunch && (isRenderStage || fragKernel?.isSome) then
          match ← (try Except.ok <$> IO.FS.readBinFile llPath catch ioErr => pure (.error (toString ioErr))) with
          | .ok airBs =>
            if let .ok mod := AIRLean.IR.Parse.parseModule airBs then
              let (lintFs, lintSeals) ← lintModuleWithSealsIO mod (some dMat.kernel) (some dMat.seq) codeTag runNonce? dispKey? effTx effTy effTz extraQuad? (!hasObjectFn)
              findings := findings ++ lintFs.toArray
              seals := seals ++ lintSeals.toArray
          | .error ioErr => notes := notes.push s!"render lint read failed for {dMat.kernel}: {ioErr}"
        if e.startsWith "unsupported: " then pure ("case", (e.drop 13).toString, "", true, 0, false, allExact)
        else
          toolErrors := toolErrors.push s!"case build failed for {dMat.kernel}: {e}"
          pure ("case", "", e, true, 0, false, allExact)
      | .ok (caseDir, mod) =>
        caseDir? := some (caseDir, mod)
        atomics? := (AIRLean.Verdict.StageD.Code.ofModule mod dMat.kernel).atomics
        if !isZeroLaunch then
          let (lintFs, lintSeals) ← lintModuleWithSealsIO mod (some dMat.kernel) (some dMat.seq) codeTag runNonce? dispKey? effTx effTy effTz extraQuad? (!hasObjectFn)
          findings := findings ++ lintFs.toArray
          seals := seals ++ lintSeals.toArray
        let (howB, uB, erB, rtB, tlB, exB) ← if !opts.sem then pure ("", "", "", 0, false, allExact)
          else match ← runStageBOnCaseDir caseDir with
            | .error e =>
              toolErrors := toolErrors.push s!"Stage B error for {dMat.kernel}: {e}"
              pure ("stageb", "", e, 0, false, allExact)
            | .ok evJson =>
              let statusStr := jStr evJson "status"
              let bufsMat := dMat.buffers.toList
              let resMat := dMat.resources.toList
              let bytesOf (b : AIRLean.Rec.Binding) : AIRLean.Check.Replay.Bytes :=
                let matchBuf? := if b.index >= 0 then
                    bufsMat.find? fun x => x.index == b.index && x.bufferId == b.bufferId && x.offset == b.offset
                  else none
                let matchRes? := matchBuf? <|>
                  resMat.find? fun x => x.bufferId == b.bufferId && x.offset == b.offset && x.index == b.index
                match matchRes? with
                | some m =>
                  let bd := match m.data with | some (.bytes bs) => some bs | _ => none
                  let bb := match m.before with | some (.bytes bs) => some bs | _ => none
                  { data := bd, before := bb, exact := m.valid }
                | none => { data := none, before := none, exact := b.valid }
              let (stageBFindings, stageBSeals, checkNotes) ←
                verifyStageBFindingsWithAirCheck mod dMat rawJson bytesOf evJson dMat.kernel (some dMat.seq) codeTag
                  runNonce? dispKey? none nax naxCoopVerified naxConvVerified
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
  if !isZeroLaunch then
    if let some fragKernel := fragKernel? then
      match fragLlRes? with
      | some (.ok fragLlPath) =>
        let fCodeTag := fragCodeTag?.getD codeTag
        match ← (try Except.ok <$> IO.FS.readBinFile fragLlPath catch ioErr => pure (.error (toString ioErr))) with
        | .ok fragBs =>
          match AIRLean.IR.Parse.parseModule fragBs with
          | .ok fragMod =>
            let (fragFs, fragSeals) ← lintModuleWithSealsIO fragMod (some fragKernel) (some dMat.seq) fCodeTag runNonce? dispKey? effTx effTy effTz none false false
            findings := findings ++ fragFs.toArray
            seals := seals ++ fragSeals.toArray
          | .error pe =>
            notes := notes.push s!"fragment AIR parse failed for {fragKernel}: line {pe.line}: {pe.msg}"
        | .error ioErr =>
          notes := notes.push s!"fragment lint read failed for {fragKernel}: {ioErr}"
      | some (.error fe) =>
        if !fe.startsWith "unsupported: Apple code: " then
          notes := notes.push s!"fragment AIR unavailable for {fragKernel}: {fe}"
      | none => pure ()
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
      match ← buildRecordedReplaySpecMat rawJson dMat replayDir recPath? opts.untrusted with
      | .error e =>
        stageAErr := true
        stageDExact := false
        replayCov? := some e
        if e == "kernel requires linked visible functions" then
          stageALinkedSkip := true
          notes := notes.push s!"Stage A skipped for {dMat.kernel}: {e}"
        else
          notes := notes.push s!"Stage A replay skipped for {dMat.kernel}: {e}"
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
        let aOut ← runStageAReplayIO rSpec stageDExact atomics? (hasFixups || fixupCount > 0)
          (some dMat.seq) codeTag opts.repeats dumpBaseEff? opts.hostBin runNonce? dispKey?
        let linkedSkip := match aOut.error? with
          | some ae => isLinkedFunctionReplayError ae
          | none => false
        stageAReplayed := if linkedSkip then false else aOut.replayed
        stageAErr := stageAErr || !aOut.ok || aOut.error?.isSome
        stageAValHits := aOut.validationHits
        stageADevice := aOut.device
        stageAGpuFamily := aOut.gpuFamily
        gpuDumps := aOut.gpuDumps
        findings := findings ++ aOut.findings.toArray
        seals := seals ++ aOut.seals.toArray
        if let some ae := aOut.error? then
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
    match caseDir? with
    | none =>
      stageDErr := true
      toolErrors := toolErrors.push s!"Stage D skipped for {dMat.kernel}: no AIR case available"
      notes := notes.push s!"Stage D skipped for {dMat.kernel}: no AIR case available"
    | some (caseDir, mod) =>
      if gpuDumps.isEmpty then
        stageDErr := true
        toolErrors := toolErrors.push s!"Stage D skipped for {dMat.kernel}: GPU replay produced no output dumps"
        notes := notes.push s!"Stage D skipped for {dMat.kernel}: GPU replay produced no output dumps"
      else
        match ← runStageDDiffExecIO caseDir mod dMat.kernel totalTgs gpuDumps fixupCount (some dMat.seq) codeTag runNonce? dispKey? stageDExact with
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
  let notAnalysedEntry? : Option (String × String) :=
    if !unsup.isEmpty then some (dMat.kernel, unsup)
    else if !err.isEmpty then some (dMat.kernel, err)
    else if stageALinkedSkip then some (dMat.kernel, "kernel requires linked visible functions")
    else none
  try IO.FS.removeDirAll workDir catch _ => pure ()
  pure {
    findings, seals, fact := mkFact how unsup err llOk runTgs replayCov? timeLimB exactB, notes, toolErrors,
    stageAReplayed, stageAErr, stageAValHits, stageADevice, stageAGpuFamily,
    stageCRan, stageCErr, stageDCompared, stageDErr, notAnalysedEntry?
  }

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

/-- Direct in-process Lean 4 recording analysis pipeline. -/
def analyzeRecordingIO (recPath : String) (opts : PipelineOpts := {}) :
    IO (Except String PipelineResult) := do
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
  let runTmpDir ← IO.FS.createTempDir
  let cacheDir := (runTmpDir / "aircache").toString
  let mut airCache : Std.HashMap String (Except String String) := {}
  let mut kernelBySeq : List (Nat × String) := []
  let mut codeTagBySeq : List (Nat × String) := []
  let mut notAnalysedEntries : Array (String × String) := #[]
  let mut recGapsEmpty : Bool := false
  let recOpenRes : Except String AIRLean.Rec.Recording ←
    try Except.ok <$> AIRLean.Rec.Recording.open recPath (untrusted := opts.untrusted)
    catch e => pure (.error (toString e))
  match recOpenRes with
  | .error e => toolFailures := toolFailures.push s!"recording reader failed: {e}"
  | .ok rec =>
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
    let mut workItems : Array DispatchWorkItem := #[]
    let mut dispIdx : Nat := 0
    for (rawJson, d) in dispatches do
      let curIdx := dispIdx; dispIdx := dispIdx + 1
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
      let runDiffThis := effectiveDiffexec && opts.diffexecMax.elim true (stageDTotal < ·)
      if effectiveGpu || runDiffThis then stageATotal := stageATotal + 1
      if opts.symbolic then stageCTotal := stageCTotal + 1
      if effectiveDiffexec then stageDTotal := stageDTotal + 1
      if effectiveDiffexec && !runDiffThis then
        notes := notes.push s!"Stage D skipped for {d.kernel}: --diffexec-max reached"
      let compileOptsJson := jGet rawJson "compile_options"
      let (compileOpts?, optsOk) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap compileOptsJson
      let (compileFlags, flagsOk) := compileOptionsToFlagsChecked compileOpts?
      let noTexOrSamp := (jArr rawJson "textures").isEmpty && (jArr rawJson "samplers").isEmpty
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
      if !opts.sem && !opts.symbolic && !gpuEnabled then
        let preExact := recordedReplayInputsExact d && dispOptsExact
        covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !preExact, replay := none }
        continue
      let needAir := opts.sem || opts.symbolic || runDiffThis
      let getOrBuildAir (key : String) (build : String → IO (Except String String))
          (cache : Std.HashMap String (Except String String)) :
          IO (Except String String × Std.HashMap String (Except String String)) := do
        match cache[key]? with
        | some cached => pure (cached, cache)
        | none =>
          let itemDir := s!"{cacheDir}/k{cache.size}"
          try IO.FS.createDirAll itemDir
          catch e =>
            return (.error s!"cannot create AIR cache directory '{itemDir}': {e}", cache)
          let res ← build itemDir
          pure (res, cache.insert key res)
      let (llRes?, airCache') ← if !needAir then pure (none, airCache) else do
        let (r, c') ← match d.source, d.libraryPath with
          | some srcTxt, _ =>
            let keyHash := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (srcTxt ++ "\x00" ++ compileOptsJson.compress).toUTF8)
            getOrBuildAir ("src:" ++ keyHash)
              (fun itemDir => do
                let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
                IO.FS.writeFile mp srcTxt
                (·.map fun _ => lp) <$> compileMetalToLl mp lp compileFlags opts.untrusted) airCache
          | none, some libPath =>
            if isAppleCodePath libPath && !opts.appleAir then
              pure (.error "unsupported: Apple code: Apple system library skipped (pass --apple-air to inspect)", airCache)
            else
              match gpuRefused?, safeLib? with
              | some msg, _ => pure (.error s!"unsupported: {msg}", airCache)
              | none, some safeLib =>
                getOrBuildAir s!"lib:{safeLib.toString}:{d.kernel}"
                  (fun itemDir => extractAirFromPath safeLib.toString itemDir (some d.kernel) compileFlags opts.untrusted) airCache
              | none, none => pure (.error "unsupported: library path unresolved", airCache)
          | none, none => pure (.error "unsupported: no source or library path recorded", airCache)
        pure (some r, c')
      airCache := airCache'
      let renderObj := jGet rawJson "render"
      let fragObj := jGet renderObj "fragment_function"
      let fragKernel? := jStrNE? fragObj "kernel"
      let mut fragLlRes? : Option (Except String String) := none
      let mut fragCodeTag? : Option String := none
      if needAir then
        if let some fragKernel := fragKernel? then
          let fragOwnSource? : Option String ←
            match jStrNE? fragObj "source" with
            | some s => pure (some s)
            | none =>
              match jGet? fragObj "source_blob" with
              | some v =>
                match AIRLean.Rec.blobId s!"dispatch seq {d.seq} fragment_function" v, rec.store with
                | .ok bid, some store =>
                  try
                    let bs ← store.read bid 0 (← store.size bid)
                    match String.fromUTF8? bs with
                    | some t => pure (some t)
                    | none =>
                      notes := notes.push s!"fragment_function source_blob for {d.kernel} is not valid UTF-8"
                      pure none
                  catch e =>
                    notes := notes.push s!"fragment_function source_blob read failed for {d.kernel}: {e}"
                    pure none
                | .error msg, _ =>
                  notes := notes.push s!"invalid fragment_function source_blob for {d.kernel}: {msg}"
                  pure none
                | .ok _, none =>
                  notes := notes.push s!"fragment_function source_blob for {d.kernel} requires blob store"
                  pure none
              | none => pure none
          let fragOwnLibPath? := jStrNE? fragObj "library_path"
          let needSeparateSource := fragOwnSource?.isSome && fragOwnSource? != d.source
          let needSeparateOwnLib := fragOwnSource?.isNone && fragOwnLibPath?.isSome && fragOwnLibPath? != d.libraryPath
          let needSeparateSharedLib := fragOwnSource?.isNone && d.source.isNone && fragKernel != d.kernel
          if needSeparateSource then
            if let some fSrc := fragOwnSource? then
              let fragCoJson := match jGet? fragObj "compile_options" with
                | some v@(.obj _) => v
                | _ => compileOptsJson
              let (fragCo?, _) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap fragCoJson
              let (fragFlags, _) := compileOptionsToFlagsChecked fragCo?
              let keyHash := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (fSrc ++ "\x00" ++ fragCoJson.compress).toUTF8)
              let (fr, c'') ← getOrBuildAir ("src:" ++ keyHash)
                (fun itemDir => do
                  let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
                  IO.FS.writeFile mp fSrc
                  (·.map fun _ => lp) <$> compileMetalToLl mp lp fragFlags opts.untrusted) airCache
              airCache := c''
              fragLlRes? := some fr
              fragCodeTag? := some ""
          else if needSeparateOwnLib || needSeparateSharedLib then
            let targetLib? := fragOwnLibPath? <|> d.libraryPath
            match targetLib? with
            | none =>
              fragLlRes? := some (.error "unsupported: fragment library path unresolved")
            | some fragLibPath =>
              if isAppleCodePath fragLibPath && !opts.appleAir then
                fragLlRes? := some (.error "unsupported: Apple code: Apple system library skipped (pass --apple-air to inspect)")
                fragCodeTag? := some ("lib:" ++ fragLibPath)
              else
                let resolvedFragLib := AIRLean.Rec.resolveLibraryPath fragLibPath recPath
                let libsDir := (System.FilePath.mk recPath).parent.getD (System.FilePath.mk ".") / "libs"
                let (safeFragLib?, fragRefused?) ←
                  if opts.untrusted then
                    match ← AIRLean.Rec.confineLibsPath libsDir resolvedFragLib fragLibPath with
                    | .error msg =>
                      if !untrusted.contains msg then untrusted := untrusted.push msg
                      pure (none, some msg)
                    | .ok safeLib => pure (some safeLib, none)
                  else
                    pure (some resolvedFragLib, none)
                match fragRefused?, safeFragLib? with
                | some msg, _ =>
                  fragLlRes? := some (.error s!"unsupported: {msg}")
                | none, some safeLib =>
                  fragCodeTag? := some ("lib:" ++ safeLib.toString)
                  let fragCoJson := match jGet? fragObj "compile_options" with
                    | some v@(.obj _) => v
                    | _ => compileOptsJson
                  let (fragCo?, _) := AIRLean.Native.MetalHost.compileOptionsOfJsonMap fragCoJson
                  let (fragFlags, _) := compileOptionsToFlagsChecked fragCo?
                  let (fr, c'') ← getOrBuildAir s!"lib:{safeLib.toString}:{fragKernel}"
                    (fun itemDir => extractAirFromPath safeLib.toString itemDir (some fragKernel) fragFlags opts.untrusted) airCache
                  airCache := c''
                  fragLlRes? := some fr
                | none, none =>
                  fragLlRes? := some (.error "unsupported: fragment library path unresolved")
      let factIdx := covFacts.size
      covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !dispOptsExact, replay := none }
      workItems := workItems.push {
        factIdx, rawJson, disp := d, llRes?,
        workDir := (runTmpDir / s!"pipe-{factIdx}-{d.seq}").toString,
        runDiffThis, totalTgs, dispOptsExact, codeTagOverride?, gpuRefused?,
        fragLlRes?, fragCodeTag?
      }
    let mut runOutputs : Array (Nat × DispatchRunOut) := #[]
    if h1 : workItems.size == 1 then
      let item := workItems[0]'(by have := beq_iff_eq.mp h1; omega)
      -- Materialize buffer bytes right before executing this single dispatch.
      let (dMat, matErrs) ← materializeDispatch rec item.disp
      let allExact := recordedReplayInputsExact dMat && matErrs.isEmpty && item.dispOptsExact
      let o ← analyzeSingleDispatchIO item.rawJson dMat matErrs item.llRes? item.workDir opts gpuEnabled item.runDiffThis item.totalTgs allExact
        runNonce? nax naxCoopVerified naxConvVerified (some recPath) item.codeTagOverride? item.gpuRefused? item.fragLlRes? item.fragCodeTag?
      runOutputs := runOutputs.push (item.factIdx, o)
    else if workItems.size > 1 then
      let batchSize := if gpuEnabled then 1 else max 1 opts.workers
      let mut start : Nat := 0
      while start < workItems.size do
        let stop := min workItems.size (start + batchSize)
        -- Materialize ONLY this batch's buffer bytes sequentially so RAM stays bounded per batch.
        let mut tasks : Array (Nat × Task (Except IO.Error DispatchRunOut)) := #[]
        for idx in [start:stop] do
          if hIdx : idx < workItems.size then
            let item := workItems[idx]
            let (dMat, matErrs) ← materializeDispatch rec item.disp
            let allExact := recordedReplayInputsExact dMat && matErrs.isEmpty && item.dispOptsExact
            let t ← IO.asTask (prio := .dedicated)
              (analyzeSingleDispatchIO item.rawJson dMat matErrs item.llRes? item.workDir opts gpuEnabled item.runDiffThis item.totalTgs allExact
                runNonce? nax naxCoopVerified naxConvVerified (some recPath) item.codeTagOverride? item.gpuRefused? item.fragLlRes? item.fragCodeTag?)
            tasks := tasks.push (item.factIdx, t)
        for (factIdx, t) in tasks do
          match t.get with
          | .ok o => runOutputs := runOutputs.push (factIdx, o)
          | .error e => toolFailures := toolFailures.push s!"parallel dispatch task failed: {e}"
        start := stop
    for (factIdx, o) in runOutputs do
      covFacts := covFacts.set! factIdx o.fact
      if let some entry := o.notAnalysedEntry? then
        notAnalysedEntries := notAnalysedEntries.push entry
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
        -- Only mark ordering checked when the trace has exactly 1 GPU operation and exactly 1 dispatch,
        -- zero recording/validation gaps, zero opaque passes, no unobserved Metal 4 queues, and unsharded visibility.
        orderingChecked := trace.ops.length == 1 && kernelBySeq.length == 1 &&
          valRep.gaps.isEmpty && recGapsEmpty && opts.shard.isNone &&
          trace.opaquePasses.isEmpty && !trace.mtl4
        if !orderingChecked then
          if trace.ops.isEmpty then
            notes := notes.push "inter-dispatch ordering incomplete: events trace contains 0 operations"
          else if !trace.opaquePasses.isEmpty then
            notes := notes.push s!"inter-dispatch ordering incomplete: {trace.opaquePasses.length} opaque pass(es) in events trace"
          else if trace.mtl4 then
            notes := notes.push "inter-dispatch ordering incomplete: Metal 4 queues observed in events trace"
          else if kernelBySeq.length > 1 && trace.ops.length ≤ 1 then
            notes := notes.push s!"inter-dispatch ordering incomplete: {kernelBySeq.length} dispatch(es) recorded but only {trace.ops.length} op(s) in events trace"
          else
            notes := notes.push s!"inter-dispatch ordering incomplete ({trace.ops.length} ops in events trace; pair ordering requires hazardcheck)"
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
          ("render_pass_hazards", .num renderHazards.length), ("raytrace_hazards", .num rtHazards.length),
          ("remanence_obligations", .num remObs.length), ("frame_ring_obligations", .num ringObs.length),
          ("ordering_checked", .bool orderingChecked),
          ("has_guard_efault", .bool assumptions.hasGuardEfault),
          ("assumptions", AIRLean.Hazard.TraceExtract.hazardAssumptionsToJson assumptions)
        ])
  try IO.FS.removeDirAll runTmpDir catch _ => pure ()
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
  let hasActiveFor (srcPred : String → Bool) : Bool :=
    finalFindings.any fun f => srcPred f.source && findingFailsGate opts.failOn f
  let covIncomplete := coverage.sampled > 0 || coverage.timeLimited > 0 ||
    !coverage.notAnalysed.isEmpty || coverage.full < coverage.launches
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

end AIRLean.Native.Pipeline
