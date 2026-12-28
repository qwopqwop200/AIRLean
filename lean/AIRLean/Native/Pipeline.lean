import Lean.Data.Json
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
import AIRLean.Sem.EvalDriver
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

/-- Canonical schema version string for emitted `findings-v1` JSON documents. -/
def findingsV1SchemaVersion : String := "findings-v1"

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
  repeats : Nat := 1
  workers : Nat := 4
  allowEmpty : Bool := false
  appleAir : Bool := false
  shard : Option (Nat × Nat) := none
  targetProfile : Option String := none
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
    a.details.compress == b.details.compress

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
  Json.mkObj ([
    ("tier", .str f.tier.toString), ("kind", .str f.kind), ("kernel", .str f.kernel),
    ("rule", .str f.rule), ("line", .num f.line), ("src", .str f.src),
    ("air_anchor", .str f.airAnchor), ("message", .str f.message), ("source", .str f.source),
    ("seq", jOptNat f.seq), ("fingerprint", .str fp),
    ("suppressed", if f.suppressed then .str f.suppressedReason else .null),
    ("suppressed_bool", .bool f.suppressed),
    ("owner", if f.owner.isEmpty then .null else .str f.owner),
    ("group", .num f.group),
    ("details", det2)
  ] ++ jOptField "thread" id f.thread ++ jOptField "other_thread" id f.otherThread ++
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
/-- Emitted `findings-v1` JSON always carries `"schema_version": "findings-v1"`. -/
theorem findingsV1_schema_version (r : PipelineResult) :
    (r.toJson).getObjVal? "schema_version" = .ok (.str "findings-v1") := by
  unfold PipelineResult.toJson findingsV1SchemaVersion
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
    hasThread := match f.thread with | some (.arr a) => !a.isEmpty | _ => false }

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
    `address`, `other_line`, `align`, and `use_line` in the fields it expects. -/
def enrichFindingForAirCheck (fj : Json) : Json :=
  let nested? := match jGet? fj "finding" with | some inner@(.obj _) => some inner | _ => none
  let core := nested?.getD fj
  let fact := jGet core "fact"
  let extra := jGet core "extra"
  let race := jGet extra "race"
  let fact1 := match jGet? fact "use_line", jGet? extra "use_line" with
    | none, some ul => if ul != .null then fact.setObjVal! "use_line" ul else fact
    | _, _ => fact
  let fact2 := match jGet? fact1 "align", jGet? extra "align" with
    | none, some al => if al != .null then fact1.setObjVal! "align" al else fact1
    | _, _ => fact1
  let fact3 := match jGet? fact2 "other_line", jGet? race "other_line" with
    | none, some ol => if ol != .null then fact2.setObjVal! "other_line" ol else fact2
    | _, _ => fact2
  let core1 := core.setObjVal! "fact" fact3
  match jStrNE? core1 "address", jStrNE? race "alloc" <|> jStrNE? fact3 "alloc" <|> jStrNE? extra "alloc" with
  | none, some a => core1.setObjVal! "address" (.str a)
  | _, _ => core1

/-- Independently replay a Stage B witness finding via `AIRLean.Check.Replay.replay` (`airlean-check`).
    Returns `(true, msg)` only when `claimOf` succeeds and the concrete witness replayer returns
    `.confirmed` across all required fills of unknown bytes. -/
def replayStageBWitness (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch) (rawLine : Json)
    (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (findingJson : Json) (lim : AIRLean.Check.Replay.Limits := {}) : Bool × String :=
  match AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) with
  | .error why => (false, s!"claim rejected: {why}")
  | .ok claim =>
    let mach := AIRLean.Check.Machine.concrete mod none false false false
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
    (h : replayStageBWitness mod d rawLine bytesOf findingJson lim = (true, msg)) :
    ∃ claim msg0 gen0,
      AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) = .ok claim ∧
      AIRLean.Check.Replay.replay (AIRLean.Check.Machine.concrete mod none false false false)
        mod "zero" d rawLine bytesOf claim lim = (.confirmed msg0, gen0) := by
  unfold replayStageBWitness at h
  cases hc : AIRLean.Check.Replay.claimOf (enrichFindingForAirCheck findingJson) with
  | error why => simp [hc] at h
  | ok claim =>
    simp only [hc, AIRLean.Check.Replay.fills, replayStageBWitness.go] at h
    cases hr : AIRLean.Check.Replay.replay (AIRLean.Check.Machine.concrete mod none false false false)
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
    (codeTag : String) (fj : Json) : PipelineFinding :=
  let apple := codeTag.startsWith "lib:/System/"
  let nested? := match jGet? fj "finding" with | some inner@(.obj _) => some inner | _ => none
  let core := nested?.getD fj
  let fact := jGet core "fact"
  let extra := jGet core "extra"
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
  let factKvs : List (String × Json) :=
    (["alloc", "size", "offset", "bytes", "use"]).filterMap fun k => (jGet? fact k).map (k, ·)
  let addrKv : List (String × Json) :=
    match jStrNE? (jGet extra "race") "alloc" <|> jStrNE? fact "alloc" <|> jStrNE? extra "alloc" with
    | some a => [("address", .str a)] | none => []
  let symbKvs : List (String × Json) :=
    if source == "symb" then
      (match jGet? fj "witness_tg" with | some wtg => if wtg != .null then [("witness_tg", wtg)] else [] | none => []) ++
      (match jStrNE? fj "symbcheck" <|> jStrNE? fj "msg" with | some sc => [("symb_condition", .str sc)] | none => [])
    else []
  let detKvs : List (String × Json) :=
    [("source", .str source)] ++
    (if !rule.isEmpty then [("rule", .str rule)] else []) ++
    (if !codeTag.isEmpty then [("code", .str codeTag)] else []) ++
    (if apple then [("apple_code", .bool true)] else []) ++
    (if rule == "dead-object" then [("dead", .bool true)] else []) ++
    factKvs ++ addrKv ++ symbKvs
  ({ tier, kind, kernel, rule, line, src := jStr core "src",
     airAnchor := jStr core "air_anchor", message := msg, source, seq := seq?,
     thread := thread?, otherThread := otherThread?, details := Json.mkObj detKvs : PipelineFinding }).withFingerprint

/-- Parse findings emitted by `LeanEval.run` or `LeanEval.symb` into `PipelineFinding` records.
    Private to `Pipeline.lean`: callers must always verify findings via
    `verifyStageBFindingsWithAirCheck` or `verifyStageCFindingsWithSealsIO` + `gateAndSealFindings`. -/
private def parseEvalFindings (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (source : String := "sem") (codeTag : String := "") :
    List PipelineFinding :=
  let rawItems := jArr evalJson "findings"
  if !rawItems.isEmpty then
    rawItems.map (parseOneEvalFinding defaultKernel seq? source codeTag)
  else match jGet? evalJson "fault" with
    | some faultObj =>
      let kind := jStr faultObj "kind"
      if kind.isEmpty then []
      else
        [({ tier := .suspect, kind, kernel := defaultKernel, line := jNat faultObj "line" 0,
            message := jStr evalJson "reason" kind, source, seq := seq?,
            details := Json.mkObj [("source", .str source)] : PipelineFinding }).withFingerprint]
    | none => []

/-- Independently verify Stage B `LeanEval.run` findings with `AIRLean.Check.Replay.replay`
    (`airlean-check`). Only findings confirmed by independent witness replay receive and log a
    `decider := "airlean-check"` seal; unconfirmed or refuted candidates receive no seal and are
    demoted to `SUSPECT` by `enforceSeals`. -/
def verifyStageBFindingsWithAirCheck (mod : AIRLean.IR.Module) (d : AIRLean.Rec.Dispatch)
    (rawLine : Json) (bytesOf : AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes)
    (evalJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (codeTag : String := "") :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record × List String) := do
  let rawItems := jArr evalJson "findings"
  if rawItems.isEmpty then
    return (parseEvalFindings evalJson defaultKernel seq? "sem" codeTag, [], [])
  let mut fs : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  for fj in rawItems do
    let pf := parseOneEvalFinding defaultKernel seq? "sem" codeTag fj
    fs := fs.push pf
    if pf.tier == .definite then
      let (ok, why) := replayStageBWitness mod d rawLine bytesOf fj
      if ok then
        let optLine := if pf.line == 0 then none else some pf.line
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "airlean-check", source := "sem", kind := pf.kind,
          tier := AIRLean.Verdict.Seal.DEFINITE, kernel := pf.kernel,
          line := optLine, rule := pf.rule
        }
        AIRLean.Verdict.Seal.appendRecord srec
        seals := seals.push srec
      else
        notes := notes.push s!"{pf.kernel} line {pf.line} ({pf.kind}): airlean-check did not confirm ({why})"
  pure (fs.toList, seals.toList, notes.toList)

/-- Parse Stage C (`LeanEval.symb`) findings and emit/log `leaneval` `symb` seals only for
    DEFINITE findings backed by both a concrete `witness_tg` and `symbcheck` certificate. -/
def verifyStageCFindingsWithSealsIO (symJson : Json) (defaultKernel : String)
    (seq? : Option Nat := none) (codeTag : String := "") :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record) := do
  let rawItems := jArr symJson "findings"
  if rawItems.isEmpty then
    return (parseEvalFindings symJson defaultKernel seq? "symb" codeTag, [])
  let mut fs : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  for fj in rawItems do
    let pf := parseOneEvalFinding defaultKernel seq? "symb" codeTag fj
    fs := fs.push pf
    if pf.tier == .definite && (jGet? fj "witness_tg").any (· != .null) && (jStrNE? fj "symbcheck").isSome then
      let optLine := if pf.line == 0 then none else some pf.line
      let srec : AIRLean.Verdict.Seal.Record := {
        decider := "leaneval", source := "symb", kind := pf.kind,
        tier := AIRLean.Verdict.Seal.DEFINITE, kernel := pf.kernel, line := optLine
      }
      AIRLean.Verdict.Seal.appendRecord srec
      seals := seals.push srec
  pure (fs.toList, seals.toList)

/-- Build a synthetic `AIRLean.Rec.Dispatch` + raw line + `bytesOf` for independent `airlean-check`
    witness replay of standalone `airlean kernel` and `airlean fuzz` runs. -/
def buildSyntheticDispatchForAirCheck (mod : AIRLean.IR.Module) (kernel : String)
    (grid tpt : List Nat) (bufData : List (Nat × ByteArray)) (exact : Bool := true)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj []) :
    AIRLean.Rec.Dispatch × Json × (AIRLean.Rec.Binding → AIRLean.Check.Replay.Bytes) :=
  let (gx, gy, gz) := parseDim3List grid (16, 1, 1)
  let (tx, ty, tz) := parseDim3List tpt (min gx 16, 1, 1)
  let bufs : Array AIRLean.Rec.Binding :=
    (bufData.map fun (idx, bs) => {
      index := Int.ofNat idx, length := bs.size, offset := 0,
      bufferId := s!"synth_b{idx}", allocLength := some bs.size,
      valid := exact, data := some (.bytes bs)
    }).toArray
  let d : AIRLean.Rec.Dispatch := {
    pid := 0, epoch := 0, seq := 0, kernel, libraryKind := "source",
    libraryPath := none, source := none, dispatchKind := "threads",
    grid := #[gx, gy, gz], tpt := #[tx, ty, tz], commandBuffer := 0,
    origin := "synthetic", buffers := bufs, resources := #[],
    bytesArgs := #[], fixupTargets := #[], indirectArgs := none
  }
  let rawLine := Json.mkObj [
    ("kernel", .str kernel),
    ("function_constants", fcJson),
    ("threadgroup_memory", tgMemJson)
  ]
  let bytesOf (b : AIRLean.Rec.Binding) : AIRLean.Check.Replay.Bytes :=
    match bufData.lookup b.index.toNat with
    | some bs => { data := some bs, before := none, exact }
    | none => { data := none, before := none, exact }
  (d, rawLine, bytesOf)

/-- Run the Lean static AIR float-CAS lint (`AIRLean.Verdict.Lint`) on a parsed module and
    return findings plus matching `verdictcheck` `lint` seals. -/
def lintModuleWithSeals (mod : AIRLean.IR.Module) (kernel? : Option String := none)
    (seq? : Option Nat := none) (codeTag : String := "") :
    List PipelineFinding × List AIRLean.Verdict.Seal.Record :=
  let apple := codeTag.startsWith "lib:/System/"
  let raw : List AIRLean.Verdict.Lint.CasFinding := AIRLean.Verdict.Lint.findings mod
  let matched : List AIRLean.Verdict.Lint.CasFinding := match kernel? with
    | some k =>
      let exact := raw.filter fun (cf : AIRLean.Verdict.Lint.CasFinding) => cf.function == k
      if exact.isEmpty then raw else exact
    | none => raw
  let pairs := matched.map fun (cf : AIRLean.Verdict.Lint.CasFinding) =>
    let kname := kernel?.getD cf.function
    let pred := AIRLean.Verdict.Lint.predName cf.pred
    let detKvs : List (String × Json) := [
      ("source", Json.str "lint"), ("rule", Json.str "float-cas-compare"),
      ("cmpxchg_line", Json.num cf.cmpxchgLine), ("predicate", Json.str pred)
    ] ++ (if codeTag.isEmpty then [] else [("code", Json.str codeTag)])
      ++ (if apple then [("apple_code", Json.bool true)] else [])
    let det := Json.mkObj detKvs
    let pf : PipelineFinding := ({
      tier := .definite, kind := "float-cas-compare", kernel := kname,
      rule := "float-cas-compare", line := cf.line,
      message := s!"float32 atomic CAS loop compared via fcmp {pred} (cmpxchg at line {cf.cmpxchgLine})",
      source := "lint", seq := seq?, details := det : PipelineFinding
    }).withFingerprint
    let srec : AIRLean.Verdict.Seal.Record := {
      decider := "verdictcheck", source := "lint", kind := "float-cas-compare",
      tier := AIRLean.Verdict.Seal.DEFINITE, kernel := kname, line := some cf.line
    }
    (pf, srec)
  (pairs.map Prod.fst, pairs.map Prod.snd)

/-- Run static AIR float-CAS lint and log matching `verdictcheck` `lint` seals to `AIRLEAN_SEAL_LOG`. -/
def lintModuleWithSealsIO (mod : AIRLean.IR.Module) (kernel? : Option String := none)
    (seq? : Option Nat := none) (codeTag : String := "") :
    IO (List PipelineFinding × List AIRLean.Verdict.Seal.Record) := do
  let (fs, ss) := lintModuleWithSeals mod kernel? seq? codeTag
  for s in ss do AIRLean.Verdict.Seal.appendRecord s
  pure (fs, ss)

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

private def writeCaseJson (dir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel dispatchKind : String) (grid tg tpg : Nat × Nat × Nat)
    (maxTgs seed maxSteps : Nat) (allocs bindings : Array Json)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj []) : IO Unit := do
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
    ("function_constants", fcJson), ("threadgroup_memory", tgMemJson),
    ("allocs", .arr allocs), ("bindings", .arr bindings), ("findings_only", .bool true)
  ]
  IO.FS.writeFile (dir / "case.json") caseObj.compress

/-- Build a self-contained `case.json` directory for a standalone kernel `.ll` file with zero-initialized
    buffers for every buffer argument of `kernel`, forwarding optional `function_constants` and
    `threadgroup_memory` bindings. -/
def buildSyntheticCaseDir (workDir llPath kernel : String)
    (grid tg : List Nat) (bufSizes : List Nat := [])
    (maxTgs : Nat := 16) (maxSteps : Nat := 100000) (seed : Nat := 1)
    (fcJson : Json := Json.mkObj []) (tgMemJson : Json := Json.mkObj []) :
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
        allocs := allocs.push (mkAllocJson allocId idx (ka.addressSpace.getD 1) sz "buffer" fname)
        bindings := bindings.push (mkBindingJson idx allocId 0 "buffer")
        allocId := allocId + 1
    writeCaseJson dir mod kernel "threads" (gx, gy, gz) (tx, ty, tz)
      (ceilDiv gx tx, ceilDiv gy ty, ceilDiv gz tz) maxTgs seed maxSteps allocs bindings fcJson tgMemJson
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

private def launchViolationToFindingWithSeal (v : AIRLean.Hazard.TraceExtract.LaunchViolation) :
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
      let det := Json.mkObj [
        ("source", .str "launch"), ("rule", .str "grid-axis-wrap"), ("kind", .str v.dispatchKind),
        ("grid", gridArr), ("tpt", tptArr),
        ("threadgroups_executed", .num execTgs), ("threadgroups_launched", .num launchTgs)]
      let s? : Option AIRLean.Verdict.Seal.Record := if tier == .definite && !losses.isEmpty then
          some { decider := "verdictcheck", source := "launch", kind := "launch-limit",
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel := v.kernel, rule := "grid-axis-wrap" }
        else none
      ("launch", det, s?)
    else
      let det := Json.mkObj ([
        ("source", .str "hazard-launch"), ("rule", .str v.rule), ("what", .str v.what),
        ("tpt", tptArr), ("max_threads", .num v.maxThreads),
        ("static", .num v.staticTg), ("dynamic", .num v.dynamicTg), ("tg_limit", .num v.limit)])
      let s? : Option AIRLean.Verdict.Seal.Record := if tier == .definite then
          some { decider := "hazardcheck", source := "hazard-launch", kind := "launch-limit",
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel := v.kernel, rule := v.rule }
        else none
      ("hazard-launch", det, s?)
  let pf : PipelineFinding := ({
    tier, kind := "launch-limit", kernel := v.kernel, rule := v.rule,
    message := s!"{v.what}: observed {v.observed} exceeds limit {v.limit}",
    source, seq := some v.seq, details := det : PipelineFinding
  }).withFingerprint
  (pf, seal?)

private def gpuErrorToFindingWithSeal (r : AIRLean.Hazard.TraceExtract.GpuErrorRecord) :
    PipelineFinding × Option AIRLean.Verdict.Seal.Record :=
  let tier := hazardTierToTier r.classification.tier
  let det := Json.mkObj [
    ("source", .str "hazard-gpu-error"), ("rule", .str r.classification.errorClass),
    ("error_code", jOptNat r.classification.code), ("later_ops", .num r.classification.laterOps),
    ("domain", .str r.classification.domain)]
  let pf : PipelineFinding := ({
    tier, kind := "gpu-error", kernel := r.kernel,
    rule := r.classification.errorClass,
    message := if r.error.isEmpty then r.classification.errorClass else r.error,
    source := "hazard-gpu-error", details := det : PipelineFinding
  }).withFingerprint
  let seal? : Option AIRLean.Verdict.Seal.Record := if AIRLean.Verdict.Seal.isStrong tier.toString then
      some { decider := "hazardcheck", source := "hazard-gpu-error", kind := "gpu-error",
             tier := tier.toString, kernel := r.kernel, rule := r.classification.errorClass }
    else none
  (pf, seal?)

private def materializeSrc (rec : AIRLean.Rec.Recording) : Option AIRLean.Rec.Src → IO (Option AIRLean.Rec.Src)
  | none => pure none
  | some (.bytes bs) => pure (some (.bytes bs))
  | some src => do
    try pure (some (.bytes (← rec.bytes src)))
    catch _ => pure none

private def materializeBinding (rec : AIRLean.Rec.Recording) (b : AIRLean.Rec.Binding) : IO AIRLean.Rec.Binding := do
  pure { b with data := ← materializeSrc rec b.data, before := ← materializeSrc rec b.before }

/-- Build a faithful Stage B/C case directory from a recorded dispatch using `AIRLean.Rec.Case.setup`
    and `AIRLean.Rec.FinderCase.finderOf`, preserving `function_constants`, `threadgroup_memory`,
    `pointer_fixups`, `data_before`, `extent`, `logical_length`, `textures`, and buffer views. -/
private def buildRecordedCaseDir (rec : AIRLean.Rec.Recording) (rawJson : Json) (d : AIRLean.Rec.Dispatch)
    (workDir llPath : String) (opts : PipelineOpts) : IO (Except String (System.FilePath × AIRLean.IR.Module)) := do
  try
    let (dir, mod) ← match ← prepareCaseAir workDir llPath with
      | .ok p => pure p | .error e => return .error e
    let bufsMat ← d.buffers.mapM (materializeBinding rec)
    let resMat ← d.resources.mapM (materializeBinding rec)
    let dMat : AIRLean.Rec.Dispatch := { d with buffers := bufsMat, resources := resMat }
    let (gx, gy, gz) := parseDim3List d.grid.toList (1, 1, 1)
    let (tx, ty, tz) := parseDim3List d.tpt.toList (1, 1, 1)
    let sampled := AIRLean.Engine.Sampling.sampleTgs
      { x := gx, y := gy, z := gz } { x := tx, y := ty, z := tz } opts.maxTgs
    let tgJson : Array Json := sampled.toArray.map fun dim => Json.arr #[.num dim.x, .num dim.y, .num dim.z]
    let runJson := Json.mkObj [
      ("air", .str "kernel.ll"),
      ("threadgroups", .arr tgJson),
      ("seed", .num opts.seed),
      ("max_steps_per_thread", .num opts.maxStepsPerThread),
      ("options", Json.mkObj [("ftz", .bool (mod.compileOptions.contains "air.compile.denorms_disable"))]),
      ("max_buffer_bytes", .num (1 <<< 30)),
      ("sparse_from", .num AIRLean.Rec.Case.sparseFrom)
    ]
    match AIRLean.Rec.Case.setup mod d.kernel dMat rawJson (Int.ofNat opts.seed) (1 <<< 30) (sparse := true) with
    | .error why => pure (.error s!"unsupported: {why}")
    | .ok setup =>
      match AIRLean.Rec.FinderCase.finderOf mod d.kernel dMat rawJson setup runJson false with
      | .error why => pure (.error s!"unsupported: {why}")
      | .ok (caseJson, files, setupInfo) =>
        let caseFinal := (caseJson.setObjVal! "findings_only" (.bool true)).setObjVal!
          "tg_threads" (.num (if sampled.length >= 2 then 4 else 1))
        for (fname, bytes) in files do IO.FS.writeBinFile (dir / fname) bytes
        IO.FS.writeFile (dir / "case.json") caseFinal.compress
        IO.FS.writeFile (dir / "setup.json") setupInfo.compress
        pure (.ok (dir, mod))
  catch e => pure (.error s!"failed to materialize recorded case: {e}")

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
    optional repeat nondeterminism checking, and optional output buffer dumping for Stage D. -/
def runStageAReplayIO (spec : AIRLean.Native.MetalHost.ReplaySpec)
    (exactInputs : Bool) (atomics? : Option Bool := none) (hasFixups : Bool := false)
    (seq? : Option Nat := none) (codeTag : String := "")
    (repeats : Nat := 1) (dumpBaseDir? : Option String := none)
    (hostBin? : Option String := none) : IO StageAReplayOutcome := do
  let apple := codeTag.startsWith "lib:/System/"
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
      let det := Json.mkObj ([
        ("source", .str "gpu-validation"), ("rule", .str kind),
        ("inputs_exact", .bool exactInputs),
        ("raw", .str (if rawJoined.isEmpty then valRes.shaderValidationStderr else rawJoined)),
        ("space", .str rep.space)
      ] ++ jOptField "offset" (fun n => Json.num n) rep.offset
        ++ jOptField "address" Json.str rep.address
        ++ jOptField "frame" Json.str rep.frame
        ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
        ++ (if apple then [("apple_code", .bool true)] else []))
      let pf : PipelineFinding := ({
        tier, kind, kernel := spec.kernel, rule := kind, line := 0,
        message := msg, source := "gpu-validation", seq := seq?, details := det : PipelineFinding
      }).withFingerprint
      fs := fs.push pf
      if tier == .confirmed then
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "verdictcheck", source := "gpu-validation", kind,
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := spec.kernel
        }
        AIRLean.Verdict.Seal.appendRecord srec
        ss := ss.push srec
    let valErr? : Option String :=
      if valRes.ok || !reports.isEmpty then none
      else valRes.error <|> some s!"GPU replay status: {valRes.status}"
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
          let det := Json.mkObj ([
            ("source", .str "gpu-nondeterminism"), ("rule", .str "gpu-nondeterminism"),
            ("inputs_exact", .bool exactInputs), ("buffers", jNatArr diffBufs),
            ("repeats", .num nPlain)
          ] ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
            ++ (if apple then [("apple_code", .bool true)] else []))
          let pf : PipelineFinding := ({
            tier, kind := "race", kernel := spec.kernel, rule := "gpu-nondeterminism",
            message := s!"repeated identical GPU replays ({nPlain}x) produced differing outputs in buffer(s) {diffBufs}",
            source := "gpu-nondeterminism", seq := seq?, details := det : PipelineFinding
          }).withFingerprint
          fs := fs.push pf
          if tier == .confirmed then
            let srec : AIRLean.Verdict.Seal.Record := {
              decider := "verdictcheck", source := "gpu-nondeterminism", kind := "race",
              tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := spec.kernel
            }
            AIRLean.Verdict.Seal.appendRecord srec
            ss := ss.push srec
        | none => pure ()
    pure {
      replayed := true,
      ok := valErr?.isNone && (nPlain == 0 || plainOk),
      device := valRes.device, gpuFamily := valRes.gpuFamily,
      validationHits := reports.length, nondetHit,
      error? := valErr? <|> plainErr?,
      findings := fs.toList, seals := ss.toList, gpuDumps
    }

/-- Pure predicate: whether every bound buffer and pointer fixup of recorded dispatch `d` can be
    replayed faithfully on the GPU without missing snapshots, missing `data_before` bytes before
    a nonzero offset, or unresolved pointer fixups. -/
def recordedReplayInputsExact (d : AIRLean.Rec.Dispatch) : Bool :=
  let bufsOk := d.buffers.toList.all fun b =>
    if b.index < 0 then true
    else b.valid && b.data.isSome && (b.offset == 0 || b.before.isSome)
  let boundIds : List String := d.buffers.toList.filterMap fun b =>
    if b.index < 0 || b.bufferId.isEmpty then none else some b.bufferId
  let fixupsOk := d.fixups.toList.all fun
    | none => false
    | some fx => !fx.inResource && fx.index ≥ 0 && fx.offset ≥ 0 && fx.targetOffset ≥ 0 &&
        boundIds.contains fx.target
  bufsOk && fixupsOk

/-- Fail-closed Stage A exactness theorem: any bound buffer with invalid or missing snapshot data
    forces `recordedReplayInputsExact d = false` (preventing false-positive Stage A `CONFIRMED`). -/
theorem recordedReplayInputsExact_false_if_invalid (d : AIRLean.Rec.Dispatch)
    (b : AIRLean.Rec.Binding) (hmem : b ∈ d.buffers.toList) (hidx : ¬(b.index < 0))
    (hbad : b.valid = false ∨ b.data = none) :
    recordedReplayInputsExact d = false := by
  unfold recordedReplayInputsExact
  dsimp only
  have hfalse : (d.buffers.toList.all fun x =>
      if x.index < 0 then true else x.valid && x.data.isSome && (x.offset == 0 || x.before.isSome)) = false := by
    cases hall : (d.buffers.toList.all fun x =>
        if x.index < 0 then true else x.valid && x.data.isSome && (x.offset == 0 || x.before.isSome)) with
    | false => rfl
    | true =>
      have hb := List.all_eq_true.mp hall b hmem
      simp only [hidx, ↓reduceIte, Bool.and_eq_true] at hb
      rcases hbad with hv | hd
      · simp [hv] at hb
      · simp [hd] at hb
  rw [hfalse]
  rfl

/-- Materialize a `MetalHost.ReplaySpec` from a recorded dispatch so Stage A can replay it on the GPU,
    preserving binding `offset`, `data_before`, `alloc_length`, `pointer_fixups`, `function_constants`,
    and `threadgroup_memory`. Returns `(spec, exactInputs, hasFixups)`. -/
def buildRecordedReplaySpec (rec : AIRLean.Rec.Recording) (rawJson : Json)
    (d : AIRLean.Rec.Dispatch) (replayDir : String) :
    IO (Except String (AIRLean.Native.MetalHost.ReplaySpec × Bool × Bool)) := do
  let (src?, lib?) ← match d.source, d.libraryPath with
    | some s, _ => pure (some s, none)
    | none, some p =>
      if p.endsWith ".metallib" then pure (none, some p)
      else pure (none, none)
    | none, none => pure (none, none)
  if src?.isNone && lib?.isNone then
    return .error "recorded launch has neither MSL source nor .metallib path for GPU replay"
  let dir : System.FilePath := replayDir
  IO.FS.createDirAll dir
  let mut bufs : Array AIRLean.Native.MetalHost.ReplayBufferSpec := #[]
  let mut idToIdx : Std.HashMap String Nat := {}
  let mut readOk := true
  for b in d.buffers do
    if b.index < 0 then continue
    let idx := b.index.toNat
    if !b.bufferId.isEmpty && !idToIdx.contains b.bufferId then
      idToIdx := idToIdx.insert b.bufferId idx
    let (rawBytes, gotData) ← match b.data with
      | some src => try pure (← rec.bytes src, true)
                    catch _ => pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
      | none => pure (ByteArray.mk (Array.replicate (min b.length 65536) 0), false)
    if !gotData || !b.valid then readOk := false
    let sz := max b.length rawBytes.size
    let padded := if rawBytes.size < sz then rawBytes ++ ByteArray.mk (Array.replicate (sz - rawBytes.size) 0) else rawBytes
    let fpath := (dir / s!"in_b{idx}.bin").toString
    IO.FS.writeBinFile fpath padded
    let beforeFile? ← if b.offset > 0 then
        match b.before with
        | some bsrc =>
          try
            let bfBytes ← rec.bytes bsrc
            let bfPath := (dir / s!"before_b{idx}.bin").toString
            IO.FS.writeBinFile bfPath bfBytes
            pure (some bfPath)
          catch _ => readOk := false; pure none
        | none => readOk := false; pure none
      else pure none
    bufs := bufs.push {
      index := idx, length := sz, allocLength := b.allocLength,
      file := some fpath, beforeFile := beforeFile?, offset := b.offset
    }
  let bytesSpecs : List AIRLean.Native.MetalHost.ReplayBytesSpec :=
    d.bytesArgs.toList.filterMap fun (bi, bs) =>
      if bi < 0 then none
      else some { index := bi.toNat, dataB64 := AIRLean.Verdict.AutoHarness.base64Encode bs }
  let mut fixupSpecs : Array AIRLean.Native.MetalHost.ReplayFixupSpec := #[]
  let mut fixupsResolved := true
  for fx? in d.fixups do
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
  let hasFixups := !d.fixups.isEmpty || !(jArr rawJson "pointer_fixups").isEmpty
  let exactInputs := recordedReplayInputsExact d && readOk && fixupsResolved
  let grid := parseDim3List d.grid.toList (1, 1, 1)
  let tg := parseDim3List d.tpt.toList (1, 1, 1)
  let fcs := AIRLean.Native.MetalHost.functionConstantsOfJsonMap (jGet rawJson "function_constants")
  let tgMem := AIRLean.Native.MetalHost.tgMemOfJsonMap (jGet rawJson "threadgroup_memory")
  pure (.ok ({
    metallib := lib?, source := src?, kernel := d.kernel,
    dispatchKind := d.dispatchKind, grid, threadgroup := tg,
    buffers := bufs.toList, bytesArgs := bytesSpecs,
    pointerFixups := fixupSpecs.toList,
    threadgroupMemory := tgMem, functionConstants := fcs,
    repeats := 1, shaderValidation := true
  }, exactInputs, hasFixups))

/-- Run Stage D (`--diffexec`) differential comparison between GPU output dumps and the Lean
    AIR reference interpreter (`LeanEval.run` with `"diffexec": {}` + `AIRLean.Verdict.StageD`). -/
def runStageDDiffExecIO (caseDir : System.FilePath) (mod : AIRLean.IR.Module)
    (kernel : String) (totalTgs : Nat) (gpuDumps : Array (List (Nat × ByteArray)))
    (fixupCount : Nat := 0) (seq? : Option Nat := none) (codeTag : String := "") :
    IO (Except String (List PipelineFinding × List AIRLean.Verdict.Seal.Record)) := do
  if gpuDumps.isEmpty then return .error "Stage D requires GPU output buffer dumps"
  try
    let caseTxt ← IO.FS.readFile (caseDir / "case.json")
    let caseJson ← match Json.parse caseTxt with
      | .ok j => pure j | .error e => return .error s!"Stage D case.json parse failed: {e}"
    let dxCase := (caseJson.setObjVal! "diffexec" (Json.mkObj [])).setObjVal! "findings_only" (.bool false)
    IO.FS.writeFile (caseDir / "case.json") dxCase.compress
    match ← runStageBOnCaseDir caseDir with
    | .error e => return .error s!"Stage D reference interpreter error: {e}"
    | .ok dxJson =>
      if jStr dxJson "status" != "ok" then
        return .error s!"Stage D reference interpreter: {jStr dxJson "reason" (jStr dxJson "status" "failed")}"
      let mut viewsMap : Std.HashMap Nat AIRLean.Verdict.StageD.View := {}
      let mut bindings : List AIRLean.Verdict.StageD.Binding := []
      let mut indices : List Nat := []
      for b in jArr dxCase "bindings" do
        if jStr b "kind" != "buffer" then continue
        let some bIdx := jNat? b "index" | continue
        let some allocId := jNat? b "alloc" | continue
        let off := jNat b "offset" 0
        let dataPath := caseDir / s!"dx{allocId}.data"
        let clsPath := caseDir / s!"dx{allocId}.cls"
        if (← dataPath.pathExists) && (← clsPath.pathExists) then
          let fullData ← IO.FS.readBinFile dataPath
          let fullCls ← IO.FS.readBinFile clsPath
          let len := (jNat? b "length").getD (fullData.size - min off fullData.size)
          let hi := min fullData.size (off + len)
          let view : AIRLean.Verdict.StageD.View :=
            { data := fullData.extract off hi, cls := fullCls.extract off hi }
          viewsMap := viewsMap.insert bIdx view
          bindings := bindings ++ [{ index := bIdx, offset := off, bufferId := s!"alloc:{allocId}" }]
          if !indices.contains bIdx then indices := indices ++ [bIdx]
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
      let cs := AIRLean.Verdict.StageD.caps code fixupCount facts false
      let apple := codeTag.startsWith "lib:/System/"
      let mut outFs : Array PipelineFinding := #[]
      let mut outSs : Array AIRLean.Verdict.Seal.Record := #[]
      for (bIdx, elems) in cl.exact do
        let fnd := AIRLean.Verdict.StageD.found launch run cs false bIdx false (cl.kinds.lookup bIdx) elems []
        let tier := normalizeTier fnd.tier
        let rule := fnd.rule.getD "gpu-interp-mismatch"
        let sigs := fnd.sigs.filterMap id
        let det := Json.mkObj ([
          ("source", .str "diffexec"), ("rule", .str rule), ("path", .str "exact"),
          ("caps", jStrArr cs), ("buffer_index", .num bIdx), ("n_elements", .num elems.length)
        ] ++ (if sigs.isEmpty then [] else [("signature", jStrArr sigs)])
          ++ (if codeTag.isEmpty then [] else [("code", .str codeTag)])
          ++ (if apple then [("apple_code", .bool true)] else []))
        let pf : PipelineFinding := ({
          tier, kind := "gpu-interp-mismatch", kernel, rule,
          message := s!"Stage D mismatch in buffer({bIdx}): {elems.length} element(s) differ between GPU and AIR interpreter",
          source := "diffexec", seq := seq?, details := det : PipelineFinding
        }).withFingerprint
        outFs := outFs.push pf
        if tier == .confirmed then
          let srec : AIRLean.Verdict.Seal.Record := {
            decider := "verdictcheck", source := "diffexec", kind := "gpu-interp-mismatch",
            tier := AIRLean.Verdict.Seal.CONFIRMED, kernel, rule
          }
          AIRLean.Verdict.Seal.appendRecord srec
          outSs := outSs.push srec
      pure (.ok (outFs.toList, outSs.toList))
  catch e => pure (.error s!"Stage D failed: {e}")

private structure DispatchRunOut where
  findings : Array PipelineFinding := #[]
  seals : Array AIRLean.Verdict.Seal.Record := #[]
  fact : AIRLean.Coverage.Fact
  notes : Array String := #[]
  stageAReplayed : Bool := false
  stageAErr : Bool := false
  stageAValHits : Nat := 0
  stageADevice : String := ""
  stageAGpuFamily : String := ""
  stageCRan : Bool := false
  stageCErr : Bool := false
  stageDCompared : Bool := false
  stageDErr : Bool := false

private def analyzeSingleDispatchIO (rec : AIRLean.Rec.Recording) (rawJson : Json) (d : AIRLean.Rec.Dispatch)
    (llRes? : Option (Except String String)) (workDir : String) (opts : PipelineOpts)
    (gpuEnabled : Bool) (runDiffexec : Bool) (totalTgs : Nat) (allExact : Bool) : IO DispatchRunOut := do
  let mut findings : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  let mut caseDir? : Option (System.FilePath × AIRLean.IR.Module) := none
  let mut atomics? : Option Bool := none
  let mut stageCRan := false; let mut stageCErr := false
  let codeTag := match d.libraryPath with | some p => "lib:" ++ p | none => ""
  let fixupCount := (jArr rawJson "pointer_fixups").length
  let mkFact (how unsup err : String) (ll : Bool) (run : Nat) (replay : Option String) :
      AIRLean.Coverage.Fact :=
    let rep? : Option AIRLean.Coverage.Rep :=
      if opts.sem then
        some { how, unsupported := unsup, error := err, ll, own := true,
               run, total := totalTgs, timeLimited := false, exact := allExact }
      else none
    { sel := .chosen, skipped := !allExact, replay, rep := rep? }
  let (how, unsup, err, llOk, runTgs) ← match llRes? with
    | none => pure ("", "", "", false, 0)
    | some (.error e) => pure ("compile", "", e, false, 0)
    | some (.ok llPath) =>
      match ← buildRecordedCaseDir rec rawJson d workDir llPath opts with
      | .error e =>
        if e.startsWith "unsupported: " then pure ("case", (e.drop 13).toString, "", true, 0)
        else pure ("case", "", e, true, 0)
      | .ok (caseDir, mod) =>
        caseDir? := some (caseDir, mod)
        atomics? := (AIRLean.Verdict.StageD.Code.ofModule mod d.kernel).atomics
        let (lintFs, lintSeals) ← lintModuleWithSealsIO mod (some d.kernel) (some d.seq) codeTag
        findings := findings ++ lintFs.toArray
        seals := seals ++ lintSeals.toArray
        let (howB, uB, erB, rtB) ← if !opts.sem then pure ("", "", "", 0)
          else match ← runStageBOnCaseDir caseDir with
            | .error e => pure ("stageb", "", e, 0)
            | .ok evJson =>
              let statusStr := jStr evJson "status"
              let bufsMat ← d.buffers.mapM (materializeBinding rec)
              let resMat ← d.resources.mapM (materializeBinding rec)
              let dMat : AIRLean.Rec.Dispatch := { d with buffers := bufsMat, resources := resMat }
              let matAll := (bufsMat ++ resMat).toList
              let bytesOf (b : AIRLean.Rec.Binding) : AIRLean.Check.Replay.Bytes :=
                match matAll.find? fun x => x.index == b.index && x.bufferId == b.bufferId with
                | some m =>
                  let bd := match m.data with | some (.bytes bs) => some bs | _ => none
                  let bb := match m.before with | some (.bytes bs) => some bs | _ => none
                  { data := bd, before := bb, exact := m.valid }
                | none => { data := none, before := none, exact := b.valid }
              let (stageBFindings, stageBSeals, checkNotes) ←
                verifyStageBFindingsWithAirCheck mod dMat rawJson bytesOf evJson d.kernel (some d.seq) codeTag
              findings := findings ++ stageBFindings.toArray
              seals := seals ++ stageBSeals.toArray
              notes := notes ++ checkNotes.toArray
              let rt := (jArr? evJson "threadgroups").elim
                (if statusStr == "ok" then min totalTgs opts.maxTgs else 0) (·.length)
              let u := if statusStr == "unsupported" && stageBFindings.isEmpty then jStr evJson "reason" "unsupported" else ""
              let er := if statusStr == "error" then jStr evJson "reason" "error" else ""
              pure ("stageb", u, er, rt)
        if opts.symbolic then
          match ← runStageCOnCaseDir caseDir opts.cadical with
          | .ok symJson =>
            stageCRan := true
            let (symFs, symSeals) ← verifyStageCFindingsWithSealsIO symJson d.kernel (some d.seq) codeTag
            findings := findings ++ symFs.toArray
            seals := seals ++ symSeals.toArray
            if jStr symJson "status" != "ok" && symFs.isEmpty then stageCErr := true
          | .error e =>
            stageCErr := true
            notes := notes.push s!"symbolic check skipped for {d.kernel}: {e}"
        pure (howB, uB, erB, true, rtB)
  let mut stageAReplayed := false; let mut stageAErr := false; let mut stageAValHits := 0
  let mut stageADevice := ""; let mut stageAGpuFamily := ""
  let mut gpuDumps : Array (List (Nat × ByteArray)) := #[]
  let mut replayCov? : Option String := none
  if gpuEnabled then
    let replayDir := workDir ++ "/gpu-replay"
    match ← buildRecordedReplaySpec rec rawJson d replayDir with
    | .error e =>
      stageAErr := true
      replayCov? := some e
      notes := notes.push s!"Stage A replay skipped for {d.kernel}: {e}"
    | .ok (rSpec, replayExact, hasFixups) =>
      let dumpBase? := if runDiffexec then some (replayDir ++ "/dumps") else none
      if let some db := dumpBase? then try IO.FS.createDirAll db catch _ => pure ()
      let aOut ← runStageAReplayIO rSpec (allExact && replayExact) atomics? (hasFixups || fixupCount > 0)
        (some d.seq) codeTag opts.repeats dumpBase? opts.hostBin
      stageAReplayed := aOut.replayed
      stageAErr := !aOut.ok || aOut.error?.isSome
      stageAValHits := aOut.validationHits
      stageADevice := aOut.device
      stageAGpuFamily := aOut.gpuFamily
      gpuDumps := aOut.gpuDumps
      findings := findings ++ aOut.findings.toArray
      seals := seals ++ aOut.seals.toArray
      if let some ae := aOut.error? then notes := notes.push s!"Stage A replay error for {d.kernel}: {ae}"
      replayCov? := if aOut.ok then none else some (aOut.error?.getD "not replayed")
  let mut stageDCompared := false; let mut stageDErr := false
  if runDiffexec then
    match caseDir? with
    | none =>
      stageDErr := true
      notes := notes.push s!"Stage D skipped for {d.kernel}: no AIR case available"
    | some (caseDir, mod) =>
      if gpuDumps.isEmpty then
        stageDErr := true
        notes := notes.push s!"Stage D skipped for {d.kernel}: GPU replay produced no output dumps"
      else
        match ← runStageDDiffExecIO caseDir mod d.kernel totalTgs gpuDumps fixupCount (some d.seq) codeTag with
        | .ok (dFs, dSs) =>
          stageDCompared := true
          findings := findings ++ dFs.toArray
          seals := seals ++ dSs.toArray
        | .error e =>
          stageDErr := true
          notes := notes.push s!"Stage D error for {d.kernel}: {e}"
  try IO.FS.removeDirAll workDir catch _ => pure ()
  pure {
    findings, seals, fact := mkFact how unsup err llOk runTgs replayCov?, notes,
    stageAReplayed, stageAErr, stageAValHits, stageADevice, stageAGpuFamily,
    stageCRan, stageCErr, stageDCompared, stageDErr
  }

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
  let mut emittedSeals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut hazardSummary? : Option Json := none
  let hasEvents := eventsText?.isSome
  let mut eventsParseOk := false
  let mut orderingChecked := false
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
        eventsParseOk := true
        -- With ≤ 1 GPU operation there are zero inter-dispatch pairs to order; multi-op traces
        -- require full per-pair CmdOrder+AIR access-set checking (`hazardcheck`).
        orderingChecked := trace.ops.length ≤ 1
        if !orderingChecked then
          notes := notes.push s!"inter-dispatch ordering incomplete ({trace.ops.length} ops in events trace; pair ordering requires hazardcheck)"
        let launchViols := AIRLean.Hazard.TraceExtract.extractLaunchViolations trace
        let gpuErrs := AIRLean.Hazard.TraceExtract.extractGpuErrors trace
        let remObs := AIRLean.Hazard.TraceExtract.extractRemanence trace
        let ringObs := AIRLean.Hazard.TraceExtract.extractFrameRing trace trace.frameSlots
        let assumptions := AIRLean.Hazard.TraceExtract.buildHazardAssumptions trace
        for v in launchViols do
          let (pf, s?) := launchViolationToFindingWithSeal v
          rawFindings := rawFindings.push pf
          if let some s := s? then
            AIRLean.Verdict.Seal.appendRecord s
            emittedSeals := emittedSeals.push s
        for ge in gpuErrs do
          let (pf, s?) := gpuErrorToFindingWithSeal ge
          rawFindings := rawFindings.push pf
          if let some s := s? then
            AIRLean.Verdict.Seal.appendRecord s
            emittedSeals := emittedSeals.push s
        hazardSummary? := some (Json.mkObj [
          ("launch_violations", .num launchViols.length), ("gpu_errors", .num gpuErrs.length),
          ("remanence_obligations", .num remObs.length), ("frame_ring_obligations", .num ringObs.length),
          ("ordering_checked", .bool orderingChecked),
          ("assumptions", AIRLean.Hazard.TraceExtract.hazardAssumptionsToJson assumptions)
        ])
  let noGpuEnv ← IO.getEnv "AIRLEAN_NO_GPU"
  let gpuInfo? : Option Json ←
    if (opts.gpu || opts.diffexec) && noGpuEnv != some "1" then
      match ← runMetalHostInfo opts.hostBin with
      | .ok j => pure (if jBool j "available" true && jBool j "ok" true then some j else none)
      | .error msg => notes := notes.push s!"GPU stage unavailable: {msg}"; pure none
    else pure none
  let gpuEnabled := (opts.gpu || opts.diffexec) && gpuInfo?.isSome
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
  let recOpenRes : Except String AIRLean.Rec.Recording ←
    try Except.ok <$> AIRLean.Rec.Recording.open recPath catch e => pure (.error (toString e))
  match recOpenRes with
  | .error e => toolFailures := toolFailures.push s!"recording reader failed: {e}"
  | .ok rec =>
    let dispatches ← try rec.forDispatches #[] fun acc _ rawBytes d => do
        let rawJson := match AIRLean.Rec.parseLine rawBytes with | .ok j => j | .error _ => Json.mkObj []
        pure (acc.push (rawJson, d))
      catch e => toolFailures := toolFailures.push s!"failed iterating dispatches: {e}"; pure #[]
    let mut workItems : Array (Nat × Json × AIRLean.Rec.Dispatch × Option (Except String String) × String × Bool × Nat × Bool) := #[]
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
          let (pf, s?) := launchViolationToFindingWithSeal v
          rawFindings := rawFindings.push pf
          if let some s := s? then
            AIRLean.Verdict.Seal.appendRecord s
            emittedSeals := emittedSeals.push s
      let seenCount := perKernelSeen.getD d.kernel 0
      if !kernelMatchesFilter opts d.kernel || !(opts.maxPerKernel.elim true (seenCount < ·)) then
        covFacts := covFacts.push { sel := .filtered, rep := none, skipped := false, replay := none }
        continue
      perKernelSeen := perKernelSeen.insert d.kernel (seenCount + 1)
      let (tpgX, tpgY, tpgZ) := parseDim3List d.threadgroupsPerGrid.toList (1, 1, 1)
      let totalTgs := max 1 (tpgX * tpgY * tpgZ)
      let allExact := d.buffers.all (·.valid)
      let runDiffThis := opts.diffexec && opts.diffexecMax.elim true (stageDTotal < ·)
      if opts.gpu || runDiffThis then stageATotal := stageATotal + 1
      if opts.symbolic then stageCTotal := stageCTotal + 1
      if runDiffThis then stageDTotal := stageDTotal + 1
      if !opts.sem && !opts.symbolic && !gpuEnabled then
        covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
        continue
      let needAir := opts.sem || opts.symbolic || runDiffThis
      let (llRes?, airCache') ← if !needAir then pure (none, airCache) else do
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
        let (r, c') ← match d.source, d.libraryPath with
          | some srcTxt, _ =>
            getOrBuildAir ("src:" ++ AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash srcTxt.toUTF8))
              (fun itemDir => do
                let mp := s!"{itemDir}/kernel.metal"; let lp := s!"{itemDir}/kernel.ll"
                IO.FS.writeFile mp srcTxt; (·.map fun _ => lp) <$> compileMetalToLl mp lp) airCache
          | none, some libPath =>
            if libPath.startsWith "/System/" && !opts.appleAir then
              pure (.error "Apple system library skipped (pass --apple-air to inspect)", airCache)
            else
              getOrBuildAir s!"lib:{libPath}:{d.kernel}" (fun itemDir => extractAirFromPath libPath itemDir (some d.kernel)) airCache
          | none, none => pure (.error "no source or library path recorded", airCache)
        pure (some r, c')
      airCache := airCache'
      let factIdx := covFacts.size
      covFacts := covFacts.push { sel := .chosen, rep := none, skipped := !allExact, replay := none }
      workItems := workItems.push (factIdx, rawJson, d, llRes?, (runTmpDir / s!"pipe-{factIdx}-{d.seq}").toString, runDiffThis, totalTgs, allExact)
    let mut runOutputs : Array (Nat × DispatchRunOut) := #[]
    if h1 : workItems.size == 1 then
      let (factIdx, rawJson, d, llRes?, workDir, runDiffThis, totalTgs, allExact) := workItems[0]'(by have := beq_iff_eq.mp h1; omega)
      let o ← analyzeSingleDispatchIO rec rawJson d llRes? workDir opts gpuEnabled runDiffThis totalTgs allExact
      runOutputs := runOutputs.push (factIdx, o)
    else if workItems.size > 1 then
      let batchSize := if gpuEnabled then 1 else max 1 opts.workers
      let mut start : Nat := 0
      while start < workItems.size do
        let stop := min workItems.size (start + batchSize)
        let mut tasks : Array (Nat × Task (Except IO.Error DispatchRunOut)) := #[]
        for idx in [start:stop] do
          if hIdx : idx < workItems.size then
            let (factIdx, rawJson, d, llRes?, workDir, runDiffThis, totalTgs, allExact) := workItems[idx]
            let t ← IO.asTask (prio := .dedicated)
              (analyzeSingleDispatchIO rec rawJson d llRes? workDir opts gpuEnabled runDiffThis totalTgs allExact)
            tasks := tasks.push (factIdx, t)
        for (factIdx, t) in tasks do
          match t.get with
          | .ok o => runOutputs := runOutputs.push (factIdx, o)
          | .error e => toolFailures := toolFailures.push s!"parallel dispatch task failed: {e}"
        start := stop
    for (factIdx, o) in runOutputs do
      covFacts := covFacts.set! factIdx o.fact
      rawFindings := rawFindings ++ o.findings
      emittedSeals := emittedSeals ++ o.seals
      notes := notes ++ o.notes
      if o.stageAReplayed then stageAReplayed := stageAReplayed + 1
      if o.stageAErr then stageAErrors := stageAErrors + 1
      stageAValHits := stageAValHits + o.stageAValHits
      if !o.stageADevice.isEmpty then gpuDeviceName := o.stageADevice
      if !o.stageAGpuFamily.isEmpty then gpuFamilyName := o.stageAGpuFamily
      if o.stageCRan then stageCRan := stageCRan + 1
      if o.stageCErr then stageCErrors := stageCErrors + 1
      if o.stageDCompared then stageDCompared := stageDCompared + 1
      if o.stageDErr then stageDErrors := stageDErrors + 1
  try IO.FS.removeDirAll runTmpDir catch _ => pure ()
  let (hostMacos, hostBuild) ← detectMacosBuildIO
  let (activeProfile?, macosVer) := resolveActiveProfile opts.targetProfile gpuInfo? hostMacos hostBuild
  let (gatedFindings, gateNotes) ←
    gateAndSealFindings opts.preview activeProfile? macosVer emittedSeals.toList rawFindings.toList
  notes := notes ++ gateNotes.toArray
  let claims := AIRLean.Coverage.claims opts.sem covFacts.toList
  let coverage := PipelineCoverage.ofClaims claims
  if coverage.launches > 0 && opts.sem && claims.nothing && stageAReplayed == 0 then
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
    stageA := decideReplayStageStatus opts.gpu
      (hasActiveFor fun s => s == "gpu" || s == "gpu-validation" || s == "gpu-nondeterminism")
      stageAReplayed stageATotal stageAErrors,
    stageB := decideEvalStageStatus opts.sem (hasActiveFor (fun s => s == "sem" || s == "lint"))
      (coverage.launches > 0 && !claims.nothing) covIncomplete,
    stageC := decideReplayStageStatus opts.symbolic (hasActiveFor (· == "symb"))
      stageCRan stageCTotal stageCErrors,
    stageD := decideReplayStageStatus opts.diffexec
      (hasActiveFor (· == "diffexec")) stageDCompared stageDTotal stageDErrors,
    interDispatch := decideInterDispatchStatus (!opts.noHazard)
      (hasActiveFor (fun s => s == "launch" || s == "hazard" || s == "hazard-launch" || s == "hazard-gpu-error"))
      hasEvents eventsParseOk orderingChecked
  }
  let gpuReplaySummary? : Option Json :=
    if !opts.gpu && !opts.diffexec then none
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
    findings := finalFindings, groups, coverage, toolFailures := toolFailuresL,
    untrusted := untrustedL, notes := notes.toList,
    recordingInfo := some recInfo.toJson, hazardSummary := hazardSummary?,
    gpuReplay := gpuReplaySummary?, checks
  })

end AIRLean.Native.Pipeline
