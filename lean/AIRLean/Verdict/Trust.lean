import Lean.Data.Json
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.Guards

/-!
# Per-finding trust records (`details.trust`)

Maps every producer (`source`), finding `kind`, and `rule` to the Lean decider, proved Lean
theorems, and hardware/model assumptions that back a `CONFIRMED` or `DEFINITE` verdict
(`docs/lean.md`, "Trust base").
-/

namespace AIRLean.Verdict.Trust
open Lean AIRLean.Verdict

structure TrustRecord where
  decider : String
  theorems : List String
  assumptions : List String
  deriving Repr, DecidableEq

def TrustRecord.toJson (t : TrustRecord) : Json :=
  Json.mkObj [
    ("decider", .str t.decider),
    ("theorems", .arr (t.theorems.map .str).toArray),
    ("assumptions", .arr (t.assumptions.map .str).toArray)
  ]

/-- Hardware/model assumptions for a rule id (measured rules vs specification-only). -/
def ruleAssumptions (source rule : String) : List String :=
  if measuredRules.contains rule then
    match rule with
    | "dispatch-race" | "dispatch-race-war-waw" => ["A-ORDER", "A-OVERLAP"]
    | "launch-threads" | "launch-tg-memory" => ["A-LAUNCH-LIMITS"]
    | "grid-axis-wrap" => ["A-GRID-WRAP"]
    | "gpu-interp-mismatch" => ["A-APPLE-FLOAT", "A-MEASURED"]
    | "misaligned-merged-load" => ["A-MERGED-LOAD"]
    | _ => ["A-MEASURED"]
  else if source == "sem" || source == "tensor-op" then
    ["A-LLVM14", "A-APPLE-FLOAT"]
  else if source == "fuzz" then
    ["A-IEEE754", "A-APPLE-FLOAT"]
  else []

/-- Per-finding trust record naming the Lean decider, proved theorems, and assumptions. -/
def forFinding (source kind rule : String) : TrustRecord :=
  let a := ruleAssumptions source rule
  match source with
  | "sem" =>
    match kind with
    | "race" | "race-threadgroup" | "race-device" =>
      { decider := "airlean-check",
        theorems := if rule == "race-texture" then
          ["AIRLean.Check.Replay.judgeTexRace_confirmed",
           "AIRLean.Sem.FinderSound.texFnd_race_definite"]
        else
          ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed",
           "AIRLean.Check.Relaxed.judge_relaxed"],
        assumptions := a }
    | "barrier-divergence" =>
      { decider := "airlean-check",
        theorems := if rule == "simdgroup-barrier-divergence" then
          ["AIRLean.Check.Replay.judgeSimdBarrier_confirmed",
           "AIRLean.Sem.FinderSound.simdBarCheck_defOK"]
        else
          ["AIRLean.Check.Replay.judgeBarrier_confirmed", "AIRLean.Barriers.same_sites_no_report"],
        assumptions := a }
    | "misaligned" =>
      { decider := "airlean-check",
        theorems := ["AIRLean.Check.Replay.judgeMisaligned_confirmed"],
        assumptions := a }
    | "inactive-lane" | "uninit-read" | "undef-use" =>
      { decider := "airlean-check",
        theorems := ["AIRLean.Check.Replay.judgeDiff_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"],
        assumptions := a }
    | "stale-tensor" =>
      { decider := "airlean-check",
        theorems := ["AIRLean.Check.Replay.judgeStale_confirmed"],
        assumptions := a }
    | "non-resident" =>
      { decider := "airlean-check",
        theorems := ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"],
        assumptions := a }
    | "infinite-loop" =>
      { decider := "airlean-check",
        theorems := ["AIRLean.Check.Replay.proveCycleReplay_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"],
        assumptions := a }
    | _ =>
      { decider := "airlean-check",
        theorems := ["AIRLean.Check.Replay.judge_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds",
                     "AIRLean.Sem.EvalModel.eval_ni_concrete"],
        assumptions := a }
  | "tensor-op" =>
    { decider := "airlean-check",
      theorems := ["AIRLean.Check.Replay.judge_confirmed",
                   "AIRLean.Check.Replay.judgeTensorScope_confirmed",
                   "AIRLean.Check.Replay.judgeTensorUniform_confirmed",
                   "AIRLean.Sem.TensorProof.slice_positiveStrided",
                   "AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds"],
      assumptions := a }
  | "hazard-sem" =>
    { decider := "airlean-check",
      theorems := ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed",
                   "AIRLean.Check.Relaxed.judge_relaxed"],
      assumptions := a }
  | "api-residency" =>
    { decider := "airlean-check",
      theorems := ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"],
      assumptions := a }
  | "launch" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.launch_pass", "AIRLean.Verdict.gridLosses_wrap"],
      assumptions := a }
  | "symb" =>
    { decider := "symbcheck",
      theorems := ["AIRLean.Symb.SymEval.concrete_sound_of_check_opt"],
      assumptions := ["A-LLVM14"] }
  | "lint" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.Lint.findings_sound"],
      assumptions := a }
  | "hazard" =>
    { decider := "hazardcheck",
      theorems := ["AIRLean.HazardRules.race_definite", "AIRLean.CmdOrder.verdictFast_sound"],
      assumptions := a }
  | "hazard-launch" =>
    { decider := "hazardcheck",
      theorems := ["AIRLean.HazardRules.Launch.threads_definite", "AIRLean.HazardRules.Launch.tgmem_definite"],
      assumptions := a }
  | "hazard-gpu-error" =>
    { decider := "hazardcheck",
      theorems := ["AIRLean.HazardRules.gpu_error_confirmed"],
      assumptions := a }
  | "hazard-host" =>
    { decider := "hazardcheck",
      theorems := ["AIRLean.HazardRules.host_definite"],
      assumptions := a }
  | "hazard-unwritten" =>
    { decider := "hazardcheck",
      theorems := ["AIRLean.HazardRules.unwritten_definite"],
      assumptions := a }
  | "api-lifetime" =>
    { decider := "apicheck",
      theorems := ["AIRLean.ApiRules.definite_sound", "AIRLean.ApiRules.uafRows_sound"],
      assumptions := [] }
  | "api-concurrent" =>
    { decider := "apicheck",
      theorems := ["AIRLean.ApiRules.concurrent_sound"],
      assumptions := [] }
  | "api-validation" =>
    { decider := "apicheck",
      theorems := ["AIRLean.ApiRules.validationRows_sound"],
      assumptions := [] }
  | "gpu-validation" | "live-validation" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.validation_confirmed", "AIRLean.Verdict.live_confirmed"],
      assumptions := ["A-GPU-VALIDATION"] }
  | "gpu-nondeterminism" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.nondet_confirmed", "AIRLean.Verdict.AirFacts.nondet_atomics_free"],
      assumptions := ["A-DETERMINISTIC-NO-ATOMICS"] }
  | "diffexec" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.decide_confirmed", "AIRLean.Verdict.StageD.found_confirmed"],
      assumptions := a }
  | "non-interference" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.Observed.non_interference_confirmed"],
      assumptions := ["A-GPU-OBSERVATION"] }
  | "layout-replay" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.Observed.layout_replay_confirmed"],
      assumptions := ["A-GPU-OBSERVATION"] }
  | "op-cpu-check" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.FuzzGate.rule_confirmed"],
      assumptions := ["A-GPU-OBSERVATION"] }
  | "build-fail" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit"],
      assumptions := [] }
  | "kernel-identity" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.KernelIdentity.definite_sound"],
      assumptions := [] }
  | "fuzz" =>
    { decider := "fuzzcheck",
      theorems := ["AIRLean.Fuzz.decideExact_confirmed_ne", "AIRLean.Verdict.FuzzGate.rule_confirmed"],
      assumptions := a }
  | "observed" =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.Observed.confirmed_all"],
      assumptions := ["A-GPU-OBSERVATION"] }
  | "overflow" =>
    { decider := "overflowcheck",
      theorems := ["AIRLean.Overflow.definite_sound", "AIRLean.Overflow.run_ni"],
      assumptions := ["A-LLVM14"] }
  | _ =>
    { decider := "verdictcheck",
      theorems := ["AIRLean.Verdict.violation_unknown_source"],
      assumptions := a }

def answer (j : Json) : Json :=
  let str (k : String) : String := match get j k with | .str s => s | _ => ""
  let tr := forFinding (str "source") (str "kind") (str "rule")
  Json.mkObj [("trust", tr.toJson)]

theorem forFinding_decider_nonempty (source kind rule : String) :
    (forFinding source kind rule).decider ≠ "" := by
  unfold forFinding
  split <;> first | (split <;> simp) | simp

theorem forFinding_theorems_nonempty (source kind rule : String) :
    (forFinding source kind rule).theorems ≠ [] := by
  unfold forFinding
  split <;> first | (split <;> first | (split <;> simp) | simp) | simp

end AIRLean.Verdict.Trust
