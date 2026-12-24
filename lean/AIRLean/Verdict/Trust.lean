import Lean.Data.Json
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.Guards
import AIRLean.Verdict.Assumptions

/-!
# Per-finding trust records (`details.trust`)

Maps every producer (`source`), finding `kind`, and `rule` to the Lean decider, proved Lean
theorems, and canonical hardware/model assumptions (`Verdict/Assumptions.lean`) that back a
`CONFIRMED` or `DEFINITE` verdict (`docs/lean.md`, "Trust base").
-/

namespace AIRLean.Verdict.Trust
open Lean AIRLean.Verdict

abbrev AssumptionState := Assumptions.AssumptionState

structure TrustRecord where
  decider : String
  theorems : List String
  assumptions : List String
  assumptionStates : List (String × Assumptions.TriggerState)
  deriving Repr, DecidableEq

def TrustRecord.toJson (t : TrustRecord) : Json :=
  Json.mkObj [
    ("decider", .str t.decider),
    ("theorems", .arr (t.theorems.map .str).toArray),
    ("assumptions", .arr (t.assumptions.map .str).toArray),
    ("assumption_states", .arr (t.assumptionStates.map fun (id, st) =>
      Json.mkObj [("id", .str id), ("triggered", st.toJson)]).toArray)
  ]

/-- Exhaustive default status over all 25 canonical assumption IDs given `(source, rule)`.
`triggered` when the rule/producer unconditionally relies on the assumption, `unknown` when
whether the assumption was exercised depends on runtime kernel/trace behaviour not visible from
`(source, rule)` alone. Any unregistered ID fails closed to `unknown`. -/
def defaultTriggerState (source rule id : String) : Assumptions.TriggerState :=
  match id with
  | "A-MEM" => .triggered
  | "A-SIMD" => if rule == "simdgroup-barrier-divergence" then .triggered else .unknown
  | "A-CMD" => .triggered
  | "A-OBS" => .triggered
  | "A-REPORT" => .triggered
  | "A-RETAIN" => .triggered
  | "A-RES" => .triggered
  | "A-ACCESS" => .triggered
  | "A-OBE" => .unknown
  | "A-RLX" => if rule == "race-relaxed-flag" then .triggered else .unknown
  | "A-REPLAY" => .triggered
  | "A-LLVM14" => .triggered
  | "A-APPLE-FLOAT" =>
    if source == "fuzz" || rule == "gpu-interp-mismatch" || rule == "format-signature" then
      .triggered
    else
      .unknown
  | "A-IEEE754" => .triggered
  | "A-MEASURED" => .triggered
  | "A-LAUNCH-LIMITS" => .triggered
  | "A-GRID-WRAP" => .triggered
  | "A-MERGED-LOAD" => .triggered
  | "A-GPU-VALIDATION" => .triggered
  | "A-DETERMINISTIC-NO-ATOMICS" => .triggered
  | "A-GPU-OBSERVATION" => .triggered
  | "A-HOST-CONTRACT" => .triggered
  | "A-IDEAL-REAL" => if rule == "ideal-real" then .triggered else .unknown
  | "A-PROVE-DISJOINT-BUFS" => .triggered
  | "A-OPAQUE-POINTWISE" => if source == "prove" then .triggered else .unknown
  | _ => .unknown

/-- Observed runtime / static IR facts used to refine per-finding assumption trigger states. -/
structure RuntimeFacts where
  atomicsFree : Bool := false
  usesFloat : Bool := true
  usedMathTable : Bool := false
  usedRcpTable : Bool := false
  idealReal : Bool := false
  aliasedBuffers : Bool := false
  multiBackingBufs : Bool := true
  deriving Repr, DecidableEq, BEq

def RuntimeFacts.ofJson (j : Json) : RuntimeFacts :=
  let flag (k : String) (d : Bool) : Bool :=
    match get j k with
    | .bool b => b
    | _ => d
  { atomicsFree := flag "atomics_free" false
    usesFloat := flag "uses_float" true
    usedMathTable := flag "used_math_table" false
    usedRcpTable := flag "used_rcp_table" false
    idealReal := flag "ideal_real" false
    aliasedBuffers := flag "aliased_buffers" false
    multiBackingBufs := flag "multi_backing_bufs" true }

/-- True when `id`'s runtime dependency is active (and not violated) under `rf`. -/
def factActive (rf : RuntimeFacts) (id : String) : Bool :=
  match id with
  | "A-RLX" => !rf.atomicsFree
  | "A-APPLE-FLOAT" => rf.usesFloat || rf.usedMathTable || rf.usedRcpTable
  | "A-IEEE754" => rf.usesFloat || rf.usedMathTable || rf.usedRcpTable
  | "A-IDEAL-REAL" => rf.idealReal
  | "A-PROVE-DISJOINT-BUFS" => !rf.aliasedBuffers && rf.multiBackingBufs
  | _ => true

/-- Refine one assumption's trigger state using observed runtime facts `rf`.
For `A-PROVE-DISJOINT-BUFS`:
* `aliasedBuffers = true` -> `.violated` (observed aliasing breaks disjointness and blocks strong tiers);
* `multiBackingBufs = false` -> `.notApplicable` (single backing buffer cannot alias another);
* otherwise preserves `st`. -/
def refineOne (rf : RuntimeFacts) (id : String) (st : AssumptionState) : AssumptionState :=
  match id with
  | "A-RLX" => if rf.atomicsFree then .notApplicable else st
  | "A-APPLE-FLOAT" =>
    if rf.usedMathTable || rf.usedRcpTable then .triggered
    else if !rf.usesFloat then .notApplicable
    else st
  | "A-IEEE754" =>
    if !rf.usesFloat && !rf.usedMathTable && !rf.usedRcpTable then .notApplicable
    else st
  | "A-IDEAL-REAL" =>
    if rf.idealReal then .triggered else .notApplicable
  | "A-PROVE-DISJOINT-BUFS" =>
    if rf.aliasedBuffers then .violated
    else if !rf.multiBackingBufs then .notApplicable
    else st
  | _ => st

/-- True when any assumption in `states` is in the `.violated` state. -/
def hasViolatedState (states : List (String × AssumptionState)) : Bool :=
  states.any fun p => p.2 == .violated

/-- Gate a verdict tier against a trust record's `assumptionStates`: any `.violated` assumption
blocks `CONFIRMED`/`DEFINITE` and caps the tier at `SUSPECT`. -/
def gateTier (t : TrustRecord) (tier : String) : String :=
  if hasViolatedState t.assumptionStates && (tier == CONFIRMED || tier == DEFINITE) then SUSPECT
  else tier

/-- Refine every `(id, state)` entry of a trust record using observed `RuntimeFacts`. -/
def refineTriggerStates (rf : RuntimeFacts) (states : List (String × AssumptionState)) :
    List (String × AssumptionState) :=
  states.map fun (id, st) => (id, refineOne rf id st)

/-- Canonical deduplicated list of every Lean theorem cited across `forFinding`.
Every entry is audited in `lean/AxiomAudit.lean` to exist and use only `propext`,
`Classical.choice`, and `Quot.sound`. -/
def citedTheorems : List String := [
  "AIRLean.Check.Replay.judgeTexRace_confirmed",
  "AIRLean.Sem.FinderSound.texFnd_race_definite",
  "AIRLean.Check.Replay.judgeRace_confirmed",
  "AIRLean.Check.Race.judge_confirmed",
  "AIRLean.Check.Relaxed.judge_relaxed",
  "AIRLean.Check.Replay.judgeSimdBarrier_confirmed",
  "AIRLean.Sem.FinderSound.simdBarCheck_defOK",
  "AIRLean.Check.Replay.judgeBarrier_confirmed",
  "AIRLean.Barriers.same_sites_no_report",
  "AIRLean.Check.Replay.judgeMisaligned_confirmed",
  "AIRLean.Check.Replay.judgeDiff_confirmed",
  "AIRLean.Sem.Monitor.finding_definite_holds",
  "AIRLean.Check.Replay.judgeStale_confirmed",
  "AIRLean.ApiRules.residency_complete",
  "AIRLean.Check.Replay.judgeNonResident_confirmed",
  "AIRLean.Check.Replay.proveCycleReplay_confirmed",
  "AIRLean.Check.Replay.judge_confirmed",
  "AIRLean.Sem.EvalModel.eval_ni_concrete",
  "AIRLean.Check.Replay.judgeTensorScope_confirmed",
  "AIRLean.Check.Replay.judgeTensorUniform_confirmed",
  "AIRLean.Sem.TensorProof.slice_positiveStrided",
  "AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds",
  "AIRLean.Verdict.launch_pass",
  "AIRLean.Verdict.gridLosses_wrap",
  "AIRLean.Symb.SymEval.concrete_sound_of_check_opt",
  "AIRLean.Verdict.Lint.findings_sound",
  "AIRLean.HazardRules.race_definite",
  "AIRLean.CmdOrder.verdictFast_sound",
  "AIRLean.HazardRules.Launch.threads_definite",
  "AIRLean.HazardRules.Launch.tgmem_definite",
  "AIRLean.HazardRules.gpu_error_confirmed",
  "AIRLean.HazardRules.host_definite",
  "AIRLean.HazardRules.unwritten_definite",
  "AIRLean.ApiRules.definite_sound",
  "AIRLean.ApiRules.uafRows_sound",
  "AIRLean.ApiRules.concurrent_sound",
  "AIRLean.ApiRules.validationRows_sound",
  "AIRLean.Verdict.validation_confirmed",
  "AIRLean.Verdict.live_confirmed",
  "AIRLean.Verdict.nondet_confirmed",
  "AIRLean.Verdict.AirFacts.nondet_atomics_free",
  "AIRLean.Verdict.decide_confirmed",
  "AIRLean.Verdict.StageD.found_confirmed",
  "AIRLean.Verdict.Observed.non_interference_confirmed",
  "AIRLean.Verdict.Observed.layout_replay_confirmed",
  "AIRLean.Verdict.FuzzGate.rule_confirmed",
  "AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit",
  "AIRLean.Verdict.KernelIdentity.definite_sound",
  "AIRLean.Fuzz.decideExact_confirmed_ne",
  "AIRLean.Verdict.Observed.confirmed_all",
  "AIRLean.Overflow.definite_sound",
  "AIRLean.Overflow.run_ni",
  "AIRLean.Prove.prove_sound",
  "AIRLean.Prove.prove_sound_sliced",
  "AIRLean.Prove.proveEquiv_sound",
  "AIRLean.Prove.proveEquiv_sound_sliced",
  "AIRLean.Verdict.violation_unknown_source"
]

/-- Build a deduplicated `TrustRecord` with aligned `assumptionStates`. -/
def mkTrust (source rule decider : String) (theorems assumptions : List String) : TrustRecord :=
  let dedup := assumptions.eraseDups
  { decider, theorems, assumptions := dedup,
    assumptionStates := dedup.map fun id => (id, defaultTriggerState source rule id) }

/-- Hardware/model assumptions for a rule id (measured rules vs specification-only). -/
def ruleAssumptions (source rule : String) : List String :=
  if measuredRules.contains rule then
    match rule with
    | "dispatch-race" | "dispatch-race-war-waw" => ["A-CMD", "A-MEASURED"]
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
      mkTrust source rule "airlean-check"
        (if rule == "race-texture" then
          ["AIRLean.Check.Replay.judgeTexRace_confirmed",
           "AIRLean.Sem.FinderSound.texFnd_race_definite"]
        else
          ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed",
           "AIRLean.Check.Relaxed.judge_relaxed"])
        (a ++ ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"])
    | "barrier-divergence" =>
      mkTrust source rule "airlean-check"
        (if rule == "simdgroup-barrier-divergence" then
          ["AIRLean.Check.Replay.judgeSimdBarrier_confirmed",
           "AIRLean.Sem.FinderSound.simdBarCheck_defOK"]
        else
          ["AIRLean.Check.Replay.judgeBarrier_confirmed", "AIRLean.Barriers.same_sites_no_report"])
        (a ++ ["A-REPLAY"])
    | "misaligned" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeMisaligned_confirmed"]
        (a ++ ["A-REPLAY"])
    | "inactive-lane" | "uninit-read" | "undef-use" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeDiff_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"]
        (a ++ ["A-REPLAY"])
    | "stale-tensor" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeStale_confirmed"]
        (a ++ ["A-REPLAY"])
    | "non-resident" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"]
        (a ++ ["A-REPLAY"])
    | "infinite-loop" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.proveCycleReplay_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"]
        (a ++ ["A-REPLAY"])
    | _ =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judge_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds",
         "AIRLean.Sem.EvalModel.eval_ni_concrete"]
        (a ++ ["A-REPLAY"])
  | "tensor-op" =>
    mkTrust source rule "airlean-check"
      ["AIRLean.Check.Replay.judge_confirmed",
       "AIRLean.Check.Replay.judgeTensorScope_confirmed",
       "AIRLean.Check.Replay.judgeTensorUniform_confirmed",
       "AIRLean.Sem.TensorProof.slice_positiveStrided",
       "AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds"]
      a
  | "hazard-sem" =>
    mkTrust source rule "airlean-check"
      ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed",
       "AIRLean.Check.Relaxed.judge_relaxed"]
      (a ++ ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"])
  | "api-residency" =>
    mkTrust source rule "airlean-check"
      ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"]
      ["A-OBS", "A-RES", "A-ACCESS"]
  | "launch" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.launch_pass", "AIRLean.Verdict.gridLosses_wrap"]
      a
  | "symb" =>
    mkTrust source rule "symbcheck"
      ["AIRLean.Symb.SymEval.concrete_sound_of_check_opt"]
      (if rule == "symbolic-sizes" then ["A-LLVM14", "A-HOST-CONTRACT"] else ["A-LLVM14"])
  | "lint" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.Lint.findings_sound"]
      a
  | "hazard" =>
    mkTrust source rule "hazardcheck"
      ["AIRLean.HazardRules.race_definite", "AIRLean.CmdOrder.verdictFast_sound"]
      a
  | "hazard-launch" =>
    mkTrust source rule "hazardcheck"
      ["AIRLean.HazardRules.Launch.threads_definite", "AIRLean.HazardRules.Launch.tgmem_definite"]
      a
  | "hazard-gpu-error" =>
    mkTrust source rule "hazardcheck"
      ["AIRLean.HazardRules.gpu_error_confirmed"]
      a
  | "hazard-host" =>
    mkTrust source rule "hazardcheck"
      ["AIRLean.HazardRules.host_definite"]
      a
  | "hazard-unwritten" =>
    mkTrust source rule "hazardcheck"
      ["AIRLean.HazardRules.unwritten_definite"]
      a
  | "api-lifetime" =>
    mkTrust source rule "apicheck"
      ["AIRLean.ApiRules.definite_sound", "AIRLean.ApiRules.uafRows_sound"]
      ["A-OBS", "A-REPORT", "A-RETAIN", "A-ACCESS"]
  | "api-concurrent" =>
    mkTrust source rule "apicheck"
      ["AIRLean.ApiRules.concurrent_sound"]
      ["A-OBS", "A-REPORT"]
  | "api-validation" =>
    mkTrust source rule "apicheck"
      ["AIRLean.ApiRules.validationRows_sound"]
      ["A-OBS", "A-REPORT"]
  | "gpu-validation" | "live-validation" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.validation_confirmed", "AIRLean.Verdict.live_confirmed"]
      ["A-GPU-VALIDATION"]
  | "gpu-nondeterminism" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.nondet_confirmed", "AIRLean.Verdict.AirFacts.nondet_atomics_free"]
      ["A-DETERMINISTIC-NO-ATOMICS"]
  | "diffexec" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.decide_confirmed", "AIRLean.Verdict.StageD.found_confirmed"]
      a
  | "non-interference" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.Observed.non_interference_confirmed"]
      ["A-GPU-OBSERVATION"]
  | "layout-replay" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.Observed.layout_replay_confirmed"]
      ["A-GPU-OBSERVATION"]
  | "op-cpu-check" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.FuzzGate.rule_confirmed"]
      ["A-GPU-OBSERVATION"]
  | "build-fail" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit"]
      []
  | "kernel-identity" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.KernelIdentity.definite_sound"]
      []
  | "fuzz" =>
    mkTrust source rule "fuzzcheck"
      ["AIRLean.Fuzz.decideExact_confirmed_ne", "AIRLean.Verdict.FuzzGate.rule_confirmed"]
      a
  | "observed" =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.Observed.confirmed_all"]
      ["A-GPU-OBSERVATION"]
  | "overflow" =>
    mkTrust source rule "overflowcheck"
      ["AIRLean.Overflow.definite_sound", "AIRLean.Overflow.run_ni"]
      ["A-LLVM14"]
  | "prove" =>
    mkTrust source rule "proveCheck"
      (if rule == "equiv" || rule == "ideal-real" then
        ["AIRLean.Prove.proveEquiv_sound", "AIRLean.Prove.proveEquiv_sound_sliced"]
      else
        ["AIRLean.Prove.prove_sound", "AIRLean.Prove.prove_sound_sliced"])
      (if rule == "ideal-real" then
        ["A-IDEAL-REAL", "A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"]
      else
        ["A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"])
  | _ =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.violation_unknown_source"]
      a

/-- Enrich a base trust record with optional detail-level context (`symbolic-sizes` mode,
Stage B `lean` replay, and optional `RuntimeFacts` trigger-state refinement). -/
def forFindingWith (source kind rule : String) (symbolicSizes : Bool := false)
    (rf : Option RuntimeFacts := none) : TrustRecord :=
  let base := forFinding source kind rule
  let tr :=
    if source == "symb" && symbolicSizes && !base.assumptions.contains "A-HOST-CONTRACT" then
      mkTrust source rule base.decider base.theorems (base.assumptions ++ ["A-HOST-CONTRACT"])
    else
      base
  match rf with
  | some facts => { tr with assumptionStates := refineTriggerStates facts tr.assumptionStates }
  | none => tr

def answer (j : Json) : Json :=
  let str (k : String) : String := match get j k with | .str s => s | _ => ""
  let source := str "source"
  let kind := str "kind"
  let rule := str "rule"
  let symSizes :=
    rule == "symbolic-sizes" ||
    str "mode" == "symbolic-sizes" ||
    (match get j "symbolic_sizes" with | .bool b => b | _ => false) ||
    !(str "pre_sha256").isEmpty
  let rf : Option RuntimeFacts :=
    match get j "runtime_facts" with
    | .obj m => some (RuntimeFacts.ofJson (.obj m))
    | _ => none
  let tr := forFindingWith source kind rule symSizes rf
  Json.mkObj [("trust", tr.toJson)]

private theorem all_known_eraseDups {xs : List String}
    (h : ∀ id ∈ xs, Assumptions.isKnown id = true) :
    ∀ id ∈ xs.eraseDups, Assumptions.isKnown id = true := by
  intro id hid
  exact h id (List.mem_eraseDups.mp hid)

private theorem all_known_append {xs ys : List String}
    (hx : ∀ id ∈ xs, Assumptions.isKnown id = true)
    (hy : ∀ id ∈ ys, Assumptions.isKnown id = true) :
    ∀ id ∈ xs ++ ys, Assumptions.isKnown id = true := by
  intro id hid
  rcases List.mem_append.mp hid with h | h
  · exact hx id h
  · exact hy id h

theorem ruleAssumptions_known (source rule : String) :
    ∀ id ∈ ruleAssumptions source rule, Assumptions.isKnown id = true := by
  unfold ruleAssumptions
  split
  · split <;> decide
  · split
    · decide
    · split
      · decide
      · decide

theorem citedTheorems_nodup : citedTheorems.Nodup := by decide

theorem defaultTriggerState_unknown_unregistered (source rule id : String)
    (h : Assumptions.isKnown id = false) :
    defaultTriggerState source rule id = .unknown := by
  have hnotmem : id ∉ Assumptions.validIds := by
    intro hmem
    have hk : Assumptions.isKnown id = true := (Assumptions.isKnown_iff_mem id).mpr hmem
    rw [hk] at h
    contradiction
  unfold defaultTriggerState
  split <;> first
    | rfl
    | (exfalso; exact hnotmem (by decide))

theorem refineTriggerStates_ids (rf : RuntimeFacts) (states : List (String × AssumptionState)) :
    (refineTriggerStates rf states).map Prod.fst = states.map Prod.fst := by
  induction states with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk id st =>
      simp [refineTriggerStates]

theorem refineOne_atomicsFree_notApplicable (rf : RuntimeFacts) (h : rf.atomicsFree = true)
    (st : AssumptionState) :
    refineOne rf "A-RLX" st = .notApplicable := by
  simp [refineOne, h]

theorem refineOne_preserves_triggered (rf : RuntimeFacts) (id : String)
    (h : factActive rf id = true) :
    refineOne rf id .triggered = .triggered := by
  unfold factActive at h
  unfold refineOne
  split at h <;> simp_all
  · cases hmt : rf.usedMathTable <;> cases hrt : rf.usedRcpTable <;> simp_all
  · cases huf : rf.usesFloat <;> cases hmt : rf.usedMathTable <;>
      cases hrt : rf.usedRcpTable <;> simp_all

theorem refineTriggerStates_preserves_triggered (rf : RuntimeFacts)
    (states : List (String × AssumptionState)) (id : String)
    (hmem : (id, .triggered) ∈ states) (hact : factActive rf id = true) :
    (id, .triggered) ∈ refineTriggerStates rf states := by
  have h1 := refineOne_preserves_triggered rf id hact
  unfold refineTriggerStates
  exact List.mem_map.mpr ⟨(id, .triggered), hmem, by simp [h1]⟩

theorem forFinding_decider_nonempty (source kind rule : String) :
    (forFinding source kind rule).decider ≠ "" := by
  unfold forFinding
  split <;> first | (split <;> simp [mkTrust]) | simp [mkTrust]

theorem forFinding_theorems_nonempty (source kind rule : String) :
    (forFinding source kind rule).theorems ≠ [] := by
  unfold forFinding
  split <;> first
    | (split <;> dsimp only [mkTrust] <;> (first | (split <;> simp) | simp))
    | (dsimp only [mkTrust]; first | (split <;> simp) | simp)

theorem forFinding_theorems_in_cited (source kind rule : String) :
    ∀ t ∈ (forFinding source kind rule).theorems, t ∈ citedTheorems := by
  unfold forFinding
  dsimp only
  split <;> first
    | (split <;> dsimp only [mkTrust] <;> (first | (split <;> decide) | decide))
    | (dsimp only [mkTrust]; first | (split <;> decide) | decide)

theorem forFinding_assumptions_known (source kind rule : String) :
    ∀ id ∈ (forFinding source kind rule).assumptions, Assumptions.isKnown id = true := by
  have ha : ∀ id ∈ ruleAssumptions source rule, Assumptions.isKnown id = true :=
    ruleAssumptions_known source rule
  have hrep : ∀ id ∈ ruleAssumptions source rule ++ ["A-REPLAY"],
      Assumptions.isKnown id = true :=
    all_known_append ha (by decide)
  have hrace : ∀ id ∈ ruleAssumptions source rule ++ ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"],
      Assumptions.isKnown id = true :=
    all_known_append ha (by decide)
  unfold forFinding
  dsimp only
  split <;> first
    | (split <;> dsimp only [mkTrust] <;> apply all_known_eraseDups <;>
        (first | exact hrace | exact hrep | exact ha | decide))
    | (dsimp only [mkTrust]; apply all_known_eraseDups;
        (first | (split <;> decide) | exact hrace | exact hrep | exact ha | decide))

theorem forFinding_assumptionStates_ids (source kind rule : String) :
    (forFinding source kind rule).assumptionStates.map Prod.fst =
      (forFinding source kind rule).assumptions := by
  have hmap : ∀ (f : String → Assumptions.TriggerState) (l : List String),
      (l.map fun id => (id, f id)).map Prod.fst = l := by
    intro f l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hmk : ∀ (s r d : String) (ts xs : List String),
      (mkTrust s r d ts xs).assumptionStates.map Prod.fst =
        (mkTrust s r d ts xs).assumptions := by
    intro s r d ts xs
    exact hmap (defaultTriggerState s r) xs.eraseDups
  change (fun t : TrustRecord => t.assumptionStates.map Prod.fst = t.assumptions)
    (forFinding source kind rule)
  unfold forFinding
  dsimp only
  split <;> first | (split <;> exact hmk _ _ _ _ _) | exact hmk _ _ _ _ _

theorem forFinding_symb_sizes_has_host_contract (kind : String) :
    "A-HOST-CONTRACT" ∈ (forFinding "symb" kind "symbolic-sizes").assumptions := by
  simp [forFinding, mkTrust]

theorem forFinding_sem_has_replay (kind rule : String) :
    "A-REPLAY" ∈ (forFinding "sem" kind rule).assumptions := by
  simp only [forFinding]
  split <;> simp [mkTrust, List.mem_eraseDups]

theorem refineOne_disjointBufs_violated (rf : RuntimeFacts) (h : rf.aliasedBuffers = true)
    (st : AssumptionState) :
    refineOne rf "A-PROVE-DISJOINT-BUFS" st = .violated := by
  simp [refineOne, h]

theorem refineOne_disjointBufs_single_notApplicable (rf : RuntimeFacts)
    (ha : rf.aliasedBuffers = false) (hm : rf.multiBackingBufs = false) (st : AssumptionState) :
    refineOne rf "A-PROVE-DISJOINT-BUFS" st = .notApplicable := by
  simp [refineOne, ha, hm]

/-- **Soundness of `.violated` assumption gating**: any trust record containing a `.violated`
assumption blocks `CONFIRMED` and `DEFINITE`, capping the tier at `SUSPECT`. -/
theorem violated_blocks_strong_tier (t : TrustRecord) (id : String)
    (hv : (id, .violated) ∈ t.assumptionStates) {tier : String}
    (ht : tier = CONFIRMED ∨ tier = DEFINITE) :
    gateTier t tier = SUSPECT := by
  have hhas : hasViolatedState t.assumptionStates = true := by
    unfold hasViolatedState
    exact List.any_eq_true.mpr ⟨(id, .violated), hv, rfl⟩
  have htier : (tier == CONFIRMED || tier == DEFINITE) = true := by
    rcases ht with rfl | rfl <;> simp
  simp [gateTier, hhas, htier]

theorem forFinding_prove_idealReal_assumptions (kind : String) :
    "A-IDEAL-REAL" ∈ (forFinding "prove" kind "ideal-real").assumptions ∧
    "A-PROVE-DISJOINT-BUFS" ∈ (forFinding "prove" kind "ideal-real").assumptions ∧
    "A-OPAQUE-POINTWISE" ∈ (forFinding "prove" kind "ideal-real").assumptions := by
  simp only [forFinding, mkTrust]
  decide

end AIRLean.Verdict.Trust
