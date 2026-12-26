import AIRLean.JsonUtil
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.Guards
import AIRLean.Verdict.Assumptions

/-! # Per-finding trust records (`details.trust`) -/

namespace AIRLean.Verdict.Trust
open Lean AIRLean.JsonUtil AIRLean.Verdict

abbrev AssumptionState := Assumptions.AssumptionState

structure TrustRecord where
  decider : String
  theorems : List String
  assumptions : List String
  assumptionStates : List (String × Assumptions.TriggerState)
  deriving Repr, DecidableEq

def TrustRecord.toJson (t : TrustRecord) : Json :=
  Json.mkObj [
    ("decider", .str t.decider), ("theorems", jStrArr t.theorems), ("assumptions", jStrArr t.assumptions),
    ("assumption_states", .arr (t.assumptionStates.map fun (id, st) =>
      Json.mkObj [("id", .str id), ("triggered", st.toJson)]).toArray)]

private def unconditionalTriggerIds : List String := [
  "A-MEM", "A-CMD", "A-OBS", "A-REPORT", "A-RETAIN", "A-RES", "A-ACCESS", "A-REPLAY",
  "A-LLVM14", "A-IEEE754", "A-MEASURED", "A-LAUNCH-LIMITS", "A-GRID-WRAP", "A-MERGED-LOAD",
  "A-GPU-VALIDATION", "A-DETERMINISTIC-NO-ATOMICS", "A-GPU-OBSERVATION", "A-HOST-CONTRACT",
  "A-PROVE-DISJOINT-BUFS"]

def defaultTriggerState (source rule id : String) : Assumptions.TriggerState :=
  match id with
  | "A-SIMD" => if rule == "simdgroup-barrier-divergence" then .triggered else .unknown
  | "A-RLX" => if rule == "race-relaxed-flag" then .triggered else .unknown
  | "A-APPLE-FLOAT" =>
    if source == "fuzz" || rule == "gpu-interp-mismatch" || rule == "format-signature" then .triggered else .unknown
  | "A-IDEAL-REAL" => if rule == "ideal-real" then .triggered else .unknown
  | "A-OPAQUE-POINTWISE" => if source == "prove" then .triggered else .unknown
  | _ => if unconditionalTriggerIds.contains id then .triggered else .unknown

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
  { atomicsFree := jBool j "atomics_free" false, usesFloat := jBool j "uses_float" true,
    usedMathTable := jBool j "used_math_table" false, usedRcpTable := jBool j "used_rcp_table" false,
    idealReal := jBool j "ideal_real" false, aliasedBuffers := jBool j "aliased_buffers" false,
    multiBackingBufs := jBool j "multi_backing_bufs" true }

private def hasFloatFact (rf : RuntimeFacts) : Bool :=
  rf.usesFloat || rf.usedMathTable || rf.usedRcpTable

def factActive (rf : RuntimeFacts) (id : String) : Bool :=
  match id with
  | "A-RLX" => !rf.atomicsFree
  | "A-APPLE-FLOAT" | "A-IEEE754" => hasFloatFact rf
  | "A-IDEAL-REAL" => rf.idealReal
  | "A-PROVE-DISJOINT-BUFS" => !rf.aliasedBuffers && rf.multiBackingBufs
  | _ => true

def refineOne (rf : RuntimeFacts) (id : String) (st : AssumptionState) : AssumptionState :=
  match id with
  | "A-RLX" => if rf.atomicsFree then .notApplicable else st
  | "A-APPLE-FLOAT" =>
    if rf.usedMathTable || rf.usedRcpTable then .triggered else if !rf.usesFloat then .notApplicable else st
  | "A-IEEE754" => if !hasFloatFact rf then .notApplicable else st
  | "A-IDEAL-REAL" => if rf.idealReal then .triggered else .notApplicable
  | "A-PROVE-DISJOINT-BUFS" =>
    if rf.aliasedBuffers then .violated else if !rf.multiBackingBufs then .notApplicable else st
  | _ => st

def hasViolatedState (states : List (String × AssumptionState)) : Bool := states.any (·.2 == .violated)

def gateTier (t : TrustRecord) (tier : String) : String :=
  if hasViolatedState t.assumptionStates && (tier == CONFIRMED || tier == DEFINITE) then SUSPECT else tier

def refineTriggerStates (rf : RuntimeFacts) (states : List (String × AssumptionState)) :
    List (String × AssumptionState) :=
  states.map fun (id, st) => (id, refineOne rf id st)

/-- Canonical deduplicated list of every Lean theorem cited across `forFinding`. -/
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

def mkTrust (source rule decider : String) (theorems assumptions : List String) : TrustRecord :=
  let dedup := assumptions.eraseDups
  { decider, theorems, assumptions := dedup,
    assumptionStates := dedup.map fun id => (id, defaultTriggerState source rule id) }

def ruleAssumptions (source rule : String) : List String :=
  if measuredRules.contains rule then
    match rule with
    | "dispatch-race" | "dispatch-race-war-waw" => ["A-CMD", "A-MEASURED"]
    | "launch-threads" | "launch-tg-memory" => ["A-LAUNCH-LIMITS"]
    | "grid-axis-wrap" => ["A-GRID-WRAP"]
    | "gpu-interp-mismatch" => ["A-APPLE-FLOAT", "A-MEASURED"]
    | "misaligned-merged-load" => ["A-MERGED-LOAD"]
    | _ => ["A-MEASURED"]
  else if source == "sem" || source == "tensor-op" then ["A-LLVM14", "A-APPLE-FLOAT"]
  else if source == "fuzz" then ["A-IEEE754", "A-APPLE-FLOAT"]
  else []

private def staticTrustTable : List (String × String × List String × Bool × List String) := [
  ("tensor-op", "airlean-check",
    ["AIRLean.Check.Replay.judge_confirmed", "AIRLean.Check.Replay.judgeTensorScope_confirmed",
     "AIRLean.Check.Replay.judgeTensorUniform_confirmed", "AIRLean.Sem.TensorProof.slice_positiveStrided",
     "AIRLean.Sem.TensorProof.slice_elemPtrAddr_bounds"], true, []),
  ("hazard-sem", "airlean-check",
    ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed",
     "AIRLean.Check.Relaxed.judge_relaxed"], true, ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"]),
  ("api-residency", "airlean-check",
    ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"],
    false, ["A-OBS", "A-RES", "A-ACCESS"]),
  ("launch", "verdictcheck", ["AIRLean.Verdict.launch_pass", "AIRLean.Verdict.gridLosses_wrap"], true, []),
  ("lint", "verdictcheck", ["AIRLean.Verdict.Lint.findings_sound"], true, []),
  ("hazard", "hazardcheck", ["AIRLean.HazardRules.race_definite", "AIRLean.CmdOrder.verdictFast_sound"], true, []),
  ("hazard-launch", "hazardcheck",
    ["AIRLean.HazardRules.Launch.threads_definite", "AIRLean.HazardRules.Launch.tgmem_definite"], true, []),
  ("hazard-gpu-error", "hazardcheck", ["AIRLean.HazardRules.gpu_error_confirmed"], true, []),
  ("hazard-host", "hazardcheck", ["AIRLean.HazardRules.host_definite"], true, []),
  ("hazard-unwritten", "hazardcheck", ["AIRLean.HazardRules.unwritten_definite"], true, []),
  ("api-lifetime", "apicheck", ["AIRLean.ApiRules.definite_sound", "AIRLean.ApiRules.uafRows_sound"],
    false, ["A-OBS", "A-REPORT", "A-RETAIN", "A-ACCESS"]),
  ("api-concurrent", "apicheck", ["AIRLean.ApiRules.concurrent_sound"], false, ["A-OBS", "A-REPORT"]),
  ("api-validation", "apicheck", ["AIRLean.ApiRules.validationRows_sound"], false, ["A-OBS", "A-REPORT"]),
  ("gpu-validation", "verdictcheck", ["AIRLean.Verdict.validation_confirmed", "AIRLean.Verdict.live_confirmed"],
    false, ["A-GPU-VALIDATION"]),
  ("live-validation", "verdictcheck", ["AIRLean.Verdict.validation_confirmed", "AIRLean.Verdict.live_confirmed"],
    false, ["A-GPU-VALIDATION"]),
  ("gpu-nondeterminism", "verdictcheck",
    ["AIRLean.Verdict.nondet_confirmed", "AIRLean.Verdict.AirFacts.nondet_atomics_free"],
    false, ["A-DETERMINISTIC-NO-ATOMICS"]),
  ("diffexec", "verdictcheck", ["AIRLean.Verdict.decide_confirmed", "AIRLean.Verdict.StageD.found_confirmed"], true, []),
  ("non-interference", "verdictcheck", ["AIRLean.Verdict.Observed.non_interference_confirmed"], false, ["A-GPU-OBSERVATION"]),
  ("layout-replay", "verdictcheck", ["AIRLean.Verdict.Observed.layout_replay_confirmed"], false, ["A-GPU-OBSERVATION"]),
  ("op-cpu-check", "verdictcheck", ["AIRLean.Verdict.FuzzGate.rule_confirmed"], false, ["A-GPU-OBSERVATION"]),
  ("build-fail", "verdictcheck", ["AIRLean.Verdict.BuildFail.build_fail_definite_requires_non_apple_and_exit"], false, []),
  ("kernel-identity", "verdictcheck", ["AIRLean.Verdict.KernelIdentity.definite_sound"], false, []),
  ("fuzz", "fuzzcheck", ["AIRLean.Fuzz.decideExact_confirmed_ne", "AIRLean.Verdict.FuzzGate.rule_confirmed"], true, []),
  ("observed", "verdictcheck", ["AIRLean.Verdict.Observed.confirmed_all"], false, ["A-GPU-OBSERVATION"]),
  ("overflow", "overflowcheck", ["AIRLean.Overflow.definite_sound", "AIRLean.Overflow.run_ni"], false, ["A-LLVM14"])]

/-- Per-kind `"sem"` trust table: `(kinds, ruleOverride?, defaultTheorems, isRace)`. -/
private def semTrustTable : List (List String × Option (String × List String) × List String × Bool) := [
  (["race", "race-threadgroup", "race-device"],
    some ("race-texture", ["AIRLean.Check.Replay.judgeTexRace_confirmed", "AIRLean.Sem.FinderSound.texFnd_race_definite"]),
    ["AIRLean.Check.Replay.judgeRace_confirmed", "AIRLean.Check.Race.judge_confirmed", "AIRLean.Check.Relaxed.judge_relaxed"], true),
  (["barrier-divergence"],
    some ("simdgroup-barrier-divergence", ["AIRLean.Check.Replay.judgeSimdBarrier_confirmed", "AIRLean.Sem.FinderSound.simdBarCheck_defOK"]),
    ["AIRLean.Check.Replay.judgeBarrier_confirmed", "AIRLean.Barriers.same_sites_no_report"], false),
  (["misaligned"], none, ["AIRLean.Check.Replay.judgeMisaligned_confirmed"], false),
  (["inactive-lane", "uninit-read", "undef-use"], none,
    ["AIRLean.Check.Replay.judgeDiff_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"], false),
  (["stale-tensor"], none, ["AIRLean.Check.Replay.judgeStale_confirmed"], false),
  (["non-resident"], none, ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"], false),
  (["infinite-loop"], none,
    ["AIRLean.Check.Replay.proveCycleReplay_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"], false)]

private def semDefaultTheorems : List String :=
  ["AIRLean.Check.Replay.judge_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds",
   "AIRLean.Sem.EvalModel.eval_ni_concrete"]

private def semEntry (kind rule : String) : List String × Bool :=
  match semTrustTable.find? (·.1.contains kind) with
  | some (_, some (ovRule, ovThms), defThms, r) => (if rule == ovRule then ovThms else defThms, r)
  | some (_, none, defThms, r) => (defThms, r)
  | none => (semDefaultTheorems, false)

def forFinding (source kind rule : String) : TrustRecord :=
  let a := ruleAssumptions source rule
  match source with
  | "sem" =>
    let (thms, isRace) := semEntry kind rule
    mkTrust source rule "airlean-check" thms (a ++ if isRace then ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"] else ["A-REPLAY"])
  | "symb" =>
    mkTrust source rule "symbcheck" ["AIRLean.Symb.SymEval.concrete_sound_of_check_opt"]
      (if rule == "symbolic-sizes" then ["A-LLVM14", "A-HOST-CONTRACT"] else ["A-LLVM14"])
  | "prove" =>
    mkTrust source rule "proveCheck"
      (if rule == "equiv" || rule == "ideal-real" then ["AIRLean.Prove.proveEquiv_sound", "AIRLean.Prove.proveEquiv_sound_sliced"]
       else ["AIRLean.Prove.prove_sound", "AIRLean.Prove.prove_sound_sliced"])
      (if rule == "ideal-real" then ["A-IDEAL-REAL", "A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"]
       else ["A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"])
  | _ => match staticTrustTable.find? (·.1 == source) with
    | some (_, decider, thms, useRuleA, extra) => mkTrust source rule decider thms (if useRuleA then a ++ extra else extra)
    | none => mkTrust source rule "verdictcheck" ["AIRLean.Verdict.violation_unknown_source"] a

def forFindingWith (source kind rule : String) (symbolicSizes : Bool := false)
    (rf : Option RuntimeFacts := none) : TrustRecord :=
  let base := forFinding source kind rule
  let tr := if source == "symb" && symbolicSizes && !base.assumptions.contains "A-HOST-CONTRACT" then
    mkTrust source rule base.decider base.theorems (base.assumptions ++ ["A-HOST-CONTRACT"]) else base
  match rf with
  | some facts => { tr with assumptionStates := refineTriggerStates facts tr.assumptionStates }
  | none => tr

def answer (j : Json) : Json :=
  let rule := jStr j "rule"
  let symSizes := rule == "symbolic-sizes" || jStr j "mode" == "symbolic-sizes" ||
    jBool j "symbolic_sizes" || (jStrNE? j "pre_sha256").isSome
  let rf := match jGet? j "runtime_facts" with | some (.obj m) => some (RuntimeFacts.ofJson (.obj m)) | _ => none
  Json.mkObj [("trust", (forFindingWith (jStr j "source") (jStr j "kind") rule symSizes rf).toJson)]

/-! ## Theorems -/

private theorem all_known_eraseDups {xs : List String} (h : ∀ id ∈ xs, Assumptions.isKnown id = true) :
    ∀ id ∈ xs.eraseDups, Assumptions.isKnown id = true := fun id hid => h id (List.mem_eraseDups.mp hid)

private theorem all_known_append {xs ys : List String}
    (hx : ∀ id ∈ xs, Assumptions.isKnown id = true) (hy : ∀ id ∈ ys, Assumptions.isKnown id = true) :
    ∀ id ∈ xs ++ ys, Assumptions.isKnown id = true := fun id hid =>
  (List.mem_append.mp hid).elim (hx id) (hy id)

private theorem staticTrustTable_ok :
    ∀ e ∈ staticTrustTable, e.2.1 ≠ "" ∧ e.2.2.1 ≠ [] ∧ (∀ t ∈ e.2.2.1, t ∈ citedTheorems) ∧
      (∀ id ∈ e.2.2.2.2, Assumptions.isKnown id = true) := by decide

private def semThmsOk (ts : List String) : Bool := !ts.isEmpty && ts.all (citedTheorems.contains ·)

private theorem semThmsOk_spec {ts : List String} (h : semThmsOk ts = true) :
    ts ≠ [] ∧ ∀ t ∈ ts, t ∈ citedTheorems := by
  simp only [semThmsOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.contains_iff_mem] at h; exact h

private theorem semTrustTable_ok :
    semThmsOk semDefaultTheorems = true ∧
    semTrustTable.all (fun e => semThmsOk e.2.2.1 && e.2.1.all (fun p => semThmsOk p.2)) = true := by decide

private theorem semEntry_thms_ok (kind rule : String) :
    (semEntry kind rule).1 ≠ [] ∧ ∀ t ∈ (semEntry kind rule).1, t ∈ citedTheorems := by
  unfold semEntry
  cases hf : semTrustTable.find? (·.1.contains kind) with
  | none => exact semThmsOk_spec semTrustTable_ok.1
  | some e =>
    have he := List.all_eq_true.mp semTrustTable_ok.2 e (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true] at he
    rcases e with ⟨ks, ov, defThms, r⟩
    cases ov with
    | none => exact semThmsOk_spec he.1
    | some p =>
      simp only [Option.all_some] at he
      dsimp only; split
      · exact semThmsOk_spec he.2
      · exact semThmsOk_spec he.1

theorem ruleAssumptions_known (source rule : String) :
    ∀ id ∈ ruleAssumptions source rule, Assumptions.isKnown id = true := by
  unfold ruleAssumptions; split
  · split <;> decide
  · split <;> first | decide | (split <;> decide)

theorem citedTheorems_nodup : citedTheorems.Nodup := by decide

private theorem unconditionalTriggerIds_mem_valid :
    ∀ id ∈ unconditionalTriggerIds, id ∈ Assumptions.validIds := by decide

theorem defaultTriggerState_unknown_unregistered (source rule id : String)
    (h : Assumptions.isKnown id = false) : defaultTriggerState source rule id = .unknown := by
  have hnotmem : id ∉ Assumptions.validIds := fun hm => by
    have := (Assumptions.isKnown_iff_mem id).mpr hm; simp [this] at h
  have hnotU : id ∉ unconditionalTriggerIds := fun hm => hnotmem (unconditionalTriggerIds_mem_valid id hm)
  unfold defaultTriggerState
  split <;> first | (exfalso; exact hnotmem (by decide)) | simp [hnotU]

theorem refineTriggerStates_ids (rf : RuntimeFacts) (states : List (String × AssumptionState)) :
    (refineTriggerStates rf states).map Prod.fst = states.map Prod.fst := by
  simp [refineTriggerStates, List.map_map, Function.comp_def]

theorem refineOne_atomicsFree_notApplicable (rf : RuntimeFacts) (h : rf.atomicsFree = true)
    (st : AssumptionState) : refineOne rf "A-RLX" st = .notApplicable := by simp [refineOne, h]

theorem refineOne_preserves_triggered (rf : RuntimeFacts) (id : String) (h : factActive rf id = true) :
    refineOne rf id .triggered = .triggered := by
  unfold factActive at h; unfold refineOne
  split at h <;> simp_all [hasFloatFact]
  all_goals cases huf : rf.usesFloat <;> cases hmt : rf.usedMathTable <;> cases hrt : rf.usedRcpTable <;> simp_all

theorem refineTriggerStates_preserves_triggered (rf : RuntimeFacts)
    (states : List (String × AssumptionState)) (id : String)
    (hmem : (id, .triggered) ∈ states) (hact : factActive rf id = true) :
    (id, .triggered) ∈ refineTriggerStates rf states :=
  List.mem_map.mpr ⟨(id, .triggered), hmem, by simp [refineOne_preserves_triggered rf id hact]⟩

theorem forFinding_decider_nonempty (source kind rule : String) :
    (forFinding source kind rule).decider ≠ "" := by
  unfold forFinding; dsimp only; split
  · simp [mkTrust]
  · simp [mkTrust]
  · simp [mkTrust]
  · cases hf : staticTrustTable.find? (·.1 == source) with
    | none => simp [mkTrust]
    | some e => exact (staticTrustTable_ok e (List.mem_of_find?_eq_some hf)).1

theorem forFinding_theorems_nonempty (source kind rule : String) :
    (forFinding source kind rule).theorems ≠ [] := by
  unfold forFinding; dsimp only; split
  · exact (semEntry_thms_ok kind rule).1
  · simp [mkTrust]
  · dsimp only [mkTrust]; split <;> simp
  · cases hf : staticTrustTable.find? (·.1 == source) with
    | none => simp [mkTrust]
    | some e => exact (staticTrustTable_ok e (List.mem_of_find?_eq_some hf)).2.1

theorem forFinding_theorems_in_cited (source kind rule : String) :
    ∀ t ∈ (forFinding source kind rule).theorems, t ∈ citedTheorems := by
  unfold forFinding; dsimp only; split
  · exact (semEntry_thms_ok kind rule).2
  · dsimp only [mkTrust]; decide
  · dsimp only [mkTrust]; split <;> decide
  · cases hf : staticTrustTable.find? (·.1 == source) with
    | none => dsimp only [mkTrust]; decide
    | some e => exact (staticTrustTable_ok e (List.mem_of_find?_eq_some hf)).2.2.1

theorem forFinding_assumptions_known (source kind rule : String) :
    ∀ id ∈ (forFinding source kind rule).assumptions, Assumptions.isKnown id = true := by
  have ha := ruleAssumptions_known source rule
  have hrep := all_known_append ha (by decide : ∀ id ∈ ["A-REPLAY"], Assumptions.isKnown id = true)
  have hrace := all_known_append ha (by decide : ∀ id ∈ ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"], Assumptions.isKnown id = true)
  unfold forFinding; dsimp only; split
  · dsimp only [mkTrust]; apply all_known_eraseDups
    cases (semEntry kind rule).2
    · exact hrep
    · exact hrace
  · dsimp only [mkTrust]; apply all_known_eraseDups; split <;> decide
  · dsimp only [mkTrust]; apply all_known_eraseDups; split <;> decide
  · cases hf : staticTrustTable.find? (·.1 == source) with
    | none => exact all_known_eraseDups ha
    | some e =>
      dsimp only [mkTrust]; apply all_known_eraseDups
      have he := (staticTrustTable_ok e (List.mem_of_find?_eq_some hf)).2.2.2
      split; · exact all_known_append ha he
      · exact he

theorem forFinding_assumptionStates_ids (source kind rule : String) :
    (forFinding source kind rule).assumptionStates.map Prod.fst =
      (forFinding source kind rule).assumptions := by
  have hmk : ∀ s r d ts xs, (mkTrust s r d ts xs).assumptionStates.map Prod.fst = (mkTrust s r d ts xs).assumptions :=
    fun _ _ _ _ _ => by simp [mkTrust, List.map_map, Function.comp_def]
  change (fun t : TrustRecord => t.assumptionStates.map Prod.fst = t.assumptions) (forFinding source kind rule)
  unfold forFinding; dsimp only; split <;> first | exact hmk _ _ _ _ _ | (split <;> exact hmk _ _ _ _ _)

theorem forFinding_symb_sizes_has_host_contract (kind : String) :
    "A-HOST-CONTRACT" ∈ (forFinding "symb" kind "symbolic-sizes").assumptions := by
  simp [forFinding, mkTrust]

theorem forFinding_sem_has_replay (kind rule : String) :
    "A-REPLAY" ∈ (forFinding "sem" kind rule).assumptions := by
  simp only [forFinding, mkTrust, List.mem_eraseDups, List.mem_append]
  right; cases (semEntry kind rule).2 <;> simp

theorem refineOne_disjointBufs_violated (rf : RuntimeFacts) (h : rf.aliasedBuffers = true)
    (st : AssumptionState) : refineOne rf "A-PROVE-DISJOINT-BUFS" st = .violated := by simp [refineOne, h]

theorem violated_blocks_strong_tier (t : TrustRecord) (id : String)
    (hv : (id, .violated) ∈ t.assumptionStates) {tier : String}
    (ht : tier = CONFIRMED ∨ tier = DEFINITE) : gateTier t tier = SUSPECT := by
  have hhas : hasViolatedState t.assumptionStates = true := List.any_eq_true.mpr ⟨(id, .violated), hv, rfl⟩
  rcases ht with rfl | rfl <;> simp [gateTier, hhas]

end AIRLean.Verdict.Trust
