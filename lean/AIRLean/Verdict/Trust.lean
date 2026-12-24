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

/-- Default tri-state status for an assumption ID given `(source, rule)`:
`triggered` when the rule/producer unconditionally relies on the assumption, `unknown` when
whether the assumption was exercised depends on runtime kernel/trace behaviour not visible from
`(source, rule)` alone. -/
def defaultTriggerState (source rule id : String) : Assumptions.TriggerState :=
  match id with
  | "A-RLX" => if rule == "race-relaxed-flag" then .triggered else .unknown
  | "A-APPLE-FLOAT" =>
    if source == "fuzz" || rule == "gpu-interp-mismatch" || rule == "format-signature" then
      .triggered
    else
      .unknown
  | "A-SIMD" => if rule == "simdgroup-barrier-divergence" then .triggered else .unknown
  | "A-OBE" => .unknown
  | _ => .triggered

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
        a
    | "misaligned" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeMisaligned_confirmed"]
        a
    | "inactive-lane" | "uninit-read" | "undef-use" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeDiff_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"]
        a
    | "stale-tensor" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judgeStale_confirmed"]
        a
    | "non-resident" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.ApiRules.residency_complete", "AIRLean.Check.Replay.judgeNonResident_confirmed"]
        a
    | "infinite-loop" =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.proveCycleReplay_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds"]
        a
    | _ =>
      mkTrust source rule "airlean-check"
        ["AIRLean.Check.Replay.judge_confirmed", "AIRLean.Sem.Monitor.finding_definite_holds",
         "AIRLean.Sem.EvalModel.eval_ni_concrete"]
        a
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
      ["A-LLVM14"]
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
  | _ =>
    mkTrust source rule "verdictcheck"
      ["AIRLean.Verdict.violation_unknown_source"]
      a

def answer (j : Json) : Json :=
  let str (k : String) : String := match get j k with | .str s => s | _ => ""
  let tr := forFinding (str "source") (str "kind") (str "rule")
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

theorem forFinding_decider_nonempty (source kind rule : String) :
    (forFinding source kind rule).decider ≠ "" := by
  unfold forFinding
  split <;> first | (split <;> simp [mkTrust]) | simp [mkTrust]

theorem forFinding_theorems_nonempty (source kind rule : String) :
    (forFinding source kind rule).theorems ≠ [] := by
  unfold forFinding
  split <;> first
    | (split <;> dsimp only [mkTrust] <;> (first | (split <;> simp) | simp))
    | simp [mkTrust]

theorem forFinding_assumptions_known (source kind rule : String) :
    ∀ id ∈ (forFinding source kind rule).assumptions, Assumptions.isKnown id = true := by
  have ha : ∀ id ∈ ruleAssumptions source rule, Assumptions.isKnown id = true :=
    ruleAssumptions_known source rule
  have hrace : ∀ id ∈ ruleAssumptions source rule ++ ["A-MEM", "A-REPLAY", "A-RLX", "A-SIMD"],
      Assumptions.isKnown id = true :=
    all_known_append ha (by decide)
  unfold forFinding
  dsimp only
  split <;> first
    | (split <;> dsimp only [mkTrust] <;> apply all_known_eraseDups <;>
        (first | exact hrace | exact ha | decide))
    | (dsimp only [mkTrust]; apply all_known_eraseDups;
        (first | exact hrace | exact ha | decide))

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

end AIRLean.Verdict.Trust
