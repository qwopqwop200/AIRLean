import AIRLean.Verdict.Py
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.Assumptions
import AIRLean.Api.ApiRules

/-!
# Tier guards, the preview gate and known-bug labels

The rules of `airlean/engine/findings.py` (docs/findings.md, "Tier guards", "Preview gate",
"Known-bug labels") as Lean functions over a finding record. `lake exe airlean-bin verdictcheck` evaluates
them for `findings.guard_tiers`, `findings.gate_preview` and `findings.label_known`
(`airlean/lean/verdict.py`); they are the only form of these rules (the Python forms were removed
after the two agreed on every test request).

A finding is the record `Finding.to_dict` writes: kind, tier, kernel, message, address, the
two witness threads, the dispatch origin, and `details`, kept as JSON and read with Python's
semantics (`Verdict/Py.lean`): the guards read whichever fields their producer
(`details.source`) sets, with Python's tests (`is True`, truthiness, `==`).

What is proved: a guard never makes a verdict stronger (`decideTier_rank`), a SUSPECT finding
always passes (`violation_suspect`), Apple code and unknown producers never pass
(`violation_apple`, `violation_unknown_source`), and the evidence the main producers need
(`sem_oob_inside`, `diffexec_pass`, `gpu_validation_pass`, `gpu_nondeterminism_pass`,
`hazard_pass`, `launch_pass`); the preview gate never strengthens either (`gate_rank`). A label never touches
the tier: `known` returns labels only, entries of the table it is given (`known_mem`).
-/

namespace AIRLean.Verdict
open Lean

def CONFIRMED := "confirmed"
def DEFINITE := "definite"
def SUSPECT := "suspect"

/-- `dispatch.tier_rank`. -/
def rank (t : String) : Nat :=
  if t == CONFIRMED then 0 else if t == DEFINITE then 1 else if t == SUSPECT then 2 else 3

/-- The fields of `dispatch.Finding` the rules read. `details` is `{}` for Python's None. -/
structure Finding where
  kind : String
  tier : String
  kernel : String
  message : String
  origin : String
  address : Json
  thread : Json
  otherThread : Json
  details : Json

def strField (j : Json) (k : String) : Except String String :=
  match get j k with
  | .str s => pure s
  | .null => pure ""
  | v => throw s!"{k} is not a string: {v.compress}"

def Finding.ofJson (j : Json) : Except String Finding := do
  let det := get j "details"
  pure { kind := ← strField j "kind", tier := ← strField j "tier", kernel := ← strField j "kernel",
         message := ← strField j "message", origin := ← strField j "dispatch_origin",
         address := get j "address", thread := get j "thread", otherThread := get j "other_thread",
         details := if truthy det then det else .obj {} }

/-- `det.get(k)`. -/
def Finding.d (f : Finding) (k : String) : Json := get f.details k

def OOB : List String := ["oob-read", "oob-write"]
def GPU_VALIDATION_KINDS : List String := ["oob-read", "oob-write", "stack-overflow", "misaligned"]

/-- The value of a details field the rule compares as an integer; `none` when it is not one
(Python would compare or fail on it; the guard fails closed, `malformed`). -/
def detInt (f : Finding) (k : String) : Option Int := int? (get f.details k)

def malformed (what : String) : Option String := some s!"malformed details: {what}"

/-! ## The allow-rules, per producer (formerly Python's findings.RULES) -/

/-- `dispatch.not_interpreted`: words of the origin for what the recorder could not capture,
other than bound textures and raytracing, which the interpreter models. -/
def notInterpreted (origin : String) : List String :=
  (words origin).filter fun w =>
    w.toList.reverse.take 13 == "(unsupported)".toList.reverse &&
      w != "textures-bound(unsupported)" && w != "raytracing(unsupported)"

/-- An interpreter OOB made CONFIRMED by a GPU replay (formerly Python's findings._promoted). -/
def promoted (f : Finding) : Option String :=
  if !OOB.contains f.kind then some s!"no rule makes an interpreter {f.kind} CONFIRMED"
  else if !isTrue (f.d "inputs_exact") then some "CONFIRMED without a GPU replay on exact inputs"
  else if pyEq (f.d "observed") (.str "gpu-validation") then none
  else if pyEq (f.d "observed") (.str "neighbour-fill") && isTrue (get (f.d "fill") "observed") then none
  else some "CONFIRMED without a GPU validation replay or neighbour fill that showed the access"

/-- The interpreter's findings (formerly Python's findings._sem). -/
def semRule (f : Finding) : Option String :=
  let has (k : String) := (get? f.details k).isSome
  if f.tier == CONFIRMED then promoted f
  else if !(notInterpreted f.origin).isEmpty then
    some "interpreter finding on a pipeline the interpreter does not model"
  else
    let oob : Option (Option String) :=
      if OOB.contains f.kind && !truthy (f.d "dead") && !pyEq (f.d "rule") (.str "constant-write") &&
          has "offset" && has "size" && has "bytes" then
        match detInt f "offset", detInt f "bytes", detInt f "size" with
        | some o, some n, some size =>
          if 0 ≤ o && o + n ≤ size then
            some (some s!"the access [{o}, {o + n}) lies inside its {size}-byte allocation")
          else none
        | _, _, _ => some (malformed "offset, bytes and size are not integers")
      else none
    match oob with
    | some r => r
    | none =>
      if f.kind == "race" && (f.otherThread == .null || pyEq f.otherThread f.thread) then
        some "race without a second thread"
      else if f.kind == "non-resident" then
        some "the interpreter's non-resident is SUSPECT; only api-residency makes it DEFINITE"
      else none

def tensorOpRule (f : Finding) : Option String :=
  if f.kind != "launch-limit" then semRule f
  else if f.tier != DEFINITE then
    some s!"the tensor-op scope check gives only DEFINITE launch-limit, not {f.tier}"
  else match strictInt (f.d "scope_simdgroups"), strictInt (f.d "launch_simdgroups") with
    | some sc, some lc =>
      if sc ≤ 0 || lc ≤ 0 then
        malformed "scope_simdgroups and launch_simdgroups must be positive integers"
      else if sc == lc then
        some "the launch has as many SIMD-groups as the operation's execution scope"
      else semRule f
    | _, _ => malformed "scope_simdgroups and launch_simdgroups are not integers"

def symbRule (f : Finding) : Option String :=
  if f.tier == DEFINITE && (f.d "witness_tg" == .null || !truthy (f.d "symb_condition")) then
    some "symbolic finding not reproduced by the interpreter on a witness threadgroup"
  else semRule f

def lintRule (f : Finding) : Option String :=
  if f.kind != "float-cas-compare" || f.tier != DEFINITE then
    some s!"the AIR lint gives only DEFINITE float-cas-compare, not {f.tier} {f.kind}"
  else if !truthy (f.d "cmpxchg_line") || !truthy (f.d "predicate") then
    some "float compare without its compare-exchange"
  else none

/-- `assumptions.GRID_AXIS_WRAP`: the GPU wraps the thread count along one grid axis modulo
this (measured on M4, docs/apple-gpu.md 6). -/
def gridAxisWrap : Int := 4294967296

/-- Python's `-(-a // b)`: the ceiling of `a / b` for `b ≥ 1`. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- A JSON list of integers (`strictInt`). -/
def intList : Json → Option (List Int)
  | .arr a => a.toList.mapM strictInt
  | _ => none

/-- The grid loss (`Select.gridLossAxes` generates the candidates): (threadgroups that execute,
threadgroups launched) of every grid axis (of the first three) whose thread count reaches
`gridAxisWrap`. `threads`: the grid counts
threads (`dispatchThreads`), else threadgroups; `T` the threads per threadgroup on the axis
(missing axes 1, at least 1). -/
def gridLosses (grid tpt : List Int) (threads : Bool) : List (Int × Int) :=
  if !(grid.all (· > 0) && tpt.all (· > 0)) then []
  else
    let tpg := if threads then grid else List.zipWith (· * ·) grid tpt
    let t3 := (tpt ++ [1, 1, 1]).take 3
    ((tpg.take 3).zip t3).filterMap fun (n, t) =>
      if n ≥ gridAxisWrap then some (ceilDiv (n % gridAxisWrap) (max 1 t), ceilDiv n (max 1 t))
      else none

/-- A grid-axis-wrap DEFINITE needs a recorded grid (`details.grid`, `tpt`, `kind`, copied from
the recorded launch) with an axis of at least 2^32 threads on which fewer threadgroups execute
than are launched, and those are the numbers the finding reports (formerly Python's
findings._launch). -/
def launchRule (f : Finding) : Option String :=
  if f.kind != "launch-limit" || f.tier != DEFINITE then
    some s!"check_launch gives only DEFINITE launch-limit, not {f.tier} {f.kind}"
  else if !pyEq (f.d "rule") (.str "grid-axis-wrap") then
    some "check_launch finding must name rule grid-axis-wrap"
  else if !(pyEq (f.d "kind") (.str "threads") || pyEq (f.d "kind") (.str "threadgroups")) then
    malformed "kind must be 'threads' or 'threadgroups'"
  else match intList (f.d "grid"), intList (f.d "tpt") with
    | some g, some t =>
      if !(g.all (· > 0) && t.all (· > 0)) then
        malformed "grid and tpt must be positive integers"
      else if (gridLosses g t (pyEq (f.d "kind") (.str "threads"))).any fun p =>
          pyEq (.num p.1) (f.d "threadgroups_executed") && pyEq (.num p.2) (f.d "threadgroups_launched") &&
            decide (p.1 < p.2)
      then none else some "the recorded grid loses no threadgroups, or not the reported ones"
    | _, _ => malformed "grid or tpt is not a list of integers"

/-- `hazard.DEVICE_MAX_THREADS` (`assumptions.MAX_THREADS_PER_THREADGROUP`). -/
def deviceMaxThreads : Int := 1024
/-- `hazard.M4_TG_MEMORY_WORKS` (`assumptions.TG_MEMORY_WORKS`). -/
def tgMemoryWorks : Int := 65536

/-- Lowest verified `tgMemoryWorks` across committed hardware profiles (48 KiB on M1/M2). -/
def minTestedTgMemoryWorks : Int :=
  testedProfiles.foldl (fun acc p =>
    if p.verifiedRules.contains "launch-tg-memory" then min acc p.tgMemoryWorks else acc) tgMemoryWorks

/-- A strict non-negative integer, or 0 when absent (`null`); rejects booleans, floats, strings,
and negative integers. -/
def strictNatOr0 : Json → Option Int
  | .null => some 0
  | j => match strictInt j with
    | some n => if n ≥ 0 then some n else none
    | none => none

def hazardLaunchRule (f : Finding) : Option String :=
  let what := f.d "what"
  if f.kind == "launch-limit" && pyEq what (.str "threads-per-threadgroup") then
    if !pyEq (f.d "rule") (.str "launch-threads") then
      some "threads-per-threadgroup launch-limit must name rule launch-threads"
    else
      let tpt := match f.d "tpt" with
        | .arr a => a.toList.mapM strictInt
        | .null => some []
        | _ => none
      match tpt, strictNatOr0 (f.d "max_threads") with
      | some xs, some mx =>
        if !xs.all (· > 0) || mx < 0 then
          malformed "tpt must be positive integers and max_threads non-negative"
        else
          let n := xs.foldl (· * ·) 1
          if n ≤ (if mx > 0 then min mx deviceMaxThreads else deviceMaxThreads) then
            some s!"{n} threads per threadgroup are within the limit"
          else if f.tier == CONFIRMED && !isTrue (f.d "replay_skipped") then
            some "CONFIRMED without a replay that showed the launch skipped"
          else none
      | _, _ => malformed "tpt or max_threads is not made of integers"
  else if f.kind == "launch-limit" && pyEq what (.str "threadgroup-memory") && f.tier == DEFINITE then
    if !pyEq (f.d "rule") (.str "launch-tg-memory") then
      some "threadgroup-memory launch-limit must name rule launch-tg-memory"
    else
      match strictNatOr0 (f.d "static"), strictNatOr0 (f.d "dynamic") with
      | some s, some y =>
        let lim := match f.d "tg_limit" with
          | .null => tgMemoryWorks
          | j => match strictInt j with
            | some n => if minTestedTgMemoryWorks ≤ n && n ≤ tgMemoryWorks then n else tgMemoryWorks
            | none => tgMemoryWorks
        if s + y ≤ lim then
          some s!"threadgroup memory {s + y} bytes is not above the measured {lim / 1024} KiB"
        else none
      | _, _ => malformed "static or dynamic must be non-negative integers"
  else some s!"no launch-limit rule for {f.tier} {pyStr what}"

/-- `hazard.OBSERVED_UNORDERED`: the relations seen to overlap on M4, in every direction
(docs/apple-gpu.md 6). -/
def overlapRelations : List String :=
  ["concurrent-encoder", "icb-call", "cross-encoder-mtl4", "cross-command-buffer", "cross-queue"]
def directionNames : List String := ["RAW", "WAR", "WAW"]

/-- Whether `relation` is one of `overlapRelations` and `directions` names a direction (formerly
Python's hazard.observed_unordered). A string of directions is iterated by character,
as Python did. -/
def observedUnordered (relation directions : Json) : Bool :=
  let dirs : List Json := match directions with
    | .arr a => a.toList
    | .str s => s.toList.map fun c => .str c.toString
    | _ => []
  match relation with
  | .str r => overlapRelations.contains r && dirs.any fun x => directionNames.any (pyEq x ∘ .str)
  | _ => false

/-- Expected rule id of a `hazard` dispatch-race finding: `"dispatch-race"` when RAW is among
`directions`, `"dispatch-race-war-waw"` when only WAR/WAW. -/
def hazardWantRule (directions : Json) : String :=
  let hasRaw := match directions with
    | .arr a => a.toList.any (pyEq · (.str "RAW"))
    | _ => false
  if hasRaw then "dispatch-race" else "dispatch-race-war-waw"

def hazardRule (f : Finding) : Option String :=
  if f.kind != "dispatch-race" then some s!"the ordering checker gives no {f.tier} {f.kind}"
  else if !observedUnordered (f.d "relation") (f.d "directions") then
    some s!"relation {pyStr (f.d "relation")} was never observed unordered on M4 in direction {pyStr (f.d "directions")}"
  else if !pyEq (f.d "rule") (.str (hazardWantRule (f.d "directions"))) then
    some s!"dispatch-race must name rule {hazardWantRule (f.d "directions")}"
  else if !truthy (f.d "bytes") then some "no conflicting bytes"
  else if pyEq (f.d "op_a") (f.d "op_b") && pyEq (f.d "seq_a") (f.d "seq_b") then
    some "race partner is the operation itself"
  else if f.tier == CONFIRMED then
    let r := f.d "replay"
    if !(pyEq (get r "status") (.str "ok") && truthy (get r "ref_stable") && truthy (get r "differs")) then
      some "CONFIRMED without a pair replay that differs from the stable serialised run"
    else none
  else none

/-- `hazard.gpu_error._PROGRAM_ERROR_CODES`: the `MTLCommandBufferError` codes a program causes. -/
def programErrorCodes : List Int := [3, 9, 10, 12]

/-- `x in s` for a set of integers: a number (or bool) of that value. -/
def inInts (x : Json) (s : List Int) : Bool :=
  match x with
  | .num _ => (int? x).any s.contains
  | .bool b => s.contains (if b then 1 else 0)
  | _ => false

def hazardGpuErrorRule (f : Finding) : Option String :=
  if f.kind != "gpu-error" || f.tier != CONFIRMED then
    some s!"no rule gives {f.tier} {f.kind} from a failed command buffer"
  else if !inInts (f.d "error_code") programErrorCodes then
    some s!"error code {pyStr (f.d "error_code")} is not one the program causes"
  else if !truthy (f.d "later_ops") then
    some "no later GPU work used the failed command buffer's buffers"
  else none

/-- `hazard.host.IN_FLIGHT`: `MTLCommandBufferStatus` committed (2) and scheduled (3). -/
def inFlight : List Int := [2, 3]

def hazardHostRule (f : Finding) : Option String :=
  if f.kind != "host-race" || f.tier != DEFINITE then
    some s!"the host-race check gives no {f.tier} {f.kind}"
  else if !(pyEq (f.d "cpu") (.str "read") && pyEq (f.d "gpu") (.str "write")) then
    some "only a CPU read of a byte the GPU writes is DEFINITE"
  else if !inInts (f.d "status") inFlight then
    some s!"command buffer status {pyStr (f.d "status")} is not in flight"
  else none

def hazardUnwrittenRule (f : Finding) : Option String :=
  if f.kind != "unwritten-read" || f.tier != DEFINITE then
    some s!"the unwritten-output check gives no {f.tier} {f.kind}"
  else if !truthy (f.d "bytes") || !truthy (f.d "use") then some "no unwritten bytes or no use of them"
  else if pyEq (f.d "seq_p") (f.d "seq_q") then some "the reader is the producer itself"
  else none

def gpuValidationRule (f : Finding) : Option String :=
  if !GPU_VALIDATION_KINDS.contains f.kind || f.tier != CONFIRMED then
    some s!"validation gives only CONFIRMED oob-read/oob-write/stack-overflow/misaligned, not {f.tier} {f.kind}"
  else if !isTrue (f.d "inputs_exact") then some "validation replay on inputs that were not exact"
  else if !truthy (f.d "raw") then some "no validation message"
  else none

def gpuNondeterminismRule (f : Finding) : Option String :=
  if f.kind != "race" || f.tier != CONFIRMED then
    some s!"repeated replays give only CONFIRMED race, not {f.tier} {f.kind}"
  else if !isTrue (f.d "inputs_exact") || !truthy (f.d "buffers") then
    some "no differing buffer across replays on exact inputs"
  else none

/-- The caps that also block the format-confusion signature (formerly Python's
diffexec._sig_caps). -/
def sigCapPrefixes : List String :=
  ["interpreter findings", "atomics", "pointer fixups", "tensor operations"]

def sigCaps (caps : List String) : List String :=
  caps.filter fun c => sigCapPrefixes.any (startsWith c)

/-- Whether the per-element signatures (their truthiness flags) confirm the mismatch (formerly
Python's diffexec._sig_confirms). -/
def sigConfirms (approx : Bool) (sigs : List Bool) (caps : List String) : Bool :=
  decide (sigs.length ≥ (if approx then 2 else 1)) && sigs.all id && (sigCaps caps).isEmpty

/-- The kept elements' signatures, the last one standing for the `n_elements` not kept (formerly
Python's diffexec._sig_list). -/
def sigList (d : Json) : Option (List Bool) := do
  let els := match get d "elements" with | .arr a => a.toList | _ => []
  let sigs := els.map fun e => truthy (get e "signature")
  let n ← if truthy (get d "n_elements") then int? (get d "n_elements") else some (els.length : Int)
  pure (sigs ++ if sigs.isEmpty then [] else List.replicate (min (n - els.length).toNat 2) (sigs.getLastD false))

/-- The caps of a finding's details, as strings (`caps or []`). -/
def capList (d : Json) : Option (List Json) :=
  match get d "caps" with
  | .arr a => some a.toList
  | j => if truthy j then none else some []

def diffexecRule (f : Finding) : Option String :=
  if f.tier != CONFIRMED then some s!"stage D gives no {f.tier} findings"
  else if f.kind == "misaligned" then
    if !isTrue (f.d "observed") || !truthy (f.d "round_to") then
      some "misaligned CONFIRMED without the observed merged-load model"
    else none
  else if f.kind != "gpu-interp-mismatch" then some s!"stage D gives no CONFIRMED {f.kind}"
  else match capList f.details with
    | none => malformed "caps is not a list"
    | some caps =>
      let path := f.d "path"
      if pyEq path (.str "exact") && caps.isEmpty then none
      else
        let strs := caps.filterMap fun | .str s => some s | _ => none
        let sig := truthy (f.d "signature") &&
          match sigList f.details with
          | some sigs => strs.length == caps.length && sigConfirms (pyEq path (.str "approx")) sigs strs
          | none => false
        if sig then none
        else if isTrue (get (f.d "misaligned_models") "confirmed") then none
        else some s!"GPU/interpreter mismatch CONFIRMED under caps {pyStr (.arr caps.toArray)}"

/-- `recording.COMPLETED`: `MTLCommandBufferStatusCompleted`. -/
def completed : Int := 4

def apiResidencyRule (f : Finding) : Option String :=
  if f.kind != "non-resident" || f.tier != DEFINITE then
    some s!"the residency check gives no {f.tier} {f.kind}"
  else if !isTrue (f.d "exact_address") || !isTrue (f.d "residency_complete") then
    some "not an exact address with complete residency information"
  else none

def apiLifetimeRule (f : Finding) : Option String :=
  if f.kind != "use-after-free" || f.tier != DEFINITE then
    some s!"the lifetime check gives no {f.tier} {f.kind}"
  else if !((pyEq (f.d "how") (.str "free") && isTrue (f.d "unretained"))
      || (pyEq (f.d "how") (.str "aliasable") && isTrue (f.d "alias_overlap_exact"))) then
    some "not a free under an unretained command buffer"
  else
    let status := match get? f.details "status" with | none => some (-1) | some j => strictInt j
    match status with
    | none => malformed "status is not an integer"
    | some st =>
      if !isTrue (f.d "committed") || !(0 ≤ st && st < completed) then
        some "the command buffer was not committed and pending"
      else if !isTrue (f.d "accessed") then
        some "no command of the command buffer is known to read or write the buffer"
      else if !isTrue (f.d "committed_after_free") && (truthy (f.d "signals") || truthy (f.d "seen_later")) then
        some "the program may have learnt of the completion another way"
      else none

def apiValidationRule (f : Finding) : Option String :=
  let v := get f.details "validation"
  let msg := if truthy v then pyStr v else ""
  if f.tier != DEFINITE || !ApiRules.validation.any fun (k, kind) => contains msg k && kind == f.kind then
    some s!"no curated API-validation message gives {f.tier} {f.kind}"
  else none

def apiConcurrentRule (f : Finding) : Option String :=
  if f.kind != "api-concurrent-use" || f.tier != DEFINITE then
    some s!"the concurrency check gives no {f.tier} {f.kind}"
  else
    let t := get f.details "tids"
    let tids := if truthy t then t else .arr #[.num 0, .num 0]
    match tids with
    | .arr a =>
      if a.size < 2 then malformed "tids has fewer than two entries"
      else if pyIn (.num 0) a.toList || pyEq a[0]! a[1]! then some "not two different threads"
      else none
    | _ => malformed "tids is not a list"

def liveRule (f : Finding) : Option String :=
  if f.tier != CONFIRMED then some "live validation gives no DEFINITE"
  else if !pyEq (f.d "order") (.num 0) || !OOB.contains f.kind then
    some "only the first report of a live run is CONFIRMED"
  else if truthy (f.d "apple_code") then some "Apple code is capped at SUSPECT"
  else none

def nonInterferenceRule (f : Finding) : Option String :=
  if f.tier != CONFIRMED || f.kind != "outside-view-read" then
    some s!"non-interference gives no {f.tier} {f.kind}"
  else if !isTrue (f.d "inputs_exact") then some "inputs are not exact"
  else if !isTrue (f.d "abab_stable") then some "A/B/A/B fills are not stable"
  else if !pyEq (f.d "fresh") (.str "REPRODUCED") then some "not reproduced in a fresh process"
  else none

def layoutReplayRule (f : Finding) : Option String :=
  if f.tier != CONFIRMED || f.kind != "layout-mismatch" then
    some s!"layout-replay gives no {f.tier} {f.kind}"
  else if !isTrue (f.d "exact_op") then some "op is not exact"
  else if truthy (f.d "specials") then some "inputs contain NaN/Inf"
  else if !isTrue (f.d "abab_stable") then some "A/B/A/B runs are not stable"
  else if !pyEq (f.d "fresh") (.str "REPRODUCED") then some "not reproduced in a fresh process"
  else none

def buildFailRule (f : Finding) : Option String :=
  if f.tier != DEFINITE || f.kind != "kernel-build-failed" then
    some s!"build-fail gives no {f.tier} {f.kind}"
  else if truthy (f.d "apple") then some "Apple library or caller is capped at SUSPECT"
  else if !isTrue (f.d "matched_exit") then some "program did not exit with the build failure error"
  else none

def opCpuCheckRule (f : Finding) : Option String :=
  if f.tier != CONFIRMED || f.kind != "numeric" then
    some s!"op-cpu-check gives no {f.tier} {f.kind}"
  else if truthy (f.d "apple_code") then some "Apple code is capped at SUSPECT"
  else if strictInt (f.d "dispatches_in_call") != some (1 : Int) then some "op did not bracket a single dispatch"
  else if strictInt (f.d "reps") != some (3 : Int) then some "not reproduced 3/3 on GPU"
  else if !isTrue (f.d "cpu_within") then some "CPU value not within Lean bound"
  else if !isTrue (f.d "lean_confirmed") then some "GPU value not confirmed by fuzzcheck"
  else if !pyEq (f.d "fresh") (.str "REPRODUCED") then some "not reproduced in a fresh process"
  else none

def kernelIdentityRule (f : Finding) : Option String :=
  if f.tier != DEFINITE || f.kind != "kernel-identity-mismatch" then
    some s!"kernel-identity gives no {f.tier} {f.kind}"
  else if truthy (f.d "apple_code") then some "Apple code is capped at SUSPECT"
  else if truthy (f.d "lazy") then some "lazy evaluation is capped at SUSPECT"
  else if truthy (f.d "ambiguous") then some "ambiguous mark bracket is capped at SUSPECT"
  else if strictInt (f.d "dispatches_in_call") != some (1 : Int) then some "call did not bracket a single dispatch"
  else none

/-- The allow-rule of each producer (`details.source`; formerly Python's findings.RULES). -/
def rules : List (String × (Finding → Option String)) :=
  [("sem", semRule), ("tensor-op", tensorOpRule), ("symb", symbRule), ("lint", lintRule),
   ("launch", launchRule), ("hazard", hazardRule), ("hazard-sem", semRule),
   ("hazard-launch", hazardLaunchRule), ("hazard-gpu-error", hazardGpuErrorRule),
   ("hazard-host", hazardHostRule), ("hazard-unwritten", hazardUnwrittenRule),
   ("gpu-validation", gpuValidationRule), ("gpu-nondeterminism", gpuNondeterminismRule),
   ("diffexec", diffexecRule), ("api-lifetime", apiLifetimeRule),
   ("api-concurrent", apiConcurrentRule), ("api-validation", apiValidationRule),
   ("api-residency", apiResidencyRule),
   ("precision", fun _ => some "the shadow-precision mode gives SUSPECT only"),
   ("live-validation", liveRule),
   ("non-interference", nonInterferenceRule), ("layout-replay", layoutReplayRule),
   ("build-fail", buildFailRule), ("op-cpu-check", opCpuCheckRule),
   ("kernel-identity", kernelIdentityRule)]

/-- `details.source`, `sem` when absent. -/
def source (f : Finding) : Json := (get? f.details "source").getD (.str "sem")

/-- Apple code (`details.apple_code`, or a library under `/System/`): capped at SUSPECT. -/
def appleCode (f : Finding) : Bool :=
  truthy (get f.details "apple_code") ||
    startsWith (pyStr ((get? f.details "code").getD (.str ""))) "lib:/System/"

/-- `findings.tier_violation`: why `f` may not carry its tier, or `none`. -/
def violation (f : Finding) : Option String :=
  if f.tier != CONFIRMED && f.tier != DEFINITE then none
  else if appleCode f then some "Apple code is capped at SUSPECT"
  else
    let src := source f
    let rule : Option (Finding → Option String) := match src with
      | .str s => (rules.find? fun (p : String × (Finding → Option String)) => p.1 == s).map Prod.snd
      | _ => none
    match rule with
    | none => some s!"no allow-rule for source {pyRepr src}"
    | some r => r f

/-- The tier `guard_tiers` leaves: the finding's own, or SUSPECT when it breaks its rule. -/
def decideTier (f : Finding) : String :=
  match violation f with
  | none => f.tier
  | some _ => SUSPECT

/-! ## The preview gate (`findings.gate_preview`) -/

/-- The preview table: finding kinds, producers, rules and paths in preview, with the AIRLean
version that added them (copied for the tests in `tests/verdict_tables_ref.py`). Every entry
entered under the untagged `0.1.0` pre-1.0 development series and is scheduled for graduation review at `1.1.0` once it
has shipped one minor release with zero false positives on controls and a library suite. -/
def previewTable : List (String × String) :=
  [("hazard-sem", "0.1.0"),
   ("dispatch-race-war-waw", "0.1.0"), ("neighbour-fill", "0.1.0"), ("host-race", "0.1.0"),
   ("hazard-unwritten", "0.1.0"), ("oob-annotated", "0.1.0"), ("api-lifetime", "0.1.0"),
   ("api-concurrent", "0.1.0"), ("api-validation", "0.1.0"),
   ("precision", "0.1.0"), ("infinite-loop", "0.1.0"), ("non-resident", "0.1.0"),
   ("linked-pipeline", "0.1.0"), ("live-validation", "0.1.0")]

def inPreview : Json → Bool
  | .str s => previewTable.any (·.1 == s)
  | _ => false

/-- A kind, producer, rule or path of the finding is in preview. -/
def previewMade (f : Finding) : Bool := [.str f.kind, source f, f.d "rule", f.d "via"].any inPreview

/-- The tier a gated finding keeps without `--preview`: SUSPECT, or for a finding only a preview
checker promoted, the tier it had before (`details.promoted_from`, when it is a tier). -/
def previewCap (f : Finding) : String :=
  match previewMade f, f.d "promoted_from" with
  | false, .str s => if 1 ≤ rank s && rank s < 3 then s else SUSPECT
  | _, _ => SUSPECT

/-- `gate_preview` for one finding: whether it is marked `details.preview`, and its tier
after the gate (`preview`: the run asked for `--preview`). -/
def gate (f : Finding) (preview : Bool) : Bool × String :=
  if !previewMade f && !inPreview (f.d "observed") then (false, f.tier)
  else if !preview && rank f.tier < rank (previewCap f) then (true, previewCap f)
  else (true, f.tier)

/-! ## Untested-hardware cap (`findings.cap_untested`) -/

def usesMeasuredRule (f : Finding) : Bool :=
  match f.d "rule" with
  | .str r => measuredRules.contains r
  | _ => false

def usesMeasuredSource (f : Finding) : Bool :=
  (match f.d "source" with
   | .str s => measuredSources.contains s
   | _ => false) ||
  truthy (f.d "measured") ||
  truthy (f.d "math_tables")

/-- True when a finding rests on either a MEASURED rule or a measured-hardware assumption/source. -/
def usesMeasuredEvidence (f : Finding) : Bool :=
  usesMeasuredRule f || usesMeasuredSource f

/-- Whether hardware profile `p` has verified every MEASURED rule, hardware-dependent source,
and measurement tag that finding `f` relies on. Specification-only findings are always supported. -/
def HardwareProfile.supports (p : HardwareProfile) (f : Finding) : Bool :=
  let ruleOk := match f.d "rule" with
    | .str r => !measuredRules.contains r || p.verifiedRules.contains r
    | _ => true
  let srcOk := match f.d "source" with
    | .str s => !measuredSources.contains s || p.verifiedSources.contains s
    | _ => true
  let tagOk := !(truthy (f.d "measured") || truthy (f.d "math_tables")) || p.allowsMeasuredTags
  let tgOk := match f.d "rule" with
    | .str "launch-tg-memory" =>
      match strictNatOr0 (f.d "static"), strictNatOr0 (f.d "dynamic") with
      | some s, some y => decide (p.tgMemoryWorks < s + y)
      | _, _ => true
    | _ => true
  ruleOk && srcOk && tagOk && tgOk

/-- Hardware build gate over an explicit optional profile (total over all profiles and findings). -/
def hwGateWith (f : Finding) (prof : Option HardwareProfile) : Bool × String :=
  match prof with
  | some p =>
    if p.supports f then (false, f.tier)
    else if f.tier == CONFIRMED || f.tier == DEFINITE then (true, SUSPECT)
    else (false, f.tier)
  | none =>
    if usesMeasuredEvidence f && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT)
    else (false, f.tier)

/-- On a build outside `testedProfiles`, or on a partial profile that has not verified the
measured evidence `f` rests on, CONFIRMED/DEFINITE findings are capped at SUSPECT. -/
def hwGate (f : Finding) (family macos osBuild chip : String) : Bool × String :=
  hwGateWith f (profileFor family macos osBuild chip)

/-! ## Assumption-violation gate (`assumptionGate`) -/

/-- True when `details.trust.assumption_states` marks any assumption as `"violated"`. -/
def hasViolatedAssumptionJson (f : Finding) : Bool :=
  match get (get f.details "trust") "assumption_states" with
  | .arr a => a.toList.any fun entry => pyEq (get entry "triggered") (.str "violated")
  | _ => false

/-- Assumption-violation gate over typed `Assumptions.TriggerState` records: any `.violated`
assumption blocks `CONFIRMED` and `DEFINITE`, capping the verdict at `SUSPECT`. -/
def assumptionGate (f : Finding) (states : List (String × Assumptions.TriggerState)) : Bool × String :=
  if states.any (fun p => p.2 == .violated) && (f.tier == CONFIRMED || f.tier == DEFINITE) then
    (true, SUSPECT)
  else
    (false, f.tier)

/-- JSON-level assumption-violation gate reading `details.trust.assumption_states`. -/
def assumptionGateJson (f : Finding) : Bool × String :=
  if hasViolatedAssumptionJson f && (f.tier == CONFIRMED || f.tier == DEFINITE) then
    (true, SUSPECT)
  else
    (false, f.tier)

/-! ## Known-bug labels (`findings.label_known`)

The table is `knownBugs` (written here) and the entries the request carries (`known_bugs.json`
of the bug folders, `airlean/engine/bugdb.py`, read by `KnownBug.ofJson`), merged by `order`. A label
never touches a tier: `known` returns labels only, and no guard reads the table. -/

/-- The extra conditions of known-bug entries (their JSON form in `When.ofJson`). -/
inductive When where
  | always
  | named (names : List String)          -- one of them in the message
  | namedOrGpu (names : List String)     -- or GPU shader validation
  | addressArg (arg : String)           -- the address is not a buffer's, or names `arg`
  | deviceOnly                          -- the address is not threadgroup memory
  | namedNumber (pre post : String)     -- the message has `pre`, decimal digits, `post`
  | namedKernelNumber (name tag : String) (m : Nat)
    -- the message has `name`, and the number after `tag` in the kernel name is not a multiple of `m`
  | signature (s : String)              -- `details.signature` has `s`
  deriving Repr, BEq

structure KnownBug where
  id : String
  lib : String
  kernels : List String
  kinds : List String
  title : String
  upstream : String
  /-- The place in the merged table (`knownTable`): entries sort by it, `knownBugs` first on a tie. -/
  order : Nat
  lastAffected : Option String := none
  fixed : List String := []
  macos : Option (String × Option String) := none
  «when» : When := .always
  documented : Bool := false

def i207536 : String :=
  "emulated 64-bit simd reductions shuffle from the inactive lanes of a partial simdgroup " ++
  "(0 on Apple GPUs: sum stays right, prod/amax/amin can return 0)"

/-- The known bugs written here (copied for the tests in `tests/verdict_tables_ref.py`, in this
order); the bug folders add theirs between them by `order`. -/
def knownBugs : List KnownBug := [
  { id := "N81", lib := "mlx", kernels := ["nvfp4_qmm_t_float_*", "nvfp4_qmm_n_*", "nvfp4_gather_qmm_t_float_*",
      "nvfp4_gather_qmm_t_bfloat16_*", "nvfp4_gather_qmm_n_*", "nvfp4_gather_qmm_rhs_*"], kinds := ["oob-read"],
    title := "nvfp4 (gather_)qmm loader checks rows only: a K (transpose) or N tail of 16 reads past w and scales",
    upstream := "BUGS.md N81", order := 10, «when» := .namedOrGpu ["'w'", "'scales'"] },
  { id := "mlx#4740", lib := "mlx", kernels := ["rader_fft_mem_*"], kinds := ["oob-read", "oob-write"],
    title := "FFT reads and writes past the buffer in a partial threadgroup", upstream := "ml-explore/mlx#4740",
    order := 20, lastAffected := "0.32.4" },
  { id := "mlx#4430", lib := "mlx", kernels := ["strided_scan_*"], kinds := ["oob-read", "oob-write"],
    title := "strided scan reads and writes out of bounds on a sliced axis", upstream := "ml-explore/mlx#4430",
    order := 30, lastAffected := "0.32.4" },
  { id := "mlx#4653", lib := "mlx", kernels := ["implicit_gemm_conv_2d_*"], kinds := ["oob-read"],
    title := "conv2d partial output-channel tiles read past the weights", upstream := "ml-explore/mlx#4653",
    order := 40, lastAffected := "0.32.4" },
  { id := "mlx#4750", lib := "mlx", kernels := ["implicit_gemm_conv_2d_*"], kinds := ["oob-read"],
    title := "flipped bounds check in the large-filter conv loader (input VJP)", upstream := "ml-explore/mlx#4750",
    order := 50, lastAffected := "0.32.4" },
  { id := "mlx#5079", lib := "mlx", kernels := ["implicit_gemm_conv_2d_*"], kinds := ["oob-read"],
    title := "3-D conv per-frame path ignores high-only depth padding", upstream := "ml-explore/mlx PR #5079",
    order := 60, lastAffected := "0.32.5" },
  { id := "mlx#4962", lib := "mlx", kernels := ["depthwise_conv_1d_*"], kinds := ["oob-read"],
    title := "depthwise conv1d fast path ignores high-only padding and reads past the sequence",
    upstream := "ml-explore/mlx#4962 (PR #4965)", order := 70, lastAffected := "0.32.5" },
  { id := "mlx#4807", lib := "mlx", kernels := ["partition_mbsort_*", "merge_mbsort_*"], kinds := ["race", "oob-read"],
    title := "multi-block sort: partition row stride differs from merge row stride", upstream := "ml-explore/mlx#4807",
    order := 80, lastAffected := "0.32.4" },
  { id := "mlx#4772", lib := "mlx", kernels := ["layer_norm*"], kinds := ["oob-write"],
    title := "layer_norm fill loop writes past a thread-local array", upstream := "ml-explore/mlx#4772",
    order := 90, lastAffected := "0.32.4" },
  { id := "mlx#4717", lib := "mlx", kernels := ["*softmax_*"], kinds := ["launch-limit"],
    title := "grids over 2^32 threads past 2^27 rows are silently truncated", upstream := "ml-explore/mlx#4717",
    order := 100, fixed := ["0.32.5"] },
  { id := "N11", lib := "torch", kernels := ["scatter_amin_*", "scatter_amax_*", "index_reduce_amin_*",
      "index_reduce_amax_*", "scatter_prod_*", "index_reduce_prod_*", "scatter_mean_*", "index_reduce_mean_*"],
    kinds := ["float-cas-compare"], title := "float32 atomic CAS loop decided by a float compare loses updates at +-0",
    upstream := "BUGS.md N11; pytorch/pytorch#202890", order := 110, lastAffected := "2.15.0" },
  { id := "pytorch#207536", lib := "torch", kernels := ["*_reduction_*_long"], kinds := ["inactive-lane-read"],
    title := i207536, upstream := "BUGS.md; pytorch/pytorch#207536", order := 120, lastAffected := "2.15.0" },
  { id := "pytorch#207536", lib := "torch", kernels := ["generated_kernel*"], kinds := ["inactive-lane-read"],
    title := i207536, upstream := "BUGS.md; pytorch/pytorch#207536", order := 130, lastAffected := "2.15.0",
    «when» := .named [".v2i32 "] },
  { id := "pytorch#207900", lib := "torch", kernels := ["large_m_int8pack_mm_*"], kinds := ["race"],
    title := "_weight_int8pack_mm large-M kernel misses two threadgroup barriers (wrong results)",
    upstream := "pytorch/pytorch#207900", order := 140, lastAffected := "2.15.0" },
  { id := "K1", lib := "torch", kernels := ["embedding_bag_*"], kinds := ["oob-tensor", "oob-read"],
    title := "embedding_bag bounds check is > num_weights instead of >=", upstream := "BUGS.md K1", order := 150 },
  { id := "torch", lib := "torch", kernels := ["index_put_[0-9]*bit", "scatter_set_*", "index_copy_*"],
    kinds := ["race"],
    title := "duplicate indices: index_put_ with accumulate=False, scatter_ and index_copy_ write them in " ++
      "an unspecified order; deduplicate the indices, or accumulate (index_put_(accumulate=True), " ++
      "scatter_reduce_, index_add_)",
    upstream := "PyTorch docs of torch.Tensor.index_put_, scatter_, index_copy_", order := 160,
    documented := true }]

/-- The table `known` reads: `knownBugs` and the request's entries, sorted by `order` (a stable
sort: on a tie `knownBugs` come first, then the request's in its order). -/
def knownTable (extra : List KnownBug) : List KnownBug :=
  (knownBugs ++ extra).mergeSort fun a b => a.order ≤ b.order

def strList (j : Json) (what : String) : Except String (List String) :=
  match j with
  | .arr a => a.toList.mapM fun | .str s => pure s | v => throw s!"{what}: not a string: {v.compress}"
  | .null => pure []
  | v => throw s!"{what} is not a list: {v.compress}"

/-- A condition in JSON: `"always"` (or null), `"device_only"`, or an object of one key:
`{"named": [..]}`, `{"named_or_gpu": [..]}`, `{"address_arg": s}`, `{"named_number": [pre, post]}`,
`{"named_kernel_number": [name, tag, m]}`, `{"signature": s}`. -/
def When.ofJson : Json → Except String When
  | .null | .str "always" => pure .always
  | .str "device_only" => pure .deviceOnly
  | j@(.obj kvs) => match kvs.toList with
    | [("named", v)] => .named <$> strList v "named"
    | [("named_or_gpu", v)] => .namedOrGpu <$> strList v "named_or_gpu"
    | [("address_arg", .str s)] => pure (.addressArg s)
    | [("named_number", .arr #[.str p, .str q])] => pure (.namedNumber p q)
    | [("named_kernel_number", .arr #[.str n, .str t, m])] =>
      match int? m with
      | some (.ofNat k) =>
        if k == 0 then throw s!"when: zero modulus: {j.compress}"
        else pure (.namedKernelNumber n t k)
      | _ => throw s!"when: not a count: {j.compress}"
    | [("signature", .str s)] => pure (.signature s)
    | _ => throw s!"when: unknown condition {j.compress}"
  | j => throw s!"when: unknown condition {j.compress}"

def When.toJson : When → Json
  | .always => .str "always"
  | .deviceOnly => .str "device_only"
  | .named ns => Json.mkObj [("named", .arr (ns.map .str).toArray)]
  | .namedOrGpu ns => Json.mkObj [("named_or_gpu", .arr (ns.map .str).toArray)]
  | .addressArg s => Json.mkObj [("address_arg", .str s)]
  | .namedNumber p q => Json.mkObj [("named_number", .arr #[.str p, .str q])]
  | .namedKernelNumber n t m => Json.mkObj [("named_kernel_number", .arr #[.str n, .str t, .num m])]
  | .signature s => Json.mkObj [("signature", .str s)]

/-- An entry of a bug folder's `known_bugs.json`: the fields of `KnownBug` (`last_affected`;
`macos` `[first affected, first fixed or null]` or `[]`), the optional ones may be left out. -/
def KnownBug.ofJson (j : Json) : Except String KnownBug := do
  let s (k : String) : Except String String := match get j k with
    | .str v => pure v
    | v => throw s!"known bug {k} is not a string: {v.compress}"
  let order ← match int? (get j "order") with
    | some (.ofNat n) => pure n
    | _ => throw s!"known bug order is not a count: {(get j "order").compress}"
  let lastAffected ← match get j "last_affected" with
    | .null => pure none
    | .str v => pure (some v)
    | v => throw s!"known bug last_affected is not a string: {v.compress}"
  let macos ← match get j "macos" with
    | .null | .arr #[] => pure none
    | .arr #[.str lo, .null] => pure (some (lo, none))
    | .arr #[.str lo, .str hi] => pure (some (lo, some hi))
    | v => throw s!"known bug macos is not [first, fixed]: {v.compress}"
  let documented ← match get j "documented" with
    | .null => pure false
    | .bool b => pure b
    | v => throw s!"known bug documented is not a bool: {v.compress}"
  pure { id := ← s "id", lib := ← s "lib", kernels := ← strList (get j "kernels") "kernels",
         kinds := ← strList (get j "kinds") "kinds", title := ← s "title", upstream := ← s "upstream",
         order, lastAffected, fixed := ← strList (get j "fixed") "fixed", macos,
         «when» := ← When.ofJson (get j "when"), documented }

/-- The ASCII digits at the start of a character list, and the rest. -/
def leadDigits (cs : List Char) : List Char × List Char := (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)

def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- `findings.vtuple`: (major, minor, patch) as far as the version has numbers. -/
def vtuple (v : String) : List Nat :=
  let rec go : Nat → List String → List Nat
    | 0, _ => []
    | _, [] => []
    | k + 1, p :: ps =>
      let (num, rest) := leadDigits p.toList
      if num.isEmpty then [] else if rest.isEmpty then digitsVal num :: go k ps else [digitsVal num]
  go 3 ((((v.splitOn "+").headD "").splitOn "."))

/-- `findings._v3`. -/
def v3 (v : String) : List Nat := ((vtuple v) ++ [0, 0, 0]).take 3

/-- Lexicographic `<` on version lists (Python tuple order). -/
def vlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && vlt as bs)

def vle (a b : List Nat) : Bool := !vlt b a

/-- `findings.BRANCHED`. -/
def branched : List String := ["torch"]

/-- `findings.first_fixed`. -/
def firstFixed (lib lastAffected : String) : String :=
  match v3 lastAffected with
  | [a, b, c] => ".".intercalate ((if branched.contains lib then [a, b + 1, 0] else [a, b, c + 1]).map toString)
  | _ => ""

/-- `findings.affected`: `some true`/`some false`, `none` for an unknown version. -/
def affected (version : Option String) (fixed : List String) : Option Bool :=
  if fixed.isEmpty then some true
  else match version with
    | none => none
    | some v =>
      if v.isEmpty || (vtuple v).isEmpty then none
      else
        let vv := v3 v
        let fvs := fixed.map v3
        let same := fvs.filter fun f => f.take 2 == vv.take 2
        if !same.isEmpty then
          some !(same.any fun f => vle f vv)
        else
          some !(fvs.all fun f => vlt (f.take 2) (vv.take 2))

/-- Libraries whose code ships in the Python package of that name. -/
def packages : List String := ["mlx", "torch"]

/-- The components of a POSIX path as `pathlib` gives them, without the root. -/
def pathParts (p : String) : List String := (p.splitOn "/").filter fun s => s != "" && s != "."

/-- Whether an entry of `lib` applies to a finding with this owner label, and the version the
label names (formerly Python's findings._owner_version). -/
def ownerVersion (owner lib : String) : Bool × Option String :=
  if startsWith owner "library " && !contains owner "owner not recorded" then
    let rest := String.ofList (owner.toList.drop 8)
    let (name, version) := match rest.splitOn " " with
      | [] => ("", "")
      | n :: vs => (n, " ".intercalate vs)
    if !startsWith name "/" then (name == lib, if version.isEmpty then none else some version)
    else (!packages.contains lib || (pathParts name).contains lib, none)
  else if startsWith owner "your kernel" || startsWith owner "Apple framework" then (false, none)
  else if startsWith owner "generated code (" then (contains owner.toLower lib.toLower, none)
  else if owner == "runtime-compiled source" || owner == "library loaded from memory (owner not recorded)" then
    (lib != "mlx", none)
  else if startsWith owner "metallib " then
    ((if lib == "mlx" then (pathParts owner).getLastD "" == "mlx.metallib" else lib != "torch"), none)
  else (true, none)

/-- `re.search(re.escape(pre) + r"\d+" + re.escape(post), s)`. -/
def numberMatch (pre post s : String) : Bool :=
  let rec go : List Char → Bool
    | [] => false
    | c :: cs =>
      (pre.toList.isPrefixOf (c :: cs) &&
        let (ds, rest) := leadDigits ((c :: cs).drop pre.length)
        !ds.isEmpty && post.toList.isPrefixOf rest) || go cs
  go s.toList

/-- The number after the first `tag` followed by digits in `s` (`re.search(re.escape(tag) +
r"(\d+)", s)`), if any. -/
def numberAfter (tag s : String) : Option Nat :=
  let rec go : List Char → Option Nat
    | [] => none
    | c :: cs =>
      if tag.toList.isPrefixOf (c :: cs) then
        let ds := (leadDigits ((c :: cs).drop tag.length)).1
        if ds.isEmpty then go cs else some (digitsVal ds)
      else go cs
  go s.toList

def whenHolds (f : Finding) : When → Bool
  | .always => true
  | .named ns => ns.any (contains f.message)
  | .namedOrGpu ns => pyEq (get f.details "source") (.str "gpu-validation") || ns.any (contains f.message)
  | .addressArg arg =>
    let a := if truthy f.address then pyStr f.address else ""
    !startsWith a "buffer(" || contains ((splitOn (pyStr f.address) " (size").headD "") arg
  | .deviceOnly => !startsWith (if truthy f.address then pyStr f.address else "") "threadgroup"
  | .namedNumber pre post => numberMatch pre post f.message
  | .namedKernelNumber name tag m =>
    m != 0 && contains f.message name && (numberAfter tag f.kernel).any (· % m != 0)
  | .signature sig =>
    match get f.details "signature" with
    | .arr a => pyIn (.str sig) a.toList
    | .str s => contains s sig
    | _ => false

/-- Whether finding `f` matches entry `kb`: `some` of the version checked (`none`: the
recording does not tell it). `macos`: the macOS version of the analysis. -/
def knownOne (f : Finding) (macos : String) (kb : KnownBug) : Option (Option String) :=
  let owner := match get f.details "owner" with | .str s => s | _ => ""
  if !kb.kinds.contains f.kind || !kb.kernels.any (fnmatch f.kernel) then none
  else
    let (ok, version) :=
      if kb.lib == "apple" then
        let (lo, hi) := kb.macos.getD ("", none)
        (!macos.isEmpty && vle (v3 lo) (v3 macos) && hi.all (fun h => vlt (v3 macos) (v3 h)),
         some macos)
      else
        let (ok, version) := ownerVersion owner kb.lib
        let fixed := if !kb.fixed.isEmpty then kb.fixed
          else match kb.lastAffected with | some la => [firstFixed kb.lib la] | none => []
        (ok && affected version fixed != some false, version)
    if ok && whenHolds f kb.when then some version else none

/-- The entries of `table` finding `f` matches, in table order, each with the version checked. -/
def known (table : List KnownBug) (f : Finding) (macos : String) : List (KnownBug × Option String) :=
  table.filterMap fun kb => (knownOne f macos kb).map (kb, ·)

/-- Every label `known` gives is an entry of its table. -/
theorem known_mem {table : List KnownBug} {f : Finding} {macos : String} {kb : KnownBug}
    {v : Option String} (h : (kb, v) ∈ known table f macos) : kb ∈ table := by
  obtain ⟨kb', hm, he⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
  cases he
  exact hm

/-! ## Theorems -/

theorem violation_suspect (f : Finding) (h : f.tier ≠ CONFIRMED ∧ f.tier ≠ DEFINITE) :
    violation f = none := by
  simp [violation, h.1, h.2]

theorem violation_apple (f : Finding) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : appleCode f = true) : (violation f).isSome := by
  have h1 : (f.tier != CONFIRMED && f.tier != DEFINITE) = false := by
    rcases ht with h | h <;> simp [h, CONFIRMED, DEFINITE]
  simp [violation, h1, h]

/-- For a CONFIRMED or DEFINITE finding that is not Apple code, the guard is its producer's rule. -/
theorem violation_rule (f : Finding) (s : String) (r : Finding → Option String)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (ha : appleCode f = false)
    (hs : source f = .str s) (hr : ((rules.find? fun p => p.1 == s).map fun p => p.2) = some r) :
    violation f = r f := by
  have h1 : (f.tier != CONFIRMED && f.tier != DEFINITE) = false := by
    rcases ht with h | h <;> simp [h, CONFIRMED, DEFINITE]
  simp only [violation, h1, ha, hs, hr, Bool.false_eq_true, ite_false]

/-- A producer without an allow-rule never passes a CONFIRMED or DEFINITE finding. -/
theorem violation_unknown_source (f : Finding) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : ∀ s, source f = .str s → ∀ p ∈ rules, p.1 ≠ s) : (violation f).isSome := by
  have h1 : (f.tier != CONFIRMED && f.tier != DEFINITE) = false := by
    rcases ht with h | h <;> simp [h, CONFIRMED, DEFINITE]
  cases ha : appleCode f
  · simp only [violation, h1, ha, Bool.false_eq_true, ite_false]
    cases hs : source f with
    | str s =>
      have : (rules.find? fun p => p.1 == s) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simpa using h s hs p hp
      simp [this]
    | _ => simp
  · exact violation_apple f ht ha

/-- The tier a guard leaves is never stronger than the finding's own. -/
theorem decideTier_rank (f : Finding) : rank f.tier ≤ rank (decideTier f) := by
  unfold decideTier
  split
  · exact Nat.le_refl _
  · rename_i r h
    have : f.tier = CONFIRMED ∨ f.tier = DEFINITE := by
      by_cases h1 : f.tier = CONFIRMED
      · exact .inl h1
      by_cases h2 : f.tier = DEFINITE
      · exact .inr h2
      rw [violation_suspect f ⟨h1, h2⟩] at h
      cases h
    rcases this with h' | h' <;> simp [h', rank, CONFIRMED, DEFINITE, SUSPECT]

/-- The preview gate never makes a verdict stronger. -/
theorem gate_rank (f : Finding) (p : Bool) : rank f.tier ≤ rank (gate f p).2 := by
  unfold gate
  by_cases h1 : (!previewMade f && !inPreview (f.d "observed")) = true
  · simp [h1]
  · by_cases h2 : (!p && decide (rank f.tier < rank (previewCap f))) = true
    · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
      simp at h2; exact Nat.le_of_lt h2.2
    · simp [h1, h2]

/-- An interpreter DEFINITE out-of-bounds access needs an access outside its allocation (or a
dead allocation, or a write to read-only constant memory). -/
theorem sem_oob_inside (f : Finding) (hk : f.kind ∈ OOB) (ht : f.tier = DEFINITE)
    (hs : source f = .str "sem") (ha : appleCode f = false) (hn : notInterpreted f.origin = [])
    (hd : truthy (f.d "dead") = false) (hc : pyEq (f.d "rule") (.str "constant-write") = false)
    (o n size : Int)
    (ho : get? f.details "offset" = some (.num ⟨o, 0⟩)) (hb : get? f.details "bytes" = some (.num ⟨n, 0⟩))
    (hz : get? f.details "size" = some (.num ⟨size, 0⟩)) (hin : 0 ≤ o ∧ o + n ≤ size) :
    (violation f).isSome := by
  rw [violation_rule f "sem" semRule (.inr ht) ha hs (by simp [rules])]
  simp [semRule, ht, DEFINITE, CONFIRMED, hn, hk, hd, hc, ho, hb, hz, detInt, get, int?, hin]

/-- A CONFIRMED GPU/interpreter mismatch passes only on the exact path without caps, with the
format-confusion signature, or with a confirmed merged-load model. -/
theorem diffexec_pass (f : Finding) (hs : source f = .str "diffexec") (ha : appleCode f = false)
    (hk : f.kind = "gpu-interp-mismatch") (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.tier = CONFIRMED ∧
      ((pyEq (f.d "path") (.str "exact") = true ∧ capList f.details = some []) ∨
       truthy (f.d "signature") = true ∨ isTrue (get (f.d "misaligned_models") "confirmed") = true) := by
  rw [violation_rule f "diffexec" diffexecRule ht ha hs (by simp [rules])] at h
  by_cases hc : f.tier = CONFIRMED
  · refine ⟨hc, ?_⟩
    simp only [diffexecRule, hc, hk, bne_self_eq_false, Bool.false_eq_true, ite_false,
      show ("gpu-interp-mismatch" == "misaligned") = false by decide] at h
    cases hcl : capList f.details with
    | none => simp [hcl, malformed] at h
    | some caps =>
      simp only [hcl] at h
      by_cases he : (pyEq (f.d "path") (.str "exact") && caps.isEmpty) = true
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at he
        exact .inl ⟨he.1, by rw [he.2]⟩
      · simp only [he, Bool.false_eq_true, ite_false] at h
        by_cases hsig : truthy (f.d "signature") = true
        · exact .inr (.inl hsig)
        · by_cases hm : isTrue (get (f.d "misaligned_models") "confirmed") = true
          · exact .inr (.inr hm)
          · simp [hsig, hm] at h
  · simp [diffexecRule, hc] at h

/-- Stage A's shader-validation CONFIRMED passes only for a parsed validation kind with exact
inputs and a validation message. -/
theorem gpu_validation_pass (f : Finding) (hs : source f = .str "gpu-validation")
    (ha : appleCode f = false) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.kind ∈ GPU_VALIDATION_KINDS ∧ f.tier = CONFIRMED ∧ isTrue (f.d "inputs_exact") = true ∧ truthy (f.d "raw") = true := by
  rw [violation_rule f "gpu-validation" gpuValidationRule ht ha hs (by simp [rules])] at h
  unfold gpuValidationRule at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        simp at h1 h2 h3
        exact ⟨h1.1, h1.2, h2, h3⟩

/-- Every loss `gridLosses` names comes from an axis of the launch (one of its first three)
whose thread count is at least 2^32. -/
theorem gridLosses_wrap {g t : List Int} {th : Bool} {p : Int × Int} (hp : p ∈ gridLosses g t th) :
    ∃ n ∈ (if th then g else List.zipWith (· * ·) g t).take 3, gridAxisWrap ≤ n := by
  unfold gridLosses at hp
  split at hp
  · cases hp
  · rw [List.mem_filterMap] at hp
    obtain ⟨⟨n, T⟩, hm, he⟩ := hp
    refine ⟨n, (List.of_mem_zip hm).1, ?_⟩
    by_cases hn : n ≥ gridAxisWrap
    · exact hn
    · simp [hn] at he

/-- A grid-axis-wrap DEFINITE passes only when the recorded grid has an axis of at least 2^32
threads on which fewer threadgroups execute than are launched, and the finding reports those
two numbers. -/
theorem launch_pass (f : Finding) (hs : source f = .str "launch") (ha : appleCode f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (h : violation f = none) :
    f.kind = "launch-limit" ∧ f.tier = DEFINITE ∧
      ∃ g t, intList (f.d "grid") = some g ∧ intList (f.d "tpt") = some t ∧
        ∃ p ∈ gridLosses g t (pyEq (f.d "kind") (.str "threads")), p.1 < p.2 ∧
          pyEq (.num p.1) (f.d "threadgroups_executed") = true ∧
          pyEq (.num p.2) (f.d "threadgroups_launched") = true := by
  rw [violation_rule f "launch" launchRule ht ha hs (by simp [rules])] at h
  unfold launchRule at h
  split at h
  · cases h
  · rename_i h1
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    split at h
    · cases h
    · rename_i _hrule
      split at h
      · cases h
      · rename_i _hkind
        split at h
        · rename_i g t hg htp
          refine ⟨g, t, hg, htp, ?_⟩
          split at h
          · cases h
          · rename_i _hpos
            split at h
            · rename_i hl
              obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hl
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
              exact ⟨p, hp, hq.2, hq.1.1, hq.1.2⟩
            · cases h
        · cases h

/-- The nondeterminism race passes only with exact inputs and a buffer that differed. -/
theorem gpu_nondeterminism_pass (f : Finding) (hs : source f = .str "gpu-nondeterminism")
    (ha : appleCode f = false) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.kind = "race" ∧ f.tier = CONFIRMED ∧ isTrue (f.d "inputs_exact") = true ∧
      truthy (f.d "buffers") = true := by
  rw [violation_rule f "gpu-nondeterminism" gpuNondeterminismRule ht ha hs (by simp [rules])] at h
  by_cases h1 : (f.kind != "race" || f.tier != CONFIRMED) = true
  · simp [gpuNondeterminismRule, h1] at h
  · by_cases h2 : (!isTrue (f.d "inputs_exact") || !truthy (f.d "buffers")) = true
    · simp [gpuNondeterminismRule, h1, h2] at h
    · simp at h1 h2; exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- An inter-dispatch race passes only for a relation observed unordered on M4 in one of its
directions, with conflicting bytes. -/
theorem hazard_pass (f : Finding) (hs : source f = .str "hazard") (ha : appleCode f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (h : violation f = none) :
    f.kind = "dispatch-race" ∧ observedUnordered (f.d "relation") (f.d "directions") = true ∧
      truthy (f.d "bytes") = true := by
  rw [violation_rule f "hazard" hazardRule ht ha hs (by simp [rules])] at h
  by_cases h1 : f.kind = "dispatch-race"
  · by_cases h2 : observedUnordered (f.d "relation") (f.d "directions") = true
    · by_cases h3 : truthy (f.d "bytes") = true
      · exact ⟨h1, h2, h3⟩
      · by_cases hrule : pyEq (f.d "rule") (.str (hazardWantRule (f.d "directions"))) = true
        · simp [hazardRule, h1, h2, hrule, h3] at h
        · simp [hazardRule, h1, h2, hrule] at h
    · simp [hazardRule, h1, h2] at h
  · simp [hazardRule, h1] at h

/-- Any specification-only finding (`usesMeasuredEvidence = false`) is supported by every profile. -/
theorem HardwareProfile.supports_unmeasured (p : HardwareProfile) (f : Finding)
    (hm : usesMeasuredEvidence f = false) : p.supports f = true := by
  simp only [usesMeasuredEvidence, usesMeasuredRule, usesMeasuredSource,
    Bool.or_eq_false_iff] at hm
  rcases hm with ⟨hrule, ⟨hsrc, hmtag⟩, hmtab⟩
  unfold HardwareProfile.supports
  have hr : (match f.d "rule" with
      | .str r => !measuredRules.contains r || p.verifiedRules.contains r
      | _ => true) = true := by
    cases h : f.d "rule" <;> simp only [h] at hrule ⊢
    rw [hrule]; rfl
  have hs : (match f.d "source" with
      | .str s => !measuredSources.contains s || p.verifiedSources.contains s
      | _ => true) = true := by
    cases h : f.d "source" <;> simp only [h] at hsrc ⊢
    rw [hsrc]; rfl
  have htg : (match f.d "rule" with
      | .str "launch-tg-memory" =>
        match strictNatOr0 (f.d "static"), strictNatOr0 (f.d "dynamic") with
        | some s, some y => decide (p.tgMemoryWorks < s + y)
        | _, _ => true
      | _ => true) = true := by
    cases h : f.d "rule" <;> simp only [h] at hrule ⊢
    rename_i r
    split
    · rename_i heq; injection heq with hr'; subst hr'; simp [measuredRules] at hrule
    · rfl
  simp only [hr, hs, hmtag, hmtab, htg, Bool.or_self, Bool.not_false, Bool.true_or, Bool.and_self]

/-- The hardware build gate never makes a verdict stronger. -/
theorem hwGate_rank (f : Finding) (fam mac bld chip : String) :
    rank f.tier ≤ rank (hwGate f fam mac bld chip).2 := by
  unfold hwGate hwGateWith
  cases profileFor fam mac bld chip with
  | none =>
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h.2 with ht | ht <;> simp [ht, rank, CONFIRMED, DEFINITE, SUSPECT]
    · exact Nat.le_refl _
  | some p =>
    dsimp only
    split
    · exact Nat.le_refl _
    · split
      · rename_i h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ht | ht <;> simp [ht, rank, CONFIRMED, DEFINITE, SUSPECT]
      · exact Nat.le_refl _

/-- On a tested build whose profile supports `f`, the hardware build gate leaves `f` unchanged. -/
theorem hwGate_tested (f : Finding) (fam mac bld chip : String) (p : HardwareProfile)
    (hp : profileFor fam mac bld chip = some p) (hs : p.supports f = true) :
    hwGate f fam mac bld chip = (false, f.tier) := by
  simp [hwGate, hwGateWith, hp, hs]

/-- On a partial profile that does not support `f`, CONFIRMED/DEFINITE findings are capped at SUSPECT. -/
theorem hwGate_partial_caps_unverified (f : Finding) (fam mac bld chip : String) (p : HardwareProfile)
    (hp : profileFor fam mac bld chip = some p) (hs : p.supports f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) := by
  have htier : (f.tier == CONFIRMED || f.tier == DEFINITE) = true := by
    rcases ht with h | h <;> simp [h]
  simp [hwGate, hwGateWith, hp, hs, htier]

/-- On an untested build every CONFIRMED/DEFINITE finding resting on a MEASURED rule becomes SUSPECT. -/
theorem hwGate_untested_measured (f : Finding) (fam mac bld chip : String)
    (hu : buildTested fam mac bld chip = false) (hm : usesMeasuredRule f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) := by
  have hnone : profileFor fam mac bld chip = none := by
    unfold buildTested at hu
    cases h : profileFor fam mac bld chip <;> simp [h] at hu ⊢
  have htier : (f.tier == CONFIRMED || f.tier == DEFINITE) = true := by
    rcases ht with h | h <;> simp [h]
  simp [hwGate, hwGateWith, usesMeasuredEvidence, hnone, hm, htier]

/-- On an untested build every CONFIRMED/DEFINITE finding resting on measured hardware evidence
(rule, source, or measurement tag) becomes SUSPECT. -/
theorem hwGate_untested_measured_evidence (f : Finding) (fam mac bld chip : String)
    (hu : buildTested fam mac bld chip = false) (hm : usesMeasuredEvidence f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) := by
  have hnone : profileFor fam mac bld chip = none := by
    unfold buildTested at hu
    cases h : profileFor fam mac bld chip <;> simp [h] at hu ⊢
  have htier : (f.tier == CONFIRMED || f.tier == DEFINITE) = true := by
    rcases ht with h | h <;> simp [h]
  simp [hwGate, hwGateWith, hnone, hm, htier]

/-- Findings that do not rest on measured hardware evidence are untouched by the hardware build gate. -/
theorem hwGate_unmeasured (f : Finding) (fam mac bld chip : String)
    (hm : usesMeasuredEvidence f = false) :
    hwGate f fam mac bld chip = (false, f.tier) := by
  unfold hwGate hwGateWith
  cases profileFor fam mac bld chip with
  | none => simp [hm]
  | some p => simp [HardwareProfile.supports_unmeasured p f hm]

/-- The assumption-violation gate never makes a verdict stronger. -/
theorem assumptionGate_rank (f : Finding) (states : List (String × Assumptions.TriggerState)) :
    rank f.tier ≤ rank (assumptionGate f states).2 := by
  unfold assumptionGate
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.2 with ht | ht <;> simp [ht, rank, CONFIRMED, DEFINITE, SUSPECT]
  · exact Nat.le_refl _

/-- **Soundness of `.violated` assumption gating in `Guards`**: whenever any assumption in `states`
is `.violated`, every `CONFIRMED` or `DEFINITE` finding is blocked and capped at `SUSPECT`. -/
theorem assumptionGate_violated_blocks_strong (f : Finding)
    (states : List (String × Assumptions.TriggerState)) (id : String)
    (hv : (id, .violated) ∈ states)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    assumptionGate f states = (true, SUSPECT) := by
  have hhas : states.any (fun p => p.2 == .violated) = true :=
    List.any_eq_true.mpr ⟨(id, .violated), hv, rfl⟩
  have htier : (f.tier == CONFIRMED || f.tier == DEFINITE) = true := by
    rcases ht with h | h <;> simp [h]
  simp [assumptionGate, hhas, htier]

/-- JSON-level `.violated` assumption gating blocks `CONFIRMED` and `DEFINITE`. -/
theorem assumptionGateJson_violated_blocks_strong (f : Finding)
    (hv : hasViolatedAssumptionJson f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    assumptionGateJson f = (true, SUSPECT) := by
  have htier : (f.tier == CONFIRMED || f.tier == DEFINITE) = true := by
    rcases ht with h | h <;> simp [h]
  simp [assumptionGateJson, hv, htier]

end AIRLean.Verdict
