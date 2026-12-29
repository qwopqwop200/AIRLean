import AIRLean.JsonUtil
import AIRLean.Verdict.Py
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.FuzzGate
import AIRLean.Api.ApiRules

/-! # Tier guards, the preview gate and known-bug labels (`AIRLean.Verdict.Guards`) -/

namespace AIRLean.Verdict
open Lean

def CONFIRMED := "confirmed"
def DEFINITE := "definite"
def SUSPECT := "suspect"

def rank (t : String) : Nat :=
  if t == CONFIRMED then 0 else if t == DEFINITE then 1 else if t == SUSPECT then 2 else 3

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

def Finding.d (f : Finding) (k : String) : Json := get f.details k

def OOB : List String := ["oob-read", "oob-write"]
def GPU_VALIDATION_KINDS : List String := ["oob-read", "oob-write", "stack-overflow", "misaligned"]
def detInt (f : Finding) (k : String) : Option Int := int? (get f.details k)
def malformed (what : String) : Option String := some s!"malformed details: {what}"

/-! ## The allow-rules, per producer -/

def notInterpreted (origin : String) : List String :=
  (words origin).filter fun w =>
    w.toList.reverse.take 13 == "(unsupported)".toList.reverse &&
      w != "textures-bound(unsupported)" && w != "raytracing(unsupported)"

def promoted (f : Finding) : Option String :=
  if !OOB.contains f.kind then some s!"no rule makes an interpreter {f.kind} CONFIRMED"
  else if !isTrue (f.d "inputs_exact") then some "CONFIRMED without a GPU replay on exact inputs"
  else if pyEq (f.d "observed") (.str "gpu-validation") then none
  else if pyEq (f.d "observed") (.str "neighbour-fill") && isTrue (get (f.d "fill") "observed") then none
  else some "CONFIRMED without a GPU validation replay or neighbour fill that showed the access"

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
      if sc ≤ 0 || lc ≤ 0 then malformed "scope_simdgroups and launch_simdgroups must be positive integers"
      else if sc == lc then some "the launch has as many SIMD-groups as the operation's execution scope"
      else semRule f
    | _, _ => malformed "scope_simdgroups and launch_simdgroups are not integers"

def symbRule (f : Finding) : Option String :=
  if f.tier == DEFINITE && (f.d "witness_tg" == .null || !truthy (f.d "symb_condition")) then
    some "symbolic finding not reproduced by the interpreter on a witness threadgroup"
  else semRule f

def lintRule (f : Finding) : Option String :=
  if f.tier != DEFINITE then
    some s!"the AIR lint gives only DEFINITE findings, not {f.tier} {f.kind}"
  else match f.kind with
  | "float-cas-compare" =>
    if !truthy (f.d "cmpxchg_line") || !truthy (f.d "predicate") then
      some "float compare without its compare-exchange"
    else none
  | "quad-derivative-after-discard" =>
    if !truthy (f.d "callee") then
      some "quad-derivative-after-discard without callee"
    else match strictInt (f.d "discard_line") with
      | some dl => if dl > 0 then none else some "quad-derivative-after-discard requires discard_line > 0"
      | none => malformed "discard_line is not an integer"
  | "quad-derivative-divergent" =>
    some "quad-derivative-divergent is SUSPECT only"
  | "mesh-output-oob" =>
    if !truthy (f.d "callee") then
      some "mesh-output-oob without callee"
    else match strictInt (f.d "limit"), strictInt (f.d "index_val") with
      | some lim, some iv =>
        if lim < 0 then malformed "limit must be a non-negative integer"
        else if iv < 0 || (if pyEq (f.d "callee") (.str "air.set_primitive_count_mesh") then iv > lim else iv ≥ lim) then none
        else some s!"mesh-output-oob index_val {iv} is within limit {lim}"
      | _, _ => malformed "limit or index_val is not an integer"
  | "mesh-prim-count-race" =>
    if !pyEq (f.d "callee") (.str "air.set_primitive_count_mesh") then
      some "mesh-prim-count-race callee must be air.set_primitive_count_mesh"
    else match strictInt (f.d "total_threads") with
      | some tt => if tt > 1 then none else some "mesh-prim-count-race requires total_threads > 1"
      | none => malformed "total_threads is not an integer"
  | _ =>
    some s!"the AIR lint does not recognize kind {f.kind}"

def gridAxisWrap : Int := 4294967296
def ceilDiv (a b : Int) : Int := -((-a) / b)

def intList : Json → Option (List Int)
  | .arr a => a.toList.mapM strictInt
  | _ => none

def gridLosses (grid tpt : List Int) (threads : Bool) : List (Int × Int) :=
  if !(grid.all (· > 0) && tpt.all (· > 0)) then []
  else
    let tpg := if threads then grid else List.zipWith (· * ·) grid tpt
    ((tpg.take 3).zip ((tpt ++ [1, 1, 1]).take 3)).filterMap fun (n, t) =>
      if n ≥ gridAxisWrap then some (ceilDiv (n % gridAxisWrap) (max 1 t), ceilDiv n (max 1 t)) else none

def launchRule (f : Finding) : Option String :=
  if f.kind != "launch-limit" || f.tier != DEFINITE then
    some s!"check_launch gives only DEFINITE launch-limit, not {f.tier} {f.kind}"
  else if !pyEq (f.d "rule") (.str "grid-axis-wrap") then
    some "check_launch finding must name rule grid-axis-wrap"
  else if !(pyEq (f.d "kind") (.str "threads") || pyEq (f.d "kind") (.str "threadgroups")) then
    malformed "kind must be 'threads' or 'threadgroups'"
  else match intList (f.d "grid"), intList (f.d "tpt") with
    | some g, some t =>
      if !(g.all (· > 0) && t.all (· > 0)) then malformed "grid and tpt must be positive integers"
      else if (gridLosses g t (pyEq (f.d "kind") (.str "threads"))).any fun p =>
          pyEq (.num p.1) (f.d "threadgroups_executed") && pyEq (.num p.2) (f.d "threadgroups_launched") &&
            decide (p.1 < p.2)
      then none else some "the recorded grid loses no threadgroups, or not the reported ones"
    | _, _ => malformed "grid or tpt is not a list of integers"

def deviceMaxThreads : Int := 1024
def tgMemoryWorks : Int := 65536

def minTestedTgMemoryWorks : Int :=
  testedProfiles.foldl (fun acc p =>
    if p.verifiedRules.contains "launch-tg-memory" then min acc p.tgMemoryWorks else acc) tgMemoryWorks

def strictNatOr0 : Json → Option Int
  | .null => some 0
  | j => (strictInt j).bind fun n => if n ≥ 0 then some n else none

def hazardLaunchRule (f : Finding) : Option String :=
  let what := f.d "what"
  if f.kind == "launch-limit" && pyEq what (.str "threads-per-threadgroup") then
    if !pyEq (f.d "rule") (.str "launch-threads") then
      some "threads-per-threadgroup launch-limit must name rule launch-threads"
    else
      let tpt := if f.d "tpt" == .null then some [] else intList (f.d "tpt")
      match tpt, strictNatOr0 (f.d "max_threads") with
      | some xs, some mx =>
        if !xs.all (· > 0) || mx < 0 then malformed "tpt must be positive integers and max_threads non-negative"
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
    else match strictNatOr0 (f.d "static"), strictNatOr0 (f.d "dynamic") with
      | some s, some y =>
        let lim := match f.d "tg_limit" with
          | .null => tgMemoryWorks
          | j => match strictInt j with
            | some n => if minTestedTgMemoryWorks ≤ n && n ≤ tgMemoryWorks then n else tgMemoryWorks
            | none => tgMemoryWorks
        if s + y ≤ lim then some s!"threadgroup memory {s + y} bytes is not above the measured {lim / 1024} KiB"
        else none
      | _, _ => malformed "static or dynamic must be non-negative integers"
  else some s!"no launch-limit rule for {f.tier} {pyStr what}"

def overlapRelations : List String :=
  ["concurrent-encoder", "icb-call", "cross-encoder-mtl4", "cross-command-buffer", "cross-queue"]
def directionNames : List String := ["RAW", "WAR", "WAW"]

def observedUnordered (relation directions : Json) : Bool :=
  let dirs : List Json := match directions with
    | .arr a => a.toList
    | .str s => s.toList.map fun c => .str c.toString
    | _ => []
  match relation with
  | .str r => overlapRelations.contains r && dirs.any fun x => directionNames.any (pyEq x ∘ .str)
  | _ => false

def hazardWantRule (directions : Json) : String :=
  let hasRaw := match directions with | .arr a => a.toList.any (pyEq · (.str "RAW")) | _ => false
  if hasRaw then "dispatch-race" else "dispatch-race-war-waw"

def firstFail : List (Bool × String) → Option String
  | [] => none
  | (ok, msg) :: rest => if ok then firstFail rest else some msg

private theorem firstFail_eq_none {cs : List (Bool × String)} (h : firstFail cs = none) :
    ∀ p ∈ cs, p.1 = true := by
  induction cs with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨ok, msg⟩; cases ok <;> simp_all [firstFail]

def hazardRule (f : Finding) : Option String :=
  let dirs := f.d "directions"; let wantRule := hazardWantRule dirs; let r := f.d "replay"
  firstFail [
    (f.kind == "dispatch-race", s!"the ordering checker gives no {f.tier} {f.kind}"),
    (observedUnordered (f.d "relation") dirs,
      s!"relation {pyStr (f.d "relation")} was never observed unordered on M4 in direction {pyStr dirs}"),
    (pyEq (f.d "rule") (.str wantRule), s!"dispatch-race must name rule {wantRule}"),
    (truthy (f.d "bytes"), "no conflicting bytes"),
    (!(pyEq (f.d "op_a") (f.d "op_b") && pyEq (f.d "seq_a") (f.d "seq_b")), "race partner is the operation itself"),
    (f.tier != CONFIRMED || (pyEq (get r "status") (.str "ok") && truthy (get r "ref_stable") && truthy (get r "differs")),
      "CONFIRMED without a pair replay that differs from the stable serialised run")]

def programErrorCodes : List Int := [3, 9, 10, 12]
def inFlight : List Int := [2, 3]
def completed : Int := 4

def inInts (x : Json) (s : List Int) : Bool :=
  match x with
  | .num _ => (int? x).any s.contains
  | .bool b => s.contains (if b then 1 else 0)
  | _ => false

def gpuValidationRule (f : Finding) : Option String := firstFail [
  (GPU_VALIDATION_KINDS.contains f.kind && f.tier == CONFIRMED,
    s!"validation gives only CONFIRMED oob-read/oob-write/stack-overflow/misaligned, not {f.tier} {f.kind}"),
  (isTrue (f.d "inputs_exact"), "validation replay on inputs that were not exact"),
  (truthy (f.d "raw"), "no validation message")]

def gpuNondeterminismRule (f : Finding) : Option String := firstFail [
  (f.kind == "race" && f.tier == CONFIRMED, s!"repeated replays give only CONFIRMED race, not {f.tier} {f.kind}"),
  (isTrue (f.d "inputs_exact") && truthy (f.d "buffers"), "no differing buffer across replays on exact inputs")]

def sigCapPrefixes : List String :=
  ["interpreter findings", "atomics", "pointer fixups", "tensor operations", "inexact replay inputs"]
def sigCaps (caps : List String) : List String := caps.filter fun c => sigCapPrefixes.any (startsWith c)

def sigConfirms (approx : Bool) (sigs : List Bool) (caps : List String) : Bool :=
  decide (sigs.length ≥ (if approx then 2 else 1)) && sigs.all id && (sigCaps caps).isEmpty

def sigList (d : Json) : Option (List Bool) := do
  let els := match get d "elements" with | .arr a => a.toList | _ => []
  let sigs := els.map fun e => truthy (get e "signature")
  let n ← if truthy (get d "n_elements") then int? (get d "n_elements") else some (els.length : Int)
  pure (sigs ++ if sigs.isEmpty then [] else List.replicate (min (n - els.length).toNat 2) (sigs.getLastD false))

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
        let strs := caps.filterMap JsonUtil.asStr?
        let sig := truthy (f.d "signature") &&
          match sigList f.details with
          | some sigs => strs.length == caps.length && sigConfirms (pyEq path (.str "approx")) sigs strs
          | none => false
        if sig || isTrue (get (f.d "misaligned_models") "confirmed") then none
        else some s!"GPU/interpreter mismatch CONFIRMED under caps {pyStr (.arr caps.toArray)}"

def apiLifetimeRule (f : Finding) : Option String :=
  if f.kind != "use-after-free" || f.tier != DEFINITE then
    some s!"the lifetime check gives no {f.tier} {f.kind}"
  else if !((pyEq (f.d "how") (.str "free") && isTrue (f.d "unretained"))
      || (pyEq (f.d "how") (.str "aliasable") && isTrue (f.d "alias_overlap_exact"))) then
    some "not a free under an unretained command buffer"
  else match match get? f.details "status" with | none => some (-1) | some j => strictInt j with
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
    match if truthy t then t else .arr #[.num 0, .num 0] with
    | .arr a =>
      if a.size < 2 then malformed "tids has fewer than two entries"
      else if pyIn (.num 0) a.toList || pyEq a[0]! a[1]! then some "not two different threads"
      else none
    | _ => malformed "tids is not a list"

private inductive GuardCheck where
  | isTrue (k : String) | truthy (k : String) | notTruthy (k : String)
  | eqStr (k v : String) | eqInt (k : String) (v : Int) | pred (p : Finding → Bool)

private def GuardCheck.eval (f : Finding) : GuardCheck → Bool
  | .isTrue k => AIRLean.Verdict.isTrue (f.d k)
  | .truthy k => AIRLean.Verdict.truthy (f.d k)
  | .notTruthy k => !AIRLean.Verdict.truthy (f.d k)
  | .eqStr k v => pyEq (f.d k) (.str v)
  | .eqInt k v => strictInt (f.d k) == some v
  | .pred p => p f

private def simpleRule (hdr : Finding → Bool × String)
    (checks : List (GuardCheck × (Finding → String))) (f : Finding) : Option String :=
  firstFail (hdr f :: checks.map fun (c, msg) => (c.eval f, msg f))

private def tkHdr (tier kind prefix_ : String) (f : Finding) : Bool × String :=
  (f.tier == tier && f.kind == kind, s!"{prefix_} {f.tier} {f.kind}")

private def msgConst (s : String) : Finding → String := fun _ => s

def appleCode (f : Finding) : Bool :=
  let code := pyStr ((get? f.details "code").getD (.str ""))
  truthy (get f.details "apple_code") || startsWith code "lib:/System/" || startsWith code "lib:/usr/lib/"

def fuzzRule (f : Finding) : Option String :=
  simpleRule (tkHdr CONFIRMED "numeric" "the differential fuzzer gives no")
    [(.pred (fun f => !appleCode f), msgConst "Apple code is capped at SUSPECT"),
     (.pred (fun f => FuzzGate.hard f.details), msgConst "not a hard numeric discrepancy"),
     (.pred (fun f => FuzzGate.reps3 f.details), msgConst "not reproduced 3/3 on GPU"),
     (.pred (fun f => FuzzGate.cpuOk f.details), msgConst "CPU reference did not pass"),
     (.eqStr "fresh" "REPRODUCED", msgConst "not reproduced in a fresh process"),
     (.pred (fun f => FuzzGate.leanElement f.details),
       msgConst "GPU value not confirmed by fuzzcheck"),
     (.pred (fun f => match f.d "missing" with | .arr a => a.isEmpty | _ => false),
       msgConst "fuzzcheck reported missing evidence")] f

def renderHazardKinds : List String :=
  ["memoryless-load-store", "msaa-resolve-conflict", "render-feedback-loop", "render-compute-barrier"]

def rtHazardKinds : List String :=
  ["rt-blas-tlas-hazard", "rt-scratch-race", "rt-ift-slot-oob"]

def hazardRenderRule (f : Finding) : Option String :=
  if f.tier != DEFINITE || !renderHazardKinds.contains f.kind then
    some s!"the render-pass checker gives only DEFINITE render hazard findings, not {f.tier} {f.kind}"
  else if !pyEq (f.d "rule") (.str f.kind) then
    some s!"render-pass finding rule must match kind {f.kind}"
  else match strictInt (f.d "cb"), strictInt (f.d "enc"), strictInt (f.d "resource_uid") with
    | some cb, some enc, some u =>
      if cb < 0 || enc < 0 then malformed "cb and enc must be non-negative integers"
      else if u > 0 then none
      else some "render-pass finding requires resource_uid > 0"
    | _, _, _ => malformed "cb, enc, or resource_uid is not an integer"

def hazardRtRule (f : Finding) : Option String :=
  if f.tier != DEFINITE || !rtHazardKinds.contains f.kind then
    some s!"the raytracing checker gives only DEFINITE raytracing hazard findings, not {f.tier} {f.kind}"
  else if !pyEq (f.d "rule") (.str f.kind) then
    some s!"raytracing finding rule must match kind {f.kind}"
  else match strictInt (f.d "cb"), strictInt (f.d "enc"), strictInt (f.d "resource_uid") with
    | some cb, some enc, some u =>
      if cb < 0 || enc < 0 then malformed "cb and enc must be non-negative integers"
      else if u > 0 then none
      else some "raytracing finding requires resource_uid > 0"
    | _, _, _ => malformed "cb, enc, or resource_uid is not an integer"

def rules : List (String × (Finding → Option String)) :=
  [("sem", semRule), ("tensor-op", tensorOpRule), ("symb", symbRule), ("lint", lintRule),
   ("launch", launchRule), ("hazard", hazardRule), ("hazard-sem", semRule),
   ("hazard-launch", hazardLaunchRule), ("hazard-render", hazardRenderRule), ("hazard-rt", hazardRtRule), ("fuzz", fuzzRule),
   ("hazard-gpu-error", simpleRule
     (fun f => (f.kind == "gpu-error" && f.tier == CONFIRMED, s!"no rule gives {f.tier} {f.kind} from a failed command buffer"))
     [(.pred (fun f => inInts (f.d "error_code") programErrorCodes), fun f => s!"error code {pyStr (f.d "error_code")} is not one the program causes"),
      (.truthy "later_ops", msgConst "no later GPU work used the failed command buffer's buffers")]),
   ("hazard-host", simpleRule (tkHdr DEFINITE "host-race" "the host-race check gives no")
     [(.pred (fun f => pyEq (f.d "cpu") (.str "read") && pyEq (f.d "gpu") (.str "write")), msgConst "only a CPU read of a byte the GPU writes is DEFINITE"),
      (.pred (fun f => inInts (f.d "status") inFlight), fun f => s!"command buffer status {pyStr (f.d "status")} is not in flight")]),
   ("hazard-unwritten", simpleRule (tkHdr DEFINITE "unwritten-read" "the unwritten-output check gives no")
     [(.pred (fun f => truthy (f.d "bytes") && truthy (f.d "use")), msgConst "no unwritten bytes or no use of them"),
      (.pred (fun f => !pyEq (f.d "seq_p") (f.d "seq_q")), msgConst "the reader is the producer itself")]),
   ("gpu-validation", gpuValidationRule), ("gpu-nondeterminism", gpuNondeterminismRule),
   ("diffexec", diffexecRule), ("api-lifetime", apiLifetimeRule),
   ("api-concurrent", apiConcurrentRule), ("api-validation", apiValidationRule),
   ("api-residency", simpleRule (tkHdr DEFINITE "non-resident" "the residency check gives no")
     [(.pred (fun f => isTrue (f.d "exact_address") && isTrue (f.d "residency_complete")),
       msgConst "not an exact address with complete residency information")]),
   ("precision", fun _ => some "the shadow-precision mode gives SUSPECT only"),
   ("live-validation", simpleRule (fun f => (f.tier == CONFIRMED, "live validation gives no DEFINITE"))
     [(.pred (fun f => pyEq (f.d "order") (.num 0) && OOB.contains f.kind), msgConst "only the first report of a live run is CONFIRMED"),
      (.notTruthy "apple_code", msgConst "Apple code is capped at SUSPECT")]),
   ("non-interference", simpleRule (tkHdr CONFIRMED "outside-view-read" "non-interference gives no")
     [(.isTrue "inputs_exact", msgConst "inputs are not exact"),
      (.isTrue "abab_stable", msgConst "A/B/A/B fills are not stable"),
      (.eqStr "fresh" "REPRODUCED", msgConst "not reproduced in a fresh process")]),
   ("layout-replay", simpleRule (tkHdr CONFIRMED "layout-mismatch" "layout-replay gives no")
     [(.isTrue "exact_op", msgConst "op is not exact"),
      (.notTruthy "specials", msgConst "inputs contain NaN/Inf"),
      (.isTrue "abab_stable", msgConst "A/B/A/B runs are not stable"),
      (.eqStr "fresh" "REPRODUCED", msgConst "not reproduced in a fresh process")]),
   ("build-fail", simpleRule (tkHdr DEFINITE "kernel-build-failed" "build-fail gives no")
     [(.notTruthy "apple", msgConst "Apple library or caller is capped at SUSPECT"),
      (.isTrue "matched_exit", msgConst "program did not exit with the build failure error")]),
   ("op-cpu-check", simpleRule (tkHdr CONFIRMED "numeric" "op-cpu-check gives no")
     [(.notTruthy "apple_code", msgConst "Apple code is capped at SUSPECT"),
      (.eqInt "dispatches_in_call" 1, msgConst "op did not bracket a single dispatch"),
      (.eqInt "reps" 3, msgConst "not reproduced 3/3 on GPU"),
      (.isTrue "cpu_within", msgConst "CPU value not within Lean bound"),
      (.isTrue "lean_confirmed", msgConst "GPU value not confirmed by fuzzcheck"),
      (.eqStr "fresh" "REPRODUCED", msgConst "not reproduced in a fresh process")]),
   ("kernel-identity", simpleRule (tkHdr DEFINITE "kernel-identity-mismatch" "kernel-identity gives no")
     [(.notTruthy "apple_code", msgConst "Apple code is capped at SUSPECT"),
      (.notTruthy "lazy", msgConst "lazy evaluation is capped at SUSPECT"),
      (.notTruthy "ambiguous", msgConst "ambiguous mark bracket is capped at SUSPECT"),
      (.eqInt "dispatches_in_call" 1, msgConst "call did not bracket a single dispatch")])]

def source (f : Finding) : Json := (get? f.details "source").getD (.str "sem")

def violation (f : Finding) : Option String :=
  if f.tier != CONFIRMED && f.tier != DEFINITE then none
  else if appleCode f then some "Apple code is capped at SUSPECT"
  else
    let src := source f
    let rule : Option (Finding → Option String) := match src with
      | .str s => (rules.find? fun (p : String × (Finding → Option String)) => p.1 == s).map Prod.snd
      | _ => none
    match rule with | none => some s!"no allow-rule for source {pyRepr src}" | some r => r f

def decideTier (f : Finding) : String :=
  match violation f with | none => f.tier | some _ => SUSPECT

/-! ## The preview gate (`findings.gate_preview`) -/

def previewTable : List (String × String) :=
  ["hazard-sem", "dispatch-race-war-waw", "neighbour-fill", "host-race", "hazard-unwritten",
   "oob-annotated", "api-lifetime", "api-concurrent", "api-validation", "precision",
   "infinite-loop", "non-resident", "linked-pipeline", "live-validation"].map (·, "0.1.0")

def inPreview : Json → Bool | .str s => previewTable.any (·.1 == s) | _ => false
def previewMade (f : Finding) : Bool := [.str f.kind, source f, f.d "rule", f.d "via"].any inPreview

def previewCap (f : Finding) : String :=
  match previewMade f, f.d "promoted_from" with
  | false, .str s => if 1 ≤ rank s && rank s < 3 then s else SUSPECT
  | _, _ => SUSPECT

def gate (f : Finding) (preview : Bool) : Bool × String :=
  if !previewMade f && !inPreview (f.d "observed") then (false, f.tier)
  else if !preview && rank f.tier < rank (previewCap f) then (true, previewCap f)
  else (true, f.tier)

/-! ## Untested-hardware & assumption-violation gates -/

abbrev capIf (cond : Bool) (f : Finding) : Bool × String :=
  if cond && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT) else (false, f.tier)

def usesMeasuredRule (f : Finding) : Bool :=
  match f.d "rule" with | .str r => measuredRules.contains r | _ => false

def usesMeasuredSource (f : Finding) : Bool :=
  (match f.d "source" with | .str s => measuredSources.contains s | _ => false) ||
  truthy (f.d "measured") || truthy (f.d "math_tables")

def usesMeasuredEvidence (f : Finding) : Bool := usesMeasuredRule f || usesMeasuredSource f

def HardwareProfile.supports (p : HardwareProfile) (f : Finding) : Bool :=
  let ruleOk := match f.d "rule" with | .str r => !measuredRules.contains r || p.verifiedRules.contains r | _ => true
  let srcOk := match f.d "source" with | .str s => !measuredSources.contains s || p.verifiedSources.contains s | _ => true
  let tagOk := !(truthy (f.d "measured") || truthy (f.d "math_tables")) || p.allowsMeasuredTags
  let tgOk := match f.d "rule" with
    | .str "launch-tg-memory" => match strictNatOr0 (f.d "static"), strictNatOr0 (f.d "dynamic") with
      | some s, some y => decide (p.tgMemoryWorks < s + y) | _, _ => true
    | _ => true
  ruleOk && srcOk && tagOk && tgOk

def hwGateWith (f : Finding) (prof : Option HardwareProfile) : Bool × String :=
  match prof with
  | some p => if !p.supports f && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT) else (false, f.tier)
  | none => if usesMeasuredEvidence f && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT) else (false, f.tier)

def hwGate (f : Finding) (family macos osBuild chip : String) : Bool × String :=
  hwGateWith f (profileFor family macos osBuild chip)

def hasViolatedAssumptionJson (f : Finding) : Bool :=
  match get (get f.details "trust") "assumption_states" with
  | .arr a => a.toList.any fun entry => pyEq (get entry "triggered") (.str "violated")
  | _ => false

def assumptionGate (f : Finding) (states : List (String × Assumptions.TriggerState)) : Bool × String :=
  if states.any (·.2 == .violated) && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT) else (false, f.tier)

def assumptionGateJson (f : Finding) : Bool × String :=
  if hasViolatedAssumptionJson f && (f.tier == CONFIRMED || f.tier == DEFINITE) then (true, SUSPECT) else (false, f.tier)

/-! ## Known-bug labels (`findings.label_known`) -/

inductive When where
  | always
  | named (names : List String)
  | namedOrGpu (names : List String)
  | addressArg (arg : String)
  | deviceOnly
  | namedNumber (pre post : String)
  | namedKernelNumber (name tag : String) (m : Nat)
  | signature (s : String)
  deriving Repr, BEq

structure KnownBug where
  id : String
  lib : String
  kernels : List String
  kinds : List String
  title : String
  upstream : String
  order : Nat
  lastAffected : Option String := none
  fixed : List String := []
  macos : Option (String × Option String) := none
  «when» : When := .always
  documented : Bool := false

def i207536 : String :=
  "emulated 64-bit simd reductions shuffle from the inactive lanes of a partial simdgroup " ++
  "(0 on Apple GPUs: sum stays right, prod/amax/amin can return 0)"

private def mkKb (id lib : String) (kernels kinds : List String) (title upstream : String) (order : Nat)
    (lastAffected : Option String := none) (fixed : List String := []) («when» : When := .always)
    (documented : Bool := false) : KnownBug :=
  { id, lib, kernels, kinds, title, upstream, order, lastAffected, fixed, «when», documented }

def knownBugs : List KnownBug := [
  mkKb "N81" "mlx" ["nvfp4_qmm_t_float_*", "nvfp4_qmm_n_*", "nvfp4_gather_qmm_t_float_*",
      "nvfp4_gather_qmm_t_bfloat16_*", "nvfp4_gather_qmm_n_*", "nvfp4_gather_qmm_rhs_*"] ["oob-read"]
    "nvfp4 (gather_)qmm loader checks rows only: a K (transpose) or N tail of 16 reads past w and scales"
    "BUGS.md N81" 10 («when» := .namedOrGpu ["'w'", "'scales'"]),
  mkKb "mlx#4740" "mlx" ["rader_fft_mem_*"] ["oob-read", "oob-write"]
    "FFT reads and writes past the buffer in a partial threadgroup" "ml-explore/mlx#4740" 20 (some "0.32.4"),
  mkKb "mlx#4430" "mlx" ["strided_scan_*"] ["oob-read", "oob-write"]
    "strided scan reads and writes out of bounds on a sliced axis" "ml-explore/mlx#4430" 30 (some "0.32.4"),
  mkKb "mlx#4653" "mlx" ["implicit_gemm_conv_2d_*"] ["oob-read"]
    "conv2d partial output-channel tiles read past the weights" "ml-explore/mlx#4653" 40 (some "0.32.4"),
  mkKb "mlx#4750" "mlx" ["implicit_gemm_conv_2d_*"] ["oob-read"]
    "flipped bounds check in the large-filter conv loader (input VJP)" "ml-explore/mlx#4750" 50 (some "0.32.4"),
  mkKb "mlx#5079" "mlx" ["implicit_gemm_conv_2d_*"] ["oob-read"]
    "3-D conv per-frame path ignores high-only depth padding" "ml-explore/mlx PR #5079" 60 (some "0.32.5"),
  mkKb "mlx#4962" "mlx" ["depthwise_conv_1d_*"] ["oob-read"]
    "depthwise conv1d fast path ignores high-only padding and reads past the sequence" "ml-explore/mlx#4962 (PR #4965)" 70 (some "0.32.5"),
  mkKb "mlx#4807" "mlx" ["partition_mbsort_*", "merge_mbsort_*"] ["race", "oob-read"]
    "multi-block sort: partition row stride differs from merge row stride" "ml-explore/mlx#4807" 80 (some "0.32.4"),
  mkKb "mlx#4772" "mlx" ["layer_norm*"] ["oob-write"]
    "layer_norm fill loop writes past a thread-local array" "ml-explore/mlx#4772" 90 (some "0.32.4"),
  mkKb "mlx#4717" "mlx" ["*softmax_*"] ["launch-limit"]
    "grids over 2^32 threads past 2^27 rows are silently truncated" "ml-explore/mlx#4717" 100 (fixed := ["0.32.5"]),
  mkKb "N11" "torch" ["scatter_amin_*", "scatter_amax_*", "index_reduce_amin_*", "index_reduce_amax_*",
      "scatter_prod_*", "index_reduce_prod_*", "scatter_mean_*", "index_reduce_mean_*"] ["float-cas-compare"]
    "float32 atomic CAS loop decided by a float compare loses updates at +-0" "BUGS.md N11; pytorch/pytorch#202890" 110 (some "2.15.0"),
  mkKb "pytorch#207536" "torch" ["*_reduction_*_long"] ["inactive-lane-read"] i207536 "BUGS.md; pytorch/pytorch#207536" 120 (some "2.15.0"),
  mkKb "pytorch#207536" "torch" ["generated_kernel*"] ["inactive-lane-read"] i207536 "BUGS.md; pytorch/pytorch#207536" 130 (some "2.15.0") («when» := .named [".v2i32 "]),
  mkKb "pytorch#207900" "torch" ["large_m_int8pack_mm_*"] ["race"]
    "_weight_int8pack_mm large-M kernel misses two threadgroup barriers (wrong results)" "pytorch/pytorch#207900" 140 (some "2.15.0"),
  mkKb "K1" "torch" ["embedding_bag_*"] ["oob-tensor", "oob-read"]
    "embedding_bag bounds check is > num_weights instead of >=" "BUGS.md K1" 150,
  mkKb "torch" "torch" ["index_put_[0-9]*bit", "scatter_set_*", "index_copy_*"] ["race"]
    ("duplicate indices: index_put_ with accumulate=False, scatter_ and index_copy_ write them in " ++
     "an unspecified order; deduplicate the indices, or accumulate (index_put_(accumulate=True), " ++
     "scatter_reduce_, index_add_)")
    "PyTorch docs of torch.Tensor.index_put_, scatter_, index_copy_" 160 (documented := true)]

def knownTable (extra : List KnownBug) : List KnownBug :=
  (knownBugs ++ extra).mergeSort fun a b => a.order ≤ b.order

def strList (j : Json) (what : String) : Except String (List String) :=
  match j with
  | .arr a => a.toList.mapM fun | .str s => pure s | v => throw s!"{what}: not a string: {v.compress}"
  | .null => pure []
  | v => throw s!"{what} is not a list: {v.compress}"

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
      | some (.ofNat k) => if k == 0 then throw s!"when: zero modulus: {j.compress}" else pure (.namedKernelNumber n t k)
      | _ => throw s!"when: not a count: {j.compress}"
    | [("signature", .str s)] => pure (.signature s)
    | _ => throw s!"when: unknown condition {j.compress}"
  | j => throw s!"when: unknown condition {j.compress}"

def When.toJson : When → Json
  | .always => .str "always"
  | .deviceOnly => .str "device_only"
  | .named ns => Json.mkObj [("named", JsonUtil.jStrArr ns)]
  | .namedOrGpu ns => Json.mkObj [("named_or_gpu", JsonUtil.jStrArr ns)]
  | .addressArg s => Json.mkObj [("address_arg", .str s)]
  | .namedNumber p q => Json.mkObj [("named_number", JsonUtil.jStrArr [p, q])]
  | .namedKernelNumber n t m => Json.mkObj [("named_kernel_number", .arr #[.str n, .str t, .num m])]
  | .signature s => Json.mkObj [("signature", .str s)]

def KnownBug.ofJson (j : Json) : Except String KnownBug := do
  let s (k : String) := match get j k with | .str v => pure v | v => throw s!"known bug {k} is not a string: {v.compress}"
  let some (.ofNat order) := int? (get j "order") | throw s!"known bug order is not a count: {(get j "order").compress}"
  let lastAffected ← match get j "last_affected" with
    | .null => pure none | .str v => pure (some v) | v => throw s!"known bug last_affected is not a string: {v.compress}"
  let macos ← match get j "macos" with
    | .null | .arr #[] => pure none
    | .arr #[.str lo, .null] => pure (some (lo, none))
    | .arr #[.str lo, .str hi] => pure (some (lo, some hi))
    | v => throw s!"known bug macos is not [first, fixed]: {v.compress}"
  let documented ← match get j "documented" with
    | .null => pure false | .bool b => pure b | v => throw s!"known bug documented is not a bool: {v.compress}"
  pure { id := ← s "id", lib := ← s "lib", kernels := ← strList (get j "kernels") "kernels",
         kinds := ← strList (get j "kinds") "kinds", title := ← s "title", upstream := ← s "upstream",
         order, lastAffected, fixed := ← strList (get j "fixed") "fixed", macos,
         «when» := ← When.ofJson (get j "when"), documented }

def leadDigits (cs : List Char) : List Char × List Char := (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)
def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def vtuple (v : String) : List Nat :=
  let rec go : Nat → List String → List Nat
    | 0, _ | _, [] => []
    | k + 1, p :: ps =>
      let (num, rest) := leadDigits p.toList
      if num.isEmpty then [] else if rest.isEmpty then digitsVal num :: go k ps else [digitsVal num]
  go 3 ((((v.splitOn "+").headD "").splitOn "."))

def v3 (v : String) : List Nat := ((vtuple v) ++ [0, 0, 0]).take 3

def vlt : List Nat → List Nat → Bool
  | [], [] | _ :: _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => a < b || (a == b && vlt as bs)

def vle (a b : List Nat) : Bool := !vlt b a
def branched : List String := ["torch"]

def firstFixed (lib lastAffected : String) : String :=
  match v3 lastAffected with
  | [a, b, c] => ".".intercalate ((if branched.contains lib then [a, b + 1, 0] else [a, b, c + 1]).map toString)
  | _ => ""

def affected (version : Option String) (fixed : List String) : Option Bool :=
  if fixed.isEmpty then some true
  else match version with
    | none => none
    | some v =>
      if v.isEmpty || (vtuple v).isEmpty then none
      else
        let vv := v3 v; let fvs := fixed.map v3
        let same := fvs.filter fun f => f.take 2 == vv.take 2
        some <| if !same.isEmpty then !(same.any (vle · vv)) else !(fvs.all fun f => vlt (f.take 2) (vv.take 2))

def packages : List String := ["mlx", "torch"]
def pathParts (p : String) : List String := (p.splitOn "/").filter fun s => s != "" && s != "."

def ownerVersion (owner lib : String) : Bool × Option String :=
  if startsWith owner "library " && !contains owner "owner not recorded" then
    let (name, version) := match (String.ofList (owner.toList.drop 8)).splitOn " " with
      | [] => ("", "") | n :: vs => (n, " ".intercalate vs)
    if !startsWith name "/" then (name == lib, if version.isEmpty then none else some version)
    else (!packages.contains lib || (pathParts name).contains lib, none)
  else if startsWith owner "your kernel" || startsWith owner "Apple framework" then (false, none)
  else if startsWith owner "generated code (" then (contains owner.toLower lib.toLower, none)
  else if owner == "runtime-compiled source" || owner == "library loaded from memory (owner not recorded)" then (lib != "mlx", none)
  else if startsWith owner "metallib " then
    ((if lib == "mlx" then (pathParts owner).getLastD "" == "mlx.metallib" else lib != "torch"), none)
  else (true, none)

private def findDigitsAfter {α : Type} (tag s : String) (f : List Char → List Char → Option α) : Option α :=
  let rec go : List Char → Option α
    | [] => none
    | c :: cs =>
      let hit := if tag.toList.isPrefixOf (c :: cs) then
        let (ds, rest) := leadDigits ((c :: cs).drop tag.length)
        if ds.isEmpty then none else f ds rest
      else none
      hit.orElse fun _ => go cs
  go s.toList

def numberMatch (pre post s : String) : Bool :=
  (findDigitsAfter pre s fun _ rest => if post.toList.isPrefixOf rest then some () else none).isSome

def numberAfter (tag s : String) : Option Nat :=
  findDigitsAfter tag s fun ds _ => some (digitsVal ds)

def whenHolds (f : Finding) : When → Bool
  | .always => true
  | .named ns => ns.any (contains f.message)
  | .namedOrGpu ns => pyEq (get f.details "source") (.str "gpu-validation") || ns.any (contains f.message)
  | .addressArg arg =>
    let a := if truthy f.address then pyStr f.address else ""
    !startsWith a "buffer(" || contains ((splitOn (pyStr f.address) " (size").headD "") arg
  | .deviceOnly => !startsWith (if truthy f.address then pyStr f.address else "") "threadgroup"
  | .namedNumber pre post => numberMatch pre post f.message
  | .namedKernelNumber name tag m => m != 0 && contains f.message name && (numberAfter tag f.kernel).any (· % m != 0)
  | .signature sig => match get f.details "signature" with
    | .arr a => pyIn (.str sig) a.toList | .str s => contains s sig | _ => false

def knownOne (f : Finding) (macos : String) (kb : KnownBug) : Option (Option String) :=
  if !kb.kinds.contains f.kind || !kb.kernels.any (fnmatch f.kernel) then none
  else
    let (ok, version) :=
      if kb.lib == "apple" then
        let (lo, hi) := kb.macos.getD ("", none)
        (!macos.isEmpty && vle (v3 lo) (v3 macos) && hi.all (vlt (v3 macos) ∘ v3), some macos)
      else
        let (ok, version) := ownerVersion (JsonUtil.jStr f.details "owner") kb.lib
        let fixed := if !kb.fixed.isEmpty then kb.fixed else (kb.lastAffected.map (firstFixed kb.lib)).toList
        (ok && affected version fixed != some false, version)
    if ok && whenHolds f kb.when then some version else none

def known (table : List KnownBug) (f : Finding) (macos : String) : List (KnownBug × Option String) :=
  table.filterMap fun kb => (knownOne f macos kb).map (kb, ·)

theorem known_mem {table : List KnownBug} {f : Finding} {macos : String} {kb : KnownBug}
    {v : Option String} (h : (kb, v) ∈ known table f macos) : kb ∈ table := by
  obtain ⟨kb', hm, he⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
  cases he; exact hm

/-! ## Theorems -/

private theorem not_strong_false {t : String} (ht : t = CONFIRMED ∨ t = DEFINITE) :
    (t != CONFIRMED && t != DEFINITE) = false := by
  rcases ht with rfl | rfl <;> simp [CONFIRMED, DEFINITE]

private theorem capIf_rank (cond : Bool) (f : Finding) :
    rank f.tier ≤ rank (capIf cond f).2 := by
  unfold capIf; split
  · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.2 with ht | ht <;> simp [ht, rank, CONFIRMED, DEFINITE, SUSPECT]
  · exact Nat.le_refl _

private theorem capIf_blocks_strong {cond : Bool} {f : Finding}
    (hc : cond = true) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    capIf cond f = (true, SUSPECT) := by
  rcases ht with h | h <;> simp [capIf, hc, h]

theorem violation_suspect (f : Finding) (h : f.tier ≠ CONFIRMED ∧ f.tier ≠ DEFINITE) :
    violation f = none := by simp [violation, h.1, h.2]

theorem violation_apple (f : Finding) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : appleCode f = true) : (violation f).isSome := by
  simp [violation, not_strong_false ht, h]

theorem violation_rule (f : Finding) (s : String) (r : Finding → Option String)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (ha : appleCode f = false)
    (hs : source f = .str s) (hr : ((rules.find? fun p => p.1 == s).map fun p => p.2) = some r) :
    violation f = r f := by
  simp only [violation, not_strong_false ht, ha, hs, hr, Bool.false_eq_true, ite_false]

theorem violation_unknown_source (f : Finding) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : ∀ s, source f = .str s → ∀ p ∈ rules, p.1 ≠ s) : (violation f).isSome := by
  cases ha : appleCode f
  · simp only [violation, not_strong_false ht, ha, Bool.false_eq_true, ite_false]
    cases hs : source f with
    | str s =>
      have : (rules.find? fun p => p.1 == s) = none :=
        List.find?_eq_none.mpr fun p hp => by simpa using h s hs p hp
      simp [this]
    | _ => simp
  · exact violation_apple f ht ha

theorem decideTier_rank (f : Finding) : rank f.tier ≤ rank (decideTier f) := by
  unfold decideTier; split
  · exact Nat.le_refl _
  · rename_i r h
    by_cases h1 : f.tier = CONFIRMED; · simp [h1, rank, CONFIRMED, DEFINITE, SUSPECT]
    by_cases h2 : f.tier = DEFINITE; · simp [h2, rank, CONFIRMED, DEFINITE, SUSPECT]
    simp [violation_suspect f ⟨h1, h2⟩] at h

theorem gate_rank (f : Finding) (p : Bool) : rank f.tier ≤ rank (gate f p).2 := by
  unfold gate; split; · exact Nat.le_refl _
  split
  · rename_i _ h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact Nat.le_of_lt h2.2
  · exact Nat.le_refl _

theorem sem_oob_inside (f : Finding) (hk : f.kind ∈ OOB) (ht : f.tier = DEFINITE)
    (hs : source f = .str "sem") (ha : appleCode f = false) (hn : notInterpreted f.origin = [])
    (hd : truthy (f.d "dead") = false) (hc : pyEq (f.d "rule") (.str "constant-write") = false)
    (o n size : Int)
    (ho : get? f.details "offset" = some (.num ⟨o, 0⟩)) (hb : get? f.details "bytes" = some (.num ⟨n, 0⟩))
    (hz : get? f.details "size" = some (.num ⟨size, 0⟩)) (hin : 0 ≤ o ∧ o + n ≤ size) :
    (violation f).isSome := by
  rw [violation_rule f "sem" semRule (.inr ht) ha hs (by simp [rules])]
  simp [semRule, ht, DEFINITE, CONFIRMED, hn, hk, hd, hc, ho, hb, hz, detInt, get, int?, hin]

theorem diffexec_pass (f : Finding) (hs : source f = .str "diffexec") (ha : appleCode f = false)
    (hk : f.kind = "gpu-interp-mismatch") (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.tier = CONFIRMED ∧
      ((pyEq (f.d "path") (.str "exact") = true ∧ capList f.details = some []) ∨
       truthy (f.d "signature") = true ∨ isTrue (get (f.d "misaligned_models") "confirmed") = true) := by
  rw [violation_rule f "diffexec" diffexecRule ht ha hs (by simp [rules])] at h
  unfold diffexecRule at h; split at h; · cases h
  have hc : f.tier = CONFIRMED := by simp_all
  simp only [hc, hk, show ("gpu-interp-mismatch" == "misaligned") = false by decide,
    Bool.false_eq_true, ↓reduceIte] at h
  cases hcl : capList f.details with
  | none => simp [hcl, malformed] at h
  | some caps =>
    simp only [hcl] at h; refine ⟨hc, ?_⟩
    split at h <;> simp_all [List.isEmpty_iff]; grind

theorem gpu_validation_pass (f : Finding) (hs : source f = .str "gpu-validation")
    (ha : appleCode f = false) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.kind ∈ GPU_VALIDATION_KINDS ∧ f.tier = CONFIRMED ∧ isTrue (f.d "inputs_exact") = true ∧ truthy (f.d "raw") = true := by
  rw [violation_rule f "gpu-validation" gpuValidationRule ht ha hs (by simp [rules])] at h
  have hall := firstFail_eq_none h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hall; grind

theorem gridLosses_wrap {g t : List Int} {th : Bool} {p : Int × Int} (hp : p ∈ gridLosses g t th) :
    ∃ n ∈ (if th then g else List.zipWith (· * ·) g t).take 3, gridAxisWrap ≤ n := by
  unfold gridLosses at hp; split at hp; · cases hp
  obtain ⟨⟨n, T⟩, hm, he⟩ := List.mem_filterMap.mp hp
  refine ⟨n, (List.of_mem_zip hm).1, ?_⟩
  by_cases hn : n ≥ gridAxisWrap <;> first | exact hn | simp [hn] at he

theorem launch_pass (f : Finding) (hs : source f = .str "launch") (ha : appleCode f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (h : violation f = none) :
    f.kind = "launch-limit" ∧ f.tier = DEFINITE ∧
      ∃ g t, intList (f.d "grid") = some g ∧ intList (f.d "tpt") = some t ∧
        ∃ p ∈ gridLosses g t (pyEq (f.d "kind") (.str "threads")), p.1 < p.2 ∧
          pyEq (.num p.1) (f.d "threadgroups_executed") = true ∧
          pyEq (.num p.2) (f.d "threadgroups_launched") = true := by
  rw [violation_rule f "launch" launchRule ht ha hs (by simp [rules])] at h
  unfold launchRule at h
  split at h; · cases h
  rename_i h1
  repeat (split at h <;> try cases h)
  rename_i g t hg htp _ hany
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hany
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  exact ⟨h1.1, h1.2, g, t, hg, htp, p, hp, hq.2, hq.1.1, hq.1.2⟩

theorem gpu_nondeterminism_pass (f : Finding) (hs : source f = .str "gpu-nondeterminism")
    (ha : appleCode f = false) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.kind = "race" ∧ f.tier = CONFIRMED ∧ isTrue (f.d "inputs_exact") = true ∧
      truthy (f.d "buffers") = true := by
  rw [violation_rule f "gpu-nondeterminism" gpuNondeterminismRule ht ha hs (by simp [rules])] at h
  have hall := firstFail_eq_none h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, beq_iff_eq] at hall; grind

theorem hazard_pass (f : Finding) (hs : source f = .str "hazard") (ha : appleCode f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (h : violation f = none) :
    f.kind = "dispatch-race" ∧ observedUnordered (f.d "relation") (f.d "directions") = true ∧
      truthy (f.d "bytes") = true := by
  rw [violation_rule f "hazard" hazardRule ht ha hs (by simp [rules])] at h
  have hall := firstFail_eq_none h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq] at hall; grind

theorem lint_float_cas_pass (f : Finding) (hs : source f = .str "lint") (ha : appleCode f = false)
    (hk : f.kind = "float-cas-compare") (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : violation f = none) :
    f.tier = DEFINITE ∧ truthy (f.d "cmpxchg_line") = true ∧ truthy (f.d "predicate") = true := by
  rw [violation_rule f "lint" lintRule ht ha hs (by simp [rules])] at h
  unfold lintRule at h
  split at h
  · cases h
  · rename_i htier
    have hdef : f.tier = DEFINITE := by simpa [bne_iff_ne] using htier
    simp only [hk] at h
    split at h
    · cases h
    · rename_i hcm
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcm
      exact ⟨hdef, hcm.1, hcm.2⟩

theorem HardwareProfile.supports_unmeasured (p : HardwareProfile) (f : Finding)
    (hm : usesMeasuredEvidence f = false) : p.supports f = true := by
  simp only [usesMeasuredEvidence, usesMeasuredRule, usesMeasuredSource, Bool.or_eq_false_iff] at hm
  unfold HardwareProfile.supports
  cases hr : f.d "rule" <;> cases hs : f.d "source" <;> simp_all
  all_goals split <;> first | rfl | (rename_i heq; injection heq with hr'; subst hr'; simp [measuredRules] at hm)

theorem hwGate_rank (f : Finding) (fam mac bld chip : String) :
    rank f.tier ≤ rank (hwGate f fam mac bld chip).2 := by
  unfold hwGate hwGateWith; cases profileFor fam mac bld chip <;> exact capIf_rank _ f

theorem hwGate_tested (f : Finding) (fam mac bld chip : String) (p : HardwareProfile)
    (hp : profileFor fam mac bld chip = some p) (hs : p.supports f = true) :
    hwGate f fam mac bld chip = (false, f.tier) := by
  simp [hwGate, hwGateWith, hp, hs]

theorem hwGate_partial_caps_unverified (f : Finding) (fam mac bld chip : String) (p : HardwareProfile)
    (hp : profileFor fam mac bld chip = some p) (hs : p.supports f = false)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) := by
  simp only [hwGate, hwGateWith, hp]; exact capIf_blocks_strong (by simp [hs]) ht

theorem hwGate_untested_measured_evidence (f : Finding) (fam mac bld chip : String)
    (hu : buildTested fam mac bld chip = false) (hm : usesMeasuredEvidence f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) := by
  have hnone : profileFor fam mac bld chip = none := by
    unfold buildTested at hu; cases h : profileFor fam mac bld chip <;> simp_all
  simp only [hwGate, hwGateWith, hnone]; exact capIf_blocks_strong hm ht

theorem hwGate_untested_measured (f : Finding) (fam mac bld chip : String)
    (hu : buildTested fam mac bld chip = false) (hm : usesMeasuredRule f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    hwGate f fam mac bld chip = (true, SUSPECT) :=
  hwGate_untested_measured_evidence f fam mac bld chip hu (by simp [usesMeasuredEvidence, hm]) ht

theorem hwGate_unmeasured (f : Finding) (fam mac bld chip : String)
    (hm : usesMeasuredEvidence f = false) :
    hwGate f fam mac bld chip = (false, f.tier) := by
  unfold hwGate hwGateWith
  cases profileFor fam mac bld chip with
  | none => simp [hm]
  | some p => simp [HardwareProfile.supports_unmeasured p f hm]

theorem assumptionGate_rank (f : Finding) (states : List (String × Assumptions.TriggerState)) :
    rank f.tier ≤ rank (assumptionGate f states).2 := capIf_rank _ f

theorem fuzzRule_pass {f : Finding} (h : fuzzRule f = none) :
    f.tier = CONFIRMED ∧ f.kind = "numeric" ∧ appleCode f = false ∧
      f.d "missing" = .arr #[] ∧ ∀ c ∈ FuzzGate.rule f.details, c.2 = true := by
  have hall := firstFail_eq_none h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.map_cons, List.map_nil, tkHdr, GuardCheck.eval, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hall
  rcases hall with ⟨⟨ht, hk⟩, hna, hhard, hreps, hcpu, hfresh, hlean, hmiss⟩
  have hmissEq : f.d "missing" = .arr #[] := by
    cases hm : f.d "missing" <;> simp [hm] at hmiss
    exact congrArg Json.arr hmiss
  refine ⟨ht, hk, hna, hmissEq, ?_⟩
  simp only [FuzzGate.rule, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hhard, hreps, hcpu, hfresh, hlean⟩

theorem decideTier_unknown_source_suspect (f : Finding)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (h : ∀ s, source f = .str s → ∀ p ∈ rules, p.1 ≠ s) : decideTier f = SUSPECT := by
  unfold decideTier
  cases hv : violation f with
  | none => have := violation_unknown_source f ht h; simp [hv] at this
  | some _ => rfl

theorem violation_none_implies_rule_pass (f : Finding)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) (h : violation f = none) :
    appleCode f = false ∧
      ∃ s r, source f = .str s ∧
        ((rules.find? fun p => p.1 == s).map Prod.snd) = some r ∧ r f = none := by
  have hna : appleCode f = false := by
    cases ha : appleCode f
    · rfl
    · have := violation_apple f ht ha; simp [h] at this
  refine ⟨hna, ?_⟩
  simp only [violation, not_strong_false ht, hna, Bool.false_eq_true, ite_false] at h
  cases hs : source f with
  | str s =>
    simp only [hs] at h
    cases hf : rules.find? (fun p => p.1 == s) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf, Option.map_some] at h
      exact ⟨s, p.2, rfl, by simp [hf], h⟩
  | _ => simp [hs] at h

theorem assumptionGate_violated_blocks_strong (f : Finding)
    (states : List (String × Assumptions.TriggerState)) (id : String)
    (hv : (id, .violated) ∈ states) (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    assumptionGate f states = (true, SUSPECT) :=
  capIf_blocks_strong (List.any_eq_true.mpr ⟨(id, .violated), hv, rfl⟩) ht

end AIRLean.Verdict
