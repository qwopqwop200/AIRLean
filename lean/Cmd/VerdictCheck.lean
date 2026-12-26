import AIRLean.Verdict.Guards
import AIRLean.Verdict.Diffexec
import AIRLean.Verdict.StageA
import AIRLean.Verdict.Lint
import AIRLean.Verdict.Observed
import AIRLean.Verdict.BuildFail
import AIRLean.Verdict.KernelIdentity
import AIRLean.Verdict.Fixups
import AIRLean.Verdict.Select
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.BarrierLint
import AIRLean.Verdict.SentinelLint
import AIRLean.Verdict.PatchAccept
import AIRLean.Verdict.Requests
import AIRLean.Verdict.AirInfo
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Trust
import AIRLean.Verdict.OptGate
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.VerdictCheck

/-! `lake exe airlean-bin verdictcheck`: JSON decider exposing `AIRLean.Verdict` rules
(`guard`, `preview`, `hw_gate`, `known`, `mismatch`, `misaligned`, `validation`, `nondet`,
`stage_d`, `triage`, `fill`, `live`, `lint`, `barrier-leads`, `sentinel-leads`, `patch-accept`,
`observed`, `fixups`, `build-fail`, `kernel-identity`, `trust`, `opt_gate`, `opt_lint`, `tables`,
`echo`, `verify_seals`, plus `Select` / `Requests` / `AirInfo` ops). -/

open Lean AIRLean.Verdict AIRLean.JsonUtil AIRLean.Cmd.JsonRpc

private def expect {α : Type} (f : Json → Option α) (msg : String) (v : Json) : Except String α :=
  match f v with | some x => pure x | none => throw s!"{msg}: {v.compress}"

def boolOf (j : Json) (k : String) : Except String Bool :=
  expect asBool? s!"{k} is not a bool" (get j k)

def optBool (j : Json) (k : String) : Except String (Option Bool) :=
  match get j k with | .null => pure none | v => some <$> expect asBool? s!"{k} is not a bool or null" v

def natOf (j : Json) : Except String Nat :=
  match int? j with
  | some i => if i ≥ 0 then pure i.toNat else throw s!"negative: {i}"
  | none => throw s!"not an integer: {j.compress}"

def arrOf (j : Json) (k : String) : Except String (List Json) :=
  match get j k with | .null => pure [] | v => expect asArr? s!"{k} is not a list" v

def strs (j : Json) (k : String) : Except String (List String) := do
  (← arrOf j k).mapM (expect asStr? s!"{k}: not a string")

def labelJson (kb : KnownBug) (v : Option String) : Json :=
  Json.mkObj ([("id", .str kb.id), ("title", .str kb.title), ("upstream", .str kb.upstream),
    ("version", jOptStr v)] ++ if kb.documented then [("documented", .bool true)] else [])

def reportJson (r : Report) (tier : String) : Json :=
  Json.mkObj [("op", .str r.op), ("space", .str r.space), ("offset", jOptNat r.offset),
    ("address", jOptStr r.address), ("function", jOptStr r.function), ("frame", jOptStr r.frame),
    ("kind", .str (findingKind r.op)), ("tier", .str tier)]

/-- The request's known-bug entries (`known_bugs`, a list; none when absent). -/
def extraBugs (j : Json) : Except String (List KnownBug) := do
  (← arrOf j "known_bugs").mapM KnownBug.ofJson

def tables (extra : List KnownBug) : Json :=
  Json.mkObj [
    ("known_bugs", .arr ((knownTable extra).map fun kb => Json.mkObj [
      ("id", .str kb.id), ("lib", .str kb.lib), ("kernels", jStrArr kb.kernels),
      ("kinds", jStrArr kb.kinds), ("title", .str kb.title), ("upstream", .str kb.upstream),
      ("order", .num kb.order), ("last_affected", jOptStr kb.lastAffected), ("fixed", jStrArr kb.fixed),
      ("macos", match kb.macos with | some (lo, hi) => .arr #[.str lo, jOptStr hi] | none => .arr #[]),
      ("when", kb.when.toJson), ("documented", .bool kb.documented)]).toArray),
    ("preview", Json.mkObj (previewTable.map fun (k, v) => (k, .str v))),
    ("tested_builds", .arr (testedBuilds.map fun (f, m, b, c) => .arr #[.str f, .str m, .str b, .str c]).toArray),
    ("tested_profiles", .arr (testedProfiles.map fun p => Json.mkObj [
      ("id", .str p.id), ("family", .str p.family), ("macos", .str p.macos),
      ("os_build", .str p.osBuild), ("chip", .str p.chip),
      ("limits", Json.mkObj [("simd_width", .num p.simdWidth),
        ("max_threads_per_threadgroup", .num p.maxThreads), ("tg_memory_api_limit", .num p.tgMemoryApiLimit),
        ("tg_memory_works", .num p.tgMemoryWorks), ("grid_axis_wrap", .num p.gridAxisWrap)]),
      ("verified_rules", jStrArr p.verifiedRules), ("verified_sources", jStrArr p.verifiedSources),
      ("allows_measured_tags", .bool p.allowsMeasuredTags)]).toArray),
    ("measured_rules", jStrArr measuredRules), ("measured_sources", jStrArr measuredSources),
    ("rules", jStrArr (rules.map Prod.fst)),
    ("rule_ids", .arr (ruleIds.map fun (k, v) => .arr #[.str k, .str v]).toArray),
    ("observed_unordered", jStrArr overlapRelations),
    ("program_error_codes", .arr (programErrorCodes.map fun i => .num i).toArray),
    ("in_flight", .arr (inFlight.map fun i => .num i).toArray),
    ("device_max_threads", .num deviceMaxThreads), ("tg_memory_works", .num tgMemoryWorks),
    ("completed", .num completed),
    ("api_validation", Json.mkObj (AIRLean.ApiRules.validation.map fun (k, v) => (k, .str v))),
    ("sig_caps", jStrArr sigCapPrefixes), ("packages", jStrArr packages), ("branched", jStrArr branched)]

def answer (j : Json) : Except String Json := do
  match get j "op" with
  | .str "guard" => pure (Json.mkObj [("violation", jOptStr (violation (← Finding.ofJson (get j "finding"))))])
  | .str "preview" =>
    let (mark, tier) := gate (← Finding.ofJson (get j "finding")) (← boolOf j "preview")
    pure (Json.mkObj [("mark", .bool mark), ("tier", .str tier)])
  | .str "hw_gate" =>
    let (capped, tier) := hwGate (← Finding.ofJson (get j "finding"))
      (jStr j "family") (jStr j "macos") (jStr j "macos_build") (jStr j "chip")
    pure (Json.mkObj [("capped", .bool capped), ("tier", .str tier)])
  | .str "known" =>
    let f ← Finding.ofJson (get j "finding")
    pure (Json.mkObj [("known_bugs", .arr ((known (knownTable (← extraBugs j)) f (jStr j "macos")).map
      fun (kb, v) => labelJson kb v).toArray)])
  | .str "mismatch" =>
    let k := (asStr? (get j "kind")).bind Fmt.ofString?
    let elems ← (← arrOf j "elements").mapM fun
      | .arr #[size, x, y, .bool whole] => do pure ({ size := ← natOf size, expect := ← natOf x, got := ← natOf y, whole } : Elem)
      | e => throw s!"element is not [size, expected, gpu, whole]: {e.compress}"
    let (tier, rule) := decide (pyEq (get j "path") (.str "approx")) k (← strs j "caps") (← boolOf j "full") elems (← boolOf j "mis")
    pure (Json.mkObj [("tier", .str tier), ("rule", jOptStr rule),
      ("signatures", .arr (elems.map fun x => jOptStr (sigOf k x)).toArray)])
  | .str "misaligned" =>
    let models ← (← arrOf j "models").mapM fun m => do
      let count (k : String) := match get m k with | .null => pure 0 | v => natOf v
      pure ({ roundTo := ← natOf (get m "round_to"),
              mismatches := ← (match get m "mismatches" with | .null => pure none | v => some <$> natOf v),
              covered := isTrue (get m "covered"),
              compared := (← count "exact_bytes") + (← count "approx_elems") } : Model)
    let blocked := !(← arrOf j "blocked").isEmpty
    let first := if blocked then none else models.find? Model.matches
    pure (Json.mkObj [("confirmed", .bool (misConfirmed blocked models)), ("round_to", jOptNat (first.map (·.roundTo)))])
  | .str "validation" =>
    let kernel := jStr j "kernel"; let fns := jStrList j "functions"
    let reports := match parseValidation (← strs j "messages") with | [] => [unparsed] | rs => rs
    let (exact, late, sure) := (← boolOf j "exact", ← boolOf j "late", ← boolOf j "sure")
    let mfp ← optBool j "may_form_pointers"
    pure (Json.mkObj [("reports", .arr (reports.map fun r =>
      let tgt := r.function.elim kernel fun fn => if fns.contains fn then fn else kernel
      reportJson r (validationTier exact late sure mfp tgt r)).toArray)])
  | .str "parse" =>
    match get j "text" with
    | .str text => match AIRLean.IR.Parse.parseModule text.toUTF8 with
      | .ok _ => pure (Json.mkObj [("ok", .bool true)])
      | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
    | _ => throw "text is not a string"
  | .str "lint" => Lint.answer j
  | .str "barrier-leads" => BarrierLint.answer j
  | .str "sentinel-leads" => SentinelLint.answer j
  | .str "patch-accept" => PatchAccept.answer j
  | .str "fixups" => Fixups.answer j
  | .str "observed" =>
    match get j "path" with
    | .str p => match Observed.missing p j with
      | some m => pure (Json.mkObj [("confirmed", .bool m.isEmpty), ("missing", jStrArr m)])
      | none => throw s!"unknown observation path {p}"
    | v => throw s!"path is not a string: {v.compress}"
  | .str "build-fail" => pure (BuildFail.answer j)
  | .str "kernel-identity" => pure (KernelIdentity.answer j)
  | .str "trust" => pure (Trust.answer j)
  | .str "opt_gate" => OptGate.answerGate j
  | .str "opt_lint" => OptGate.answerLint j
  | .str "tables" => pure (tables (← extraBugs j))
  | .str "echo" => pure (Json.mkObj [("value", get j "value")])
  | .str op => (Select.answer? op j).getD (throw s!"unknown op {op}")
  | op => throw s!"unknown op {op.compress}"

def sealAnswer (req ans : Json) : IO Unit := do
  let emit (source kind tier kernel : String) (line : Option Nat := none)
      (rule : String := "") (observed : String := "") : IO Unit :=
    if Seal.isStrong tier then
      Seal.appendRecord { decider := "verdictcheck", source, kind, tier, kernel, line, rule, observed }
    else pure ()
  let emitMis (kernel : String) : IO Unit :=
    if jBool ans "confirmed" then emit "diffexec" "misaligned" Seal.CONFIRMED kernel (rule := "misaligned-merged-load") else pure ()
  let emitTriage (cond : Bool) (obs : String) : IO Unit := do
    let k := jStr req "kind"
    if cond && (k == "oob-read" || k == "oob-write") then
      emit "triage" k Seal.CONFIRMED (jStr req "kernel")
        (line := Seal.optNat (req.getObjValD "line")) (rule := jStr req "rule") (observed := obs)
  let emitDefinite (source kind : String) : IO Unit :=
    if jStr ans "tier" == Seal.DEFINITE then emit source kind Seal.DEFINITE (jStr req "kernel") else pure ()
  let kernel := jStr req "kernel"
  match get req "op" with
  | .str "validation" =>
    for r in jArr ans "reports" do emit "gpu-validation" (jStr r "kind") (jStr r "tier") kernel
  | .str "nondet" => emit "gpu-nondeterminism" "race" (jStr ans "tier") kernel
  | .str "stage_d" =>
    emitMis kernel
    for f in jArr ans "found" do emit "diffexec" "gpu-interp-mismatch" (jStr f "tier") kernel (rule := jStr f "rule")
  | .str "mismatch" => emit "diffexec" "gpu-interp-mismatch" (jStr ans "tier") kernel (rule := jStr ans "rule")
  | .str "misaligned" => emitMis kernel
  | .str "triage" => emitTriage (jStr ans "verdict" == Seal.CONFIRMED) "gpu-validation"
  | .str "fill" => emitTriage (jBool ans "observed") "neighbour-fill"
  | .str "live" =>
    for grp in jArr ans "reports" do
      for r in (asArr? grp).getD [] do emit "live-validation" (jStr r "kind") (jStr r "tier") (jStr r "function")
  | .str "launch" =>
    for _ in jArr ans "losses" do emit "launch" "launch-limit" Seal.DEFINITE kernel (rule := "grid-axis-wrap")
  | .str "observed" =>
    if jBool ans "confirmed" then
      let p := jStr req "path"
      let kind := let rk := jStr req "kind"; if rk.isEmpty then p else rk
      match p, kernel != "" with
      | "non-interference", _ => emit "non-interference" "outside-view-read" Seal.CONFIRMED kernel
      | "layout-replay", _ => emit "layout-replay" "layout-mismatch" Seal.CONFIRMED kernel
      | "fuzz", true => emit "op-cpu-check" "numeric" Seal.CONFIRMED kernel (rule := "fuzz")
      | "fuzz", false => emit "observed" "fuzz" Seal.CONFIRMED kernel (observed := p)
      | _, _ => emit "observed" kind Seal.CONFIRMED kernel (observed := p)
  | .str "build-fail" => emitDefinite "build-fail" "kernel-build-failed"
  | .str "kernel-identity" => emitDefinite "kernel-identity" "kernel-identity-mismatch"
  | _ => pure ()

def main : IO UInt32 := do
  let cache : Requests.Cache ← IO.mkRef {}
  let withSealGuard (act : IO Unit) (ok : Json) : IO Json :=
    try act; pure ok catch e => pure (bareErrJson s!"seal write failed: {e}")
  runJsonLoopIO (lax := true) (onParseErr := fun e => bareErrJson s!"not JSON: {e}") fun j => do
    match get j "op" with
    | .str "verify_seals" => Seal.answer j
    | .str "lint" =>
      match Lint.answerWithSeals j with
      | .ok (a, seals) => withSealGuard (seals.forM Seal.appendRecord) a
      | .error e => pure (bareErrJson e)
    | _ =>
      let info ← AirInfo.answer? j
      let a := match ← Requests.answer? cache j with
        | some a => a
        | none => match info with | some a => .ok a | none => answer j
      match a with
      | .ok a => withSealGuard (sealAnswer j a) a
      | .error e => pure (bareErrJson e)

end AIRLean.Cmd.VerdictCheck
