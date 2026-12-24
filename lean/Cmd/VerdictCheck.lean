import AIRLean.Verdict.Guards
import AIRLean.Verdict.Diffexec
import AIRLean.Verdict.StageA
import AIRLean.Verdict.Lint
import AIRLean.Verdict.Observed
import AIRLean.Verdict.BuildFail
import AIRLean.Verdict.KernelIdentity
import AIRLean.Verdict.JsonLax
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

namespace AIRLean.Cmd.VerdictCheck

/-!
`lake exe airlean-bin verdictcheck`: the verdict rules of `AIRLean.Verdict` for
`airlean/lean/verdict.py`. Input: one JSON object per line, `{"op": ..., ...}`; output: one JSON
object per line, in order (`{"error": ...}` for a request it cannot read). Lines are read as
Python's `json.loads` reads them, `NaN` and `Infinity` included (`AIRLean.Verdict.JsonLax`).

* `guard` `{finding}` -> `{violation}`: `AIRLean.Verdict.violation` (`findings.tier_violation`)
* `preview` `{finding, preview}` -> `{mark, tier}`: `AIRLean.Verdict.gate` (`findings.gate_preview`)
* `known` `{finding, macos, known_bugs}` -> `{known_bugs}`: `AIRLean.Verdict.known` (`findings.label_known`)
  over `knownTable` of the request's entries (`known_bugs`: the bug folders' `known_bugs.json`)
* `mismatch` `{path, kind, caps, full, elements, mis}` -> `{tier, rule, signatures}`:
  `AIRLean.Verdict.decide` (stage D; `elements`: `[size, expected, gpu, whole]`, little-endian integers)
* `misaligned` `{blocked, models}` -> `{confirmed, round_to}`: `AIRLean.Verdict.misConfirmed`
* `validation` `{messages, kernel, exact, late, sure, may_form_pointers}` -> `{reports}`:
  `AIRLean.Verdict.parseValidation`, `findingKind`, `validationTier` (stage A)
* `nondet` `{exact, plain_ok, ll, differs, fixups, oob}` -> `{tier, atomics}`: `AIRLean.Verdict.nondetTier`
  on the atomics of the `.ll` file (`AirFacts.atomicsOf`); `atomics` `{ll}` -> `{atomics}`
* `stage_d`, `triage`, `fill`, `live`: stage D's comparison (`AIRLean.Verdict.StageD`), the
  triage of a SUSPECT by a validation replay, the neighbour fill and live validation
  (`AIRLean.Verdict.Replays`); `AIRLean.Verdict.Requests` reads their files
* `lint` `{text}` (the `.ll` text) -> `{findings: [{function, line, predicate, cmpxchg_line}]}`:
  `AIRLean.Verdict.Lint.findings` over `AIRLean.IR.Parse.parseModule` (the float-CAS lint)
* `barrier-leads` `{text, kernel}` -> `{kernels: [{name, leads: [{line, barriers}]}]}`:
  `AIRLean.Verdict.BarrierLint.leads` (the barrier-uniformity lint; every kernel when `kernel` is
  null)
* `patch-accept` `{before, after, gone, base_tgs, tgs, base_notes, notes, unsupported}` ->
  `{accept, missing}`: `AIRLean.Verdict.PatchAccept.rule` (whether an advisory AIR patch is shown)
* `observed` `{path, ...observations}` -> `{confirmed, missing}`: `AIRLean.Verdict.Observed.missing`
  (CONFIRMED from GPU observations: fuzz errors and crashes, metamorphic, boundary rows,
  large-stride, large-tensor, ggml audit)
* `fixups` `{text, kernel, indices}` -> `{how}`: `AIRLean.Verdict.Fixups.answer` (which recorded
  pointer fixups the setup applies, and how)
* `launch`, `merge`, `merge_new`, `cap`, `multi_fill`: `AIRLean.Verdict.Select.answer?`
  (the grid-loss launch check, the merges of findings, the caps of strong tiers, the multi-fill
  decision)
* `kernel`, `kernels`, `guard_site`, `devirtualize`, `devirt_check`: what Python asks of a
  kernel's AIR (its arguments, function constants, kernel names, the advisory guard's site, the
  calls through recorded visible function tables made direct): `AIRLean.Verdict.AirInfo`
* `tables` `{known_bugs}` -> the tables the rules use (the known bugs merged with the request's
  entries), for the test that they are Python's, and the rule ids (`rule_ids`, `AIRLean.Verdict.ruleIds`)
* `echo` `{value}` -> `{value}`: the value as read, for the test of the reader
-/

open Lean AIRLean.Verdict

def optStr : Option String → Json
  | some s => .str s
  | none => .null

def boolOf (j : Json) (k : String) : Except String Bool :=
  match get j k with
  | .bool b => pure b
  | v => throw s!"{k} is not a bool: {v.compress}"

def optBool (j : Json) (k : String) : Except String (Option Bool) :=
  match get j k with
  | .bool b => pure (some b)
  | .null => pure none
  | v => throw s!"{k} is not a bool or null: {v.compress}"

def natOf (j : Json) : Except String Nat :=
  match int? j with
  | some i => if i ≥ 0 then pure i.toNat else throw s!"negative: {i}"
  | none => throw s!"not an integer: {j.compress}"

def arrOf (j : Json) (k : String) : Except String (List Json) :=
  match get j k with
  | .arr a => pure a.toList
  | .null => pure []
  | v => throw s!"{k} is not a list: {v.compress}"

def strs (j : Json) (k : String) : Except String (List String) := do
  (← arrOf j k).mapM fun | .str s => pure s | v => throw s!"{k}: not a string: {v.compress}"

def labelJson (kb : KnownBug) (v : Option String) : Json :=
  Json.mkObj ([("id", .str kb.id), ("title", .str kb.title), ("upstream", .str kb.upstream),
    ("version", optStr v)] ++ if kb.documented then [("documented", .bool true)] else [])

def reportJson (r : Report) (tier : String) : Json :=
  Json.mkObj [("op", .str r.op), ("space", .str r.space),
    ("offset", match r.offset with | some n => .num n | none => .null), ("address", optStr r.address),
    ("function", optStr r.function), ("frame", optStr r.frame), ("kind", .str (findingKind r.op)),
    ("tier", .str tier)]

/-- The request's known-bug entries (`known_bugs`, a list; none when absent). -/
def extraBugs (j : Json) : Except String (List KnownBug) := do
  (← arrOf j "known_bugs").mapM KnownBug.ofJson

def tables (extra : List KnownBug) : Json :=
  Json.mkObj [
    ("known_bugs", .arr ((knownTable extra).map fun kb => Json.mkObj [
      ("id", .str kb.id), ("lib", .str kb.lib), ("kernels", .arr (kb.kernels.map .str).toArray),
      ("kinds", .arr (kb.kinds.map .str).toArray), ("title", .str kb.title), ("upstream", .str kb.upstream),
      ("order", .num kb.order), ("last_affected", optStr kb.lastAffected), ("fixed", .arr (kb.fixed.map .str).toArray),
      ("macos", match kb.macos with | some (lo, hi) => .arr #[.str lo, optStr hi] | none => .arr #[]),
      ("when", kb.when.toJson), ("documented", .bool kb.documented)]).toArray),
    ("preview", Json.mkObj (previewTable.map fun (k, v) => (k, .str v))),
    ("tested_builds", .arr (testedBuilds.map fun (f, m, b, c) =>
      .arr #[.str f, .str m, .str b, .str c]).toArray),
    ("tested_profiles", .arr (testedProfiles.map fun p => Json.mkObj [
      ("id", .str p.id), ("family", .str p.family), ("macos", .str p.macos),
      ("os_build", .str p.osBuild), ("chip", .str p.chip),
      ("limits", Json.mkObj [
        ("simd_width", .num p.simdWidth),
        ("max_threads_per_threadgroup", .num p.maxThreads),
        ("tg_memory_api_limit", .num p.tgMemoryApiLimit),
        ("tg_memory_works", .num p.tgMemoryWorks),
        ("grid_axis_wrap", .num p.gridAxisWrap)]),
      ("verified_rules", .arr (p.verifiedRules.map .str).toArray),
      ("verified_sources", .arr (p.verifiedSources.map .str).toArray),
      ("allows_measured_tags", .bool p.allowsMeasuredTags)]).toArray),
    ("measured_rules", .arr (measuredRules.map .str).toArray),
    ("measured_sources", .arr (measuredSources.map .str).toArray),
    ("rules", .arr (rules.map fun p => .str p.1).toArray),
    ("rule_ids", .arr (ruleIds.map fun (k, v) => .arr #[.str k, .str v]).toArray),
    ("observed_unordered", .arr (overlapRelations.map .str).toArray),
    ("program_error_codes", .arr (programErrorCodes.map fun i => .num i).toArray),
    ("in_flight", .arr (inFlight.map fun i => .num i).toArray),
    ("device_max_threads", .num deviceMaxThreads), ("tg_memory_works", .num tgMemoryWorks),
    ("completed", .num completed),
    ("api_validation", Json.mkObj (AIRLean.ApiRules.validation.map fun (k, v) => (k, .str v))),
    ("sig_caps", .arr (sigCapPrefixes.map .str).toArray),
    ("packages", .arr (packages.map .str).toArray), ("branched", .arr (branched.map .str).toArray)]

def answer (j : Json) : Except String Json := do
  match get j "op" with
  | .str "guard" =>
    let f ← Finding.ofJson (get j "finding")
    pure (Json.mkObj [("violation", optStr (violation f))])
  | .str "preview" =>
    let f ← Finding.ofJson (get j "finding")
    let (mark, tier) := gate f (← boolOf j "preview")
    pure (Json.mkObj [("mark", .bool mark), ("tier", .str tier)])
  | .str "hw_gate" =>
    let f ← Finding.ofJson (get j "finding")
    let fam := match get j "family" with | .str s => s | _ => ""
    let mac := match get j "macos" with | .str s => s | _ => ""
    let bld := match get j "macos_build" with | .str s => s | _ => ""
    let chip := match get j "chip" with | .str s => s | _ => ""
    let (capped, tier) := hwGate f fam mac bld chip
    pure (Json.mkObj [("capped", .bool capped), ("tier", .str tier)])
  | .str "known" =>
    let f ← Finding.ofJson (get j "finding")
    let macos := match get j "macos" with | .str s => s | _ => ""
    let table := knownTable (← extraBugs j)
    pure (Json.mkObj [("known_bugs", .arr ((known table f macos).map fun (kb, v) => labelJson kb v).toArray)])
  | .str "mismatch" =>
    let approx := pyEq (get j "path") (.str "approx")
    let k := match get j "kind" with | .str s => Fmt.ofString? s | _ => none
    let elems ← (← arrOf j "elements").mapM fun e => do
      match e with
      | .arr #[size, x, y, .bool whole] => pure ({ size := ← natOf size, expect := ← natOf x, got := ← natOf y, whole } : Elem)
      | _ => throw s!"element is not [size, expected, gpu, whole]: {e.compress}"
    let (tier, rule) := decide approx k (← strs j "caps") (← boolOf j "full") elems (← boolOf j "mis")
    pure (Json.mkObj [("tier", .str tier), ("rule", optStr rule),
      ("signatures", .arr (elems.map fun x => optStr (sigOf k x)).toArray)])
  | .str "misaligned" =>
    let models ← (← arrOf j "models").mapM fun m => do
      let count (k : String) : Except String Nat := match get m k with
        | .null => pure 0
        | v => natOf v
      pure ({ roundTo := ← natOf (get m "round_to"),
              mismatches := ← (match get m "mismatches" with | .null => pure none | v => some <$> natOf v),
              covered := isTrue (get m "covered"),
              compared := (← count "exact_bytes") + (← count "approx_elems") } : Model)
    let blocked := !(← arrOf j "blocked").isEmpty
    let first := if blocked then none else models.find? Model.matches
    pure (Json.mkObj [("confirmed", .bool (misConfirmed blocked models)),
      ("round_to", match first with | some m => .num m.roundTo | none => .null)])
  | .str "validation" =>
    let msgs ← strs j "messages"
    let kernel := match get j "kernel" with | .str s => s | _ => ""
    let fns : List String := match get j "functions" with
      | .arr xs => xs.toList.filterMap fun | .str s => some s | _ => none
      | _ => []
    let reports := match parseValidation msgs with | [] => [unparsed] | rs => rs
    let (exact, late, sure) := (← boolOf j "exact", ← boolOf j "late", ← boolOf j "sure")
    let mfp ← optBool j "may_form_pointers"
    pure (Json.mkObj [("reports", .arr (reports.map fun r =>
      let tgt := match r.function with
        | some fn => if fns.contains fn then fn else kernel
        | none => kernel
      reportJson r (validationTier exact late sure mfp tgt r)).toArray)])
  | .str "parse" =>
    match get j "text" with
    | .str text =>
      match AIRLean.IR.Parse.parseModule text.toUTF8 with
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
      | some m => pure (Json.mkObj [("confirmed", .bool m.isEmpty), ("missing", .arr (m.map .str).toArray)])
      | none => throw s!"unknown observation path {p}"
    | v => throw s!"path is not a string: {v.compress}"
  | .str "build-fail" => pure (BuildFail.answer j)
  | .str "kernel-identity" => pure (KernelIdentity.answer j)
  | .str "trust" => pure (Trust.answer j)
  | .str "opt_gate" => OptGate.answerGate j
  | .str "opt_lint" => OptGate.answerLint j
  | .str "tables" => pure (tables (← extraBugs j))
  | .str "echo" => pure (Json.mkObj [("value", get j "value")])
  | .str op => match Select.answer? op j with
    | some a => a
    | none => throw s!"unknown op {op}"
  | op => throw s!"unknown op {op.compress}"

def sealAnswer (req ans : Json) : IO Unit := do
  let str (j : Json) (k : String) : String :=
    match get j k with | .str s => s | _ => ""
  let emit (source kind tier kernel : String) (line : Option Nat := none)
      (rule : String := "") (observed : String := "") : IO Unit :=
    if Seal.isStrong tier then
      Seal.appendRecord { decider := "verdictcheck", source, kind, tier, kernel, line, rule, observed }
    else pure ()
  match get req "op" with
  | .str "validation" =>
    let kernel := str req "kernel"
    for r in (ans.getObjValD "reports").getArr?.toOption.getD #[] do
      emit "gpu-validation" (str r "kind") (str r "tier") kernel
  | .str "nondet" =>
    emit "gpu-nondeterminism" "race" (str ans "tier") (str req "kernel")
  | .str "stage_d" =>
    let kernel := str req "kernel"
    if ans.getObjValD "confirmed" == .bool true then
      emit "diffexec" "misaligned" Seal.CONFIRMED kernel (rule := "misaligned-merged-load")
    for f in (ans.getObjValD "found").getArr?.toOption.getD #[] do
      emit "diffexec" "gpu-interp-mismatch" (str f "tier") kernel (rule := str f "rule")
  | .str "mismatch" =>
    emit "diffexec" "gpu-interp-mismatch" (str ans "tier") (str req "kernel") (rule := str ans "rule")
  | .str "misaligned" =>
    if ans.getObjValD "confirmed" == .bool true then
      emit "diffexec" "misaligned" Seal.CONFIRMED (str req "kernel") (rule := "misaligned-merged-load")
  | .str "triage" =>
    let k := str req "kind"
    if str ans "verdict" == Seal.CONFIRMED && (k == "oob-read" || k == "oob-write") then
      emit "triage" k Seal.CONFIRMED (str req "kernel")
        (line := Seal.optNat (req.getObjValD "line")) (rule := str req "rule")
        (observed := "gpu-validation")
  | .str "fill" =>
    let k := str req "kind"
    if ans.getObjValD "observed" == .bool true && (k == "oob-read" || k == "oob-write") then
      emit "triage" k Seal.CONFIRMED (str req "kernel")
        (line := Seal.optNat (req.getObjValD "line")) (rule := str req "rule")
        (observed := "neighbour-fill")
  | .str "live" =>
    for grp in (ans.getObjValD "reports").getArr?.toOption.getD #[] do
      for r in grp.getArr?.toOption.getD #[] do
        emit "live-validation" (str r "kind") (str r "tier") (str r "function")
  | .str "launch" =>
    for _ in (ans.getObjValD "losses").getArr?.toOption.getD #[] do
      emit "launch" "launch-limit" Seal.DEFINITE (str req "kernel") (rule := "grid-axis-wrap")
  | .str "observed" =>
    if ans.getObjValD "confirmed" == .bool true then
      let p := str req "path"
      let k := str req "kernel"
      let kind := let rk := str req "kind"; if rk.isEmpty then p else rk
      if p == "non-interference" then
        emit "non-interference" "outside-view-read" Seal.CONFIRMED k
      else if p == "layout-replay" then
        emit "layout-replay" "layout-mismatch" Seal.CONFIRMED k
      else if p == "fuzz" && k != "" then
        emit "op-cpu-check" "numeric" Seal.CONFIRMED k (rule := "fuzz")
      else if p == "fuzz" then
        emit "observed" "fuzz" Seal.CONFIRMED k (observed := p)
      else
        emit "observed" kind Seal.CONFIRMED k (observed := p)
  | .str "build-fail" =>
    let t := str ans "tier"
    if t == Seal.DEFINITE then
      emit "build-fail" "kernel-build-failed" Seal.DEFINITE (str req "kernel")
  | .str "kernel-identity" =>
    let t := str ans "tier"
    if t == Seal.DEFINITE then
      emit "kernel-identity" "kernel-identity-mismatch" Seal.DEFINITE (str req "kernel")
  | _ => pure ()

partial def loop (cache : Requests.Cache) (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  unless t.isEmpty do
    let res ← match JsonLax.parse t with
      | .ok j => do
        if get j "op" == .str "verify_seals" then
          Seal.answer j
        else if get j "op" == .str "lint" then
          match Lint.answerWithSeals j with
          | .ok (a, seals) =>
            try
              for s in seals do Seal.appendRecord s
              pure a
            catch e => pure (Json.mkObj [("error", .str s!"seal write failed: {e}")])
          | .error e => pure (Json.mkObj [("error", .str e)])
        else
          let info ← AirInfo.answer? j
          let a := match ← Requests.answer? cache j with
            | some a => a
            | none => match info with
              | some a => .ok a
              | none => answer j
          match a with
          | .ok a =>
            try
              sealAnswer j a
              pure a
            catch e => pure (Json.mkObj [("error", .str s!"seal write failed: {e}")])
          | .error e => pure (Json.mkObj [("error", .str e)])
      | .error e => pure (Json.mkObj [("error", .str s!"not JSON: {e}")])
    out.putStrLn res.compress
    out.flush
  loop cache inp out

def main : IO UInt32 := do
  loop (← IO.mkRef {}) (← IO.getStdin) (← IO.getStdout)
  return 0

end AIRLean.Cmd.VerdictCheck
