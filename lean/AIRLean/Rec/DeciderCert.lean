import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Rec.Sha256
import AIRLean.Rec.Api
import AIRLean.Api.ApiRulesCheck
import AIRLean.Fuzz.More
import AIRLean.Verdict.Observed
import AIRLean.Verdict.BuildFail
import AIRLean.Verdict.KernelIdentity
import AIRLean.Verdict.Guards
import AIRLean.Verdict.Seal
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.CmdOrderKeys
import AIRLean.Hazard.HazardPairsDefs
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.Inline
import AIRLean.Overflow.RunNI

/-!
# Verification of decider certificates

Extends `airlean-check` (`AIRLean.Rec.Cert`) so every Lean decider — `fuzzcheck`, `observed`
(`verdictcheck` observation/build-fail/kernel-identity/guard rules), `apicheck`, `hazardcheck`,
and `overflowcheck` — can emit a version-2 `airlean-witness` certificate and be independently
re-verified inside Lean with `airlean verify`.
-/

namespace AIRLean.Rec.DeciderCert
open Lean AIRLean.Rec AIRLean.JsonUtil

inductive Status where
  | verified | refuted | cannotCheck
  deriving BEq, DecidableEq

abbrev Outcome := Status × String

/-- Public JSON object lookup used in `DeciderCert` specifications. -/
def field? (j : Json) (k : String) : Option Json := jGet? j k
def strOf (j : Json) (k : String) : String := jStr j k
def boolOf (j : Json) (k : String) (d : Bool := false) : Bool := jBool j k d

/-- Does `finding.tier` explicitly name `"definite"` or `"confirmed"`? -/
def tierAllowed (finding : Json) : Bool :=
  match field? finding "tier" with
  | some (.str "definite") | some (.str "confirmed") => true
  | _ => false

private def optBool (j : Json) (k : String) : Except String Bool :=
  match jGet? j k with | none | some .null => pure false | some v => v.getBool?

def maxAirBytes : Nat := 256 * 1024 * 1024

/-- Read an AIR `.ll` file with a regular-file check and (under `AIRLEAN_UNTRUSTED`) a size cap. -/
def readAirFile (path : String) : IO (Except String ByteArray) := do
  let p : System.FilePath := path
  if !(← p.pathExists) then return .error s!"the AIR file is gone: {path}"
  let md ← try p.metadata catch e => return .error s!"cannot stat AIR file {path}: {e}"
  if md.type != .file then return .error s!"the AIR file is not a regular file: {path}"
  let untrusted := ((← IO.getEnv "AIRLEAN_UNTRUSTED").map (!·.isEmpty)).getD false
  if untrusted && md.byteSize.toNat > maxAirBytes then
    return .error s!"the AIR file {path} has {md.byteSize.toNat} bytes, above the --untrusted cap"
  try return .ok (← IO.FS.readBinFile p) catch e => return .error s!"cannot read AIR file {path}: {e}"

/-! ## Pure verdict helpers -/

/-- Verdict of a `fuzzcheck` answer line (`id verdict ...`). -/
def fuzzVerdict (ans : String) : Status :=
  match ans.splitOn " " with
  | _ :: "confirmed" :: _ => .verified
  | _ :: "within" :: _ => .refuted
  | _ => .cannotCheck

theorem fuzzVerdict_verified_iff (ans : String) :
    fuzzVerdict ans = .verified ↔ ∃ id rest, ans.splitOn " " = id :: "confirmed" :: rest := by
  unfold fuzzVerdict
  cases hs : ans.splitOn " " with
  | nil => simp
  | cons id tl => cases tl with
    | nil => simp
    | cons v rest => by_cases hv : v = "confirmed" <;> by_cases hw : v = "within" <;> simp_all

/-- Verdict of an `Observed.missing` result list. -/
def observedVerdict (miss : List String) : Status :=
  if miss.isEmpty then .verified else .refuted

theorem observedVerdict_verified_iff (miss : List String) :
    observedVerdict miss = .verified ↔ miss = [] := by
  unfold observedVerdict; cases miss <;> simp

/-! ## fuzzcheck -/

def checkFuzz (payload : Json) : Outcome :=
  match jGet? payload "request" with
  | some (.str req) =>
    let ans := AIRLean.Fuzz.answerAll req
    match fuzzVerdict ans with
    | .verified => (.verified, s!"fuzzcheck confirmed ({ans})")
    | .refuted => (.refuted, s!"fuzzcheck did not confirm ({ans})")
    | .cannotCheck => (.cannotCheck, s!"fuzzcheck could not decide ({ans})")
  | _ => (.cannotCheck, "fuzzcheck certificate missing payload.request")

/-! ## observed / verdictcheck -/

def checkDefiniteAnswer (label src : String) (req : Json) (ans : Json → Json) : Outcome :=
  if !src.isEmpty && src != label then
    (.cannotCheck, s!"{label} certificate has incompatible finding.source '{src}'")
  else
    let a := ans req; let tier := strOf a "tier"; let why := strOf a "why"
    if tier == "definite" then (.verified, s!"{label} confirmed DEFINITE ({why})")
    else (.refuted, s!"{label} evaluated to {tier} ({why})")

def jsonAppleCode (d : Json) : Bool :=
  let code := AIRLean.Verdict.pyStr ((AIRLean.Verdict.get? d "code").getD (.str ""))
  AIRLean.Verdict.truthy (AIRLean.Verdict.get d "apple_code") ||
    AIRLean.Verdict.startsWith code "lib:/System/" ||
    AIRLean.Verdict.startsWith code "lib:/usr/lib/"

def checkObserved (finding payload : Json) : Outcome :=
  let src := strOf finding "source"
  let op := (jStr? payload "op").getD "observed"
  let req := (jGet? payload "request").getD payload
  match op with
  | "observed" =>
    match jGet? req "path" with
    | some (.str p) =>
      if jsonAppleCode req || jsonAppleCode (jGet finding "details") then
        (.refuted, "Apple code is capped at SUSPECT")
      else if p == "fuzz" && !(match AIRLean.Verdict.get req "missing" with | .arr a => a.isEmpty | _ => false) then
        (.refuted, "fuzz/op-cpu-check reported missing evidence")
      else if p == "fuzz" && !(strOf req "kernel").isEmpty &&
          AIRLean.Verdict.strictInt (AIRLean.Verdict.get req "dispatches_in_call") != some 1 then
        (.refuted, "op-cpu-check requires dispatches_in_call = 1")
      else match AIRLean.Verdict.Observed.missing p req with
      | some miss =>
        match observedVerdict miss with
        | .verified => (.verified, s!"observed rule '{p}' holds (all conditions satisfied)")
        | .refuted => (.refuted, s!"observed rule '{p}' failed: {", ".intercalate miss}")
        | .cannotCheck => (.cannotCheck, s!"observed rule '{p}' could not be checked")
      | none => (.cannotCheck, s!"unknown observed path '{p}'")
    | _ => (.cannotCheck, "observed certificate missing payload.request.path")
  | "build-fail" =>
    if jsonAppleCode req || jsonAppleCode (jGet finding "details") then
      (.refuted, "Apple code is capped at SUSPECT")
    else checkDefiniteAnswer "build-fail" src req AIRLean.Verdict.BuildFail.answer
  | "kernel-identity" =>
    if jsonAppleCode req || jsonAppleCode (jGet finding "details") then
      (.refuted, "Apple code is capped at SUSPECT")
    else checkDefiniteAnswer "kernel-identity" src req AIRLean.Verdict.KernelIdentity.answer
  | "guard" =>
    let fTier := strOf finding "tier"
    let fKind := strOf finding "kind"
    match AIRLean.Verdict.Finding.ofJson ((jGet? payload "finding").getD finding) with
    | .error e => (.cannotCheck, s!"malformed finding for guard check: {e}")
    | .ok f =>
      if f.tier != AIRLean.Verdict.CONFIRMED && f.tier != AIRLean.Verdict.DEFINITE then
        (.cannotCheck, s!"verdictcheck tier guard requires confirmed or definite tier, got '{f.tier}'")
      else if !fTier.isEmpty && fTier != f.tier then
        (.cannotCheck, s!"guard certificate finding.tier '{fTier}' differs from payload.finding.tier '{f.tier}'")
      else if !fKind.isEmpty && fKind != f.kind then
        (.cannotCheck, s!"guard certificate finding.kind '{fKind}' differs from payload.finding.kind '{f.kind}'")
      else match AIRLean.Verdict.violation f with
        | none => (.verified, "verdictcheck tier guard passed")
        | some why => (.refuted, s!"verdictcheck tier guard failed: {why}")
  | other => (.cannotCheck, s!"unsupported observed certificate op '{other}'")

/-! ## apicheck -/

def hzArr (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjValD k with | .null => pure #[] | v => v.getArr?

def apiRows (j : Json) (k : String) : Except String (List Json) := Array.toList <$> hzArr j k

def parseApiTrace (j : Json) : Except String AIRLean.ApiRules.Trace := do
  let cbs ← (← apiRows j "cbs").mapM fun r => do
    pure (← natAt r 0, ⟨← natAt r 1, ← boolAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← optAt r 6, ← boolAt r 7⟩)
  let releases ← (← apiRows j "releases").mapM fun r => do
    let ps ← (← (← r.getArrVal? 3).getArr?).toList.mapM fun p => do
      let ov ← match p.getArrVal? 4 with | .ok v => v.getBool? | .error _ => pure false
      pure ⟨← natAt p 0, ← (← p.getArrVal? 1).getInt?, ← boolAt p 2, ← boolAt p 3, ov⟩
    pure ⟨← natAt r 0, ← natAt r 1, (AIRLean.ApiRules.How.ofString? (← (← r.getArrVal? 2).getStr?)).getD .other, ps⟩
  return { cbs, releases }

/-- Pure core of `checkApi`, deciding `api-lifetime`, `api-concurrent`, and `api-validation`. -/
def checkApiPure (src kind : String) (table : Json) (trusted : Bool) : Outcome :=
  match src with
  | "api-lifetime" =>
    if !trusted then (.refuted, "apicheck trace is not trusted (repeated command buffer ids)")
    else match parseApiTrace table with
    | .error e => (.cannotCheck, s!"malformed apicheck table: {e}")
    | .ok tr =>
      if !((AIRLean.ApiRules.uafRows tr).filter fun (_, _, v, _) => v == .definite).isEmpty then
        (.verified, "apicheck confirmed DEFINITE use-after-free")
      else (.refuted, "apicheck found no DEFINITE use-after-free in table")
  | "api-concurrent" =>
    match (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) with
    | .error e => (.cannotCheck, s!"malformed apicheck concurrent table: {e}")
    | .ok tiers =>
      if tiers.any (· == .definite) then (.verified, "apicheck confirmed DEFINITE concurrent encoder use")
      else (.refuted, "apicheck found no DEFINITE concurrent encoder use")
  | "api-validation" =>
    match (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | .error e => (.cannotCheck, s!"malformed apicheck validation table: {e}")
    | .ok msgs =>
      if (AIRLean.ApiRules.validationRows msgs).any (·.2 == kind) then (.verified, s!"apicheck confirmed DEFINITE {kind}")
      else (.refuted, s!"apicheck found no validation message matching {kind}")
  | other => (.cannotCheck, s!"unknown apicheck source '{other}'")

private def loadApiTable (payload : Json) (recArg : Option String) : IO (Except String (Json × Bool)) := do
  let some ev := jGet? payload "events" | return .error "apicheck certificate is missing recording events"
  let parsed : Except String _ := do
    pure (recArg.getD (← (← ev.getArrVal? 0).getStr?), ← natAt ev 1, ← natAt ev 2)
  match parsed with
  | .error e => return .error s!"malformed apicheck events: {e}"
  | .ok (recPath, pid, epoch) =>
    if !(← System.FilePath.pathExists recPath) then return .error s!"recording not found: {recPath}"
    let ims ← AIRLean.Rec.readImages recPath (← IO.mkRef #[])
    let some (_, im) := ims.find? (·.1 == (pid, epoch)) | return .error s!"no events for process {pid} epoch {epoch}"
    match AIRLean.Rec.apiTable s!"{recPath}.events.jsonl" im.acc im.validation {} {} with
    | .error e => return .error s!"cannot build apiTable: {e}"
    | .ok tb => return .ok (tb, im.acc.cbsUnique)

/-! ## hazardcheck -/

def hzRows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) := do
  (← hzArr j k).toList.mapM f

def hzNatsAt (r : Json) (i : Nat) : Except String (List Nat) := do
  (← (← r.getArrVal? i).getArr?).toList.mapM Json.getNat?

def parseHzTrace (j : Json) : Except String (AIRLean.CmdOrder.Trace × (AIRLean.CmdOrder.Op → Nat → Bool)) := do
  let untr : Std.HashSet Nat := Std.HashSet.ofList ((← hzArr j "untracked").toList.filterMap (·.getNat?.toOption))
  let mwl : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (← hzRows j "may_write" fun r => do pure (← natAt r 0, ← natAt r 1))
  let evc (r : Json) : Except String AIRLean.CmdOrder.EvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let qevc (r : Json) : Except String AIRLean.CmdOrder.QEvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let hev (r : Json) : Except String AIRLean.CmdOrder.HostEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let fev (r : Json) : Except String AIRLean.CmdOrder.FenceEv := do
    let st ← match r.getArrVal? 3 with | .ok .null | .error _ => pure none | .ok v => some <$> v.getNat?
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, st⟩
  let boolD (r : Json) (i : Nat) : Except String Bool := match r.getArrVal? i with | .ok v => v.getBool? | .error _ => pure false
  let natD0 (r : Json) (i : Nat) : Except String Nat := match r.getArrVal? i with | .ok v => v.getNat? | .error _ => pure 0
  let opStage (r : Json) : Except String Nat := match r.getArrVal? 4 with
    | .ok (.num _) => (r.getArrVal? 4).bind Json.getNat?
    | .ok (.bool b) => pure (if b then AIRLean.CmdOrder.stageDispatch else AIRLean.CmdOrder.stageBlit)
    | _ => pure AIRLean.CmdOrder.stageDispatch
  let texs : Std.HashSet Nat := Std.HashSet.ofList (jNatList j "textures")
  let t : AIRLean.CmdOrder.Trace := {
    cbs := ← hzRows j "cbs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← hzRows j "encs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← hzRows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← hzNatsAt r 3, ← opStage r⟩
    barriers := ← hzRows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← hzNatsAt r 3, ← boolD r 4, ← natD0 r 5, ← natD0 r 6, ← natD0 r 7, ← boolD r 8⟩
    untracked := untr.contains, isTex := texs.contains
    fenceUpd := ← hzRows j "fence_updates" fev, fenceWait := ← hzRows j "fence_waits" fev
    signals := ← hzRows j "signals" evc, waits := ← hzRows j "waits" evc
    hostEv := ← hzRows j "host_events" hev, hostSig := ← hzRows j "host_signals" hev
    mlx := ← hzRows j "mlx" fun r => do
      let mn ← match r.getArrVal? 4 with | .ok .null | .error _ => pure none | .ok v => some <$> v.getNat?
      pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3, mn⟩
    calls := ← hzRows j "icb_calls" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
    qBarriers := ← hzRows j "q_barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← boolAt r 3, ← natAt r 4, ← natAt r 5, ← natAt r 6⟩
    qSignals := ← hzRows j "q_signals" qevc, qWaits := ← hzRows j "q_waits" qevc }
  return (t, fun o u => mwl.contains (o.n, u))

def parseHzCtx (j : Json) : Except String AIRLean.HazardRules.Ctx := do
  match j.getObjValD "ctx" with
  | .null => pure { blits := [], icb := [], mtl4 := false, efault := false, opaquePass := false }
  | c@(.obj _) =>
    let nats (k : String) : Except String (List Nat) := do (← hzArr c k).toList.mapM Json.getNat?
    pure { blits := ← nats "blits", icb := ← nats "icb",
           mtl4 := ← optBool c "mtl4", efault := ← optBool c "efault", opaquePass := ← optBool c "opaque" }
  | _ => throw "ctx is not an object"

def parseHzByte (b : Json) : Except String AIRLean.HazardRules.Byte := do
  pure { ar := ← natAt b 0, aw := ← natAt b 1, ax := ← natAt b 2, br := ← natAt b 3, bw := ← natAt b 4, bx := ← natAt b 5,
         ac := ← boolAt b 6, bc := ← boolAt b 7, faD := ← natAt b 8, faS := ← natAt b 9, fbD := ← natAt b 10, fbS := ← natAt b 11,
         aiD := ← natAt b 12, aiV := ← natAt b 13, biD := ← natAt b 14, biV := ← natAt b 15 }

def hzSourceOk (src mode : String) : Bool :=
  src.isEmpty || match mode with
    | "launch" => src == "hazard-launch" | "unwritten" => src == "hazard-unwritten"
    | "gpu_error" => src == "hazard-gpu-error" | "host" => src == "hazard-host"
    | "race" => src == "hazard" | _ => false

def hzMode (finding payload : Json) : String :=
  match jGet? payload "kind" with
  | some (.str s) => s
  | _ => match strOf finding "source" with
    | "hazard-launch" => "launch" | "hazard-gpu-error" => "gpu_error"
    | "hazard-host" => "host" | "hazard-unwritten" => "unwritten" | _ => "race"

def parseHzLaunch (payload : Json) (checkLen : Bool := true) : Except String AIRLean.HazardRules.Launch := do
  let r := payload.getObjValD "row"
  if checkLen then
    let arr ← r.getArr?
    if arr.size != 5 then throw s!"launch row expected 5 elements, got {arr.size}"
  let tpt ← (← (← r.getArrVal? 0).getArr?).toList.mapM Json.getNat?
  let dyn ← match ← r.getArrVal? 4 with | .null => pure none | v => some <$> v.getNat?
  pure { tpt, maxTotal := ← natAt r 1, grid := ← boolAt r 2, static := ← natAt r 3, dynamic := dyn }

def parseHzFenceOps (payload : Json) : Except String (Std.HashMap Nat Nat) := do
  let fws ← match jGet? payload "fence_ops" with
    | some .null | none =>
      match jGet? payload "fword" with
      | some (.arr _) => hzRows payload "fword" fun r => do pure (← natAt r 0, ← natAt r 1)
      | some (.obj kvs) =>
        kvs.toList.mapM fun (k, v) => do
          let some n := k.toNat? | throw s!"fword key '{k}' is not a natural number"
          pure (n, ← v.getNat?)
      | some .null | none => pure []
      | some _ => throw "fword must be an array or object"
    | some _ => hzRows payload "fence_ops" fun r => do pure (← natAt r 0, ← natAt r 1)
  pure (Std.HashMap.ofList fws)

def checkHazard (finding payload : Json) : Outcome :=
  let src := strOf finding "source"; let mode := hzMode finding payload
  if !hzSourceOk src mode then (.cannotCheck, s!"hazardcheck certificate source '{src}' does not match kind '{mode}'")
  else match mode with
  | "launch" =>
    match parseHzLaunch payload with
    | .error e => (.cannotCheck, s!"malformed hazardcheck launch payload: {e}")
    | .ok l =>
      if l.threadsTier == .definite || l.tgTier == .definite then (.verified, "hazardcheck confirmed DEFINITE launch-limit")
      else (.refuted, "hazardcheck did not confirm DEFINITE launch-limit")
  | "unwritten" =>
    match (do
        let r := payload.getObjValD "row"
        let sees ← match ← r.getArrVal? 1 with | .null => pure none | v => some <$> v.getBool?
        pure ({ hold := ← boolAt r 0, sees, generated := ← boolAt r 2, saturated := ← boolAt r 3,
                readerWrites := ← boolAt r 4, clean := ← boolAt r 5 } : AIRLean.HazardRules.Unwritten) : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck unwritten payload: {e}")
    | .ok u =>
      if AIRLean.HazardRules.unwrittenTier u == .definite then (.verified, "hazardcheck confirmed DEFINITE unwritten-read")
      else (.refuted, "hazardcheck did not confirm DEFINITE unwritten-read")
  | "gpu_error" =>
    match (do
        let (tr, _) ← parseHzTrace (payload.getObjValD "trace")
        if !AIRLean.CmdOrder.keysUniqueB tr then
          throw "a command buffer or encoder id is repeated"
        let r := payload.getObjValD "row"
        pure (AIRLean.HazardRules.gpuErrorTier tr { cb := ← natAt r 0, code := ← optAt r 1, domainOk := ← boolAt r 2 })
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck gpu_error payload: {e}")
    | .ok .confirmed => (.verified, "hazardcheck confirmed CONFIRMED gpu-error")
    | .ok _ => (.refuted, "hazardcheck did not confirm CONFIRMED gpu-error")
  | "race" =>
    match (do
        let (tr, mw) ← parseHzTrace (payload.getObjValD "trace"); let cx ← parseHzCtx payload
        let ix := AIRLean.CmdOrder.index tr
        if !AIRLean.CmdOrder.trackedOk tr ix then
          throw "tracked groups not strictly ordered"
        if !AIRLean.CmdOrder.keysUniqueB tr then
          throw "a command buffer or encoder id is repeated"
        let r := payload.getObjValD "row"
        let na ← natAt r 0; let nb ← natAt r 1; let uid ← natAt r 2
        let ws ← (← (← r.getArrVal? 3).getArr?).toList.mapM parseHzByte
        let some a := tr.ops.find? (·.n == na) | throw s!"op {na} not in trace"
        let some b := tr.ops.find? (·.n == nb) | throw s!"op {nb} not in trace"
        AIRLean.HazardRules.raceTier tr ix (AIRLean.CmdOrder.graph tr mw ix true)
          (AIRLean.CmdOrder.graph tr mw ix false) cx ws a b uid : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck race payload: {e}")
    | .ok (_, _, .definite) => (.verified, "hazardcheck confirmed DEFINITE dispatch-race")
    | .ok (_, _, .confirmed) => (.verified, "hazardcheck confirmed CONFIRMED dispatch-race")
    | .ok (_, _, t) => (.refuted, s!"hazardcheck evaluated race to {repr t}")
  | "host" =>
    match (do
        let (tr, _) ← parseHzTrace (payload.getObjValD "trace"); let cx ← parseHzCtx payload
        if !AIRLean.CmdOrder.keysUniqueB tr then
          throw "a command buffer or encoder id is repeated"
        let r := payload.getObjValD "row"; let n ← natAt r 0; let nop ← natAt r 1
        let some op := tr.ops.find? (·.n == nop) | throw s!"op {nop} not in trace"
        let fword ← parseHzFenceOps payload
        let uid? ← match r.getArrVal? 14 with
          | .ok .null | .error _ => pure none
          | .ok v => some <$> v.getNat?
        let uid ← match uid?, fword.isEmpty with
          | some u, _ => pure u
          | none, true => pure 0
          | none, false => throw "host row missing uid (element 14) with non-empty fence_ops/fword"
        let trap : AIRLean.HazardRules.Trap := {
          n, op, cb := ← natAt r 2, status := ← optAt r 3, write := ← boolAt r 4,
          dispatch := ← boolAt r 5, hit := ← natAt r 6, exactSet := ← boolAt r 7,
          complete := ← boolAt r 8, finD := ← natAt r 9, finS := ← natAt r 10,
          inD := ← natAt r 11, inV := ← natAt r 12, hostSync := ← boolAt r 13 }
        pure (AIRLean.HazardPairs.hostTierW tr cx ⟨{}, fword⟩ uid trap) : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck host payload: {e}")
    | .ok .definite => (.verified, "hazardcheck confirmed DEFINITE host-race")
    | .ok t => (.refuted, s!"hazardcheck evaluated host-race to {repr t}")
  | other => (.cannotCheck, s!"unknown hazardcheck certificate kind '{other}'")

/-! ## overflowcheck -/

def ovfNatArr? (j : Json) (k : String) (d : Array Nat) : Except String (Array Nat) :=
  match jGet? j k with
  | none | some .null => .ok d
  | some (.arr a) =>
    if a.size != 3 then .error s!"overflowcheck field '{k}' must have length 3, got {a.size}"
    else do
      let xs ← a.toList.mapM fun x =>
        match asNat? x with
        | some n => .ok n
        | none => .error s!"overflowcheck field '{k}' contains non-natural element"
      .ok xs.toArray
  | some _ => .error s!"overflowcheck field '{k}' must be a 3-element array"

private def ovfComplete (w : Std.HashMap String Int) : Std.HashMap String Int := Id.run do
  let mut w := w
  for ax in AIRLean.Overflow.axes do
    let g (k : String) := w.get? s!"{k}.{ax}"
    let tptg := (g "tptg").getD 1; let tid? := g "tid"
    let lid := (g "lid").getD ((tid?.map (· % tptg)).getD 0)
    let tgid := (g "tgid").getD ((tid?.map (· / tptg)).getD 0)
    let tid := tid?.getD (tgid * tptg + lid)
    for (k, v) in [("tptg", tptg), ("lid", lid), ("tgid", tgid), ("tid", tid),
                   ("tgpg", (g "tgpg").getD (tgid + 1)), ("tpg", (g "tpg").getD (tid + 1))] do
      if !(w.contains s!"{k}.{ax}") then w := w.insert s!"{k}.{ax}" v
  return w

private def ovfPicker (l : AIRLean.Overflow.Lowered) (w : Std.HashMap String Int) : Nat → Int := Id.run do
  let mut m : Std.HashMap Nat Int := {}
  for b in l.prog.blocks do
    for i in b.ins do
      if let .havoc d lo hi := i then m := m.insert d (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo)
  for (r, k) in l.keyOf do if let some v := w.get? k then m := m.insert r v
  return fun r => m.getD r 0

private def ovfCorners (tptg tgpg : Array Nat) : List (Std.HashMap String Int) := Id.run do
  let mut out : List (Std.HashMap String Int) := [{}]
  for ax in [0:3] do
    let a := AIRLean.Overflow.axes[ax]!
    let gs := [0, (tgpg.getD ax 1 : Int) - 1].eraseDups
    let ls := [0, (tptg.getD ax 1 : Int) - 1].eraseDups
    out := out.flatMap fun m => gs.flatMap fun g => ls.map fun l => (m.insert s!"tgid.{a}" g).insert s!"lid.{a}" l
  return out

def ovfEvalWitnessesWithLine (l : AIRLean.Overflow.Lowered) (r : AIRLean.Overflow.Result)
    (data : Nat → Bool) (recorded : Bool) (cap : Int) (fuel : Nat) (wantLine : Option Nat)
    (witnesses : List (Std.HashMap String Int)) : Bool × Bool × Option Nat :=
  let accSlices := AIRLean.Overflow.accSliceRegs l
  witnesses.foldl (fun (acc : Bool × Bool × Option Nat) w =>
    let (found, _) := AIRLean.Overflow.runGuarded l.prog (ovfPicker l w) data
      l.demandedGuards accSlices fuel l.prog.init (Array.replicate l.prog.nregs false) #[]
    found.foldl (fun (wr, dw, dl) gf =>
      let fnd := gf.finding
      match r.accs.find? (·.info.id == fnd.id) with
      | some v =>
        if wantLine.isNone || wantLine == some v.info.line then
          let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd gf.demandedReasons
          (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
        else (wr, dw, dl)
      | none => (wr, dw, dl)) acc) (false, false, none)

def evalOverflowPure (airBytes : ByteArray) (cert finding payload : Json) : Outcome × Option Nat :=
  match jGet? cert "air_sha256" with
  | some (.str want) =>
    if Sha256.hex (Sha256.hash airBytes) != want then ((.cannotCheck, "the AIR differs from the certificate's"), none)
    else
      let kname := strOf payload "kernel"; let fk := strOf finding "kernel"
      if kname.isEmpty then ((.cannotCheck, "overflowcheck certificate missing payload.kernel"), none)
      else if !fk.isEmpty && fk != kname then
        ((.cannotCheck, s!"overflowcheck certificate finding.kernel '{fk}' differs from payload.kernel '{kname}'"), none)
      else match AIRLean.IR.Parse.parseModule airBytes with
      | .error e => ((.cannotCheck, s!"AIR parse error at line {e.line}: {e.msg}"), none)
      | .ok mod =>
        let recorded := boolOf payload "recorded" false
        let recv := (jArr payload "rec").foldl (init := ({} : Std.HashMap (Nat × Nat × Nat) Int)) fun m r =>
          match (r.getArrVal? 0).toOption.bind asNat?, (r.getArrVal? 1).toOption.bind asNat?,
                (r.getArrVal? 2).toOption.bind asNat?, (r.getArrVal? 3).toOption.bind asInt? with
          | some p, some o, some b, some v => m.insert (p, o, b) v | _, _, _, _ => m
        let fc := (jArr payload "fc").foldl (init := ({} : Std.HashMap String (Option Int))) fun m r =>
          ((r.getArrVal? 0).toOption.bind asStr?).elim m fun g => m.insert g ((r.getArrVal? 1).toOption.bind asInt?)
        match (do
            let tptg ← ovfNatArr? payload "tptg" #[1, 1, 1]
            let tgpg ← ovfNatArr? payload "tgpg" #[1, 1, 1]
            let tpg ← ovfNatArr? payload "tpg" #[1, 1, 1]
            pure (tptg, tgpg, tpg) : Except String _) with
        | .error e => ((.cannotCheck, e), none)
        | .ok (tptg, tgpg, tpg) =>
          let ctx : AIRLean.Overflow.Ctx := { recorded, recv, fc, tptg, tgpg, tpg }
          let mod := AIRLean.Overflow.inlineCalls mod kname
          match AIRLean.Overflow.lowerKernel mod kname ctx with
          | .error e => ((.cannotCheck, s!"overflowcheck lowering failed: {e}"), none)
          | .ok l =>
            let dataArr := l.data.foldl (fun (a : Array Bool) d => a.setIfInBounds d true) (Array.replicate l.prog.nregs false)
            let witnesses : List (Std.HashMap String Int) :=
              if recorded then ovfCorners tptg tgpg
              else
                let ws := jArr payload "witness"
                if !ws.isEmpty then ws.map fun w => ovfComplete ((jObjEntries w).foldl
                  (fun (m : Std.HashMap String Int) (k, v) => (asInt? v).elim m (m.insert k)) {})
                else [{}]
            let cap : Int := min (jInt payload "cap" (2 ^ 36)) (2 ^ 36)
            let (wrapped, defWrap, defLine) := ovfEvalWitnessesWithLine l (AIRLean.Overflow.verdicts l)
              (fun d => dataArr.getD d false) recorded cap
              (jInt payload "fuel" 300000).toNat (jNat? finding "line") witnesses
            if defWrap then ((.verified, "overflowcheck confirmed DEFINITE 32-bit index overflow"), defLine)
            else if !recorded && wrapped then ((.verified, "overflowcheck confirmed 32-bit index overflow witness"), none)
            else ((.refuted, "overflowcheck did not observe a matching 32-bit index overflow"), none)
  | _ => ((.cannotCheck, "overflowcheck certificate missing air_sha256"), none)

def checkOverflowPure (airBytes : ByteArray) (cert finding payload : Json) : Outcome :=
  (evalOverflowPure airBytes cert finding payload).1

private def loadAirBytes (cert payload : Json) : IO (Except String ByteArray) :=
  match jStr? payload "text", jStr? cert "air_path" with
  | some t, _ => pure (.ok t.toUTF8)
  | _, some p => readAirFile p
  | _, _ => pure (.error "overflowcheck certificate has neither air_path nor payload.text")

/-! ## Seal-bound decider certificate checks (`checkWithSeal`) -/

private def validationKernel (msg : String) : String :=
  let pfx := "Compute Function("
  if !msg.startsWith pfx then "<command buffer>"
  else match ((msg.drop pfx.length).toString).splitOn ")" with
    | k :: tail :: _ => if !k.isEmpty && tail.startsWith ":" then k else "<command buffer>"
    | _ => "<command buffer>"

def checkWithSealGuard (label : String) (finding : Json)
    (expSrc? : Option String) (expKind : String) (expTier? : Option String)
    (reqK : String := "") (checkKernel : Bool := false)
    (run : Unit → Outcome) (mkSeal : Unit → AIRLean.Verdict.Seal.Record) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"; let kind := strOf finding "kind"
  let tier := strOf finding "tier"; let fKern := strOf finding "kernel"
  if expSrc?.any (fun s => !src.isEmpty && src != s) then
    ((.cannotCheck, s!"{label} certificate has incompatible finding.source '{src}'"), none)
  else if !kind.isEmpty && kind != expKind then
    ((.cannotCheck, s!"{label} certificate has incompatible finding.kind '{kind}'"), none)
  else if expTier?.any (fun t => tier != t) then
    ((.cannotCheck, s!"{label} certificate tier must be {expTier?.getD ""}, not '{tier}'"), none)
  else if checkKernel && !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
    ((.cannotCheck, s!"{label} certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
  else
    let res := run ()
    (res, if res.1 == .verified then some (mkSeal ()) else none)

def fuzzReqKernel (payload : Json) : String :=
  match jGet? payload "request" with
  | some (.str req) =>
    let kv := (AIRLean.Fuzz.parseReq req).kv
    kv.getD "kernel" (kv.getD "op" "")
  | _ => ""

def checkFuzzWithSeal (finding payload : Json) : Outcome × Option AIRLean.Verdict.Seal.Record :=
  if jsonAppleCode (jGet finding "details") || jsonAppleCode payload then
    ((.refuted, "fuzzcheck Apple code is capped at SUSPECT"), none)
  else
    let reqKern := match jGet? payload "request" with
      | some (.str req) => (AIRLean.Fuzz.parseReq req).kv.getD "kernel" ""
      | _ => ""
    let sealKern := fuzzReqKernel payload
    checkWithSealGuard "fuzzcheck" finding (some "fuzz") "numeric" (some AIRLean.Verdict.Seal.CONFIRMED)
      (reqK := reqKern) (checkKernel := true)
      (run := fun () => checkFuzz payload)
      (mkSeal := fun () => {
        decider := "fuzzcheck", source := "fuzz", kind := "numeric",
        tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := sealKern, rule := "fuzz"
      })

private def observedSealPair (req : Json) (p reqK : String) : String × String :=
  if p == "non-interference" then ("non-interference", "outside-view-read")
  else if p == "layout-replay" then ("layout-replay", "layout-mismatch")
  else if p == "fuzz" && !reqK.isEmpty then ("op-cpu-check", "numeric")
  else if p == "fuzz" then ("observed", "fuzz")
  else let rk := strOf req "kind"; ("observed", if rk.isEmpty then p else rk)

def checkObservedWithSeal (finding payload : Json) : Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"; let kind := strOf finding "kind"
  let tier := strOf finding "tier"; let fKern := strOf finding "kernel"
  let op := (jStr? payload "op").getD "observed"
  let req := (jGet? payload "request").getD payload
  let defSeal (label kind reqK : String) :=
    if !fKern.isEmpty && reqK.isEmpty then
      ((.cannotCheck, s!"{label} certificate missing request.kernel for finding.kernel '{fKern}'"), none)
    else
      checkWithSealGuard label finding (some label) kind (some AIRLean.Verdict.Seal.DEFINITE) reqK true
        (fun () => checkObserved finding payload)
        (fun () => { decider := "verdictcheck", source := label, kind, tier := AIRLean.Verdict.Seal.DEFINITE, kernel := reqK })
  match op with
  | "observed" =>
    if tier != AIRLean.Verdict.Seal.CONFIRMED then
      ((.cannotCheck, s!"observed certificate tier must be confirmed, not '{tier}'"), none)
    else
      let reqK := strOf req "kernel"
      let p := strOf req "path"; let sp := observedSealPair req p reqK
      if !src.isEmpty && src != sp.1 then
        ((.cannotCheck, s!"observed certificate has incompatible finding.source '{src}' for path '{p}' (expected '{sp.1}')"), none)
      else if !AIRLean.Verdict.Seal.kernelOptional sp.1 && !fKern.isEmpty && reqK.isEmpty then
        ((.cannotCheck, s!"observed certificate for '{sp.1}' missing request.kernel for finding.kernel '{fKern}'"), none)
      else if !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
        ((.cannotCheck, s!"observed certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
      else if !kind.isEmpty && kind != sp.2 then
        ((.cannotCheck, s!"observed certificate finding.kind '{kind}' does not match path '{p}'"), none)
      else
        let res := checkObserved finding payload
        (res, if res.1 == .verified then some {
          decider := "verdictcheck", source := sp.1, kind := sp.2,
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := reqK,
          rule := if sp.1 == "op-cpu-check" then "fuzz" else ""
        } else none)
  | "build-fail" =>
    defSeal "build-fail" "kernel-build-failed" (let k := strOf req "kernel"; if k.isEmpty then strOf req "name" else k)
  | "kernel-identity" => defSeal "kernel-identity" "kernel-identity-mismatch" (strOf req "kernel")
  | "guard" => (checkObserved finding payload, none)
  | other => ((.cannotCheck, s!"unsupported observed certificate op '{other}'"), none)

def checkApiPureWithSeal (finding : Json) (table : Json) (trusted : Bool) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"; let kind := strOf finding "kind"
  let tier := strOf finding "tier"; let fKern := strOf finding "kernel"
  if tier != AIRLean.Verdict.Seal.DEFINITE then
    ((.cannotCheck, s!"apicheck certificate tier must be definite, not '{tier}'"), none)
  else if jsonAppleCode (jGet finding "details") || jsonAppleCode table then
    ((.refuted, "apicheck Apple code is capped at SUSPECT"), none)
  else match src with
  | "api-lifetime" =>
    checkWithSealGuard "api-lifetime" finding none "use-after-free" none
      (run := fun () => checkApiPure src "use-after-free" table trusted)
      (mkSeal := fun () => { decider := "apicheck", source := "api-lifetime", kind := "use-after-free", tier := AIRLean.Verdict.Seal.DEFINITE })
  | "api-concurrent" =>
    checkWithSealGuard "api-concurrent" finding none "api-concurrent-use" none
      (run := fun () => checkApiPure src "api-concurrent-use" table trusted)
      (mkSeal := fun () => { decider := "apicheck", source := "api-concurrent", kind := "api-concurrent-use", tier := AIRLean.Verdict.Seal.DEFINITE })
  | "api-validation" =>
    match (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | .error e => ((.cannotCheck, s!"malformed apicheck validation table: {e}"), none)
    | .ok msgs =>
      let rows := AIRLean.ApiRules.validationRows msgs
      let matching := rows.filter fun (idx, k) =>
        let vk := validationKernel (msgs.getD idx "")
        k == kind && (fKern.isEmpty || vk.isEmpty || vk == fKern)
      match matching with
      | (idx, k) :: _ =>
        ((.verified, s!"apicheck confirmed DEFINITE {k}"),
         some { decider := "apicheck", source := "api-validation", kind := k,
                tier := AIRLean.Verdict.Seal.DEFINITE, kernel := validationKernel (msgs.getD idx "") })
      | [] =>
        if rows.any (·.2 == kind) then
          ((.cannotCheck, s!"apicheck validation message kernel does not match finding.kernel '{fKern}'"), none)
        else ((.refuted, s!"apicheck found no validation message matching {kind}"), none)
  | other => ((.cannotCheck, s!"unknown apicheck source '{other}'"), none)

private def checkApiWithSeal (finding payload : Json) (recArg : Option String) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  match ← loadApiTable payload recArg with
  | .error e => return ((.cannotCheck, e), none)
  | .ok (table, trusted) => return checkApiPureWithSeal finding table trusted

def hzSealSpec : String → Option (String × String × String × String)
  | "unwritten" => some ("hazardcheck unwritten", "hazard-unwritten", "unwritten-read", AIRLean.Verdict.Seal.DEFINITE)
  | "gpu_error" => some ("hazardcheck gpu_error", "hazard-gpu-error", "gpu-error", AIRLean.Verdict.Seal.CONFIRMED)
  | "host" => some ("hazardcheck host", "hazard-host", "host-race", AIRLean.Verdict.Seal.DEFINITE)
  | _ => none

def checkHazardWithSeal (finding payload : Json) : Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"; let kind := strOf finding "kind"; let tier := strOf finding "tier"
  let mode := hzMode finding payload
  if !hzSourceOk src mode then
    ((.cannotCheck, s!"hazardcheck certificate source '{src}' does not match kind '{mode}'"), none)
  else if jsonAppleCode (jGet finding "details") || jsonAppleCode payload then
    ((.refuted, "hazardcheck Apple code is capped at SUSPECT"), none)
  else match mode with
  | "launch" =>
    checkWithSealGuard "hazardcheck launch" finding none "launch-limit" (some AIRLean.Verdict.Seal.DEFINITE)
      (run := fun () => checkHazard finding payload)
      (mkSeal := fun () =>
        let rule := match parseHzLaunch payload false with
          | .ok l => if l.threadsTier == .definite then "launch-threads" else "launch-tg-memory"
          | .error _ => "launch-threads"
        { decider := "hazardcheck", source := "hazard-launch", kind := "launch-limit",
          tier := AIRLean.Verdict.Seal.DEFINITE, rule })
  | "race" =>
    if !kind.isEmpty && kind != "dispatch-race" then
      ((.cannotCheck, s!"hazardcheck race certificate has incompatible finding.kind '{kind}'"), none)
    else
      let res := checkHazard finding payload
      if res.1 != .verified then (res, none)
      else
        let isConf := res.2 == "hazardcheck confirmed CONFIRMED dispatch-race"
        let sealTier := if isConf then AIRLean.Verdict.Seal.CONFIRMED else AIRLean.Verdict.Seal.DEFINITE
        if tier != sealTier then
          ((.refuted, if isConf then "hazardcheck evaluated race to CONFIRMED, not DEFINITE"
            else "hazardcheck evaluated race to DEFINITE, not CONFIRMED"), none)
        else
          let hasRaw : Bool :=
            match (do
              let (tr, _) ← parseHzTrace (payload.getObjValD "trace")
              let r := payload.getObjValD "row"
              let na ← natAt r 0; let nb ← natAt r 1; let uid ← natAt r 2
              let ws ← (← (← r.getArrVal? 3).getArr?).toList.mapM parseHzByte
              let some a := tr.ops.find? (·.n == na) | throw s!"op {na} not in trace"
              let some b := tr.ops.find? (·.n == nb) | throw s!"op {nb} not in trace"
              let rel := AIRLean.HazardRules.relation tr a b uid
              pure (AIRLean.HazardRules.measured rel .raw && ws.any fun b => b.backs == some .raw)
              : Except String Bool) with
            | .ok b => b
            | .error _ => false
          (res, some { decider := "hazardcheck", source := "hazard", kind := "dispatch-race",
                       tier := sealTier, rule := if hasRaw then "dispatch-race" else "dispatch-race-war-waw" })
  | other =>
    match hzSealSpec other with
    | some (label, sSrc, sKind, sTier) =>
      checkWithSealGuard label finding none sKind (some sTier)
        (run := fun () => checkHazard finding payload)
        (mkSeal := fun () => { decider := "hazardcheck", source := sSrc, kind := sKind, tier := sTier, rule := sKind })
    | none => ((.cannotCheck, s!"unknown hazardcheck certificate kind '{other}'"), none)

def checkOverflowPureWithSeal (airBytes : ByteArray) (cert finding payload : Json) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"; let kind := strOf finding "kind"; let tier := strOf finding "tier"
  if !src.isEmpty && src != "overflow" then
    ((.cannotCheck, s!"overflowcheck certificate has incompatible finding.source '{src}'"), none)
  else if !kind.isEmpty && kind != "integer-overflow" && kind != "index-overflow" then
    ((.cannotCheck, s!"overflowcheck certificate has incompatible finding.kind '{kind}'"), none)
  else if tier != AIRLean.Verdict.Seal.DEFINITE then
    ((.cannotCheck, s!"overflowcheck certificate tier must be definite, not '{tier}'"), none)
  else if jsonAppleCode (jGet finding "details") || jsonAppleCode payload || jsonAppleCode cert then
    ((.refuted, "overflowcheck Apple code is capped at SUSPECT"), none)
  else if !boolOf payload "recorded" false then
    ((.cannotCheck, "overflowcheck certificate for DEFINITE tier requires payload.recorded = true"), none)
  else
    let (res, defLine) := evalOverflowPure airBytes cert finding payload
    if res.1 != .verified then (res, none)
    else (res, some {
      decider := "overflowcheck", source := "overflow",
      kind := if kind == "index-overflow" then "index-overflow" else "integer-overflow",
      tier := AIRLean.Verdict.Seal.DEFINITE, kernel := strOf payload "kernel", line := defLine
    })

private def checkOverflowWithSeal (cert finding payload : Json) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  match ← loadAirBytes cert payload with
  | .error e => return ((.cannotCheck, e), none)
  | .ok airBytes => return checkOverflowPureWithSeal airBytes cert finding payload

def checkWithSeal (cert : Json) (recArg : Option String) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  let decider := strOf cert "decider"
  let finding := jGet cert "finding"; let payload := jGet cert "payload"
  if !tierAllowed finding then return ((.cannotCheck, "only DEFINITE and CONFIRMED findings are certified"), none)
  match decider with
  | "fuzzcheck" => pure (checkFuzzWithSeal finding payload)
  | "observed" => pure (checkObservedWithSeal finding payload)
  | "apicheck" => checkApiWithSeal finding payload recArg
  | "hazardcheck" => pure (checkHazardWithSeal finding payload)
  | "overflowcheck" => checkOverflowWithSeal cert finding payload
  | other => pure ((.cannotCheck, s!"unknown certificate decider '{other}'"), none)

def check (cert : Json) (recArg : Option String) : IO Outcome := (·.1) <$> checkWithSeal cert recArg

end AIRLean.Rec.DeciderCert
