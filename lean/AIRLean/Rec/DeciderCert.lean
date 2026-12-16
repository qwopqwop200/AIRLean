import Lean.Data.Json
import AIRLean.Rec.Sha256
import AIRLean.Rec.Api
import AIRLean.ApiRulesCheck
import AIRLean.Fuzz.More
import AIRLean.Verdict.Observed
import AIRLean.Verdict.BuildFail
import AIRLean.Verdict.KernelIdentity
import AIRLean.Verdict.Guards
import AIRLean.HazardRules
import AIRLean.CmdOrderFastComplete
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.RunNI

/-!
# Verification of decider certificates (`#74 D4`)

Extends `airlean-check` (`AIRLean.Rec.Cert`) so every Lean decider — `fuzzcheck`, `observed`
(`verdictcheck` observation/build-fail/kernel-identity/guard rules), `apicheck`, `hazardcheck`,
and `overflowcheck` — can emit a version-2 `airlean-witness` certificate and be independently
re-verified inside Lean with `airlean verify`.
-/

namespace AIRLean.Rec.DeciderCert
open Lean AIRLean.Rec

inductive Status where
  | verified | refuted | cannotCheck
  deriving BEq, DecidableEq

abbrev Outcome := Status × String

private def get? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok v => some v | .error _ => none

private def strOf (j : Json) (k : String) : String :=
  match get? j k with | some (.str s) => s | _ => ""

private def intOf : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

private def natOf (j : Json) : Option Nat :=
  (intOf j).bind fun i => if i ≥ 0 then some i.toNat else none

private def boolOf (j : Json) (k : String) (d : Bool := false) : Bool :=
  match get? j k with | some (.bool b) => b | _ => d

/-! ## Pure verdict helpers & contract theorems -/

/-- Verdict of a `fuzzcheck` answer line (`id verdict ...`). -/
def fuzzVerdict (ans : String) : Status :=
  match ans.splitOn " " with
  | _ :: "confirmed" :: _ => .verified
  | _ :: "within" :: _ => .refuted
  | _ => .cannotCheck

theorem fuzzVerdict_verified_iff (ans : String) :
    fuzzVerdict ans = .verified ↔ ∃ id rest, ans.splitOn " " = id :: "confirmed" :: rest := by
  unfold fuzzVerdict
  constructor
  · intro h
    cases hs : ans.splitOn " " with
    | nil => rw [hs] at h; cases h
    | cons id tl =>
      cases tl with
      | nil => rw [hs] at h; cases h
      | cons v rest =>
        rw [hs] at h
        by_cases hv : v = "confirmed"
        · subst hv; exact ⟨id, rest, rfl⟩
        · by_cases hw : v = "within"
          · subst hw; simp at h
          · simp [hv, hw] at h
  · rintro ⟨id, rest, h⟩
    simp [h]

/-- Verdict of an `Observed.missing` result list. -/
def observedVerdict (miss : List String) : Status :=
  if miss.isEmpty then .verified else .refuted

theorem observedVerdict_verified_iff (miss : List String) :
    observedVerdict miss = .verified ↔ miss = [] := by
  unfold observedVerdict
  cases miss <;> simp

/-! ## fuzzcheck -/

def checkFuzz (payload : Json) : Outcome :=
  match get? payload "request" with
  | some (.str req) =>
    let ans := AIRLean.Fuzz.answerAll req
    match fuzzVerdict ans with
    | .verified => (.verified, s!"fuzzcheck confirmed ({ans})")
    | .refuted => (.refuted, s!"fuzzcheck did not confirm ({ans})")
    | .cannotCheck => (.cannotCheck, s!"fuzzcheck could not decide ({ans})")
  | _ => (.cannotCheck, "fuzzcheck certificate missing payload.request")

/-! ## observed / verdictcheck -/

def checkObserved (finding payload : Json) : Outcome :=
  let op := match get? payload "op" with
    | some (.str s) => s
    | _ => "observed"
  let req := (get? payload "request").getD payload
  match op with
  | "observed" =>
    match get? req "path" with
    | some (.str p) =>
      match AIRLean.Verdict.Observed.missing p req with
      | some miss =>
        match observedVerdict miss with
        | .verified => (.verified, s!"observed rule '{p}' holds (all conditions satisfied)")
        | .refuted => (.refuted, s!"observed rule '{p}' failed: {", ".intercalate miss}")
        | .cannotCheck => (.cannotCheck, s!"observed rule '{p}' could not be checked")
      | none => (.cannotCheck, s!"unknown observed path '{p}'")
    | _ => (.cannotCheck, "observed certificate missing payload.request.path")
  | "build-fail" =>
    let ans := AIRLean.Verdict.BuildFail.answer req
    let tier := strOf ans "tier"
    let why := strOf ans "why"
    if tier == "definite" then (.verified, s!"build-fail confirmed DEFINITE ({why})")
    else (.refuted, s!"build-fail evaluated to {tier} ({why})")
  | "kernel-identity" =>
    let ans := AIRLean.Verdict.KernelIdentity.answer req
    let tier := strOf ans "tier"
    let why := strOf ans "why"
    if tier == "definite" then (.verified, s!"kernel-identity confirmed DEFINITE ({why})")
    else (.refuted, s!"kernel-identity evaluated to {tier} ({why})")
  | "guard" =>
    let fJson := (get? payload "finding").getD finding
    match AIRLean.Verdict.Finding.ofJson fJson with
    | .error e => (.cannotCheck, s!"malformed finding for guard check: {e}")
    | .ok f =>
      match AIRLean.Verdict.violation f with
      | none => (.verified, "verdictcheck tier guard passed")
      | some why => (.refuted, s!"verdictcheck tier guard failed: {why}")
  | other => (.cannotCheck, s!"unsupported observed certificate op '{other}'")

/-! ## apicheck -/

private def apiRows (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with
  | .null => pure []
  | v => return (← v.getArr?).toList

private def apiHowOf : String → AIRLean.ApiRules.How
  | "free" => .free | "volatile" => .volatile | "empty" => .empty | _ => .other

private def parseApiTrace (j : Json) : Except String AIRLean.ApiRules.Trace := do
  let cbs ← (← apiRows j "cbs").mapM fun r => do
    pure (← natAt r 0, ⟨← natAt r 1, ← boolAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5,
      ← optAt r 6, ← boolAt r 7⟩)
  let releases ← (← apiRows j "releases").mapM fun r => do
    let ps ← (← (← r.getArrVal? 3).getArr?).toList.mapM fun p => do
      pure ⟨← natAt p 0, ← (← p.getArrVal? 1).getInt?, ← boolAt p 2, ← boolAt p 3⟩
    pure ⟨← natAt r 0, ← natAt r 1, apiHowOf (← (← r.getArrVal? 2).getStr?), ps⟩
  return { cbs, releases }

def checkApi (finding payload : Json) (recArg : Option String) : IO Outcome := do
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let (table, trusted) ← match get? payload "events" with
    | some ev =>
      match (do
          let recPath := recArg.getD (← (← ev.getArrVal? 0).getStr?)
          let pid ← natAt ev 1
          let epoch ← natAt ev 2
          let quiet ← (← apiRows payload "quiet").mapM Json.getNat?
          let uses ← (← apiRows payload "uses").mapM fun r => do pure (← natAt r 0, ← natAt r 1)
          pure (recPath, pid, epoch, quiet, uses) : Except String _) with
      | .error e => return (.cannotCheck, s!"malformed apicheck events: {e}")
      | .ok (recPath, pid, epoch, quiet, uses) =>
        if !(← System.FilePath.pathExists recPath) then
          return (.cannotCheck, s!"recording not found: {recPath}")
        let ims ← AIRLean.Rec.readImages recPath (← IO.mkRef #[])
        let some (_, im) := ims.find? (·.1 == (pid, epoch))
          | return (.cannotCheck, s!"no events for process {pid} epoch {epoch}")
        match AIRLean.Rec.apiTable s!"{recPath}.events.jsonl" im.acc im.validation
            (Std.HashSet.ofList quiet) (Std.HashSet.ofList uses) with
        | .error e => return (.cannotCheck, s!"cannot build apiTable: {e}")
        | .ok tb => pure (payload.mergeObj tb, im.acc.cbsUnique)
    | none => pure (payload, true)
  match src with
  | "api-lifetime" =>
    if !trusted then
      return (.refuted, "apicheck trace is not trusted (repeated command buffer ids)")
    match parseApiTrace table with
    | .error e => return (.cannotCheck, s!"malformed apicheck table: {e}")
    | .ok tr =>
      let hits := (AIRLean.ApiRules.uafRows tr).filter fun (_, _, v, _) => v == .definite
      if !hits.isEmpty then return (.verified, "apicheck confirmed DEFINITE use-after-free")
      else return (.refuted, "apicheck found no DEFINITE use-after-free in table")
  | "api-concurrent" =>
    match (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) with
    | .error e => return (.cannotCheck, s!"malformed apicheck concurrent table: {e}")
    | .ok tiers =>
      if tiers.any (· == .definite) then
        return (.verified, "apicheck confirmed DEFINITE concurrent encoder use")
      else return (.refuted, "apicheck found no DEFINITE concurrent encoder use")
  | "api-validation" =>
    match (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | .error e => return (.cannotCheck, s!"malformed apicheck validation table: {e}")
    | .ok msgs =>
      let rows := AIRLean.ApiRules.validationRows msgs
      if rows.any (fun (_, k) => k == kind) then
        return (.verified, s!"apicheck confirmed DEFINITE {kind}")
      else return (.refuted, s!"apicheck found no validation message matching {kind}")
  | other => return (.cannotCheck, s!"unknown apicheck source '{other}'")

/-! ## hazardcheck -/

private def hzArr (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjValD k with
  | .null => pure #[]
  | v => v.getArr?

private def hzRows {β : Type} (j : Json) (k : String) (f : Json → Except String β) :
    Except String (List β) := do
  (← hzArr j k).toList.mapM f

private def hzNatsAt (r : Json) (i : Nat) : Except String (List Nat) := do
  (← (← r.getArrVal? i).getArr?).toList.mapM Json.getNat?

private def parseHzTrace (j : Json) :
    Except String (AIRLean.CmdOrder.Trace × (AIRLean.CmdOrder.Op → Nat → Bool)) := do
  let untr : Std.HashSet Nat :=
    Std.HashSet.ofList ((← hzArr j "untracked").toList.filterMap (·.getNat?.toOption))
  let mwl : Std.HashSet (Nat × Nat) :=
    Std.HashSet.ofList (← hzRows j "may_write" fun r => do pure (← natAt r 0, ← natAt r 1))
  let evc (r : Json) : Except String AIRLean.CmdOrder.EvCmd := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let qevc (r : Json) : Except String AIRLean.CmdOrder.QEvCmd := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let hev (r : Json) : Except String AIRLean.CmdOrder.HostEv := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let fev (r : Json) : Except String AIRLean.CmdOrder.FenceEv := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let boolD (r : Json) (i : Nat) : Except String Bool :=
    match r.getArrVal? i with | .ok v => v.getBool? | .error _ => pure false
  let t : AIRLean.CmdOrder.Trace := {
    cbs := ← hzRows j "cbs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← hzRows j "encs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← hzRows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← hzNatsAt r 3⟩
    barriers := ← hzRows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← hzNatsAt r 3⟩
    untracked := fun u => untr.contains u
    fenceUpd := ← hzRows j "fence_updates" fev
    fenceWait := ← hzRows j "fence_waits" fev
    signals := ← hzRows j "signals" evc
    waits := ← hzRows j "waits" evc
    hostEv := ← hzRows j "host_events" hev
    hostSig := ← hzRows j "host_signals" hev
    mlx := ← hzRows j "mlx" fun r => do pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3⟩
    calls := ← match j.getObjValD "icb_calls" with
      | .null => pure []
      | _ => hzRows j "icb_calls" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
    qBarriers := ← match j.getObjValD "q_barriers" with
      | .null => pure []
      | _ => hzRows j "q_barriers" fun r => do
          pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← boolAt r 3, ← natAt r 4, ← natAt r 5, ← natAt r 6⟩
    qSignals := ← match j.getObjValD "q_signals" with
      | .null => pure []
      | _ => hzRows j "q_signals" qevc
    qWaits := ← match j.getObjValD "q_waits" with
      | .null => pure []
      | _ => hzRows j "q_waits" qevc }
  return (t, fun o u => mwl.contains (o.n, u))

private def parseHzCtx (j : Json) : Except String AIRLean.HazardRules.Ctx := do
  match j.getObjValD "ctx" with
  | .null => pure { blits := [], icb := [], mtl4 := false, efault := false, opaquePass := false }
  | c =>
    let nats (k : String) : Except String (List Nat) := do
      (← hzArr c k).toList.mapM Json.getNat?
    pure { blits := ← nats "blits", icb := ← nats "icb",
           mtl4 := boolOf c "mtl4", efault := boolOf c "efault", opaquePass := boolOf c "opaque" }

private def parseHzByte (b : Json) : Except String AIRLean.HazardRules.Byte := do
  pure { ar := ← natAt b 0, aw := ← natAt b 1, ax := ← natAt b 2,
         br := ← natAt b 3, bw := ← natAt b 4, bx := ← natAt b 5,
         ac := ← boolAt b 6, bc := ← boolAt b 7,
         faD := ← natAt b 8, faS := ← natAt b 9,
         fbD := ← natAt b 10, fbS := ← natAt b 11,
         aiD := ← natAt b 12, aiV := ← natAt b 13,
         biD := ← natAt b 14, biV := ← natAt b 15 }

def checkHazard (finding payload : Json) : Outcome :=
  let src := strOf finding "source"
  let mode := match get? payload "kind" with
    | some (.str s) => s
    | _ =>
      match src with
      | "hazard-launch" => "launch"
      | "hazard-gpu-error" => "gpu_error"
      | "hazard-host" => "host"
      | "hazard-unwritten" => "unwritten"
      | _ => "race"
  match mode with
  | "launch" =>
    match (do
        let r ← (payload.getObjValD "row").getArr?
        let tpt ← (← r[0]!.getArr?).toList.mapM Json.getNat?
        let maxTotal ← r[1]!.getNat?
        let grid ← r[2]!.getBool?
        let stat ← r[3]!.getNat?
        let dyn ← match r[4]! with | .null => pure none | v => some <$> v.getNat?
        pure ({ tpt, maxTotal, grid, static := stat, dynamic := dyn } : AIRLean.HazardRules.Launch)
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck launch payload: {e}")
    | .ok l =>
      if l.threadsTier == .definite || l.tgTier == .definite then
        (.verified, "hazardcheck confirmed DEFINITE launch-limit")
      else (.refuted, "hazardcheck did not confirm DEFINITE launch-limit")
  | "unwritten" =>
    match (do
        let r := payload.getObjValD "row"
        let sees ← match ← r.getArrVal? 1 with | .null => pure none | v => some <$> v.getBool?
        pure ({ hold := ← boolAt r 0, sees, generated := ← boolAt r 2,
                saturated := ← boolAt r 3, readerWrites := ← boolAt r 4,
                clean := ← boolAt r 5 } : AIRLean.HazardRules.Unwritten)
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck unwritten payload: {e}")
    | .ok u =>
      if AIRLean.HazardRules.unwrittenTier u == .definite then
        (.verified, "hazardcheck confirmed DEFINITE unwritten-read")
      else (.refuted, "hazardcheck did not confirm DEFINITE unwritten-read")
  | "gpu_error" =>
    match (do
        let (tr, _) ← parseHzTrace (payload.getObjValD "trace")
        let r := payload.getObjValD "row"
        let cb ← natAt r 0
        let code ← optAt r 1
        let dom ← boolAt r 2
        pure (AIRLean.HazardRules.gpuErrorTier tr { cb, code, domainOk := dom })
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck gpu_error payload: {e}")
    | .ok .confirmed => (.verified, "hazardcheck confirmed CONFIRMED gpu-error")
    | .ok _ => (.refuted, "hazardcheck did not confirm CONFIRMED gpu-error")
  | "race" =>
    match (do
        let (tr, mw) ← parseHzTrace (payload.getObjValD "trace")
        let cx ← parseHzCtx payload
        let r := payload.getObjValD "row"
        let na ← natAt r 0
        let nb ← natAt r 1
        let uid ← natAt r 2
        let ws ← (← (← r.getArrVal? 3).getArr?).toList.mapM parseHzByte
        let some a := tr.ops.find? (·.n == na) | throw s!"op {na} not in trace"
        let some b := tr.ops.find? (·.n == nb) | throw s!"op {nb} not in trace"
        let ix := AIRLean.CmdOrder.index tr
        let gt := AIRLean.CmdOrder.graph tr mw ix true
        let gf := AIRLean.CmdOrder.graph tr mw ix false
        AIRLean.HazardRules.raceTier tr ix gt gf cx ws a b uid
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck race payload: {e}")
    | .ok (_, _, .definite) => (.verified, "hazardcheck confirmed DEFINITE dispatch-race")
    | .ok (_, _, .confirmed) => (.verified, "hazardcheck confirmed CONFIRMED dispatch-race")
    | .ok (_, _, t) => (.refuted, s!"hazardcheck evaluated race to {repr t}")
  | "host" =>
    match (do
        let (tr, _) ← parseHzTrace (payload.getObjValD "trace")
        let cx ← parseHzCtx payload
        let r := payload.getObjValD "row"
        let n ← natAt r 0
        let nop ← natAt r 1
        let some op := tr.ops.find? (·.n == nop) | throw s!"op {nop} not in trace"
        let trap : AIRLean.HazardRules.Trap := {
          n, op, cb := ← natAt r 2, status := ← optAt r 3, write := ← boolAt r 4,
          dispatch := ← boolAt r 5, hit := ← natAt r 6, exactSet := ← boolAt r 7,
          complete := ← boolAt r 8, finD := ← natAt r 9, finS := ← natAt r 10,
          inD := ← natAt r 11, inV := ← natAt r 12, hostSync := ← boolAt r 13 }
        pure (AIRLean.HazardRules.hostTier tr cx trap)
        : Except String _) with
    | .error e => (.cannotCheck, s!"malformed hazardcheck host payload: {e}")
    | .ok .definite => (.verified, "hazardcheck confirmed DEFINITE host-race")
    | .ok t => (.refuted, s!"hazardcheck evaluated host-race to {repr t}")
  | other => (.cannotCheck, s!"unknown hazardcheck certificate kind '{other}'")

/-! ## overflowcheck -/

private def ovfNatArr (j : Json) (k : String) (d : Array Nat) : Array Nat :=
  let a := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[]
  if a.size == 3 then a.map fun x => (x.getNat?.toOption).getD 1 else d

private def ovfComplete (w : Std.HashMap String Int) : Std.HashMap String Int := Id.run do
  let mut w := w
  for ax in AIRLean.Overflow.axes do
    let g (k : String) := w.get? s!"{k}.{ax}"
    let tptg := (g "tptg").getD 1
    let tid? := g "tid"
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
      if let .havoc d lo hi := i then
        m := m.insert d (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo)
  for (r, k) in l.keyOf do
    if let some v := w.get? k then m := m.insert r v
  return fun r => m.getD r 0

private def ovfCorners (tptg tgpg : Array Nat) : List (Std.HashMap String Int) := Id.run do
  let mut out : List (Std.HashMap String Int) := [{}]
  for ax in [0:3] do
    let a := AIRLean.Overflow.axes[ax]!
    let gs := [0, (tgpg.getD ax 1 : Int) - 1].eraseDups
    let ls := [0, (tptg.getD ax 1 : Int) - 1].eraseDups
    out := out.flatMap fun m => gs.flatMap fun g => ls.map fun l =>
      (m.insert s!"tgid.{a}" g).insert s!"lid.{a}" l
  return out

def checkOverflow (cert finding payload : Json) : IO Outcome := do
  let airBytes? : Except String ByteArray ← match get? payload "text", get? cert "air_path" with
    | some (.str t), _ => pure (Except.ok t.toUTF8)
    | _, some (.str p) =>
      if !(← System.FilePath.pathExists p) then
        pure (Except.error s!"the AIR file is gone: {p}")
      else
        pure (Except.ok (← IO.FS.readBinFile p))
    | _, _ => pure (Except.error "overflowcheck certificate has neither air_path nor payload.text")
  let airBytes ← match airBytes? with
    | Except.ok b => pure b
    | Except.error e => return (.cannotCheck, e)
  if let some (.str want) := get? cert "air_sha256" then
    if Sha256.hex (Sha256.hash airBytes) != want then
      return (.cannotCheck, "the AIR differs from the certificate's")
  let mod ← match AIRLean.IR.Parse.parseModule airBytes with
    | .ok m => pure m
    | .error e => return (.cannotCheck, s!"AIR parse error at line {e.line}: {e.msg}")
  let kname := strOf payload "kernel"
  if kname.isEmpty then return (.cannotCheck, "overflowcheck certificate missing payload.kernel")
  let recorded := boolOf payload "recorded" false
  let mut recv : Std.HashMap (Nat × Nat × Nat) Int := {}
  for r in ((payload.getObjVal? "rec").toOption.bind (·.getArr?.toOption)).getD #[] do
    match (r.getArrVal? 0).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 1).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 2).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 3).toOption.bind (·.getInt?.toOption) with
    | some p, some o, some b, some v => recv := recv.insert (p, o, b) v
    | _, _, _, _ => pure ()
  let mut fc : Std.HashMap String (Option Int) := {}
  for r in ((payload.getObjVal? "fc").toOption.bind (·.getArr?.toOption)).getD #[] do
    if let some g := (r.getArrVal? 0).toOption.bind (·.getStr?.toOption) then
      fc := fc.insert g ((r.getArrVal? 1).toOption.bind (·.getInt?.toOption))
  let tptg := ovfNatArr payload "tptg" #[1, 1, 1]
  let tgpg := ovfNatArr payload "tgpg" #[1, 1, 1]
  let ctx : AIRLean.Overflow.Ctx :=
    { recorded, recv, fc, tptg, tgpg, tpg := ovfNatArr payload "tpg" #[1, 1, 1] }
  let cap := ((get? payload "cap").bind intOf).getD (2 ^ 36)
  let fuel := (((get? payload "fuel").bind intOf).getD 300000).toNat
  let l ← match AIRLean.Overflow.lowerKernel mod kname ctx with
    | .ok l => pure l
    | .error e => return (.cannotCheck, s!"overflowcheck lowering failed: {e}")
  let r := AIRLean.Overflow.verdicts l
  let dataArr := l.data.foldl (fun (a : Array Bool) d => a.setIfInBounds d true)
    (Array.replicate l.prog.nregs false)
  let data := fun d => dataArr.getD d false
  let witnesses : List (Std.HashMap String Int) :=
    let ws := ((payload.getObjVal? "witness").toOption.bind (·.getArr?.toOption)).getD #[]
    if !ws.isEmpty then
      ws.toList.map fun w => ovfComplete (match w.getObj? with
        | .ok kv => kv.toArray.foldl (fun (m : Std.HashMap String Int) (k, v) =>
            match v.getInt? with | .ok i => m.insert k i | .error _ => m) {}
        | .error _ => {})
    else if recorded then ovfCorners tptg tgpg
    else [{}]
  let wantLine := (get? finding "line").bind natOf
  let mut wrapped := false
  let mut defWrap := false
  for w in witnesses do
    let (found, _) := AIRLean.Overflow.run l.prog (ovfPicker l w) data fuel l.prog.init
      (Array.replicate l.prog.nregs false) #[]
    for fnd in found do
      if let some v := r.accs.find? (·.info.id == fnd.id) then
        if wantLine.isNone || wantLine == some v.info.line then
          wrapped := true
          if recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd then
            defWrap := true
  if defWrap then
    return (.verified, "overflowcheck confirmed DEFINITE 32-bit index overflow")
  else if !recorded && wrapped then
    return (.verified, "overflowcheck confirmed 32-bit index overflow witness")
  else
    return (.refuted, "overflowcheck did not observe a matching 32-bit index overflow")

/-! ## Top-level decider certificate dispatch -/

def check (cert : Json) (recArg : Option String) : IO Outcome := do
  let decider := strOf cert "decider"
  let finding := (get? cert "finding").getD .null
  let payload := (get? cert "payload").getD .null
  if let some t := get? finding "tier" then
    if t != .str "definite" && t != .str "confirmed" then
      return (.cannotCheck, "only DEFINITE and CONFIRMED findings are certified")
  match decider with
  | "fuzzcheck" => pure (checkFuzz payload)
  | "observed" => pure (checkObserved finding payload)
  | "apicheck" => checkApi finding payload recArg
  | "hazardcheck" => pure (checkHazard finding payload)
  | "overflowcheck" => checkOverflow cert finding payload
  | other => pure (.cannotCheck, s!"unknown certificate decider '{other}'")

end AIRLean.Rec.DeciderCert
