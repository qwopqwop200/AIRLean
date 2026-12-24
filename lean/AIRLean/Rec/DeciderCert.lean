import Lean.Data.Json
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
import AIRLean.Hazard.CmdOrderFastComplete
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.RunNI

/-!
# Verification of decider certificates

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

def get? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok v => some v | .error _ => none

/-- Public JSON object lookup used in `DeciderCert` specifications. -/
def field? (j : Json) (k : String) : Option Json := get? j k

def strOf (j : Json) (k : String) : String :=
  match get? j k with | some (.str s) => s | _ => ""

/-- Does `finding.tier` explicitly name `"definite"` or `"confirmed"`? Missing or non-string tiers
fail closed. -/
def tierAllowed (finding : Json) : Bool :=
  match field? finding "tier" with
  | some (.str "definite") | some (.str "confirmed") => true
  | _ => false

theorem tierAllowed_iff (finding : Json) :
    tierAllowed finding = true ↔
      field? finding "tier" = some (.str "definite") ∨
      field? finding "tier" = some (.str "confirmed") := by
  unfold tierAllowed
  split <;> simp_all

private def intOf : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

private def natOf (j : Json) : Option Nat :=
  (intOf j).bind fun i => if i ≥ 0 then some i.toNat else none

def boolOf (j : Json) (k : String) (d : Bool := false) : Bool :=
  match get? j k with | some (.bool b) => b | _ => d

private def optBool (j : Json) (k : String) : Except String Bool :=
  match get? j k with
  | none | some .null => pure false
  | some v => v.getBool?

def maxAirBytes : Nat := 256 * 1024 * 1024

/-- Read an AIR `.ll` file with a regular-file check and (under `AIRLEAN_UNTRUSTED`) a size cap. -/
def readAirFile (path : String) : IO (Except String ByteArray) := do
  let p : System.FilePath := path
  if !(← p.pathExists) then
    return .error s!"the AIR file is gone: {path}"
  let md ← try p.metadata catch e =>
    return .error s!"cannot stat AIR file {path}: {e}"
  if md.type != .file then
    return .error s!"the AIR file is not a regular file: {path}"
  let untrusted := ((← IO.getEnv "AIRLEAN_UNTRUSTED").map (!·.isEmpty)).getD false
  if untrusted && md.byteSize.toNat > maxAirBytes then
    return .error s!"the AIR file {path} has {md.byteSize.toNat} bytes, above the --untrusted cap"
  try return .ok (← IO.FS.readBinFile p)
  catch e => return .error s!"cannot read AIR file {path}: {e}"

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

theorem checkFuzz_verified {payload : Json} {msg : String}
    (h : checkFuzz payload = (.verified, msg)) :
    ∃ req id rest, field? payload "request" = some (.str req) ∧
      (AIRLean.Fuzz.answerAll req).splitOn " " = id :: "confirmed" :: rest := by
  unfold checkFuzz at h
  split at h
  · rename_i req hreq
    dsimp only at h
    cases hv : fuzzVerdict (AIRLean.Fuzz.answerAll req) with
    | verified =>
      obtain ⟨id, rest, hs⟩ := (fuzzVerdict_verified_iff _).mp hv
      exact ⟨req, id, rest, hreq, hs⟩
    | refuted => rw [hv] at h; cases h
    | cannotCheck => rw [hv] at h; cases h
  · cases h

/-! ## observed / verdictcheck -/

def checkObserved (finding payload : Json) : Outcome :=
  let src := strOf finding "source"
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
    if !src.isEmpty && src != "build-fail" then
      (.cannotCheck, s!"build-fail certificate has incompatible finding.source '{src}'")
    else
      let ans := AIRLean.Verdict.BuildFail.answer req
      let tier := strOf ans "tier"
      let why := strOf ans "why"
      if tier == "definite" then (.verified, s!"build-fail confirmed DEFINITE ({why})")
      else (.refuted, s!"build-fail evaluated to {tier} ({why})")
  | "kernel-identity" =>
    if !src.isEmpty && src != "kernel-identity" then
      (.cannotCheck, s!"kernel-identity certificate has incompatible finding.source '{src}'")
    else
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

theorem checkObserved_verified {finding payload : Json} {msg : String}
    (h : checkObserved finding payload = (.verified, msg)) :
    let req := (field? payload "request").getD payload
    (∃ p, field? req "path" = some (.str p) ∧ AIRLean.Verdict.Observed.missing p req = some []) ∨
    field? (AIRLean.Verdict.BuildFail.answer req) "tier" = some (.str "definite") ∨
    field? (AIRLean.Verdict.KernelIdentity.answer req) "tier" = some (.str "definite") ∨
    (∃ f, AIRLean.Verdict.Finding.ofJson ((field? payload "finding").getD finding) = .ok f ∧
      AIRLean.Verdict.violation f = none) := by
  unfold checkObserved at h
  dsimp only at h ⊢
  split at h
  · split at h
    · rename_i p hp
      split at h
      · rename_i miss hmiss
        cases hv : observedVerdict miss with
        | verified =>
          rw [(observedVerdict_verified_iff miss).mp hv] at hmiss
          exact .inl ⟨p, hp, hmiss⟩
        | refuted => rw [hv] at h; cases h
        | cannotCheck => rw [hv] at h; cases h
      · cases h
    · cases h
  · split at h
    · cases h
    · split at h
      · rename_i ht
        simp only [beq_iff_eq, strOf] at ht
        cases hq : get? (AIRLean.Verdict.BuildFail.answer ((get? payload "request").getD payload)) "tier" with
        | none => simp [hq] at ht
        | some v =>
          rw [hq] at ht
          cases v <;> simp at ht
          subst ht
          exact .inr (.inl hq)
      · cases h
  · split at h
    · cases h
    · split at h
      · rename_i ht
        simp only [beq_iff_eq, strOf] at ht
        cases hq : get? (AIRLean.Verdict.KernelIdentity.answer ((get? payload "request").getD payload)) "tier" with
        | none => simp [hq] at ht
        | some v =>
          rw [hq] at ht
          cases v <;> simp at ht
          subst ht
          exact .inr (.inr (.inl hq))
      · cases h
  · split at h
    · cases h
    · rename_i f hf
      split at h
      · rename_i hv
        exact .inr (.inr (.inr ⟨f, hf, hv⟩))
      · cases h
  · cases h

/-! ## apicheck -/

private def apiRows (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with
  | .null => pure []
  | v => return (← v.getArr?).toList

private def apiHowOf : String → AIRLean.ApiRules.How
  | "free" => .free | "allocator_reset" => .allocatorReset | "volatile" => .volatile
  | "empty" => .empty | "aliasable" => .aliasable | _ => .other

private def parseApiTrace (j : Json) : Except String AIRLean.ApiRules.Trace := do
  let cbs ← (← apiRows j "cbs").mapM fun r => do
    pure (← natAt r 0, ⟨← natAt r 1, ← boolAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5,
      ← optAt r 6, ← boolAt r 7⟩)
  let releases ← (← apiRows j "releases").mapM fun r => do
    let ps ← (← (← r.getArrVal? 3).getArr?).toList.mapM fun p => do
      let ov ← match p.getArrVal? 4 with
        | .ok v => v.getBool?
        | .error _ => pure false
      pure ⟨← natAt p 0, ← (← p.getArrVal? 1).getInt?, ← boolAt p 2, ← boolAt p 3, ov⟩
    pure ⟨← natAt r 0, ← natAt r 1, apiHowOf (← (← r.getArrVal? 2).getStr?), ps⟩
  return { cbs, releases }

/-- Pure core of `checkApi`, deciding `api-lifetime`, `api-concurrent`, and `api-validation`. -/
def checkApiPure (src kind : String) (table : Json) (trusted : Bool) : Outcome :=
  match src with
  | "api-lifetime" =>
    if !trusted then
      (.refuted, "apicheck trace is not trusted (repeated command buffer ids)")
    else match parseApiTrace table with
    | .error e => (.cannotCheck, s!"malformed apicheck table: {e}")
    | .ok tr =>
      let hits := (AIRLean.ApiRules.uafRows tr).filter fun (_, _, v, _) => v == .definite
      if !hits.isEmpty then (.verified, "apicheck confirmed DEFINITE use-after-free")
      else (.refuted, "apicheck found no DEFINITE use-after-free in table")
  | "api-concurrent" =>
    match (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) with
    | .error e => (.cannotCheck, s!"malformed apicheck concurrent table: {e}")
    | .ok tiers =>
      if tiers.any (· == .definite) then
        (.verified, "apicheck confirmed DEFINITE concurrent encoder use")
      else (.refuted, "apicheck found no DEFINITE concurrent encoder use")
  | "api-validation" =>
    match (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | .error e => (.cannotCheck, s!"malformed apicheck validation table: {e}")
    | .ok msgs =>
      let rows := AIRLean.ApiRules.validationRows msgs
      if rows.any (fun (_, k) => k == kind) then
        (.verified, s!"apicheck confirmed DEFINITE {kind}")
      else (.refuted, s!"apicheck found no validation message matching {kind}")
  | other => (.cannotCheck, s!"unknown apicheck source '{other}'")

theorem checkApiPure_verified {src kind : String} {table : Json} {trusted : Bool} {msg : String}
    (h : checkApiPure src kind table trusted = (.verified, msg)) :
    (src = "api-lifetime" ∧ trusted = true ∧
      ∃ tr, parseApiTrace table = .ok tr ∧
        ∃ row ∈ AIRLean.ApiRules.uafRows tr, row.2.2.1 = .definite) ∨
    (src = "api-concurrent" ∧
      ∃ tiers, (do (← apiRows table "concurrent").mapM fun r => do
        pure (AIRLean.ApiRules.concurrentTier (← natAt r 0) (← natAt r 1)) : Except String _) = .ok tiers ∧
        .definite ∈ tiers) ∨
    (src = "api-validation" ∧
      ∃ msgs, (do (← apiRows table "validation").mapM Json.getStr? : Except String _) = .ok msgs ∧
        ∃ row ∈ AIRLean.ApiRules.validationRows msgs, row.2 = kind) := by
  unfold checkApiPure at h
  split at h
  · split at h
    · cases h
    · rename_i htr
      have htr' : trusted = true := by cases trusted <;> simp_all
      split at h
      · cases h
      · rename_i tr hparse
        dsimp only at h
        split at h
        · rename_i hne
          have hnil : (AIRLean.ApiRules.uafRows tr).filter (fun x => x.2.2.1 == .definite) ≠ [] := by
            intro he; simp [he] at hne
          cases hfilt : (AIRLean.ApiRules.uafRows tr).filter (fun x => x.2.2.1 == .definite) with
          | nil => exact absurd hfilt hnil
          | cons row rest =>
            have hmem : row ∈ (AIRLean.ApiRules.uafRows tr).filter (fun x => x.2.2.1 == .definite) := by
              rw [hfilt]; exact List.mem_cons_self
            obtain ⟨hm, hp⟩ := List.mem_filter.mp hmem
            exact .inl ⟨rfl, htr', tr, hparse, row, hm, by simpa using hp⟩
        · cases h
  · split at h
    · cases h
    · rename_i tiers hparse
      split at h
      · rename_i hany
        obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hany
        simp only [beq_iff_eq] at heq
        subst heq
        exact .inr (.inl ⟨rfl, tiers, hparse, ht⟩)
      · cases h
  · split at h
    · cases h
    · rename_i msgs hparse
      dsimp only at h
      split at h
      · rename_i hany
        obtain ⟨row, hrow, heq⟩ := List.any_eq_true.mp hany
        simp only [beq_iff_eq] at heq
        exact .inr (.inr ⟨rfl, msgs, hparse, row, hrow, heq⟩)
      · cases h
  · cases h

def checkApi (finding payload : Json) (recArg : Option String) : IO Outcome := do
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let (table, trusted) ← match get? payload "events" with
    | some ev =>
      match (do
          let recPath := recArg.getD (← (← ev.getArrVal? 0).getStr?)
          let pid ← natAt ev 1
          let epoch ← natAt ev 2
          pure (recPath, pid, epoch) : Except String _) with
      | .error e => return (.cannotCheck, s!"malformed apicheck events: {e}")
      | .ok (recPath, pid, epoch) =>
        if !(← System.FilePath.pathExists recPath) then
          return (.cannotCheck, s!"recording not found: {recPath}")
        let ims ← AIRLean.Rec.readImages recPath (← IO.mkRef #[])
        let some (_, im) := ims.find? (·.1 == (pid, epoch))
          | return (.cannotCheck, s!"no events for process {pid} epoch {epoch}")
        match AIRLean.Rec.apiTable s!"{recPath}.events.jsonl" im.acc im.validation {} {} with
        | .error e => return (.cannotCheck, s!"cannot build apiTable: {e}")
        | .ok tb => pure (tb, im.acc.cbsUnique)
    | none => return (.cannotCheck, "apicheck certificate is missing recording events")
  return checkApiPure src kind table trusted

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
    let st ← match r.getArrVal? 3 with
      | .ok .null | .error _ => pure none
      | .ok v => some <$> v.getNat?
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, st⟩
  let boolD (r : Json) (i : Nat) : Except String Bool :=
    match r.getArrVal? i with | .ok v => v.getBool? | .error _ => pure false
  let natD0 (r : Json) (i : Nat) : Except String Nat :=
    match r.getArrVal? i with | .ok v => v.getNat? | .error _ => pure 0
  let opStage (r : Json) : Except String Nat :=
    match r.getArrVal? 4 with
    | .ok (.num _) => (r.getArrVal? 4).bind Json.getNat?
    | .ok (.bool b) => pure (if b then AIRLean.CmdOrder.stageDispatch else AIRLean.CmdOrder.stageBlit)
    | _ => pure AIRLean.CmdOrder.stageDispatch
  let texs : Std.HashSet Nat := match j.getObjValD "textures" with
    | .arr a => Std.HashSet.ofList (a.toList.filterMap (·.getNat?.toOption))
    | _ => {}
  let t : AIRLean.CmdOrder.Trace := {
    cbs := ← hzRows j "cbs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← hzRows j "encs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← hzRows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← hzNatsAt r 3, ← opStage r⟩
    barriers := ← hzRows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← hzNatsAt r 3,
        ← boolD r 4, ← natD0 r 5, ← natD0 r 6, ← natD0 r 7, ← boolD r 8⟩
    untracked := fun u => untr.contains u
    isTex := fun u => texs.contains u
    fenceUpd := ← hzRows j "fence_updates" fev
    fenceWait := ← hzRows j "fence_waits" fev
    signals := ← hzRows j "signals" evc
    waits := ← hzRows j "waits" evc
    hostEv := ← hzRows j "host_events" hev
    hostSig := ← hzRows j "host_signals" hev
    mlx := ← hzRows j "mlx" fun r => do
      let mn ← match r.getArrVal? 4 with
        | .ok .null | .error _ => pure none
        | .ok v => some <$> v.getNat?
      pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3, mn⟩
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
  | c@(.obj _) =>
    let nats (k : String) : Except String (List Nat) := do
      (← hzArr c k).toList.mapM Json.getNat?
    pure { blits := ← nats "blits", icb := ← nats "icb",
           mtl4 := ← optBool c "mtl4", efault := ← optBool c "efault",
           opaquePass := ← optBool c "opaque" }
  | _ => throw "ctx is not an object"

private def parseHzByte (b : Json) : Except String AIRLean.HazardRules.Byte := do
  pure { ar := ← natAt b 0, aw := ← natAt b 1, ax := ← natAt b 2,
         br := ← natAt b 3, bw := ← natAt b 4, bx := ← natAt b 5,
         ac := ← boolAt b 6, bc := ← boolAt b 7,
         faD := ← natAt b 8, faS := ← natAt b 9,
         fbD := ← natAt b 10, fbS := ← natAt b 11,
         aiD := ← natAt b 12, aiV := ← natAt b 13,
         biD := ← natAt b 14, biV := ← natAt b 15 }

private def hzSourceOk (src mode : String) : Bool :=
  src.isEmpty || match mode with
    | "launch" => src == "hazard-launch"
    | "unwritten" => src == "hazard-unwritten"
    | "gpu_error" => src == "hazard-gpu-error"
    | "host" => src == "hazard-host"
    | "race" => src == "hazard"
    | _ => false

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
  if !hzSourceOk src mode then
    (.cannotCheck, s!"hazardcheck certificate source '{src}' does not match kind '{mode}'")
  else
  match mode with
  | "launch" =>
    match (do
        let r := payload.getObjValD "row"
        let arr ← r.getArr?
        if arr.size != 5 then throw s!"launch row expected 5 elements, got {arr.size}"
        let tpt ← (← (← r.getArrVal? 0).getArr?).toList.mapM Json.getNat?
        let maxTotal ← natAt r 1
        let grid ← boolAt r 2
        let stat ← natAt r 3
        let dyn ← match ← r.getArrVal? 4 with | .null => pure none | v => some <$> v.getNat?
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

theorem checkHazard_verified {finding payload : Json} {msg : String}
    (h : checkHazard finding payload = (.verified, msg)) :
    (∃ l : AIRLean.HazardRules.Launch, l.threadsTier = .definite ∨ l.tgTier = .definite) ∨
    (∃ u : AIRLean.HazardRules.Unwritten, AIRLean.HazardRules.unwrittenTier u = .definite) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (g : AIRLean.HazardRules.CbError),
      AIRLean.HazardRules.gpuErrorTier tr g = .confirmed) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (mw : AIRLean.CmdOrder.Op → Nat → Bool)
       (cx : AIRLean.HazardRules.Ctx) (ws : List AIRLean.HazardRules.Byte)
       (a b : AIRLean.CmdOrder.Op) (uid : Nat) (v : AIRLean.CmdOrder.Verdict)
       (rel : AIRLean.HazardRules.Rel) (t : AIRLean.HazardRules.Tier),
      let ix := AIRLean.CmdOrder.index tr
      AIRLean.HazardRules.raceTier tr ix (AIRLean.CmdOrder.graph tr mw ix true)
        (AIRLean.CmdOrder.graph tr mw ix false) cx ws a b uid = .ok (v, rel, t) ∧
      (t = .definite ∨ t = .confirmed)) ∨
    (∃ (tr : AIRLean.CmdOrder.Trace) (cx : AIRLean.HazardRules.Ctx) (tp : AIRLean.HazardRules.Trap),
      AIRLean.HazardRules.hostTier tr cx tp = .definite) := by
  unfold checkHazard at h
  dsimp only at h
  generalize (match get? payload "kind" with
    | some (.str s) => s
    | _ =>
      match strOf finding "source" with
      | "hazard-launch" => "launch"
      | "hazard-gpu-error" => "gpu_error"
      | "hazard-host" => "host"
      | "hazard-unwritten" => "unwritten"
      | _ => "race") = mode at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i l _
        split at h
        · rename_i hd
          simp only [Bool.or_eq_true, beq_iff_eq] at hd
          exact .inl ⟨l, hd⟩
        · cases h
    · split at h
      · cases h
      · rename_i u _
        split at h
        · rename_i hd
          simp only [beq_iff_eq] at hd
          exact .inr (.inl ⟨u, hd⟩)
        · cases h
    · cases hge : (do
          let (tr, _) ← parseHzTrace (payload.getObjValD "trace")
          let r := payload.getObjValD "row"
          let cb ← natAt r 0
          let code ← optAt r 1
          let dom ← boolAt r 2
          pure (AIRLean.HazardRules.gpuErrorTier tr { cb, code, domainOk := dom })
          : Except String _) with
      | error e => rw [hge] at h; cases h
      | ok tier =>
        rw [hge] at h
        cases tier with
        | confirmed =>
          simp only [bind, Except.bind, pure, Except.pure] at hge
          cases htr : parseHzTrace (payload.getObjValD "trace") with
          | error e => rw [htr] at hge; cases hge
          | ok p =>
            rw [htr] at hge; dsimp only at hge
            cases hcb : natAt (payload.getObjValD "row") 0 with
            | error e => rw [hcb] at hge; cases hge
            | ok cb =>
              rw [hcb] at hge
              cases hcd : optAt (payload.getObjValD "row") 1 with
              | error e => rw [hcd] at hge; cases hge
              | ok code =>
                rw [hcd] at hge
                cases hdm : boolAt (payload.getObjValD "row") 2 with
                | error e => rw [hdm] at hge; cases hge
                | ok dom =>
                  rw [hdm] at hge
                  simp only [Except.ok.injEq] at hge
                  exact .inr (.inr (.inl ⟨p.1, { cb, code, domainOk := dom }, hge⟩))
        | _ => cases h
    · cases hrc : (do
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
      | error e => rw [hrc] at h; cases h
      | ok res =>
        rw [hrc] at h
        rcases res with ⟨v, rel, t⟩
        have ht : t = .definite ∨ t = .confirmed := by
          cases t <;> first | exact .inl rfl | exact .inr rfl | cases h
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrc
        repeat (split at hrc <;> first | cases hrc | skip)
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, v, rel, t, hrc, ht⟩)))
    · cases hho : (do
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
      | error e => rw [hho] at h; cases h
      | ok t =>
        rw [hho] at h
        cases t with
        | definite =>
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hho
          repeat (split at hho <;> first | cases hho | skip)
          simp only [Except.ok.injEq] at hho
          exact .inr (.inr (.inr (.inr ⟨_, _, _, hho⟩)))
        | _ => cases h
    · cases h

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

/-- Pure witness evaluation over `witnesses` for `checkOverflowPure`: returns `(wrapped, defWrap, defLine)`. -/
def ovfEvalWitnessesWithLine (l : AIRLean.Overflow.Lowered) (r : AIRLean.Overflow.Result)
    (data : Nat → Bool) (recorded : Bool) (cap : Int) (fuel : Nat) (wantLine : Option Nat)
    (witnesses : List (Std.HashMap String Int)) : Bool × Bool × Option Nat :=
  witnesses.foldl (fun (acc : Bool × Bool × Option Nat) w =>
    let (found, _) := AIRLean.Overflow.run l.prog (ovfPicker l w) data fuel l.prog.init
      (Array.replicate l.prog.nregs false) #[]
    found.foldl (fun (wr, dw, dl) fnd =>
      match r.accs.find? (·.info.id == fnd.id) with
      | some v =>
        if wantLine.isNone || wantLine == some v.info.line then
          let isDef := recorded && AIRLean.Overflow.definiteWrap cap v.info.size v.flags fnd
          (true, dw || isDef, dl.orElse fun () => if isDef then some v.info.line else none)
        else (wr, dw, dl)
      | none => (wr, dw, dl)) acc) (false, false, none)

/-- Pure witness evaluation over `witnesses` for `checkOverflowPure`: returns `(wrapped, defWrap)`. -/
def ovfEvalWitnesses (l : AIRLean.Overflow.Lowered) (r : AIRLean.Overflow.Result)
    (data : Nat → Bool) (recorded : Bool) (cap : Int) (fuel : Nat) (wantLine : Option Nat)
    (witnesses : List (Std.HashMap String Int)) : Bool × Bool :=
  let (wr, dw, _) := ovfEvalWitnessesWithLine l r data recorded cap fuel wantLine witnesses
  (wr, dw)

/-- Pure core of `checkOverflow` after reading `airBytes`: requires `cert.air_sha256` to match
`Sha256.hash airBytes`, checks `finding.kernel` consistency, parses and lowers `payload.kernel`,
and runs the overflow witness evaluator. -/
def checkOverflowPure (airBytes : ByteArray) (cert finding payload : Json) : Outcome :=
  match get? cert "air_sha256" with
  | some (.str want) =>
    if Sha256.hex (Sha256.hash airBytes) != want then
      (.cannotCheck, "the AIR differs from the certificate's")
    else
      let kname := strOf payload "kernel"
      let fk := strOf finding "kernel"
      if kname.isEmpty then (.cannotCheck, "overflowcheck certificate missing payload.kernel")
      else if !fk.isEmpty && fk != kname then
        (.cannotCheck, s!"overflowcheck certificate finding.kernel '{fk}' differs from payload.kernel '{kname}'")
      else match AIRLean.IR.Parse.parseModule airBytes with
      | .error e => (.cannotCheck, s!"AIR parse error at line {e.line}: {e.msg}")
      | .ok mod =>
        let recorded := boolOf payload "recorded" false
        let recv : Std.HashMap (Nat × Nat × Nat) Int :=
          (((payload.getObjVal? "rec").toOption.bind (·.getArr?.toOption)).getD #[]).foldl
            (fun m r =>
              match (r.getArrVal? 0).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 1).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 2).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 3).toOption.bind (·.getInt?.toOption) with
              | some p, some o, some b, some v => m.insert (p, o, b) v
              | _, _, _, _ => m) {}
        let fc : Std.HashMap String (Option Int) :=
          (((payload.getObjVal? "fc").toOption.bind (·.getArr?.toOption)).getD #[]).foldl
            (fun m r =>
              match (r.getArrVal? 0).toOption.bind (·.getStr?.toOption) with
              | some g => m.insert g ((r.getArrVal? 1).toOption.bind (·.getInt?.toOption))
              | none => m) {}
        let tptg := ovfNatArr payload "tptg" #[1, 1, 1]
        let tgpg := ovfNatArr payload "tgpg" #[1, 1, 1]
        let ctx : AIRLean.Overflow.Ctx :=
          { recorded, recv, fc, tptg, tgpg, tpg := ovfNatArr payload "tpg" #[1, 1, 1] }
        let cap := ((get? payload "cap").bind intOf).getD (2 ^ 36)
        let fuel := (((get? payload "fuel").bind intOf).getD 300000).toNat
        match AIRLean.Overflow.lowerKernel mod kname ctx with
        | .error e => (.cannotCheck, s!"overflowcheck lowering failed: {e}")
        | .ok l =>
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
          let (wrapped, defWrap) := ovfEvalWitnesses l r data recorded cap fuel wantLine witnesses
          if defWrap then
            (.verified, "overflowcheck confirmed DEFINITE 32-bit index overflow")
          else if !recorded && wrapped then
            (.verified, "overflowcheck confirmed 32-bit index overflow witness")
          else
            (.refuted, "overflowcheck did not observe a matching 32-bit index overflow")
  | _ => (.cannotCheck, "overflowcheck certificate missing air_sha256")

theorem checkOverflowPure_verified {airBytes : ByteArray} {cert finding payload : Json} {msg : String}
    (h : checkOverflowPure airBytes cert finding payload = (.verified, msg)) :
    (∃ want, field? cert "air_sha256" = some (.str want) ∧
      Sha256.hex (Sha256.hash airBytes) = want) ∧
    (∃ mod, AIRLean.IR.Parse.parseModule airBytes = .ok mod ∧
      ∃ ctx l, AIRLean.Overflow.lowerKernel mod (strOf payload "kernel") ctx = .ok l) := by
  unfold checkOverflowPure at h
  split at h
  · rename_i want hsha
    split at h
    · cases h
    · rename_i hne
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i mod hmod
            split at h
            · cases h
            · rename_i l hl
              exact ⟨⟨want, hsha, hne⟩, ⟨mod, hmod, _, l, hl⟩⟩
  · cases h

def checkOverflow (cert finding payload : Json) : IO Outcome := do
  let airBytes? : Except String ByteArray ← match get? payload "text", get? cert "air_path" with
    | some (.str t), _ => pure (Except.ok t.toUTF8)
    | _, some (.str p) => readAirFile p
    | _, _ => pure (Except.error "overflowcheck certificate has neither air_path nor payload.text")
  match airBytes? with
  | Except.error e => return (.cannotCheck, e)
  | Except.ok airBytes => return checkOverflowPure airBytes cert finding payload

/-! ## Seal-bound decider certificate checks (`checkWithSeal`)

Every decider binds the certificate's `finding` fields (`source`, `kind`, `tier`, `kernel`) to
the verified payload/request and derives its own `AIRLean.Verdict.Seal.Record` directly from the
Lean decision (never copying arbitrary untrusted `finding.*` fields into `AIRLEAN_SEAL_LOG`). -/

private def observedSources : List String :=
  ["observed", "fuzz", "non-interference", "layout-replay", "op-cpu-check",
   "gpu-error", "worker-crash", "metamorphic", "boundary-rows", "large-stride",
   "large-tensor", "ggml", "harness", "call-order", "random-invariant", "ggml-exact", "fused-dag"]

private def validationKernel (msg : String) : String :=
  let pfx := "Compute Function("
  if !msg.startsWith pfx then "<command buffer>"
  else
    let rest := (msg.drop pfx.length).toString
    match rest.splitOn ")" with
    | k :: tail :: _ =>
      if !k.isEmpty && tail.startsWith ":" then k else "<command buffer>"
    | _ => "<command buffer>"

/-- Check a `fuzzcheck` certificate, binding `finding.source`/`finding.kind` and deriving its seal. -/
def checkFuzzWithSeal (finding payload : Json) : Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let tier := strOf finding "tier"
  if !src.isEmpty && src != "fuzz" then
    ((.cannotCheck, s!"fuzzcheck certificate has incompatible finding.source '{src}'"), none)
  else if !kind.isEmpty && kind != "numeric" then
    ((.cannotCheck, s!"fuzzcheck certificate has incompatible finding.kind '{kind}'"), none)
  else if tier != AIRLean.Verdict.Seal.CONFIRMED then
    ((.cannotCheck, s!"fuzzcheck certificate tier must be confirmed, not '{tier}'"), none)
  else
    let res := checkFuzz payload
    let seal? := if res.1 == .verified then
        some { decider := "fuzzcheck", source := "fuzz", kind := "numeric",
               tier := AIRLean.Verdict.Seal.CONFIRMED }
      else none
    (res, seal?)

/-- Check an `observed` (`verdictcheck`) certificate, binding `finding` to `payload.request` and
deriving its `verdictcheck` seal. `op = "guard"` never mints a seal record. -/
def checkObservedWithSeal (finding payload : Json) : Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let tier := strOf finding "tier"
  let fKern := strOf finding "kernel"
  let op := match get? payload "op" with
    | some (.str s) => s
    | _ => "observed"
  let req := (get? payload "request").getD payload
  match op with
  | "observed" =>
    if !src.isEmpty && !observedSources.contains src then
      ((.cannotCheck, s!"observed certificate has incompatible finding.source '{src}'"), none)
    else if tier != AIRLean.Verdict.Seal.CONFIRMED then
      ((.cannotCheck, s!"observed certificate tier must be confirmed, not '{tier}'"), none)
    else
      let reqK := strOf req "kernel"
      if !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
        ((.cannotCheck, s!"observed certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
      else
        let p := strOf req "path"
        let (sealSrc, sealKind) :=
          if p == "non-interference" then ("non-interference", "outside-view-read")
          else if p == "layout-replay" then ("layout-replay", "layout-mismatch")
          else if p == "fuzz" && !reqK.isEmpty then ("op-cpu-check", "numeric")
          else if p == "fuzz" then ("observed", "fuzz")
          else
            let rk := strOf req "kind"
            ("observed", if rk.isEmpty then p else rk)
        if !kind.isEmpty && kind != sealKind && !(p == "fuzz" && kind == "numeric") then
          ((.cannotCheck, s!"observed certificate finding.kind '{kind}' does not match path '{p}'"), none)
        else
          let res := checkObserved finding payload
          let seal? := if res.1 == .verified then
              some { decider := "verdictcheck", source := sealSrc, kind := sealKind,
                     tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := reqK,
                     rule := if sealSrc == "op-cpu-check" then "fuzz" else "" }
            else none
          (res, seal?)
  | "build-fail" =>
    let reqK := let k := strOf req "kernel"; if k.isEmpty then strOf req "name" else k
    if !src.isEmpty && src != "build-fail" then
      ((.cannotCheck, s!"build-fail certificate has incompatible finding.source '{src}'"), none)
    else if !kind.isEmpty && kind != "kernel-build-failed" then
      ((.cannotCheck, s!"build-fail certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.DEFINITE then
      ((.cannotCheck, s!"build-fail certificate tier must be definite, not '{tier}'"), none)
    else if !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
      ((.cannotCheck, s!"build-fail certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
    else
      let res := checkObserved finding payload
      let seal? := if res.1 == .verified then
          some { decider := "verdictcheck", source := "build-fail", kind := "kernel-build-failed",
                 tier := AIRLean.Verdict.Seal.DEFINITE, kernel := reqK }
        else none
      (res, seal?)
  | "kernel-identity" =>
    let reqK := strOf req "kernel"
    if !src.isEmpty && src != "kernel-identity" then
      ((.cannotCheck, s!"kernel-identity certificate has incompatible finding.source '{src}'"), none)
    else if !kind.isEmpty && kind != "kernel-identity-mismatch" then
      ((.cannotCheck, s!"kernel-identity certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.DEFINITE then
      ((.cannotCheck, s!"kernel-identity certificate tier must be definite, not '{tier}'"), none)
    else if !reqK.isEmpty && !fKern.isEmpty && fKern != reqK then
      ((.cannotCheck, s!"kernel-identity certificate finding.kernel '{fKern}' differs from request.kernel '{reqK}'"), none)
    else
      let res := checkObserved finding payload
      let seal? := if res.1 == .verified then
          some { decider := "verdictcheck", source := "kernel-identity",
                 kind := "kernel-identity-mismatch", tier := AIRLean.Verdict.Seal.DEFINITE,
                 kernel := reqK }
        else none
      (res, seal?)
  | "guard" =>
    -- Guards check report invariants, not independent Lean evidence: never mint a seal record.
    (checkObserved finding payload, none)
  | other => ((.cannotCheck, s!"unsupported observed certificate op '{other}'"), none)

def checkApiPureWithSeal (finding : Json) (table : Json) (trusted : Bool) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let tier := strOf finding "tier"
  let fKern := strOf finding "kernel"
  if tier != AIRLean.Verdict.Seal.DEFINITE then
    ((.cannotCheck, s!"apicheck certificate tier must be definite, not '{tier}'"), none)
  else match src with
  | "api-lifetime" =>
    if !kind.isEmpty && kind != "use-after-free" then
      ((.cannotCheck, s!"api-lifetime certificate has incompatible finding.kind '{kind}'"), none)
    else
      let res := checkApiPure src "use-after-free" table trusted
      let seal? := if res.1 == .verified then
          some { decider := "apicheck", source := "api-lifetime", kind := "use-after-free",
                 tier := AIRLean.Verdict.Seal.DEFINITE }
        else none
      (res, seal?)
  | "api-concurrent" =>
    if !kind.isEmpty && kind != "api-concurrent-use" then
      ((.cannotCheck, s!"api-concurrent certificate has incompatible finding.kind '{kind}'"), none)
    else
      let res := checkApiPure src "api-concurrent-use" table trusted
      let seal? := if res.1 == .verified then
          some { decider := "apicheck", source := "api-concurrent", kind := "api-concurrent-use",
                 tier := AIRLean.Verdict.Seal.DEFINITE }
        else none
      (res, seal?)
  | "api-validation" =>
    match (do (← apiRows table "validation").mapM Json.getStr? : Except String _) with
    | .error e => ((.cannotCheck, s!"malformed apicheck validation table: {e}"), none)
    | .ok msgs =>
      let rows := AIRLean.ApiRules.validationRows msgs
      let matching := rows.filter fun (idx, k) =>
        let msg := msgs.getD idx ""
        k == kind &&
        (fKern.isEmpty || (validationKernel msg).isEmpty || validationKernel msg == fKern)
      match matching with
      | (idx, k) :: _ =>
        let msg := msgs.getD idx ""
        ((.verified, s!"apicheck confirmed DEFINITE {k}"),
         some { decider := "apicheck", source := "api-validation", kind := k,
                tier := AIRLean.Verdict.Seal.DEFINITE, kernel := validationKernel msg })
      | [] =>
        if rows.any (fun (_, k) => k == kind) then
          ((.cannotCheck, s!"apicheck validation message kernel does not match finding.kernel '{fKern}'"), none)
        else
          ((.refuted, s!"apicheck found no validation message matching {kind}"), none)
  | other => ((.cannotCheck, s!"unknown apicheck source '{other}'"), none)

private def checkApiWithSeal (finding payload : Json) (recArg : Option String) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  let (table, trusted) ← match get? payload "events" with
    | some ev =>
      match (do
          let recPath := recArg.getD (← (← ev.getArrVal? 0).getStr?)
          let pid ← natAt ev 1
          let epoch ← natAt ev 2
          pure (recPath, pid, epoch) : Except String _) with
      | .error e => return ((.cannotCheck, s!"malformed apicheck events: {e}"), none)
      | .ok (recPath, pid, epoch) =>
        if !(← System.FilePath.pathExists recPath) then
          return ((.cannotCheck, s!"recording not found: {recPath}"), none)
        let ims ← AIRLean.Rec.readImages recPath (← IO.mkRef #[])
        let some (_, im) := ims.find? (·.1 == (pid, epoch))
          | return ((.cannotCheck, s!"no events for process {pid} epoch {epoch}"), none)
        match AIRLean.Rec.apiTable s!"{recPath}.events.jsonl" im.acc im.validation {} {} with
        | .error e => return ((.cannotCheck, s!"cannot build apiTable: {e}"), none)
        | .ok tb => pure (tb, im.acc.cbsUnique)
    | none => return ((.cannotCheck, "apicheck certificate is missing recording events"), none)
  return checkApiPureWithSeal finding table trusted

def checkHazardWithSeal (finding payload : Json) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let tier := strOf finding "tier"
  let mode := match get? payload "kind" with
    | some (.str s) => s
    | _ =>
      match src with
      | "hazard-launch" => "launch"
      | "hazard-gpu-error" => "gpu_error"
      | "hazard-host" => "host"
      | "hazard-unwritten" => "unwritten"
      | _ => "race"
  if !hzSourceOk src mode then
    ((.cannotCheck, s!"hazardcheck certificate source '{src}' does not match kind '{mode}'"), none)
  else match mode with
  | "launch" =>
    if !kind.isEmpty && kind != "launch-limit" then
      ((.cannotCheck, s!"hazardcheck launch certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.DEFINITE then
      ((.cannotCheck, s!"hazardcheck launch certificate tier must be definite, not '{tier}'"), none)
    else
      let res := checkHazard finding payload
      let seal? := if res.1 == .verified then
          let rule := match (do
              let r := payload.getObjValD "row"
              let tpt ← (← (← r.getArrVal? 0).getArr?).toList.mapM Json.getNat?
              let maxTotal ← natAt r 1
              let grid ← boolAt r 2
              let stat ← natAt r 3
              let dyn ← match ← r.getArrVal? 4 with | .null => pure none | v => some <$> v.getNat?
              pure ({ tpt, maxTotal, grid, static := stat, dynamic := dyn } : AIRLean.HazardRules.Launch)
              : Except String _) with
            | .ok l => if l.threadsTier == .definite then "launch-threads" else "launch-tg-memory"
            | .error _ => "launch-threads"
          some { decider := "hazardcheck", source := "hazard-launch", kind := "launch-limit",
                 tier := AIRLean.Verdict.Seal.DEFINITE, rule }
        else none
      (res, seal?)
  | "unwritten" =>
    if !kind.isEmpty && kind != "unwritten-read" then
      ((.cannotCheck, s!"hazardcheck unwritten certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.DEFINITE then
      ((.cannotCheck, s!"hazardcheck unwritten certificate tier must be definite, not '{tier}'"), none)
    else
      let res := checkHazard finding payload
      let seal? := if res.1 == .verified then
          some { decider := "hazardcheck", source := "hazard-unwritten", kind := "unwritten-read",
                 tier := AIRLean.Verdict.Seal.DEFINITE, rule := "unwritten-read" }
        else none
      (res, seal?)
  | "gpu_error" =>
    if !kind.isEmpty && kind != "gpu-error" then
      ((.cannotCheck, s!"hazardcheck gpu_error certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.CONFIRMED then
      ((.cannotCheck, s!"hazardcheck gpu_error certificate tier must be confirmed, not '{tier}'"), none)
    else
      let res := checkHazard finding payload
      let seal? := if res.1 == .verified then
          some { decider := "hazardcheck", source := "hazard-gpu-error", kind := "gpu-error",
                 tier := AIRLean.Verdict.Seal.CONFIRMED, rule := "gpu-error" }
        else none
      (res, seal?)
  | "host" =>
    if !kind.isEmpty && kind != "host-race" then
      ((.cannotCheck, s!"hazardcheck host certificate has incompatible finding.kind '{kind}'"), none)
    else if tier != AIRLean.Verdict.Seal.DEFINITE then
      ((.cannotCheck, s!"hazardcheck host certificate tier must be definite, not '{tier}'"), none)
    else
      let res := checkHazard finding payload
      let seal? := if res.1 == .verified then
          some { decider := "hazardcheck", source := "hazard-host", kind := "host-race",
                 tier := AIRLean.Verdict.Seal.DEFINITE, rule := "host-race" }
        else none
      (res, seal?)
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
          if isConf then
            ((.refuted, "hazardcheck evaluated race to CONFIRMED, not DEFINITE"), none)
          else
            ((.refuted, "hazardcheck evaluated race to DEFINITE, not CONFIRMED"), none)
        else
          let hasRaw : Bool :=
            let wsJson := ((payload.getObjValD "row").getArrVal? 3).toOption.getD .null
            match wsJson.getArr? with
            | .ok ws => ws.any fun w => match parseHzByte w with
              | .ok b => b.backs == some .raw
              | .error _ => false
            | .error _ => false
          let rule := if hasRaw then "dispatch-race" else "dispatch-race-war-waw"
          (res, some { decider := "hazardcheck", source := "hazard", kind := "dispatch-race",
                       tier := sealTier, rule })
  | other => ((.cannotCheck, s!"unknown hazardcheck certificate kind '{other}'"), none)

def checkOverflowPureWithSeal (airBytes : ByteArray) (cert finding payload : Json) :
    Outcome × Option AIRLean.Verdict.Seal.Record :=
  let src := strOf finding "source"
  let kind := strOf finding "kind"
  let tier := strOf finding "tier"
  if !src.isEmpty && src != "overflow" then
    ((.cannotCheck, s!"overflowcheck certificate has incompatible finding.source '{src}'"), none)
  else if !kind.isEmpty && kind != "integer-overflow" && kind != "index-overflow" then
    ((.cannotCheck, s!"overflowcheck certificate has incompatible finding.kind '{kind}'"), none)
  else if tier != AIRLean.Verdict.Seal.DEFINITE then
    ((.cannotCheck, s!"overflowcheck certificate tier must be definite, not '{tier}'"), none)
  else if !boolOf payload "recorded" false then
    ((.cannotCheck, "overflowcheck certificate for DEFINITE tier requires payload.recorded = true"), none)
  else
    let res := checkOverflowPure airBytes cert finding payload
    if res.1 != .verified then (res, none)
    else
      -- Re-extract the verified line only when recorded DEFINITE overflow was confirmed.
      let kname := strOf payload "kernel"
      let recorded := boolOf payload "recorded" false
      if !recorded then ((.cannotCheck, "overflowcheck certificate for DEFINITE tier requires payload.recorded = true"), none)
      else match AIRLean.IR.Parse.parseModule airBytes with
      | .error _ => (res, none)
      | .ok mod =>
        let recv : Std.HashMap (Nat × Nat × Nat) Int :=
          (((payload.getObjVal? "rec").toOption.bind (·.getArr?.toOption)).getD #[]).foldl
            (fun m r =>
              match (r.getArrVal? 0).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 1).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 2).toOption.bind (·.getNat?.toOption),
                    (r.getArrVal? 3).toOption.bind (·.getInt?.toOption) with
              | some p, some o, some b, some v => m.insert (p, o, b) v
              | _, _, _, _ => m) {}
        let fc : Std.HashMap String (Option Int) :=
          (((payload.getObjVal? "fc").toOption.bind (·.getArr?.toOption)).getD #[]).foldl
            (fun m r =>
              match (r.getArrVal? 0).toOption.bind (·.getStr?.toOption) with
              | some g => m.insert g ((r.getArrVal? 1).toOption.bind (·.getInt?.toOption))
              | none => m) {}
        let tptg := ovfNatArr payload "tptg" #[1, 1, 1]
        let tgpg := ovfNatArr payload "tgpg" #[1, 1, 1]
        let ctx : AIRLean.Overflow.Ctx :=
          { recorded, recv, fc, tptg, tgpg, tpg := ovfNatArr payload "tpg" #[1, 1, 1] }
        let cap := ((get? payload "cap").bind intOf).getD (2 ^ 36)
        let fuel := (((get? payload "fuel").bind intOf).getD 300000).toNat
        match AIRLean.Overflow.lowerKernel mod kname ctx with
        | .error _ => (res, none)
        | .ok l =>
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
            else ovfCorners tptg tgpg
          let wantLine := (get? finding "line").bind natOf
          let (_, defWrap, defLine) := ovfEvalWitnessesWithLine l r data recorded cap fuel wantLine witnesses
          let seal? := if defWrap then
              some { decider := "overflowcheck", source := "overflow",
                     kind := if kind == "index-overflow" then "index-overflow" else "integer-overflow",
                     tier := AIRLean.Verdict.Seal.DEFINITE, kernel := kname, line := defLine }
            else none
          (res, seal?)

private def checkOverflowWithSeal (cert finding payload : Json) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  let airBytes? : Except String ByteArray ← match get? payload "text", get? cert "air_path" with
    | some (.str t), _ => pure (Except.ok t.toUTF8)
    | _, some (.str p) => readAirFile p
    | _, _ => pure (Except.error "overflowcheck certificate has neither air_path nor payload.text")
  match airBytes? with
  | Except.error e => return ((.cannotCheck, e), none)
  | Except.ok airBytes => return checkOverflowPureWithSeal airBytes cert finding payload

theorem checkFuzzWithSeal_sound {finding payload : Json} {msg : String}
    {rec : AIRLean.Verdict.Seal.Record}
    (h : checkFuzzWithSeal finding payload = ((.verified, msg), some rec)) :
    rec.decider = "fuzzcheck" ∧ rec.source = "fuzz" ∧
    rec.kind = "numeric" ∧ rec.tier = AIRLean.Verdict.Seal.CONFIRMED ∧
    ∃ req id rest, field? payload "request" = some (.str req) ∧
      (AIRLean.Fuzz.answerAll req).splitOn " " = id :: "confirmed" :: rest := by
  unfold checkFuzzWithSeal at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hcf : checkFuzz payload with
        | mk st m =>
          rw [hcf] at h
          cases st with
          | verified =>
            simp only [show (Status.verified == Status.verified) = true from rfl, ↓reduceIte,
              Prod.mk.injEq, Option.some.injEq] at h
            rcases h with ⟨⟨_, _⟩, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl, checkFuzz_verified hcf⟩
          | refuted => simp at h
          | cannotCheck => simp at h

/-! ## Top-level decider certificate dispatch -/

def checkWithSeal (cert : Json) (recArg : Option String) :
    IO (Outcome × Option AIRLean.Verdict.Seal.Record) := do
  let decider := strOf cert "decider"
  let finding := (get? cert "finding").getD .null
  let payload := (get? cert "payload").getD .null
  if !tierAllowed finding then
    return ((.cannotCheck, "only DEFINITE and CONFIRMED findings are certified"), none)
  match decider with
  | "fuzzcheck" => pure (checkFuzzWithSeal finding payload)
  | "observed" => pure (checkObservedWithSeal finding payload)
  | "apicheck" => checkApiWithSeal finding payload recArg
  | "hazardcheck" => pure (checkHazardWithSeal finding payload)
  | "overflowcheck" => checkOverflowWithSeal cert finding payload
  | other => pure ((.cannotCheck, s!"unknown certificate decider '{other}'"), none)

def check (cert : Json) (recArg : Option String) : IO Outcome := do
  return (← checkWithSeal cert recArg).1

end AIRLean.Rec.DeciderCert
