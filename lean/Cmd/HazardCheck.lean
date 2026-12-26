import Lean.Data.Json
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.CmdOrderKeys
import AIRLean.Hazard.HazardPairsDefs
import AIRLean.Rec.Trace
import AIRLean.Hazard.HazardWhy
import AIRLean.Hazard.HeapAlias
import AIRLean.Rec.Observe
import AIRLean.Hazard.HazardAir
import AIRLean.Hazard.HazardConflictDefs
import AIRLean.Hazard.HazardUnwritten
import AIRLean.Hazard.HazardCaps
import AIRLean.Hazard.HazardWalk
import AIRLean.Access.PerfWrites
import AIRLean.Hazard.HazardBindRead
import AIRLean.Hazard.HazardAirFile
import AIRLean.Verdict.Seal
import AIRLean.Verdict.HwProfiles
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.HazardCheck

/-! `lake exe airlean-bin hazardcheck`: inter-dispatch hazard decider over NDJSON
(`order`, `race`, `alias_race`, `pairs`, `gpu_error`, `host`, `launch`, `unwritten`, `air`,
`cap`, `confirm`, recording-backed `events`/`kernel_air`, and conflict/unwritten/perf answers). -/

open Lean AIRLean.CmdOrder AIRLean.HazardRules AIRLean.JsonUtil AIRLean.Cmd.JsonRpc
open AIRLean.Rec (natAt boolAt optAt)

def arr (j : Json) (k : String) : Except String (Array Json) := (j.getObjValD k).getArr?
def natsAt (r : Json) (i : Nat) : Except String (List Nat) := do (← (← r.getArrVal? i).getArr?).toList.mapM Json.getNat?
def rows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) := do (← arr j k).toList.mapM f

/-- Rows of optional key `k` (`[]` when absent/null). -/
def qrows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) :=
  match j.getObjValD k with | .null => pure [] | _ => rows j k f

def parseTrace (j : Json) : Except String (Trace × (Op → Nat → Bool)) := do
  let untr : Std.HashSet Nat := Std.HashSet.ofList (← rows j "untracked" Json.getNat?)
  let texs : Std.HashSet Nat := Std.HashSet.ofList (← qrows j "textures" Json.getNat?)
  let mwl : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (← rows j "may_write" fun r => do pure (← natAt r 0, ← natAt r 1))
  let elemOr {α} (p : Json → Except String α) (d : α) (r : Json) (i : Nat) : Except String α :=
    match r.getArrVal? i with | .ok v => p v | .error _ => pure d
  let optAtD (r : Json) (i : Nat) : Except String (Option Nat) :=
    match r.getArrVal? i with | .ok .null | .error _ => pure none | .ok v => some <$> v.getNat?
  let boolD := elemOr Json.getBool? false
  let natD0 := elemOr Json.getNat? 0
  let evc (r : Json) : Except String EvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let qevc (r : Json) : Except String QEvCmd := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let hev (r : Json) : Except String HostEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let fev (r : Json) : Except String FenceEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← optAtD r 3⟩
  let opStage (r : Json) : Except String Nat :=
    match r.getArrVal? 8 with
    | .ok (.num _) => natAt r 8
    | _ => match r.getArrVal? 4 with
      | .ok (.num _) => natAt r 4
      | .ok (.bool b) => pure (if b then stageDispatch else stageBlit)
      | _ => pure stageDispatch
  let t : Trace := {
    cbs := ← rows j "cbs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← rows j "encs" fun r => do pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← rows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natsAt r 3, ← opStage r⟩
    barriers := ← rows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← natsAt r 3, ← boolD r 4, ← natD0 r 5, ← natD0 r 6, ← natD0 r 7, ← boolD r 8⟩
    untracked := untr.contains, isTex := texs.contains
    fenceUpd := ← rows j "fence_updates" fev, fenceWait := ← rows j "fence_waits" fev
    signals := ← rows j "signals" evc, waits := ← rows j "waits" evc
    hostEv := ← rows j "host_events" hev, hostSig := ← rows j "host_signals" hev
    mlx := ← rows j "mlx" fun r => do pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3, ← optAtD r 4⟩
    calls := ← qrows j "icb_calls" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
    qBarriers := ← qrows j "q_barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← boolAt r 3, ← natAt r 4, ← natAt r 5, ← natAt r 6⟩
    qSignals := ← qrows j "q_signals" qevc, qWaits := ← qrows j "q_waits" qevc }
  return (t, fun o u => mwl.contains (o.n, u))

def badMap (bad : List (String × Nat × String)) (k : String) : Std.HashMap Nat String :=
  bad.foldl (fun m (k', i, why) => if k' == k then m.insert i why else m) {}

def qrowsSkip {β : Type} (j : Json) (k : String) (skip : Std.HashMap Nat String)
    (onSkip : String → β) (f : Json → Except String β) : Except String (List β) :=
  match j.getObjValD k with
  | .null => pure []
  | _ => do (← arr j k).toList.zipIdx.mapM fun (r, i) =>
      match skip[i]? with | some why => pure (onSkip why) | none => f r

def tierS : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

def relS : Rel → String
  | .concurrent => "concurrent-encoder" | .partialBarrier => "concurrent-encoder-partial-barrier"
  | .crossEncoder => "cross-encoder" | .crossEncoderMtl4 => "cross-encoder-mtl4"
  | .crossCB => "cross-command-buffer" | .crossQueue => "cross-queue"
  | .crossQueueTracked => "cross-queue-tracked" | .icbCall => "icb-call"

def verdictS : Verdict → String | .ordered => "o" | .serialized => "s" | .unordered => "u"
def optBoolAt (r : Json) (i : Nat) : Except String (Option Bool) := r.getArrVal? i >>= (optOf · Json.getBool?)

def byteOf (r : Json) : Except String Byte := do
  pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6,
    ← boolAt r 7, ← natAt r 8, ← natAt r 9, ← natAt r 10, ← natAt r 11, ← natAt r 12, ← natAt r 13,
    ← natAt r 14, ← natAt r 15⟩

def tierAt (r : Json) (i : Nat) : Except String Tier := do
  match ← (← r.getArrVal? i).getStr? with
  | "none" => pure .none | "suspect" => pure .suspect | "definite" => pure .definite | "confirmed" => pure .confirmed
  | t => throw s!"tier {t}"

def ctxOf (j : Json) : Except String Ctx := do
  let flag (k : String) : Except String Bool := (·.getD false) <$> optOf (j.getObjValD k) Json.getBool?
  pure ⟨← qrows j "blits" Json.getNat?, ← qrows j "icb" Json.getNat?,
    ← flag "mtl4", ← flag "efault", ← flag "opaque"⟩

def pairS (t : Trace) (byN : Std.HashMap Nat Op) : Nat × Nat × Nat × Except String Verdict → Json
  | (a, b, u, r) =>
    let rel := match byN[a]?, byN[b]? with | some oa, some ob => some (relation t oa ob u) | _, _ => none
    .arr #[toJson a, toJson b, toJson u, .str (match r with | .ok v => verdictS v | .error e => "!" ++ e),
      .str ((rel.map relS).getD ""), .str ((rel.map (pairWhy · r)).getD "")]

def bufRangesOf (j : Json) : Except String (List AIRLean.HeapAlias.BufRange) :=
  qrows j "buf_ranges" fun r => do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6, ← boolAt r 7⟩

def aliasPairS (ap : AIRLean.HeapAlias.AliasPair) : Json :=
  .arr #[toJson ap.na, toJson ap.nb, toJson ap.ov.u1, toJson ap.ov.u2, toJson ap.ov.heapUid,
    .bool ap.ov.exact, toJson ap.ov.offA, toJson ap.ov.offB, toJson ap.ov.span,
    .str (match ap.verdict with | .ok v => verdictS v | .error e => "!" ++ e), .str (relS ap.rel), .str ap.why]

def traceAnswers (j : Json) (bad : List (String × Nat × String) := []) : Except String (List (String × Json)) := do
  let tj := j.getObjValD "trace"
  let (t, mw) ← parseTrace tj
  let branges ← bufRangesOf tj
  let cx ← ctxOf (j.getObjValD "ctx")
  let ix := index t
  let byN : Std.HashMap Nat Op := Std.HashMap.ofList (t.ops.map fun o => (o.n, o))
  let qs ← qrows j "order" fun r => do pure (← natAt r 0, ← natAt r 1, ← natAt r 2)
  let rs ← qrowsSkip j "race" (badMap bad "race") Except.error fun r => do
    pure (.ok (← natAt r 0, ← natAt r 1, ← natAt r 2, ← (← (← r.getArrVal? 3).getArr?).toList.mapM byteOf))
  let ars ← qrowsSkip j "alias_race" (badMap bad "alias_race") Except.error fun r => do
    pure (.ok (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5,
      ← boolAt r 6, ← (← (← r.getArrVal? 7).getArr?).toList.mapM byteOf))
  let pq := j.getObjValD "pairs"
  let modes ← qrows pq "modes" fun r => do pure ((← natAt r 0, ← natAt r 1), ← natAt r 2)
  let fws ← qrows j "fence_ops" fun r => do pure (← natAt r 0, ← natAt r 1)
  let x : AIRLean.HazardPairs.Obs := ⟨Std.HashMap.ofList modes, Std.HashMap.ofList fws⟩
  let (cap, budget) := (jNat pq "cap" 100000, jNat pq "budget" 100000)
  let isOk {α : Type} : Except String α → Bool | .ok _ => true | .error _ => false
  let asked := !(qs.isEmpty && !(rs.any isOk) && !(ars.any isOk))
  let (gt, gf) := if !asked then (⟨{}, {}, 0, true, none⟩, ⟨{}, {}, 0, true, none⟩)
    else (graph t mw ix true, graph t mw ix false)
  let pairs := if pq.isNull then [] else
    let k := AIRLean.HazardPairs.ctx t mw cap budget
    let st := AIRLean.HazardPairs.pairsWith k x
    let aps := AIRLean.HeapAlias.aliasPairs t mw x branges cap budget
    [("pairs", Json.mkObj ([("pairs", jArrMap st.out.reverse (pairS t byN)),
      ("found", toJson st.n), ("decided", toJson st.spent), ("trusted", toJson k.ok)] ++
      (if aps.isEmpty then [] else [("alias_pairs", jArrMap aps aliasPairS)])))]
  let (ok, uniq) := (!asked || trackedOk t ix, !asked || keysUniqueB t)
  let pair {β : Type} (na nb : Nat) (f : Op → Op → Except String β) : Except String β :=
    if !ok then .error "tracked groups not strictly ordered"
    else if !uniq then .error "a command buffer or encoder id is repeated"
    else match byN[na]?, byN[nb]? with | some a, some b => f a b | _, _ => .error "unknown operation"
  let order := (qs.foldl (fun (acc, rc) (na, nb, u) =>
    match pair na nb fun a b => let (r, rc') := verdictFastCached t ix gt gf rc a b u; pure (r, rc') with
    | .ok (.ok v, rc') => (.str (verdictS v) :: acc, rc')
    | .ok (.error e, rc') => (.str ("!" ++ e) :: acc, rc')
    | .error e => (.str ("!" ++ e) :: acc, rc)) ([], ReachCache.empty)).1.reverse
  let fmtRaced (items : List (Except String (Verdict × Rel × Tier × String))) : Json × Json :=
    (jArrMap items fun
      | .ok (v, r, k, _) => .arr #[.str (verdictS v), .str (relS r ++ if v == .serialized then "-serialized" else ""), .str (tierS k)]
      | .error e => .str ("!" ++ e),
     jStrArr (items.map fun | .ok (_, _, _, w) => w | .error _ => ""))
  let (race, raceW) := fmtRaced <| rs.map fun
    | .error why => .error why
    | .ok (na, nb, u, ws) => pair na nb fun a b => do
      let (v, r, k) ← raceTier t ix gt gf cx ws a b u
      pure (v, r, k, if k == .suspect then ((raceWhy t cx ws a b r v gf.acyclic).map (RaceWhy.text r)).getD "" else "")
  let (arace, araceW) := fmtRaced <| ars.map fun
    | .error why => .error why
    | .ok (na, nb, u1, u2, offA, offB, exact, ws) => pair na nb fun a b => do
      let (v, r, k) ← AIRLean.HeapAlias.aliasRaceTier t ix gt gf cx ⟨u1, u2, 0, exact, offA, offB, 1⟩ ws a b
      let why := if k != .suspect then "" else if !exact then "aliasing heap offsets are unknown"
        else ((raceWhy t cx ws a b r v gf.acyclic).map (RaceWhy.text r)).getD ""
      pure (v, r, k, why)
  let ids := keysUniqueB t
  let gpu ← qrowsSkip j "gpu_error" (badMap bad "gpu_error") ("!" ++ ·) fun r => do
    if !ids then return "!a command buffer or encoder id is repeated"
    pure (tierS (gpuErrorTier t ⟨← natAt r 0, ← optAt r 1, ← boolAt r 2⟩))
  let host ← qrowsSkip j "host" (badMap bad "host") (fun why => ("!" ++ why, "")) fun r => do
    match byN[← natAt r 1]? with
    | none => pure ("!unknown operation", "")
    | some o =>
      if !ids then return ("!a command buffer or encoder id is repeated", "")
      let tr : Trap := ⟨← natAt r 0, o, ← natAt r 2, ← optAt r 3, ← boolAt r 4, ← boolAt r 5,
        ← natAt r 6, ← boolAt r 7, ← boolAt r 8, ← natAt r 9, ← natAt r 10, ← natAt r 11, ← natAt r 12, ← boolAt r 13⟩
      let k := AIRLean.HazardPairs.hostTierW t cx x (← natAt r 14) tr
      pure (tierS k, if k == .suspect then ((hostWhy t cx tr).map HostWhy.text).getD "" else "")
  let aliasOut := if (j.getObjValD "alias_race").isNull then [] else [("alias_race", arace), ("alias_race_why", araceW)]
  return [("order", .arr order.toArray), ("race", race), ("race_why", raceW), ("gpu_error", jStrArr gpu),
    ("host", jStrArr (host.map (·.1))), ("host_why", jStrArr (host.map (·.2)))] ++ aliasOut ++ pairs

def minProfileTgWorks : Nat :=
  AIRLean.Verdict.testedProfiles.foldl (fun acc p =>
    if p.verifiedRules.contains "launch-tg-memory" && p.tgMemoryWorks > 0 then min acc p.tgMemoryWorks.toNat else acc) tgWorks

def launchTiers (r : Json) : Except String Json := do
  let tgLim ← match r.getArrVal? 6 with | .ok (.num _) => max (← natAt r 6) minProfileTgWorks |> pure | _ => pure tgWorks
  let l : Launch := ⟨← natsAt r 0, ← natAt r 1, ← boolAt r 2, ← natAt r 3, ← optAt r 4, tgLim⟩
  pure (.arr #[.str (tierS l.threadsTier), .str (tierS l.tgTier)])

def answer (j : Json) (bad : List (String × Nat × String) := []) : Except String Json := do
  let _ ← j.getObj?
  let launch ← qrowsSkip j "launch" (badMap bad "launch") (fun why => .str ("!" ++ why)) launchTiers
  let unw ← qrows j "unwritten" fun r => do
    pure (tierS (unwrittenTier ⟨← boolAt r 0, ← optBoolAt r 1, ← boolAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolAt r 5⟩))
  let air ← qrows j "air" AIRLean.HazardAir.answer
  let cap ← qrows j "cap" fun r => do
    pure (tierS (AIRLean.HazardCaps.capTier (← (← r.getArrVal? 0).getStr?) (← tierAt r 1) (← boolAt r 2) (← boolAt r 3)))
  let confirm ← qrows j "confirm" fun r => do
    match ← (← r.getArrVal? 0).getStr? with
    | "race" => pure (.str (tierS (AIRLean.HazardCaps.raceConfirm (← tierAt r 1) (← boolAt r 2) (← boolAt r 3) (← natAt r 4))))
    | "launch" =>
      let (t, ok, u, c) := (← tierAt r 1, ← boolAt r 2, ← boolAt r 3, ← boolAt r 4)
      pure (.arr #[.str (tierS (AIRLean.HazardCaps.launchConfirm t ok u c)), ((AIRLean.HazardCaps.skipped ok u c).map .bool).getD .null])
    | k => throw s!"confirm: {k}"
  let tr ← match j.getObjValD "trace" with | .null => pure [] | _ => traceAnswers j bad
  return Json.mkObj (tr ++ [("launch", .arr launch.toArray), ("unwritten", jStrArr unw),
    ("air", .arr air.toArray), ("cap", jStrArr cap), ("confirm", .arr confirm.toArray)])

def setAt (a : Json) (k : String) (i : Nat) (v : Json) : Json :=
  match a.getObjValD k with | .arr xs => a.setObjVal! k (.arr (xs.set! i v)) | _ => a

def rewrite (j : Json) (k : String) (f : Json → IO (Except String Json)) :
    IO (Json × List (String × Nat × String)) := do
  match j.getObjValD k with
  | .arr rs =>
    let mut out := #[]
    let mut bad := []
    for r in rs do
      match ← f r with
      | .ok r' => out := out.push r'
      | .error why => bad := (k, out.size, why) :: bad; out := out.push r
    return (j.setObjVal! k (.arr out), bad)
  | _ => return (j, [])

def withEvents (j : Json) :
    IO (Json × List (String × Json) × List (String × Nat × String) × Option (String × AIRLean.Rec.TraceAcc × Nat × Nat)) := do
  match j.getObjValD "events" with
  | .null => pure (j, [], [], none)
  | ev =>
    let (rec, pid, epoch) ← IO.ofExcept (do pure (← (← ev.getArrVal? 0).getStr?, ← natAt ev 1, ← natAt ev 2) : Except String _)
    let ims ← AIRLean.Rec.readImages rec (← IO.mkRef #[])
    let some (_, im) := ims.find? (·.1 == (pid, epoch))
      | throw (IO.userError s!"{rec}: no events of process {pid} epoch {epoch}")
    let (t, tj) := (im.acc, im.acc.json)
    let asked (k : String) := match j.getObjValD k with | .arr rs => !rs.isEmpty | _ => false
    let idx ← if asked "race" || asked "alias_race" || asked "host" || asked "launch" then AIRLean.Rec.lineIndex rec (ims.map (·.1)) else pure {}
    let snaps ← IO.mkRef (none : Option AIRLean.Rec.Snapshots)
    let snap : IO AIRLean.Rec.Snapshots := do
      match ← snaps.get with | some s => pure s | none => let s ← AIRLean.Rec.Snapshots.open rec idx pid epoch; snaps.set (some s); pure s
    let before (op : AIRLean.Rec.OpRow) (bid : Json) (off : Nat) : IO (Nat × Nat) := do (← snap).before op bid off
    let opOf (n : Nat) := t.opRows.find? (·.n == n)
    let known (op : AIRLean.Rec.OpRow) : Bool := op.dispatch && match op.seq with | some q => (idx.getD (pid, epoch, q) #[]).size == 1 | none => false
    let nat (v : Nat) : Json := toJson v
    let fillWitnesses (ops : Option AIRLean.Rec.OpRow × Option AIRLean.Rec.OpRow) (bidA bidB : Json)
        (baseA baseB : Nat) (ws : Array Json) : IO (Array Json) :=
      ws.mapM fun w => do
        let some a := w.getArr?.toOption | return w
        let (ai, bi) ← match a[16]?.bind (·.getNat?.toOption), ops with
          | some off, (some oa, some ob) => pure (← before oa bidA (baseA + off), ← before ob bidB (baseB + off))
          | _, _ => pure ((0, 0), (0, 0))
        return .arr ((a.extract 0 12).push (nat ai.1) |>.push (nat ai.2) |>.push (nat bi.1) |>.push (nat bi.2))
    let (j, bad1) ← rewrite j "gpu_error" fun r => do
      return (do let cb ← natAt r 0; let (code, dom) ← AIRLean.Rec.cbError t cb; pure (.arr #[nat cb, (code.map nat).getD .null, .bool dom]))
    let (j, bad2) ← rewrite j "host" fun r => do
      match (do
        let a ← r.getArr?
        unless a.size ≥ 16 do throw "the trap has no offset"
        pure (a, (⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← optAt r 3, ← boolAt r 4, ← natAt r 14, ← natAt r 15⟩ : AIRLean.Rec.TrapObs), ← natAt r 6) : Except String _) with
      | .error e => return .error e
      | .ok (a, x, hit) =>
        if let some why := AIRLean.Rec.trapMismatch t x then return .error why
        let some op := opOf x.op | return .error "unknown operation"
        let disp := known op
        let (d, v) ← if !x.write && disp && hit == 1 then before op ((op.bid? x.uid).getD .null) x.off else pure (0, 0)
        return .ok (.arr ((a.set! 5 (.bool disp)).set! 11 (nat d) |>.set! 12 (nat v)))
    let (j, bad3) ← rewrite j "race" fun r => do
      match (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← (← r.getArrVal? 3).getArr?) : Except String _) with
      | .error e => return .error e
      | .ok (na, nb, u, ws) =>
        let ops := (opOf na, opOf nb)
        let bidA := (ops.1.bind (·.bid? u)).getD .null
        let bid := match ops.2.bind (·.bid? u) with | some b => if AIRLean.Rec.truthy b then b else bidA | none => bidA
        return .ok (.arr #[nat na, nat nb, nat u, .arr (← fillWitnesses ops bid bid 0 0 ws)])
    let (j, bad3b) ← rewrite j "alias_race" fun r => do
      match (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6, ← (← r.getArrVal? 7).getArr?) : Except String _) with
      | .error e => return .error e
      | .ok (na, nb, u1, u2, offA, offB, exact, ws) =>
        let ops := (opOf na, opOf nb)
        let ws ← fillWitnesses ops ((ops.1.bind (·.bid? u1)).getD .null) ((ops.2.bind (·.bid? u2)).getD .null) offA offB ws
        return .ok (.arr #[nat na, nat nb, nat u1, nat u2, nat offA, nat offB, .bool exact, .arr ws])
    let (j, bad4) ← rewrite j "launch" fun r => do
      let some a := r.getArr?.toOption | return .error "not a launch row"
      let some n := a[5]?.bind (·.getNat?.toOption) | return .error "the launch names no operation"
      let some op := opOf n | return .error "unknown operation"
      let some q := op.seq | return .error "not a dispatch"
      let rows := (← (← snap).launchRows q op.pso (a[4]?.bind (·.getNat?.toOption))).map fun
        | .ok (.arr xs) => .ok (.arr ([a[5]?, a[6]?].foldl (fun acc v? => match v? with | some v => acc.push v | none => acc) xs))
        | other => other
      match rows[0]? with
      | none => return .error "no dispatch line has this launch's key"
      | some r0 =>
        if rows.all (fun r => (r >>= launchTiers).toOption == (r0 >>= launchTiers).toOption) then return r0
        return .error "the dispatch lines that share this launch's key give other tiers"
    let icb := if asked "race" || asked "alias_race" then AIRLean.Rec.icbOps t idx pid epoch else []
    let cx := Json.mkObj ((["blits", "mtl4", "efault", "opaque"].map fun k => (k, tj.getObjValD k)) ++ [("icb", toJson icb)])
    pure ((j.setObjVal! "trace" ((j.getObjValD "trace").mergeObj tj)).setObjVal! "ctx" cx,
      [("lost", AIRLean.Rec.lostJson im.lost)], bad1 ++ bad2 ++ bad3 ++ bad3b ++ bad4, some (rec, t, pid, epoch))

def sealAnswer (req out : Json) : IO Unit := do
  let reqKernel := jStr req "kernel"
  let emit (source kind tier rule : String) (kernel : String := reqKernel) : IO Unit :=
    if AIRLean.Verdict.Seal.isStrong tier then
      AIRLean.Verdict.Seal.appendRecord { decider := "hazardcheck", source, kind, tier, kernel, rule }
    else pure ()
  let raceRule (wsJson : Json) : String :=
    let hasRaw : Bool := match wsJson with
      | .arr ws => ws.any fun w => match byteOf w with | .ok b => b.backs == some .raw | .error _ => false
      | _ => false
    if hasRaw then "dispatch-race" else "dispatch-race-war-waw"
  for (k, idx) in [("race", 3), ("alias_race", 7)] do
    let (reqs, outs) := ((jArr req k).toArray, (jArr out k).toArray)
    for i in [0:min reqs.size outs.size] do
      if let .ok (.str t) := outs[i]!.getArrVal? 2 then
        emit "hazard" "dispatch-race" t (raceRule ((reqs[i]!.getArrVal? idx).toOption.getD .null))
  for r in jArr out "launch" do
    if let .ok (.str t) := r.getArrVal? 0 then emit "hazard-launch" "launch-limit" t "launch-threads"
    if let .ok (.str t) := r.getArrVal? 1 then emit "hazard-launch" "launch-limit" t "launch-tg-memory"
  for (k, src, kind, rule) in [("gpu_error", "hazard-gpu-error", "gpu-error", "gpu-error"),
      ("host", "hazard-host", "host-race", "host-race"), ("unwritten", "hazard-unwritten", "unwritten-read", "unwritten-read")] do
    for r in jArr out k do if let .str t := r then emit src kind t rule
  for r in jArr out "unwritten_read" do
    if jBool? r "drop" != some true then
      if let some t := jStr? r "tier" then emit "hazard-unwritten" "unwritten-read" t "unwritten-read"
  let (creqs, cans) := ((jArr req "confirm").toArray, (jArr out "confirm").toArray)
  for i in [0:min creqs.size cans.size] do
    match creqs[i]!.getArrVal? 0, cans[i]! with
    | .ok (.str "race"), .str t =>
      let rule := match creqs[i]!.getArrVal? 5 with
        | .ok (.str r) => if r == "dispatch-race" || r == "dispatch-race-war-waw" then r else "dispatch-race"
        | _ => "dispatch-race"
      emit "hazard" "dispatch-race" t rule
    | .ok (.str "launch"), .arr #[.str t, _] => emit "hazard-launch" "launch-limit" t "launch-threads"
    | _, _ => pure ()

def main : IO UInt32 := do
  let c ← AIRLean.HazardBindRead.Cache.new
  runJsonLoopIO (lax := false) (onParseErr := bareErrJson) fun j =>
    try
      match j with
      | .obj _ =>
        let (j, extra, bad, ev) ← withEvents j
        let (j, facts) ← AIRLean.HazardBindRead.request c j ev
        let extra := extra ++ facts ++ (← AIRLean.HazardConflict.answers j) ++
          (← AIRLean.HazardUnwritten.answers j) ++ AIRLean.HazardWalk.answers j ++
          (← AIRLean.PerfWrites.answers j) ++ (← AIRLean.HazardAirFile.answers j)
        match answer j bad with
        | .ok a =>
          let a := bad.foldl (fun a (k, i, why) => setAt (setAt a k i (.str ("!" ++ why))) (k ++ "_why") i (.str "")) a
          let full := a.mergeObj (Json.mkObj extra)
          sealAnswer j full; pure full
        | .error e => pure (bareErrJson e)
      | _ => pure (bareErrJson "request must be a JSON object")
    catch e => pure (bareErrJson (toString e))

end AIRLean.Cmd.HazardCheck
