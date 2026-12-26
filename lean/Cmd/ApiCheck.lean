import Lean.Data.Json
import AIRLean.Api.ApiRulesCheck
import AIRLean.Hazard.HeapAlias
import AIRLean.Rec.Api
import AIRLean.Verdict.Seal
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.ApiCheck

/-! `lake exe airlean-bin apicheck`: Metal API rules (`AIRLean.ApiRules`) over NDJSON requests
(`cbs`, `releases`, `concurrent`, `validation`, `residency`, or recording-backed `events`/`residency_at`).
Exit code 2 on malformed input. -/

open Lean AIRLean.ApiRules AIRLean.JsonUtil AIRLean.Cmd.JsonRpc
open AIRLean.Rec (natAt boolAt optAt)

def rows (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with | .null => pure [] | v => (·.toList) <$> v.getArr?

def howOf (s : String) : How := (How.ofString? s).getD .other

def optBoolAt (j : Json) (i : Nat) : Except String Bool :=
  match j.getArrVal? i with
  | .ok (.bool b) => pure b | .ok .null | .error _ => pure false
  | .ok _ => throw s!"element {i} is not a bool"

def parse (j : Json) : Except String Trace := do
  let cbs ← (← rows j "cbs").mapM fun r => do
    pure (← natAt r 0, ⟨← natAt r 1, ← boolAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← optAt r 6, ← boolAt r 7⟩)
  let releases ← (← rows j "releases").mapM fun r => do
    let relOv ← optBoolAt r 4
    let ps ← (← (← r.getArrVal? 3).getArr?).toList.mapM fun p => do
      pure ⟨← natAt p 0, ← (← p.getArrVal? 1).getInt?, ← boolAt p 2, ← boolAt p 3, relOv || (← optBoolAt p 4)⟩
    pure ⟨← natAt r 0, ← natAt r 1, howOf (← (← r.getArrVal? 2).getStr?), ps⟩
  return { cbs, releases }

def tierStr : Tier → String | .none => "-" | .suspect => "s" | .definite => "d"

def whyJson : ResWhy → Json
  | .complete => .arr #["complete", .arr #[]] | .noCensus => .arr #["no-census", .arr #[]]
  | .incomplete => .arr #["incomplete", .arr #[]] | .unhooked idx => .arr #["unhooked", jNatArr idx]
  | .late => .arr #["late", .arr #[]]

def decideLine (j : Json) : Except String Json := do
  let _ ← j.getObj?
  let t ← parse j
  let uaf := jArrMap (uafRows t) fun (i, k, v, f) => .arr #[i, k, tierStr v, f.seen, f.sig]
  let conc ← (← rows j "concurrent").mapM fun r => do
    pure (Json.str (tierStr (concurrentTier (← natAt r 0) (← natAt r 1))))
  let val := jArrMap (validationRows (← (← rows j "validation").mapM Json.getStr?)) fun (i, k) => .arr #[i, k]
  let res ← (← rows j "residency").mapM fun r => do
    let census ← optOf (← r.getArrVal? 0) fun c => do
      pure (← boolAt c 0, ← (← (← c.getArrVal? 1).getArr?).toList.mapM Json.getStr?)
    pure (whyJson (resWhy census (← boolAt r 1)))
  return Json.mkObj [("uaf", uaf), ("concurrent", .arr conc.toArray), ("validation", val), ("residency", .arr res.toArray)]

def withResidency (j : Json) : IO Json := do
  match j.getObjValD "residency_at" with
  | .null => pure j
  | at_ =>
    let (rec, keys) ← IO.ofExcept (do
      let keys ← (← at_.getArr?).toList.mapM fun r => do pure (← natAt r 0, ← natAt r 1, ← natAt r 2)
      pure (← (j.getObjValD "recording").getStr?, keys) : Except String _)
    let ims ← AIRLean.Rec.metaImages rec (← IO.mkRef #[])
    return j.setObjVal! "residency" (jArrMap keys fun (p, e, q) => AIRLean.Rec.residencyRow ims p e q)

def readBufFirstN (eventsPath : String) (pid epoch : Nat) : IO (Std.HashMap Nat Nat) := do
  let mut out : Std.HashMap Nat Nat := {}
  for line in (← IO.FS.readFile eventsPath).splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let .ok j := Json.parse line | continue
    if jNat j "pid" != pid || jNat j "epoch" != epoch || jGet j "ev" != .str "buffer" then continue
    let (.ok uid, .ok n) := ((j.getObjValD "uid").getNat?, (j.getObjValD "n").getNat?) | continue
    if !out.contains uid then out := out.insert uid n
  return out

private def mkBufRange (u : Nat) (r : Nat × Nat × Nat × Nat × Nat × Bool × Bool) : AIRLean.HeapAlias.BufRange :=
  let (hu, ht, ad, ho, ln, al, un) := r; ⟨u, hu, ht, ad, ho, ln, al, un⟩

/-- Compute `aliasOverlapExact` for `"aliasable"` releases via `AIRLean.HeapAlias.aliasOverlap`. -/
def enrichAliasOverlaps (tb : Json) (acc : AIRLean.Rec.TraceAcc) (eventsPath : String)
    (pid epoch : Nat) : IO Json := do
  let .ok relArr := (tb.getObjValD "releases").getArr? | return tb
  unless relArr.any fun r => r.getArrVal? 2 matches .ok (.str "aliasable") do return tb
  let .ok t := parse tb | return tb
  let bads := badReads t
  let bufFirstN ← readBufFirstN eventsPath pid epoch
  let allRanges := acc.bufRanges.toList.map fun (u, r) => mkBufRange u r
  let outRels := relArr.map fun r =>
    if r.getArrVal? 2 matches .ok (.str "aliasable") then
      match r.getArr?, (r.getArrVal? 0).bind Json.getNat?, (r.getArrVal? 1).bind Json.getNat?,
            (r.getArrVal? 3).bind Json.getArr? with
      | .ok rArr, .ok relN, .ok uid, .ok pendArr =>
        let overlapAllocs : List Nat := match acc.bufRanges.get? uid with
          | none => []
          | some raw1 =>
            let r1 := mkBufRange uid raw1
            allRanges.filterMap fun r2 => do
              let ov ← AIRLean.HeapAlias.aliasOverlap r1 r2
              guard ov.exact
              let allocN ← bufFirstN.get? r2.uid
              guard (relN < allocN)
              pure allocN
        if overlapAllocs.isEmpty then r
        else
          let outPend := pendArr.map fun p =>
            match (p.getArrVal? 0).bind Json.getNat?, p.getArr? with
            | .ok cb, .ok pArr =>
              let ci := (t.cb cb).getD CB.unknown
              let exactBeforeDone := overlapAllocs.any fun allocN =>
                ci.complete.all (allocN < ·) && ci.host.all (allocN < ·) &&
                (commitAfter ci allocN || let fa := flags t bads cb ci allocN; !(fa.seen || fa.sig))
              if exactBeforeDone then .arr (pArr.push (.bool true)) else p
            | _, _ => p
          .arr (rArr.set! 3 (.arr outPend))
      | _, _, _, _ => r
    else r
  return tb.setObjVal! "releases" (.arr outRels)

def answer (j : Json) : IO Json := do
  let _ ← IO.ofExcept j.getObj?
  let j ← withResidency j
  match j.getObjValD "events" with
  | .null => IO.ofExcept (decideLine j)
  | ev =>
    let (rec, pid, epoch, quiet, uses) ← IO.ofExcept (do
      let quiet ← (← rows j "quiet").mapM Json.getNat?
      let uses ← (← rows j "uses").mapM fun r => do pure (← natAt r 0, ← natAt r 1)
      pure (← (← ev.getArrVal? 0).getStr?, ← natAt ev 1, ← natAt ev 2, quiet, uses) : Except String _)
    let some (_, im) := (← AIRLean.Rec.readImages rec (← IO.mkRef #[])).find? (·.1 == (pid, epoch))
      | throw (IO.userError s!"{rec}: no events of process {pid} epoch {epoch}")
    let evPath := s!"{rec}.events.jsonl"
    let tb ← IO.ofExcept (AIRLean.Rec.apiTable evPath im.acc im.validation
      (Std.HashSet.ofList quiet) (Std.HashSet.ofList uses))
    let tb ← enrichAliasOverlaps tb im.acc evPath pid epoch
    let trusted := im.acc.cbsUnique
    let a ← IO.ofExcept (decideLine (j.mergeObj tb))
    let cap : Json → Json | .arr #[i, k, .str "d", f, g] => .arr #[i, k, .str "s", f, g] | r => r
    let a := if trusted then a else a.setObjVal! "uaf" (jArrMap (jArr a "uaf") cap)
    return a.mergeObj (Json.mkObj [("table", tb), ("trusted", .bool trusted)])

/-- Extract `k` from `"Compute Function(k): ..."`, falling back to `"<command buffer>"`. -/
def validationKernel (msg : String) : String :=
  let pfx := "Compute Function("
  if !msg.startsWith pfx then "<command buffer>"
  else match (msg.drop pfx.length).toString.splitOn ")" with
    | k :: tail :: _ => if !k.isEmpty && tail.startsWith ":" then k else "<command buffer>"
    | _ => "<command buffer>"

def sealAnswer (req a : Json) : IO Unit := do
  let emit (source kind : String) (kernel : String := "") :=
    AIRLean.Verdict.Seal.appendRecord { decider := "apicheck", source, kind, tier := "definite", kernel }
  for r in jArr a "uaf" do if r.getArrVal? 2 matches .ok (.str "d") then emit "api-lifetime" "use-after-free"
  for r in jArr a "concurrent" do if r == .str "d" then emit "api-concurrent" "api-concurrent-use"
  let rawMsgs := match (a.getObjValD "table").getObjValD "validation" with
    | .arr arr => arr | _ => (jArr req "validation").toArray
  for r in jArr a "validation" do
    if let .ok (.str kind) := r.getArrVal? 1 then
      let msg := match r.getArrVal? 0 with
        | .ok (.str s) => s
        | .ok v => (v.getNat?.toOption.bind fun idx => rawMsgs[idx]?.bind asStr?).getD ""
        | _ => ""
      emit "api-validation" kind (validationKernel msg)

def main : IO UInt32 :=
  runLinesExitIO fun line => do
    match ← (do let req ← IO.ofExcept (Json.parse line); let v ← answer req; sealAnswer req v; pure v).toBaseIO with
    | .ok v => pure (.ok (some v.compress))
    | .error e => IO.eprintln s!"apicheck: {e}"; pure (.error 2)

end AIRLean.Cmd.ApiCheck
