import Lean.Data.Json
import AIRLean.Api.ApiRulesCheck
import AIRLean.Rec.Api
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.ApiCheck

/-!
`lake exe airlean-bin apicheck`: the Metal API rules (`AIRLean.ApiRules`) on tables of recorded events, one
JSON object per input line (written by `apicheck.table`), one JSON object per output line.

Input keys, each optional (`null` = unknown):
`cbs [[cb, q, unretained, commit, enqueue, host, complete, sig]]`,
`releases [[n, uid, how, [[cb, status, committed, access], ...]]]` (`how`: "free", "volatile",
"empty"),
`concurrent [[tid, other_tid]]`, `validation [message]`,
`residency [[census, late]]` (`census`: `null`, or `[complete, [selector, ...]]`).
With `events: [rec, pid, epoch]` the table of that process image is read from the recording
(`AIRLean.Rec.apiTable`) instead of `cbs`, `releases`, `concurrent` and
`validation`, with the AIR's `quiet: [n]` and `uses: [[n, uid]]`; the answer then has `table`, what
was read, and `trusted`: false when a command buffer id repeats (an exec recorded before format
1.1), which leaves every use-after-free at most SUSPECT.
With `recording: rec` and `residency_at: [[pid, epoch, seq]]` the `residency` rows of those
launches are read from the recording's meta file (`AIRLean.Rec.residencyRow`) instead.
Output: `uaf [[release, pending, tier, seen, sig]]` (`uafRows`; tier "-", "s" or "d"),
`concurrent [tier]` (`concurrentTier`), `validation [[message, kind]]` (`validationRows`),
`residency [[why, [selector index, ...]]]` (`resWhy`). Exit code 2 on malformed input.
-/

open Lean AIRLean.ApiRules
open AIRLean.Rec (natAt boolAt optAt)

def rows (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with
  | Json.null => pure []
  | v => return (← v.getArr?).toList

def howOf : String → How
  | "free" => .free | "allocator_reset" => .allocatorReset | "volatile" => .volatile
  | "empty" => .empty | _ => .other

def parse (j : Json) : Except String Trace := do
  let cbs ← (← rows j "cbs").mapM fun r => do
    pure (← natAt r 0, ⟨← natAt r 1, ← boolAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5,
      ← optAt r 6, ← boolAt r 7⟩)
  let releases ← (← rows j "releases").mapM fun r => do
    let ps ← (← (← r.getArrVal? 3).getArr?).toList.mapM fun p => do
      pure ⟨← natAt p 0, ← (← p.getArrVal? 1).getInt?, ← boolAt p 2, ← boolAt p 3⟩
    pure ⟨← natAt r 0, ← natAt r 1, howOf (← (← r.getArrVal? 2).getStr?), ps⟩
  return { cbs, releases }

def tierStr : Tier → String
  | .none => "-" | .suspect => "s" | .definite => "d"

def whyJson : ResWhy → Json
  | .complete => Json.arr #["complete", Json.arr #[]]
  | .noCensus => Json.arr #["no-census", Json.arr #[]]
  | .incomplete => Json.arr #["incomplete", Json.arr #[]]
  | .unhooked idx => Json.arr #["unhooked", Json.arr (idx.map fun (i : Nat) => toJson i).toArray]
  | .late => Json.arr #["late", Json.arr #[]]

def decideLine (j : Json) : Except String Json := do
  let _ ← j.getObj?
  let t ← parse j
  let uaf := (uafRows t).map fun (i, k, v, f) =>
    Json.arr #[i, k, tierStr v, f.seen, f.sig]
  let conc ← (← rows j "concurrent").mapM fun r => do
    pure (Json.str (tierStr (concurrentTier (← natAt r 0) (← natAt r 1))))
  let msgs ← (← rows j "validation").mapM Json.getStr?
  let val := (validationRows msgs).map fun (i, k) => Json.arr #[i, k]
  let res ← (← rows j "residency").mapM fun r => do
    let census ← match ← r.getArrVal? 0 with
      | Json.null => pure none
      | c => pure (some (← boolAt c 0, ← (← (← c.getArrVal? 1).getArr?).toList.mapM Json.getStr?))
    pure (whyJson (resWhy census (← boolAt r 1)))
  return Json.mkObj [("uaf", Json.arr uaf.toArray), ("concurrent", Json.arr conc.toArray),
    ("validation", Json.arr val.toArray), ("residency", Json.arr res.toArray)]

/-- Request `j` with the residency rows of the launches its `residency_at` names read from
its `recording`. -/
def withResidency (j : Json) : IO Json := do
  match j.getObjValD "residency_at" with
  | Json.null => pure j
  | at_ =>
    let (rec, keys) ← IO.ofExcept (do
      let keys ← (← at_.getArr?).toList.mapM fun r => do pure (← natAt r 0, ← natAt r 1, ← natAt r 2)
      pure (← (j.getObjValD "recording").getStr?, keys) : Except String _)
    let ims ← AIRLean.Rec.metaImages rec (← IO.mkRef #[])
    return j.setObjVal! "residency" (Json.arr (keys.map fun (p, e, q) => AIRLean.Rec.residencyRow ims p e q).toArray)

/-- The answer to request `j`, reading the table from the recording its `events` names. -/
def answer (j : Json) : IO Json := do
  let _ ← IO.ofExcept j.getObj?
  let j ← withResidency j
  match j.getObjValD "events" with
  | Json.null => IO.ofExcept (decideLine j)
  | ev =>
    let (rec, pid, epoch, quiet, uses) ← IO.ofExcept (do
      let quiet ← (← rows j "quiet").mapM Json.getNat?
      let uses ← (← rows j "uses").mapM fun r => do pure (← natAt r 0, ← natAt r 1)
      pure (← (← ev.getArrVal? 0).getStr?, ← natAt ev 1, ← natAt ev 2, quiet, uses) : Except String _)
    let some (_, im) := (← AIRLean.Rec.readImages rec (← IO.mkRef #[])).find? (·.1 == (pid, epoch))
      | throw (IO.userError s!"{rec}: no events of process {pid} epoch {epoch}")
    let tb ← IO.ofExcept (AIRLean.Rec.apiTable s!"{rec}.events.jsonl" im.acc im.validation
      (Std.HashSet.ofList quiet) (Std.HashSet.ofList uses))
    let trusted := im.acc.cbsUnique
    let a ← IO.ofExcept (decideLine (j.mergeObj tb))
    let cap : Json → Json
      | Json.arr #[i, k, Json.str "d", f, g] => Json.arr #[i, k, Json.str "s", f, g]
      | r => r
    let a := if trusted then a else
      a.setObjVal! "uaf" (Json.arr ((a.getObjValD "uaf").getArr?.toOption.getD #[] |>.map cap))
    return a.mergeObj (Json.mkObj [("table", tb), ("trusted", Json.bool trusted)])

/-- Extract `k` from a Metal API validation message `"Compute Function(k): ..."`,
matching `^Compute Function\(([^)]+)\):` and falling back to `"<command buffer>"`. -/
def validationKernel (msg : String) : String :=
  let pfx := "Compute Function("
  if !msg.startsWith pfx then "<command buffer>"
  else
    let rest := (msg.drop pfx.length).toString
    match rest.splitOn ")" with
    | k :: tail :: _ =>
      if !k.isEmpty && tail.startsWith ":" then k else "<command buffer>"
    | _ => "<command buffer>"

def sealAnswer (req a : Json) : IO Unit := do
  for r in (a.getObjValD "uaf").getArr?.toOption.getD #[] do
    if r.getArrVal? 2 matches .ok (Json.str "d") then
      AIRLean.Verdict.Seal.appendRecord
        { decider := "apicheck", source := "api-lifetime", kind := "use-after-free", tier := "definite" }
  for r in (a.getObjValD "concurrent").getArr?.toOption.getD #[] do
    if r == Json.str "d" then
      AIRLean.Verdict.Seal.appendRecord
        { decider := "apicheck", source := "api-concurrent", kind := "api-concurrent-use", tier := "definite" }
  let rawMsgs := match (a.getObjValD "table").getObjValD "validation" with
    | Json.arr arr => arr
    | _ => (req.getObjValD "validation").getArr?.toOption.getD #[]
  for r in (a.getObjValD "validation").getArr?.toOption.getD #[] do
    if let .ok (.str kind) := r.getArrVal? 1 then
      let msg := match r.getArrVal? 0 with
        | .ok (.str s) => s
        | .ok v => match v.getNat? with
          | .ok idx => (rawMsgs[idx]?.bind fun m => m.getStr?.toOption).getD ""
          | .error _ => ""
        | _ => ""
      AIRLean.Verdict.Seal.appendRecord
        { decider := "apicheck", source := "api-validation", kind, tier := "definite",
          kernel := validationKernel msg }

partial def loop (inp out : IO.FS.Stream) : IO UInt32 := do
  let line ← inp.getLine
  if line.isEmpty then return 0
  if line.trimAscii.isEmpty then return ← loop inp out
  match ← (do
      let req ← IO.ofExcept (Json.parse line)
      let v ← answer req
      sealAnswer req v
      pure v).toBaseIO with
  | .ok v => out.putStrLn v.compress; out.flush; loop inp out
  | .error e => IO.eprintln s!"apicheck: {e}"; return 2

def main : IO UInt32 := do loop (← IO.getStdin) (← IO.getStdout)

end AIRLean.Cmd.ApiCheck
