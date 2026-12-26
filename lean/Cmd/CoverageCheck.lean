import Lean.Data.Json
import AIRLean.Coverage.Rules
import AIRLean.Coverage.Run
import AIRLean.Rec.Launches
import AIRLean.Rec.Signature
import AIRLean.Coverage.Support
import AIRLean.IR.DataDep
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.CoverageCheck

/-! `lake exe airlean-bin coveragecheck`: NDJSON decider for run coverage claims (`AIRLean.Coverage`),
recording gaps, data-dep buffers, AIR support scans, and threshold checks. -/

open Lean AIRLean.Coverage AIRLean.JsonUtil AIRLean.Cmd.JsonRpc
open AIRLean.Rec (natAt boolAt)

def at? (r : Json) (i : Nat) : Except String Json := r.getArrVal? i
def strAt (r : Json) (i : Nat) : Except String String := at? r i >>= Json.getStr?
def keyAt (r : Json) (i : Nat) : Except String Key := do pure (← natAt r i, ← natAt r (i + 1), ← natAt r (i + 2))
def listOf {α} (j : Json) (k : String) (f : Json → Except String α) : Except String (List α) := do
  (← (j.getObjValD k).getArr?).toList.mapM f
def arrMap {α} (v : Json) (f : Json → Except String α) : Except String (List α) := do (← v.getArr?).toList.mapM f

def repOf (v : Json) : Except String (Option Rep) :=
  optOf v fun r => do
    pure ⟨← strAt r 0, ← strAt r 1, ← strAt r 2, ← boolAt r 3, ← boolAt r 4,
      ← natAt r 5, ← natAt r 6, ← boolAt r 7, ← boolAt r 8⟩

def factOf (r : Json) : Except String Fact := do
  let sel ← match ← strAt r 0 with
    | "chosen" => pure Sel.chosen | "filtered" => pure .filtered | "unchanged" => pure .unchanged
    | s => throw s!"unknown selection {s}"
  pure ⟨sel, ← repOf (← at? r 1), ← boolAt r 2, ← optOf (← at? r 3) Json.getStr?⟩

def counter (m : List (String × Nat)) : Json := Json.mkObj (m.map fun (k, n) => (k, toJson n))

def claimsJson (c : Claims) : Json :=
  Json.mkObj [("launches", c.launches), ("full", c.full), ("sampled", jNatArr c.sampled),
    ("time_limited", jNatArr c.timeLimited), ("generated", c.generated),
    ("represented", c.represented), ("apple_replayed", c.appleReplayed),
    ("not_analysed", counter c.notAnalysed), ("apple_not_replayed", counter c.appleNotReplayed)]

def withLaunches (fs : List Fact) (keys : List (Nat × Nat × Nat)) (ls : Array AIRLean.Rec.Launch) :
    Except String (List Fact) := do
  unless keys.length == fs.length && keys == ls.toList.map (·.1) do
    throw s!"the {fs.length} launches are not the recording's {ls.size} launches in file order"
  return (fs.zip ls.toList).map fun (f, _, total, skipped) => { f with skipped, rep := f.rep.map ({ · with total }) }

def repIn (sigOf : Key → Json → IO Nat) (r : Json) : IO RepIn := do
  let (k, how, uns, err, ll, run, tl, ex, line) ← IO.ofExcept (do
    pure (← keyAt r 0, ← strAt r 4, ← strAt r 5, ← strAt r 6, ← boolAt r 7,
      ← natAt r 8, ← boolAt r 9, ← boolAt r 10, ← at? r 3))
  pure ⟨k, ← sigOf k line, how, uns, err, ll, run, tl, ex⟩

def replayIn (r : Json) : Except String ReplayIn := do pure ⟨← keyAt r 0, ← strAt r 3, ← boolAt r 4, ← strAt r 5⟩

def runAnswer (sem : Bool) (j : Json) (rec : String) : IO Json := do
  let (ls, tab) ← AIRLean.Rec.launchSigs rec
  let keys ← IO.ofExcept (listOf j "launches" (keyAt · 0))
  unless keys == ls.toList.map (·.key) do
    throw (IO.userError s!"the {keys.length} launches are not the recording's {ls.size} launches in file order")
  let launches : List LaunchIn := ls.toList.map fun l => ⟨l.key, l.sig, l.total, l.skipped, l.apple⟩
  let byKey : Std.HashMap Key (List Nat) := ls.foldl (fun m l => m.insert l.key (l.sig :: m.getD l.key [])) {}
  let tab ← IO.mkRef tab
  let sigOf (k : Key) (line : Json) : IO Nat := do
    if !line.isNull then
      let (n, t) ← (← tab.get).ofLine line; tab.set t; return n
    match (byKey.getD k []).eraseDups with
    | [n] => return n
    | [] => let (n, t) := (← tab.get).number s!"report {k}"; tab.set t; return n
    | _ => throw (IO.userError s!"the report of launch {k} needs its dispatch line: that key names launches of different signatures")
  let reports ← (← IO.ofExcept (listOf j "reports" pure)).mapM (repIn sigOf)
  let only ← IO.ofExcept (optOf (j.getObjValD "only") (arrMap · (keyAt · 0)))
  let repPairs := (← IO.ofExcept (optOf (j.getObjValD "rep_of") (arrMap · fun p => do pure (← keyAt p 0, ← keyAt p 3)))).getD []
  let r : RunIn := ⟨launches, only, ← IO.ofExcept (listOf j "unchanged" (keyAt · 0)), reports,
    ← IO.ofExcept (listOf j "replays" replayIn), repPairs⟩
  let (fs, c) := (runFacts r, claims sem (runFacts r))
  let part (i : Nat) : Json := match fs[i]?.bind (·.rep) with
    | some p => .arr #[toJson i, toJson p.run, toJson p.total]
    | none => .arr #[toJson i]
  pure ((claimsJson c).setObjVal! "sampled" (jArrMap c.sampled part)
    |>.setObjVal! "time_limited" (jArrMap c.timeLimited part)
    |>.setObjVal! "replay_failed" (counter (replayFailed r)))

def answer (j : Json) (ls : Option (Array AIRLean.Rec.Launch)) : Except String Json := do
  match j.getObjValD "below" with
  | .null =>
    let sem ← (j.getObjValD "sem").getBool?
    let fs ← listOf j "launches" factOf
    let fs ← match ls with
      | none => pure fs
      | some ls => withLaunches fs (← listOf j "keys" (keyAt · 0)) ls
    pure (claimsJson (claims sem fs))
  | b => pure (Json.mkObj [("below", .bool (below (← natAt b 0) (← natAt b 1) (← natAt b 2) (← natAt b 3)))])

def answerIO (j : Json) : IO Json := do
  let rec? ← IO.ofExcept (optOf (j.getObjValD "recording") Json.getStr?)
  if let .str rec := j.getObjValD "gaps" then
    let (gs, inc) ← AIRLean.Rec.recordingGaps rec
    return Json.mkObj [("gaps", .arr (gs.map AIRLean.Rec.Gap.toJson)), ("incomplete", .bool inc)]
  if let .str path := j.getObjValD "data_dep" then
    let kernel ← IO.ofExcept ((j.getObjValD "kernel").getStr?)
    return match AIRLean.IR.Kernel.parseKernel (← IO.FS.readBinFile path) kernel with
      | .ok m => Json.mkObj [("buffers", jNatArr (AIRLean.IR.DataDep.dataDepBuffers m kernel))]
      | .error e => Json.mkObj [("parse_error", .str s!"{e.line}: {e.msg}")]
  if let .str path := j.getObjValD "support" then
    let only ← IO.ofExcept (optOf (j.getObjValD "kernels") (arrMap · Json.getStr?))
    let res ← IO.ofExcept (AIRLean.Coverage.Support.scan (← IO.FS.readBinFile path) only)
    return Json.mkObj [("support", jArrMap res fun (k, cs) => .arr #[.str k, jStrArr cs])]
  if let .obj _ := j.getObjValD "run" then
    let some rec := rec? | throw (IO.userError "a run needs its recording")
    return ← runAnswer (← IO.ofExcept (j.getObjValD "sem").getBool?) (j.getObjValD "run") rec
  let ls ← match rec? with | some rec => some <$> AIRLean.Rec.launches rec | none => pure none
  IO.ofExcept (answer j ls)

def main : IO UInt32 :=
  runJsonLoopIO (lax := false) (onParseErr := bareErrJson) fun j =>
    try answerIO j catch e => pure (bareErrJson (toString e))

end AIRLean.Cmd.CoverageCheck
