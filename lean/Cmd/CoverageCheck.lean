import Lean.Data.Json
import AIRLean.Coverage.Rules
import AIRLean.Coverage.Run
import AIRLean.Rec.Launches
import AIRLean.Rec.Signature
import AIRLean.Coverage.Support
import AIRLean.IR.DataDep

namespace AIRLean.Cmd.CoverageCheck

/-!
`lake exe airlean-bin coveragecheck`: JSON decider computing run coverage claims via
`AIRLean.Coverage` for the Lean-native pipeline. Input: one JSON object per line; output: one
JSON object per line, in order (`{"error": ...}` for a request it cannot read).

* `{"sem": b, "launches": [[sel, rep, skipped, replay]]}`, `sel` one of `"chosen"`,
  `"filtered"`, `"unchanged"`; `rep` null or `[how, unsupported, error, ll, own, run, total,
  time_limited, exact]` (`AIRLean.Coverage.Rep`, empty strings for none); `replay` null or a
  string → `{"launches", "full", "sampled": [i], "time_limited": [i], "generated",
  "represented", "apple_replayed", "not_analysed": {reason: n}, "apple_not_replayed":
  {reason: n}}` (`AIRLean.Coverage.claims`; `i` a position in `launches`)
  With `"recording": REC` and `"keys": [[pid, epoch, seq]]` (one per launch), the launches must
  be the recording's dispatch lines in file order, and each launch's threadgroups in the grid
  (`total`) and `skipped` are read from the recording (`AIRLean.Rec.launches`),
  not taken from the facts
* `{"sem": b, "recording": REC, "run": {"launches": [[pid, epoch, seq]], "only": null or [[pid,
  epoch, seq]], "unchanged": [[pid, epoch, seq]], "reports": [[pid, epoch, seq, line, how,
  unsupported, error, ll, run, time_limited, exact]], "replays": [[pid, epoch, seq, status, exact,
  why]]}}`: what the run gathered (`AIRLean.Coverage.RunIn`) → the counts of its facts
  (`AIRLean.Coverage.runFacts`), as above but with `sampled` and `time_limited` as `[i, run,
  total]`, and `"replay_failed": {reason: n}`. The launches must be the recording's dispatch lines
  in file order; each launch's threadgroups, `skipped`, launch signature and Apple flag are read
  from the recording (`AIRLean.Rec.launchSigs`). A report names the launch it ran by its key; its
  `line` (serialized dispatch JSON object, else null) is needed only when the key names launches of different
  signatures, and its signature is then the line's
* `{"support": PATH, "kernels": null or [name]}`: the constructs of the kernels of the `.ll` file
  PATH (all, or those named) that stop the Lean finder (`AIRLean.Coverage.Support.scan`) →
  `{"support": [[kernel, [construct]]]}`, kernels in name order; a file that does not parse →
  `{"error": MESSAGE}`.
* `{"below": [full, launches, num, den]}` → `{"below": b}` (`AIRLean.Coverage.below`)
-/

open Lean AIRLean.Coverage

def at? (r : Json) (i : Nat) : Except String Json := r.getArrVal? i

def strAt (r : Json) (i : Nat) : Except String String := at? r i >>= Json.getStr?

def natAt (r : Json) (i : Nat) : Except String Nat := at? r i >>= Json.getNat?

def boolAt (r : Json) (i : Nat) : Except String Bool := at? r i >>= Json.getBool?

def repOf : Json → Except String (Option Rep)
  | .null => pure none
  | r => do
    pure (some ⟨← strAt r 0, ← strAt r 1, ← strAt r 2, ← boolAt r 3, ← boolAt r 4, ← natAt r 5,
      ← natAt r 6, ← boolAt r 7, ← boolAt r 8⟩)

def factOf (r : Json) : Except String Fact := do
  let sel ← match ← strAt r 0 with
    | "chosen" => pure Sel.chosen
    | "filtered" => pure .filtered
    | "unchanged" => pure .unchanged
    | s => throw s!"unknown selection {s}"
  let replay ← match ← at? r 3 with
    | .null => pure none
    | v => some <$> v.getStr?
  pure ⟨sel, ← repOf (← at? r 1), ← boolAt r 2, replay⟩

def nats (l : List Nat) : Json := .arr (l.map fun n => toJson n).toArray

def counter (m : List (String × Nat)) : Json := Json.mkObj (m.map fun (k, n) => (k, toJson n))

def claimsJson (c : Claims) : Json :=
  Json.mkObj [("launches", c.launches), ("full", c.full), ("sampled", nats c.sampled),
    ("time_limited", nats c.timeLimited), ("generated", c.generated),
    ("represented", c.represented), ("apple_replayed", c.appleReplayed),
    ("not_analysed", counter c.notAnalysed), ("apple_not_replayed", counter c.appleNotReplayed)]

/-- Facts `fs` of the launches `keys` with the grids and `skipped` of the recording's launches
`ls`, which must be the same launches in the same order. -/
def withLaunches (fs : List Fact) (keys : List (Nat × Nat × Nat)) (ls : Array AIRLean.Rec.Launch) :
    Except String (List Fact) := do
  unless keys.length == fs.length && keys == ls.toList.map (·.1) do
    throw s!"the {fs.length} launches are not the recording's {ls.size} launches in file order"
  return (fs.zip ls.toList).map fun (f, _, total, skipped) =>
    { f with skipped, rep := f.rep.map ({ · with total }) }

def keyAt (r : Json) (i : Nat) : Except String Key := do
  pure (← natAt r i, ← natAt r (i + 1), ← natAt r (i + 2))

def natsAt (r : Json) (i : Nat) : Except String (Array Nat) := do
  (← (← at? r i).getArr?).mapM Json.getNat?

/-- A report: its key, the signature of the launch it ran (`sigOf`), what it says. -/
def repIn (sigOf : Key → Json → IO Nat) (r : Json) : IO RepIn := do
  let k ← IO.ofExcept (keyAt r 0)
  let x ← IO.ofExcept (do pure (← strAt r 4, ← strAt r 5, ← strAt r 6, ← boolAt r 7, ← natAt r 8,
    ← boolAt r 9, ← boolAt r 10))
  let (how, uns, err, ll, run, tl, ex) := x
  pure ⟨k, ← sigOf k (← IO.ofExcept (at? r 3)), how, uns, err, ll, run, tl, ex⟩

def replayIn (r : Json) : Except String ReplayIn := do
  pure ⟨← keyAt r 0, ← strAt r 3, ← boolAt r 4, ← strAt r 5⟩

def listOf {α} (j : Json) (k : String) (f : Json → Except String α) : Except String (List α) := do
  (← (j.getObjValD k).getArr?).toList.mapM f

/-- The counts of a run (`"run"`) of recording `rec`. -/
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
      let (n, t) ← (← tab.get).ofLine line
      tab.set t
      return n
    match (byKey.getD k []).eraseDups with
    | [n] => return n
    | [] =>   -- not a recorded launch: its report stands for none
      let (n, t) := (← tab.get).number s!"report {k}"
      tab.set t
      return n
    | _ => throw (IO.userError s!"the report of launch {k} needs its dispatch line: that key names launches of different signatures")
  let reports ← ((j.getObjValD "reports").getArr? |> IO.ofExcept) >>= (·.toList.mapM (repIn sigOf))
  let only ← IO.ofExcept (match j.getObjValD "only" with
    | .null => pure none
    | o => do pure (some (← (← o.getArr?).toList.mapM (keyAt · 0))))
  let repPairs ← IO.ofExcept (match j.getObjValD "rep_of" with
    | .null => pure []
    | o => do (← o.getArr?).toList.mapM fun p => do pure (← keyAt p 0, ← keyAt p 3))
  let r : RunIn := ⟨launches, only, ← IO.ofExcept (listOf j "unchanged" (keyAt · 0)), reports,
    ← IO.ofExcept (listOf j "replays" replayIn), repPairs⟩
  let fs := runFacts r
  let c := claims sem fs
  let part (i : Nat) : Json := match (fs[i]?.bind (·.rep)) with
    | some p => .arr #[toJson i, toJson p.run, toJson p.total]
    | none => .arr #[toJson i]
  pure ((claimsJson c).setObjVal! "sampled" (.arr (c.sampled.map part).toArray)
    |>.setObjVal! "time_limited" (.arr (c.timeLimited.map part).toArray)
    |>.setObjVal! "replay_failed" (counter (replayFailed r)))

/-- The answer to a request without a run (`"launches"` or `"below"`); `ls`: the launches of the
recording it names. -/
def answer (j : Json) (ls : Option (Array AIRLean.Rec.Launch)) : Except String Json := do
  match j.getObjValD "below" with
  | .null =>
    let sem ← (j.getObjValD "sem").getBool?
    let fs ← (← (j.getObjValD "launches").getArr?).toList.mapM factOf
    let fs ← match ls with
      | none => pure fs
      | some ls => withLaunches fs (← (← (j.getObjValD "keys").getArr?).toList.mapM fun k => do
          pure (← natAt k 0, ← natAt k 1, ← natAt k 2)) ls
    pure (claimsJson (claims sem fs))
  | b => pure (Json.mkObj [("below", .bool (below (← natAt b 0) (← natAt b 1) (← natAt b 2) (← natAt b 3)))])

/-- The answer to request `j`. -/
def answerIO (j : Json) : IO Json := do
  let rec? ← IO.ofExcept (match j.getObjValD "recording" with
    | .null => pure none
    | r => some <$> r.getStr?)
  if let .str rec := j.getObjValD "gaps" then
    let (gs, inc) ← AIRLean.Rec.recordingGaps rec
    return Json.mkObj [
      ("gaps", .arr (gs.map AIRLean.Rec.Gap.toJson)),
      ("incomplete", .bool inc)]
  if let .str path := j.getObjValD "data_dep" then
    let kernel ← IO.ofExcept ((j.getObjValD "kernel").getStr?)
    match AIRLean.IR.Kernel.parseKernel (← IO.FS.readBinFile path) kernel with
    | .ok m =>
      let bufs := AIRLean.IR.DataDep.dataDepBuffers m kernel
      return Json.mkObj [("buffers", .arr (bufs.map toJson).toArray)]
    | .error e =>
      return Json.mkObj [("parse_error", .str s!"{e.line}: {e.msg}")]
  if let .str path := j.getObjValD "support" then
    let only ← IO.ofExcept (match j.getObjValD "kernels" with
      | .null => pure none
      | ks => do pure (some (← (← ks.getArr?).toList.mapM (·.getStr?))))
    let res ← IO.ofExcept (AIRLean.Coverage.Support.scan (← IO.FS.readBinFile path) only)
    return Json.mkObj [("support", .arr (res.map fun (k, cs) =>
      Json.arr #[.str k, .arr (cs.map Json.str).toArray]).toArray)]
  if let .obj _ := j.getObjValD "run" then
    let some rec := rec? | throw (IO.userError "a run needs its recording")
    return ← runAnswer (← IO.ofExcept (j.getObjValD "sem").getBool?) (j.getObjValD "run") rec
  let ls ← match rec? with
    | some rec => some <$> AIRLean.Rec.launches rec
    | none => pure none
  IO.ofExcept (answer j ls)

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  unless t.isEmpty do
    let res ← try
        match Json.parse t with
        | .error e => pure (Json.mkObj [("error", .str e)])
        | .ok j => answerIO j
      catch e => pure (Json.mkObj [("error", .str (toString e))])
    out.putStrLn res.compress
    out.flush
  loop inp out

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0

end AIRLean.Cmd.CoverageCheck
