import AIRLean.Rec.Recording
import AIRLean.Rec.Trace
import AIRLean.Rec.Launches
import AIRLean.Rec.Signature
import AIRLean.Rec.Api
import AIRLean.Rec.Observe
import AIRLean.JsonUtil

namespace AIRLean.Cmd.RecRead

/-! `lake exe airlean-test recread`: batch recording reader oracle for differential tests
(`dump`, `trace`, `launches`, `sigs`, `obs`, `gaps`, `before`, `sha256`, `inflate`). -/

open Lean AIRLean.Rec AIRLean.JsonUtil

def bytesJson (r : Recording) : Option Src → IO Json
  | none => pure .null
  | some s => do
    let b ← r.bytes s
    return .arr #[(b.size : Json), .str (Sha256.hex (Sha256.hash b))]

def bindingJson (r : Recording) (b : Binding) : IO Json := do
  return Json.mkObj [
    ("index", (b.index : Json)), ("offset", (b.offset : Json)), ("length", (b.length : Json)),
    ("buffer_id", .str b.bufferId), ("alloc_length", jOptNat b.allocLength),
    ("gpu_address", jOptNat b.gpuAddress), ("valid", .bool b.valid),
    ("data", ← bytesJson r b.data), ("before", ← bytesJson r b.before),
    ("unordered", jOpt (fun u => .arr (u.map fun (i : Int) => Json.num i)) b.unordered),
    ("extent", jOpt (fun (lo, hi) => .arr #[Json.num lo, Json.num hi, jOptStr b.extentSrc]) b.extent)]

def dispatchJson (r : Recording) (d : Dispatch) : IO Json := do
  return Json.mkObj [
    ("key", jNatArr [d.pid, d.epoch, d.seq]), ("kernel", .str d.kernel), ("kind", .str d.dispatchKind),
    ("grid", jNatArr d.grid.toList), ("tpt", jNatArr d.tpt.toList), ("library_kind", .str d.libraryKind),
    ("library_path", jOptStr d.libraryPath),
    ("source", jOpt (fun s => .str (Sha256.hex (Sha256.hash s.toUTF8))) d.source),
    ("cb", (d.commandBuffer : Json)), ("origin", .str d.origin),
    ("buffers", .arr (← d.buffers.mapM (bindingJson r))),
    ("resources", .arr (← d.resources.mapM (bindingJson r))),
    ("bytes_args", .arr (d.bytesArgs.map fun (i, b) => .arr #[(i : Json), .str (Sha256.hex (Sha256.hash b))]))]

private def emitRecStream (rec : String) (f : IO.FS.Stream → IO Unit) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj [("recording", .str rec)]).compress
  try f out
  catch e => out.putStrLn (Json.mkObj [("error", .str (toString e))]).compress

private def emitRecLine (rec : String) (f : IO (List (String × Json))) : IO Unit := do
  let line ← try pure (Json.mkObj (("recording", .str rec) :: (← f)))
    catch e => pure (Json.mkObj [("recording", .str rec), ("error", .str (toString e))])
  (← IO.getStdout).putStrLn line.compress

def dump (rec : String) : IO Unit := emitRecStream rec fun out => do
  let r ← Recording.open rec
  r.forDispatches () fun _ _ _ d => do out.putStrLn (← dispatchJson r d).compress
  forEvents rec r.notes () fun _ e => do
    out.putStrLn (Json.mkObj [("event", .arr #[jGet e "pid", jGet e "epoch", jGet e "n", jGet e "ev"])]).compress
  out.putStrLn (Json.mkObj [("notes", ((← r.notes.get).size : Json))]).compress

def traces (rec : String) : IO Unit := emitRecStream rec fun out => do
  for ((pid, epoch), t) in ← readTraces rec (← IO.mkRef #[]) do
    out.putStrLn (Json.mkObj [("image", jNatArr [pid, epoch]), ("trace", t)]).compress

def launchesOf (rec : String) : IO Unit := emitRecLine rec do
  let ls ← launches rec
  pure [("launches", .arr (ls.map fun ((p, e, s), n, sk) =>
    .arr #[(p : Json), (e : Json), (s : Json), (n : Json), .bool sk]))]

def sigsOf (rec : String) : IO Unit := emitRecLine rec do
  let (ls, _) ← launchSigs rec
  pure [("sigs", .arr (ls.map fun l => .arr #[(l.sig : Json), .bool l.apple]))]

/-- SHA-256 of `b` fed to `State.update` in pieces of 1, 2, 3, ... bytes. -/
def piecewise (b : ByteArray) : ByteArray := Id.run do
  let mut s := Sha256.init; let mut i := 0; let mut k := 1
  while i < b.size do
    s := s.update (b.extract i (i + k)); i := i + k; k := k + 1
  return s.finish

def eachLine (f : String → IO Unit) : IO Unit := do
  let stdin ← IO.getStdin; let out ← IO.getStdout
  while true do
    let line ← stdin.getLine
    if line.isEmpty then break
    f line.trimAsciiEnd.toString
    out.flush

def obs (rec : String) : IO Unit := emitRecStream rec fun out => do
  let ims ← readImages rec (← IO.mkRef #[])
  let idx ← lineIndex rec (ims.map (·.1))
  for ((pid, epoch), im) in ims do
    let t := im.acc
    let api ← IO.ofExcept (apiTable s!"{rec}.events.jsonl" t im.validation {} {})
    let ids := t.cbIds.foldl (fun (l : Array Nat) c => if l.contains c then l else l.push c) #[]
    let errs := ids.filterMap fun cb => match cbError t cb with
      | .ok (code, dom) => some (Json.arr #[(cb : Json), jOptNat code, .bool dom])
      | .error _ => none
    let traps := t.traps.map fun (n, e) =>
      Json.arr #[(n : Json), field e "uid", field e "off", .bool (truthy (field e "write")),
        .arr (jArr e "cbs").toArray]
    let s ← Snapshots.open rec idx pid epoch
    let launches ← t.opRows.filterMapM fun op => do
      match op.dispatch, op.seq with
      | true, some q => match ← s.launchRows q op.pso none with
        | #[r] => pure (some (Json.arr #[(op.n : Json), match r with | .ok r => r | .error e => .str e]))
        | _ => pure none
      | _, _ => pure none
    out.putStrLn (Json.mkObj [("image", jNatArr [pid, epoch]), ("api", api),
      ("icb", toJson (icbOps t idx pid epoch)), ("errors", .arr errs), ("traps", .arr traps),
      ("launches", .arr launches)]).compress

def beforeOf (rec : String) : IO Unit := do
  let out ← IO.getStdout
  let ims ← readImages rec (← IO.mkRef #[])
  let s ← Snapshots.open rec (← lineIndex rec (ims.map (·.1))) 0 0
  eachLine fun l => do
    match l.splitOn " " with
    | [p, e, q, o, bid] => match p.toNat?, e.toNat?, q.toNat?, o.toNat? with
      | some p, some e, some q, some o =>
        match ← ({ s with pid := p, epoch := e }).dispatch q with
        | some d => let (v, ok) ← inputByte s.r d bid o; out.putStrLn s!"{v} {ok}"
        | none => out.putStrLn "none"
      | _, _, _, _ => out.putStrLn "error bad input"
    | _ => out.putStrLn "error bad input"

def gapsOf (rec : String) : IO Unit := emitRecLine rec do
  let (gs, inc) ← recordingGaps rec
  pure [("gaps", .arr (gs.map Gap.toJson)), ("incomplete", .bool inc)]

private def recCmds : List (String × (String → IO Unit)) :=
  [("dump", dump), ("trace", traces), ("launches", launchesOf),
   ("sigs", sigsOf), ("obs", obs), ("gaps", gapsOf)]

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["before", rec] => beforeOf rec
  | ["sha256"] => eachLine fun l => do
    match Codec.unhex l with
    | .ok b =>
      let h := Sha256.hash b
      out.putStrLn (if piecewise b == h then Sha256.hex h else "error incremental")
    | .error e => out.putStrLn s!"error {e}"
  | ["inflate"] => eachLine fun l => do
    match l.splitOn " " with
    | [n, h] => match n.toNat?, Codec.unhex h with
      | some n, .ok b => match Inflate.zlib b n with
        | .ok v => out.putStrLn (Sha256.hex (Sha256.hash v))
        | .error e => out.putStrLn s!"error {e}"
      | _, _ => out.putStrLn "error bad input"
    | _ => out.putStrLn "error bad input"
  | cmd :: recs =>
    match recCmds.lookup cmd with
    | some fn => recs.forM fn
    | none =>
      IO.eprintln "usage: recread dump|trace|launches|sigs|obs|gaps REC... | recread before REC | recread sha256 | recread inflate"
      return 2
  | [] =>
    IO.eprintln "usage: recread dump|trace|launches|sigs|obs|gaps REC... | recread before REC | recread sha256 | recread inflate"
    return 2
  out.flush
  return 0

end AIRLean.Cmd.RecRead
