import AIRLean.Rec.Recording
import AIRLean.Rec.Trace
import AIRLean.Rec.Launches
import AIRLean.Rec.Signature
import AIRLean.Rec.Api
import AIRLean.Rec.Observe

namespace AIRLean.Cmd.RecRead

/-!
`lake exe airlean-test recread`: the recording reader of `AIRLean.Rec`, driven in batch by
`tests/lean/test_lean_rec.py` to compare it with `airlean/record/reader.py`.

- `recread dump REC...`: per recording a line `{"recording": REC}`, then one JSON line per
  dispatch (key, kernel, kind, grid, threadgroup size, library, source hash, command buffer,
  origin, and per binding its offsets, sizes, validity, the length and SHA-256 of its bytes
  and of the bytes before its offset, and its tensor extent with its source), one `{"event": [pid, epoch, n, ev]}` per event line, and
  `{"notes": N}`; a recording that cannot be read ends with `{"error": MESSAGE}` instead.
- `recread trace REC...`: per recording a line `{"recording": REC}`, then per process image
  `{"image": [pid, epoch], "trace": ROWS}` (`AIRLean.Rec.readTraces`), or `{"error": MESSAGE}`.
- `recread launches REC...`: per recording a line `{"recording": REC, "launches": [[pid, epoch,
  seq, threadgroups, skipped]]}` (`AIRLean.Rec.launches`), or `{"recording": REC, "error": MESSAGE}`.
- `recread sigs REC...`: per recording a line `{"recording": REC, "sigs": [[sig, apple]]}`, the
  number of each launch's signature and whether it runs Apple code (`AIRLean.Rec.launchSigs`), or
  `{"recording": REC, "error": MESSAGE}`.
- `recread obs REC...`: per recording a line `{"recording": REC}`, then per process image
  `{"image": [pid, epoch], "api": TABLE, "icb": [n], "errors": [[cb, code, domain ok]], "traps":
  [[n, uid, off, write, [[cb, status]]]]}`: the Metal API table without the AIR's facts
  (`AIRLean.Rec.apiTable`), the indirect commands, the failed command buffers (`cbError`) and the
  host traps, and `"launches": [[n, ROW]]`, the launch row of each dispatch with one line
  (`Snapshots.launchRows`, without an AIR sum); or `{"error": MESSAGE}`.
- `recread before REC`: per stdin line `PID EPOCH SEQ OFF BID`, `D V`: the byte at MTLBuffer
  offset OFF of buffer BID as dispatch (PID, EPOCH, SEQ) saw it (`Snapshots.dispatch`,
  `inputByte`), `none` when no single line has that key.
- `recread sha256`: per stdin line of hex bytes, the hex SHA-256 (`error` when hashing the bytes
  in pieces of 1, 2, 3, ... bytes gives another value).
- `recread inflate`: per stdin line `N HEX` (a zlib stream, at most N bytes out), the SHA-256 of its content
  or `error MESSAGE`.
-/

open Lean AIRLean.Rec

def bytesJson (r : Recording) : Option Src → IO Json
  | none => pure .null
  | some s => do
    let b ← r.bytes s
    return .arr #[(b.size : Json), .str (Sha256.hex (Sha256.hash b))]

def optJson {α} (f : α → Json) : Option α → Json
  | some a => f a
  | none => .null

def bindingJson (r : Recording) (b : Binding) : IO Json := do
  return Json.mkObj [
    ("index", (b.index : Json)), ("offset", (b.offset : Json)), ("length", (b.length : Json)),
    ("buffer_id", .str b.bufferId), ("alloc_length", optJson (fun n => (n : Json)) b.allocLength),
    ("gpu_address", optJson (fun n => (n : Json)) b.gpuAddress), ("valid", .bool b.valid),
    ("data", ← bytesJson r b.data), ("before", ← bytesJson r b.before),
    ("unordered", optJson (fun u => .arr (u.map fun (i : Int) => Json.num i)) b.unordered),
    ("extent", optJson (fun (lo, hi) => .arr #[Json.num lo, Json.num hi, optJson .str b.extentSrc]) b.extent)]

def dispatchJson (r : Recording) (d : Dispatch) : IO Json := do
  let nats (a : Array Nat) : Json := .arr (a.map fun (n : Nat) => Json.num n)
  return Json.mkObj [
    ("key", nats #[d.pid, d.epoch, d.seq]), ("kernel", .str d.kernel), ("kind", .str d.dispatchKind),
    ("grid", nats d.grid), ("tpt", nats d.tpt), ("library_kind", .str d.libraryKind),
    ("library_path", optJson .str d.libraryPath),
    ("source", optJson (fun s => .str (Sha256.hex (Sha256.hash s.toUTF8))) d.source),
    ("cb", (d.commandBuffer : Json)), ("origin", .str d.origin),
    ("buffers", .arr (← d.buffers.mapM (bindingJson r))),
    ("resources", .arr (← d.resources.mapM (bindingJson r))),
    ("bytes_args", .arr (d.bytesArgs.map fun (i, b) => .arr #[(i : Json), .str (Sha256.hex (Sha256.hash b))]))]

def dump (rec : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj [("recording", .str rec)]).compress
  try
    let r ← Recording.open rec
    r.forDispatches () fun _ _ _ d => do out.putStrLn (← dispatchJson r d).compress
    forEvents rec r.notes () fun _ e => do
      let g k := (get? e k).getD .null
      out.putStrLn (Json.mkObj [("event", .arr #[g "pid", g "epoch", g "n", g "ev"])]).compress
    out.putStrLn (Json.mkObj [("notes", ((← r.notes.get).size : Json))]).compress
  catch e =>
    out.putStrLn (Json.mkObj [("error", .str (toString e))]).compress

def traces (rec : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj [("recording", .str rec)]).compress
  try
    for ((pid, epoch), t) in ← readTraces rec (← IO.mkRef #[]) do
      out.putStrLn (Json.mkObj [("image", .arr #[(pid : Json), (epoch : Json)]), ("trace", t)]).compress
  catch e =>
    out.putStrLn (Json.mkObj [("error", .str (toString e))]).compress

def launchesOf (rec : String) : IO Unit := do
  let line ← try
      let ls ← launches rec
      pure (Json.mkObj [("recording", .str rec), ("launches", .arr (ls.map fun ((p, e, s), n, sk) =>
        .arr #[(p : Json), (e : Json), (s : Json), (n : Json), .bool sk]))])
    catch e => pure (Json.mkObj [("recording", .str rec), ("error", .str (toString e))])
  (← IO.getStdout).putStrLn line.compress

def sigsOf (rec : String) : IO Unit := do
  let line ← try
      let (ls, _) ← launchSigs rec
      pure (Json.mkObj [("recording", .str rec), ("sigs", .arr (ls.map fun l =>
        .arr #[(l.sig : Json), .bool l.apple]))])
    catch e => pure (Json.mkObj [("recording", .str rec), ("error", .str (toString e))])
  (← IO.getStdout).putStrLn line.compress

/-- SHA-256 of `b` fed to `State.update` in pieces of 1, 2, 3, ... bytes. -/
def piecewise (b : ByteArray) : ByteArray := Id.run do
  let mut s := Sha256.init
  let mut i := 0
  let mut k := 1
  while i < b.size do
    s := s.update (b.extract i (i + k))
    i := i + k
    k := k + 1
  return s.finish

partial def eachLine (f : String → IO Unit) : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  if line.isEmpty then return
  f line.trimAsciiEnd.toString
  eachLine f

def obs (rec : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj [("recording", .str rec)]).compress
  try
    let ims ← readImages rec (← IO.mkRef #[])
    let idx ← lineIndex rec (ims.map (·.1))
    for ((pid, epoch), im) in ims do
      let t := im.acc
      let api ← IO.ofExcept (apiTable s!"{rec}.events.jsonl" t im.validation {} {})
      let ids := (t.cbIds.foldl (fun (l : Array Nat) c => if l.contains c then l else l.push c) #[])
      let errs := ids.filterMap fun cb => match cbError t cb with
        | .ok (code, dom) => some (Json.arr #[(cb : Json), optJson (fun (n : Nat) => (n : Json)) code, .bool dom])
        | .error _ => none
      let traps := t.traps.map fun (n, e) =>
        Json.arr #[(n : Json), field e "uid", field e "off", .bool (truthy (field e "write")),
          match field e "cbs" with | .arr cs => .arr cs | _ => .arr #[]]
      let s ← Snapshots.open rec idx pid epoch
      let launches ← t.opRows.filterMapM fun op => do
        match op.dispatch, op.seq with
        | true, some q => match ← s.launchRows q op.pso none with
          | #[r] => pure (some (Json.arr #[(op.n : Json), match r with | .ok r => r | .error e => .str e]))
          | _ => pure none
        | _, _ => pure none
      out.putStrLn (Json.mkObj [("image", .arr #[(pid : Json), (epoch : Json)]), ("api", api),
        ("icb", toJson (icbOps t idx pid epoch)), ("errors", .arr errs), ("traps", .arr traps),
        ("launches", .arr launches)]).compress
  catch e =>
    out.putStrLn (Json.mkObj [("error", .str (toString e))]).compress

def beforeOf (rec : String) : IO Unit := do
  let out ← IO.getStdout
  let ims ← readImages rec (← IO.mkRef #[])
  let s ← Snapshots.open rec (← lineIndex rec (ims.map (·.1))) 0 0
  eachLine fun l => do
    match l.splitOn " " with
    | [p, e, q, o, bid] => match p.toNat?, e.toNat?, q.toNat?, o.toNat? with
      | some p, some e, some q, some o =>
        let s := { s with pid := p, epoch := e }
        match ← s.dispatch q with
        | some d => let (v, ok) ← inputByte s.r d bid o; out.putStrLn s!"{v} {ok}"
        | none => out.putStrLn "none"
      | _, _, _, _ => out.putStrLn "error bad input"
    | _ => out.putStrLn "error bad input"
    out.flush

def gapsOf (rec : String) : IO Unit := do
  let line ← try
      let (gs, inc) ← recordingGaps rec
      pure (Json.mkObj [
        ("recording", .str rec),
        ("gaps", .arr (gs.map Gap.toJson)),
        ("incomplete", .bool inc)])
    catch e => pure (Json.mkObj [("recording", .str rec), ("error", .str (toString e))])
  (← IO.getStdout).putStrLn line.compress

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | "dump" :: recs => recs.forM dump
  | "trace" :: recs => recs.forM traces
  | "launches" :: recs => recs.forM launchesOf
  | "sigs" :: recs => recs.forM sigsOf
  | "obs" :: recs => recs.forM obs
  | "gaps" :: recs => recs.forM gapsOf
  | ["before", rec] => beforeOf rec
  | ["sha256"] => eachLine fun l => do
    match Codec.unhex l with
    | .ok b =>
      let h := Sha256.hash b
      out.putStrLn (if piecewise b == h then Sha256.hex h else "error incremental")
    | .error e => out.putStrLn s!"error {e}"
    out.flush
  | ["inflate"] => eachLine fun l => do
    match l.splitOn " " with
    | [n, h] => match n.toNat?, Codec.unhex h with
      | some n, .ok b => match Inflate.zlib b n with
        | .ok v => out.putStrLn (Sha256.hex (Sha256.hash v))
        | .error e => out.putStrLn s!"error {e}"
      | _, _ => out.putStrLn "error bad input"
    | _ => out.putStrLn "error bad input"
    out.flush
  | _ =>
    IO.eprintln "usage: recread dump|trace|launches|sigs|obs|gaps REC... | recread before REC | recread sha256 | recread inflate"
    return 2
  out.flush
  return 0

end AIRLean.Cmd.RecRead
