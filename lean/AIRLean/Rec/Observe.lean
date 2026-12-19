import AIRLean.Rec.Trace
import AIRLean.Hazard.HazardRules

/-!
# The recorded observations of the inter-dispatch questions

What `hazardcheck` reads from a recording besides the ordering trace (`Rec/Trace.lean`), so that
the parts of a question's observations the recording holds are not taken from Python:
* the indirect command buffer commands (`HazardRules.Ctx.icb`): the dispatches whose line's
  origin says ` icb(` (`hazard.lean._with_trace`);
* a failed command buffer's error code and domain (`gpu_error.check_gpu_errors`), from its
  completion or host wait with status Error;
* a host trap (`host.check_host_races`): its buffer, offset, read or write, and the command
  buffers it names with their status, from the `host_access` event;
* the byte a dispatch saw before it ran (`access._input_bytes`), from its snapshots: the
  previous value of a race's witness byte and of a host trap's byte;
* a launch's limits (`launch.check_launch_limits`): threads per threadgroup and dispatch kind
  from its dispatch line, the pipeline's maximum and static threadgroup memory from its event,
  the dynamic threadgroup memory from the line (an AIR-filtered sum from Python is taken only
  when it is at most the line's).
The dispatches are those `hazard.check_recording` indexes (`_dispatch_index`): the dispatch lines
by (pid, epoch, seq), the single process image's when the lines name no pid. A key two lines
share is read as unknown (no byte, but an indirect command when either is one), which only
weakens a verdict. Nothing here is proved: `tests/lean/test_lean_rec_read.py` compares each read with
Python's.
-/

namespace AIRLean.Rec
open Lean Std

abbrev Key := Nat × Nat × Nat

/-- Every dispatch line of `rec` by key: its byte offsets and origins, in file order; not the
indirect commands not known to have run (`icbRan`). -/
def lineIndex (rec : String) (images : Array Image) : IO (HashMap Key (Array (Nat × String))) := do
  if !(← System.FilePath.pathExists rec) then return {}
  let notes ← IO.mkRef #[]
  let ranges ← readIcbRanges rec none notes
  let idx ← forLines rec notes ({} : HashMap Key (Array (Nat × String))) fun m no ofs _ o => do
    let w := s!"{rec}:{no}"
    if !(← lift (icbRan ranges w o)) then return m
    let origin ← lift (strD w o "origin" "")
    let key := (← lift (natD w o "pid" (pidOfOrigin origin)), ← lift (natD w o "epoch" 0), ← lift (natD w o "seq" 0))
    return m.alter key fun l => some ((l.getD #[]).push (ofs, origin))
  -- lines without a pid belong to the only process image of the events
  match images with
  | #[(pid, epoch)] =>
    if idx.toList.any (·.1.1 != 0) then return idx
    return idx.fold (init := {}) fun m (_, _, s) ls =>
      m.alter (pid, epoch, s) fun l => some ((l.getD #[]) ++ ls)
  | _ => return idx

/-- The operations of `t` (image `pid`, `epoch`) that are indirect command buffer commands. -/
def icbOps (t : TraceAcc) (idx : HashMap Key (Array (Nat × String))) (pid epoch : Nat) : List Nat :=
  t.opRows.toList.filterMap fun op =>
    match op.dispatch, op.seq with
    | true, some s =>
      if ((idx.getD (pid, epoch, s) #[]).any fun (_, o) => (o.splitOn " icb(").length > 1) then some op.n
      else none
    | _, _ => none

/-- The error code and whether the error domain is Metal's (or none) of command buffer `cb`,
which failed (status Error); an error when the recording shows no such failure. -/
def cbError (t : TraceAcc) (cb : Nat) : Except String (Option Nat × Bool) := do
  let some c := t.cbs.get? cb | throw s!"the recording has no command buffer {cb}"
  unless (match c.status with | .num x => x.exponent == 0 && x.mantissa == 5 | _ => false) do
    throw s!"the recording shows no failure of command buffer {cb}"
  let code := match c.code with
    | .num x => if x.exponent == 0 && x.mantissa ≥ 0 then some x.mantissa.toNat else none
    | _ => none
  return (code, [Json.str "MTLCommandBufferErrorDomain", .str "", .null].contains c.domain)

/-- A host trap as the question gives it: the trap's `n`, the operation's, the command buffer
and its status at the trap, read or write, the buffer uid and the byte offset. -/
structure TrapObs where
  n : Nat
  op : Nat
  cb : Nat
  status : Option Nat
  write : Bool
  uid : Nat
  off : Nat

/-- Why the recording does not show trap `x` on operation `x.op` (none: it does). -/
def trapMismatch (t : TraceAcc) (x : TrapObs) : Option String := Id.run do
  let st : Json := match x.status with | some s => nj s | none => .null
  let some (_, e) := t.traps.find? (·.1 == x.n) | return some "the recording has no such trap"
  let cbs := match field e "cbs" with | .arr cs => cs | _ => #[]
  unless field e "uid" == nj x.uid && field e "off" == nj x.off && truthy (field e "write") == x.write &&
      cbs.contains (.arr #[nj x.cb, st]) do
    return some "the trap is not the recording's"
  unless t.opRows.any (fun op => op.n == x.op && op.cb == x.cb && (op.bid? x.uid).isSome) do
    return some "the operation is not one of the trap's command buffer on its buffer"
  return none

/-- `[data, valid]` of byte `off` of MTLBuffer `bid` as dispatch `d` saw it (`_input_bytes`): the
last binding of it whose valid snapshot (the bytes before its offset, or its own) holds the
byte; `(0, 0)` when none does or the byte is past the buffer. -/
def inputByte (r : Recording) (d : Dispatch) (bid : String) (off : Nat) : IO (Nat × Nat) := do
  let bs := (d.buffers ++ d.resources).filter (·.bufferId == bid)
  let size := bs.foldl (fun m b => max m (max (b.allocLength.getD 0) (b.offset + b.length))) 0
  if size ≤ off then return (0, 0)
  let byte (s : Src) (i : Nat) : IO (Nat × Nat) := do
    let v ← r.bytes (s.sub i 1)
    return if v.size == 1 then (v[0]!.toNat, 1) else (0, 0)
  let mut v := (0, 0)
  for b in bs do
    if !b.valid then continue
    if let some s := b.before then
      if off < s.size then v ← byte s off
    if let some s := b.data then
      if b.offset ≤ off && off < b.offset + s.size then v ← byte s (off - b.offset)
  return v

/-- The snapshot reader of one process image: dispatch `(pid, epoch, seq)` read once. -/
structure Snapshots where
  r : Recording
  idx : HashMap Key (Array (Nat × String))
  pid : Nat
  epoch : Nat
  cache : IO.Ref (HashMap Key (Option Dispatch))

def Snapshots.open (rec : String) (idx : HashMap Key (Array (Nat × String))) (pid epoch : Nat) :
    IO Snapshots := do
  return { r := ← Recording.open rec, idx, pid, epoch, cache := ← IO.mkRef {} }

/-- The dispatch of line `seq`; none when no line or two lines have its key. -/
def Snapshots.dispatch (s : Snapshots) (seq : Nat) : IO (Option Dispatch) := do
  let k := (s.pid, s.epoch, seq)
  if let some d := (← s.cache.get).get? k then return d
  let d ← match s.idx.getD k #[] with
    | #[(ofs, _)] => some <$> (·.2) <$> s.r.dispatchAt ofs
    | _ => pure none
  s.cache.modify (·.insert k d)
  return d

/-- The JSON of every dispatch line of `rec` with key `k`. -/
def linesOf (rec : String) (idx : HashMap Key (Array (Nat × String))) (k : Key) : IO (Array Json) := do
  let ls := idx.getD k #[]
  if ls.isEmpty then return #[]
  let rd ← Reader.open rec
  ls.mapM fun (ofs, _) => do
    rd.seek ofs
    lift (parseLine (← rd.line))

/-- Python's `int(x or 0)` of a whole number. -/
def natOr0 (k : String) : Json → Except String Nat
  | .null | .bool false => pure 0
  | v => asNat "launch" k v

/-- The launch row `[tpt, max_threads, grid, static, dynamic]` of the dispatch with line `o` and
pipeline `pso` (`check_launch_limits`); `dyn`: Python's dynamic threadgroup memory, used only
when the line's lengths exceed the API limit (the AIR then names the arguments that count) and
it is at most their sum; `kind?`: the dispatch kind as the recording reads it, if not the line's. -/
def launchRow (o pso : Json) (dyn : Option Nat) (kind? : Option String := none) : Except String Json := do
  let tpt ← match get? o "threads_per_threadgroup" with
    | none => pure #[1, 1, 1]
    | some v => (← match v with | .arr a => pure a | _ => throw "tpt is not a list").mapM (asNat "launch" "tpt")
  let kind ← match kind? with | some k => pure k | none => strD "launch" o "dispatch_kind" "threadgroups"
  let mx ← natOr0 "max_threads" (field pso "max_threads")
  let st ← natOr0 "static_tg" (field pso "static_tg")
  let every ← match field o "threadgroup_memory" with
    | .obj kv => kv.foldlM (init := 0) fun acc _ v => do pure (acc + (← asNat "launch" "threadgroup_memory" v))
    | .null => pure 0
    | _ => throw "threadgroup_memory is not an object"
  let dyn ← if st + every ≤ HazardRules.tgApi then pure (some every) else match dyn with
    | some d => if d ≤ every then pure (some d) else throw "the dynamic threadgroup memory is not the line's"
    | none => pure none
  return Json.arr #[toJson ((tpt.toList ++ [1, 1, 1]).take 3), toJson mx,
    .bool (kind == "threads" || kind == "threadgroups"), toJson st, (dyn.map toJson).getD .null]

/-- The launch rows of the dispatch lines with key `(pid, epoch, q)`. The dispatch kind of a
line no other shares is the recording's read of it (an indirect grid resolved from its GPU copy,
`Recording`; the line's own when that read fails), of a shared one the line's. -/
def Snapshots.launchRows (s : Snapshots) (q : Nat) (pso : Json) (dyn : Option Nat) :
    IO (Array (Except String Json)) := do
  let os ← linesOf s.r.path s.idx (s.pid, s.epoch, q)
  let kind ← if os.size == 1 then
      try pure ((← s.dispatch q).map (·.dispatchKind)) catch _ => pure none
    else pure none
  return os.map fun o => launchRow o pso dyn kind

/-- The byte before operation `op` at offset `off` of MTLBuffer `bid` (`(0, 0)` for a blit or
an unknown dispatch, as Python's `_input_bytes` of no dispatch). -/
def Snapshots.before (s : Snapshots) (op : OpRow) (bid : Json) (off : Nat) : IO (Nat × Nat) := do
  match op.dispatch, op.seq, bid with
  | true, some q, .str b =>
    match ← s.dispatch q with
    | some d => inputByte s.r d b off
    | none => return (0, 0)
  | _, _, _ => return (0, 0)

end AIRLean.Rec
