import Lean.Data.Json
import AIRLean.Hazard.HazardBind
import AIRLean.Hazard.HazardAirFile
import AIRLean.Rec.Trace
import AIRLean.Bounds.KernelExtent

/-!
# `hazardcheck`'s binding facts read from the recording

Python sends, for the dispatches a request is about, the AIR file of each one's kernel
(`kernel_air`: `{"files": [[path, kernel, function constants]], "of": [[pid, epoch, seq,
i]]}`; finding the file is Python's, what the kernel uses of it is parsed here,
`HazardAirFile`) and nothing it derived from the bindings. The
dispatch lines are read here: from the recording (`readLines`, as `Rec.Recording.dispatch` reads
them: snapshot validity, GPU copies, extents; a key two lines share is unknown), or, for a trace
built in memory (tests), from `lines` (`[[pid, epoch, seq, line]]`). From them and the AIR facts
(`HazardAirFile.answer`) `HazardBind` gives:
* a trace's `may_write` and `mlx` rows, `fence_ops` and the `pairs` question's `modes`;
* the bindings of an `unwritten_walk` row (`[uid]` → `[uid, cannot access, may write]`, and its
  kind `line` or `dispatch`, by the operation's `n`, a 7th field);
* `binding_rows` (`true`): `{"may_write", "mlx", "fence_ops", "modes"}`, the rows above;
* `unwritten_outputs` (`true`): `[[n, uid, buffer id, index, lo, hi, type]]` of each output of a
  committed `mx.fast.metal_kernel` launch (`HazardBind.outputs`);
* `untaint` (`{"rec": path or null, "keys": [[pid, epoch, seq]]}`): `[[pid, epoch, seq, 0 for
  buffers or 1 for resources, position, bytes kept, before kept, buffer id]]`
  (`HazardBind.untaint`);
* `kernel_extents` (a recording's path; no `kernel_air` needed): `[[byte offset of the line,
  position, index, lo, hi]]` of the bindings `Rec.attachKernelExtents` gives the extent of an
  `mx.fast.metal_kernel` array, each checked by `KernelExtent.ok` (`KernelExtent.rows_sound`).
The AIR facts are parsed once per file (its path, size and modification time), kernel and
function constants, and a recording's lines
once per size and modification time, for the life of the process. Nothing here is proved:
`tests/hazard/test_hazard_bind.py` compares the answers with `tests/bindings_ref.py`.
-/

namespace AIRLean.HazardBindRead
open Lean Std AIRLean.HazardBind AIRLean.Rec

abbrev Key := Nat × Nat × Nat

structure Cache where
  air : IO.Ref (HashMap (String × String × String) (Option Air))
  lines : IO.Ref (HashMap String ((Nat × String) × HashMap Key Line))
  extents : IO.Ref (HashMap String (List (Nat × String) × Json))

def Cache.new : IO Cache := do
  return { air := ← IO.mkRef {}, lines := ← IO.mkRef {}, extents := ← IO.mkRef {} }

/-- (size, modification time) of a file; (0, "") when it does not exist. -/
def stampOf (p : String) : IO (Nat × String) := do
  if !(← System.FilePath.pathExists p) then return (0, "")
  let md ← System.FilePath.metadata p
  return (md.byteSize.toNat, toString md.modified.sec ++ "." ++ toString md.modified.nsec)

def natsOf (j : Json) (k : String) : List Nat :=
  match j.getObjValD k with
  | .arr a => a.toList.filterMap (·.getNat?.toOption)
  | _ => []

/-- The facts of `HazardAir.answer`'s JSON (none when it or its `modes` is `"!why"`). -/
def airOfAnswer (j : Json) : Option Air := do
  let m := j.getObjValD "modes"
  let .obj _ := m | none
  let forms ← (j.getObjValD "forms_pointers").getBool?.toOption
  let types := match m.getObjValD "types" with
    | .obj kv => kv.toList.filterMap fun (k, v) => do pure (← k.toNat?, ← v.getStr?.toOption)
    | _ => []
  return { ro := natsOf m "ro", declared := natsOf m "declared", unused := natsOf m "unused",
           declaredRo := natsOf m "declared_ro", types, forms,
           texRo := natsOf m "tex_ro", texDeclared := natsOf m "tex_declared",
           texUnused := natsOf m "tex_unused", texDeclaredRo := natsOf m "tex_declared_ro" }

/-- The AIR facts of each dispatch key `kernel_air` names. -/
def kernelAir (c : Cache) (j : Json) : IO (HashMap Key (Option Air)) := do
  let ka := j.getObjValD "kernel_air"
  let files := match ka.getObjValD "files" with | .arr a => a | _ => #[]
  let mut airs : Array (Option Air) := #[]
  for t in files do
    let path := ((t.getArrVal? 0).toOption.bind (·.getStr?.toOption)).getD ""
    let (size, time) ← stampOf path
    let k := (s!"{path}\x00{size}\x00{time}",
              ((t.getArrVal? 1).toOption.bind (·.getStr?.toOption)).getD "",
              ((t.getArrVal? 2).toOption.getD .null).compress)
    match (← c.air.get)[k]? with
    | some a => airs := airs.push a
    | none =>
      let a := airOfAnswer (← HazardAirFile.answer t)
      c.air.modify (·.insert k a)
      airs := airs.push a
  let mut out : HashMap Key (Option Air) := {}
  for r in (match ka.getObjValD "of" with | .arr a => a | _ => #[]) do
    if let .ok (p, e, s, i) := (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3) : Except String _) then
      out := out.insert (p, e, s) (airs[i]?.getD none)
  return out

/-! ## Dispatch lines -/

def bindOf (b : Rec.Binding) : Bind :=
  { index := b.index, bid := b.bufferId, offset := b.offset, length := b.length, alloc := b.allocLength,
    gpu := b.gpuAddress, extent := b.extent, extentSrc := b.extentSrc, stored := b.data.isSome,
    unordered := b.unordered.map (·.toList) }

def fixupOf (f : Json) : Option HazardBind.Fixup :=
  match f with
  | .obj _ => some {
      target := (f.getObjValD "target").getStr?.toOption
      inBuffer := f.getObjValD "in" == .str "buffer"
      index := match f.getObjValD "index" with
        | .null => none
        | v => some v.getNat?.toOption }
  | _ => none

def texBindsOf (o : Json) : List (Nat × String) :=
  match o.getObjValD "textures" with
  | .arr a => a.toList.filterMap fun t => do
      let idx ← (t.getObjValD "index").getNat?.toOption
      let bid := (t.getObjValD "buffer").getStr?.toOption.filter (!·.isEmpty)
        |>.orElse fun _ => (t.getObjValD "tex_id").getStr?.toOption.filter (!·.isEmpty)
      let bid ← bid
      some (idx, bid)
  | _ => []

/-- The line `o`, read as dispatch `d`, as `HazardBind` reads it. -/
def lineOf (d : Rec.Dispatch) (o : Json) : Line :=
  let fx := match o.getObjValD "pointer_fixups" with | .arr a => a.toList.filterMap fixupOf | _ => []
  let v1 := (d.bytesArgs.find? (·.1 == 1)).bind fun (_, b) =>
    if b.size ≥ 4 then some (Codec.le32 b 0) else none
  { kernel := d.kernel, origin := d.origin, source := !(d.source.getD "").isEmpty,
    buffers := (d.buffers.map bindOf).toList, resources := (d.resources.map bindOf).toList,
    fixups := fx, value1 := v1, texBindings := texBindsOf o }

/-- Every dispatch line of `rec` by its own key; a key two lines share is left out. -/
def readLines (c : Cache) (rec : String) : IO (HashMap Key Line) := do
  let stamp ← stampOf rec
  if let some (s, m) := (← c.lines.get)[rec]? then
    if s == stamp then return m
  let r ← Recording.open rec
  let (m, dup) ← forLines rec r.notes (({} : HashMap Key Line), ({} : HashSet Key)) fun (m, dup) no _ _ o => do
    let w := s!"{rec}:{no}"
    -- an indirect command not known to have run is no dispatch (`Recording.forDispatches`)
    if !(← lift (icbRan r.ranges w o)) then return (m, dup)
    let d ← r.dispatch w o
    let k := d.key
    if dup.contains k then return (m, dup)
    if m.contains k then return (m.erase k, dup.insert k)
    return (m.insert k (lineOf d o), dup)
  let _ := dup
  c.lines.modify (·.insert rec (stamp, m))
  return m

/-- The extents of custom-kernel arrays in the lines of `rec` (`kernel_extents`): every line of
an `mx.fast.metal_kernel` launch as its line has it and with `Rec.attachKernelExtents`'
extents, compared by `KernelExtent.rows`; once per size and modification time of the dispatch
and meta files. -/
def kernelExtents (c : Cache) (rec : String) : IO Json := do
  let stamp := [← stampOf rec, ← stampOf (rec ++ ".meta.jsonl")]
  if let some (s, a) := (← c.extents.get)[rec]? then
    if s == stamp then return a
  let r ← Recording.open rec
  let rows ← if r.md.calls.isEmpty then pure #[] else do
    let n ← countLaunches rec r.ranges
    forLines rec r.notes #[] fun acc no ofs _ o => do
      let w := s!"{rec}:{no}"
      if !(← lift (icbRan r.ranges w o)) then return acc
      let d ← parseDispatch w r.store o
      if !d.kernel.startsWith "custom_kernel_" then return acc
      return (KernelExtent.rows r.md d (attachKernelExtents r.md n d)).foldl (init := acc)
        fun acc (k, i, lo, hi) => acc.push (toJson [(ofs : Int), (k : Int), i, lo, hi])
  let a := Json.arr rows
  c.extents.modify (·.insert rec (stamp, a))
  return a

/-- The lines of `lines` (`[[pid, epoch, seq, line]]`, a trace built in memory). -/
def givenLines (j : Json) : IO (HashMap Key Line) := do
  let mut m : HashMap Key Line := {}
  for r in (match j.getObjValD "lines" with | .arr a => a | _ => #[]) do
    let (p, e, s) ← IO.ofExcept (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2) : Except String _)
    let o := (r.getArrVal? 3).toOption.getD .null
    m := m.insert (p, e, s) (lineOf (← parseDispatch "lines" none o) o)
  return m

/-- The keys of the lines of one process image `(pid, epoch)`: a line without a pid is the
image's when no line names one (`hazard._dispatch_map`, `Rec.lineIndex`). -/
def imageLines (m : HashMap Key Line) (pid epoch : Nat) : HashMap Key Line :=
  if m.toList.any (·.1.1 != 0) then m
  else m.fold (init := {}) fun acc (_, _, s) l => acc.insert (pid, epoch, s) l

/-! ## The operations of a trace -/

/-- An operation as the facts read it: `n`, encoder, command buffer, a dispatch (Python's
`kind == "dispatch"`), its line's `seq`, its bindings (uid, MTLBuffer) and a blit's destination. -/
structure BOp where
  n : Nat
  enc : Nat
  cb : Nat
  dispatch : Bool
  seq : Option Nat
  bufs : List (Nat × String)
  dst : Option Nat

def strBufs (bs : Array (Nat × Json)) : List (Nat × String) :=
  bs.toList.map fun (u, b) => (u, (b.getStr?.toOption).getD "\x00")

/-- The operations of a trace read from the events. -/
def opsOfAcc (t : TraceAcc) : List BOp :=
  let enc : HashMap Nat Nat := HashMap.ofList (t.ops.toList.filterMap fun r => do
    pure (← (natAt r 0).toOption, ← (natAt r 1).toOption))
  t.opRows.toList.map fun o =>
    { n := o.n, enc := enc.getD o.n 0, cb := o.cb, dispatch := o.dispatch, seq := o.seq,
      bufs := strBufs o.bufs, dst := o.dst }

/-- The operations of a trace built in memory: its `ops` rows `[n, enc, cb, uids, dispatch, seq,
[[uid, MTLBuffer]], blit destination]`. -/
def opsOfRows (trace : Json) : Except String (List BOp) := do
  let rows := match trace.getObjValD "ops" with | .arr a => a.toList | _ => []
  rows.mapM fun r => do
    let bufs ← match (r.getArrVal? 6).toOption with
      | some (.arr a) => a.toList.mapM fun p => do pure (← natAt p 0, ((p.getArrVal? 1).toOption.bind (·.getStr?.toOption)).getD "\x00")
      | _ => throw "an in-memory trace's ops need their bindings"
    pure { n := ← natAt r 0, enc := ← natAt r 1, cb := ← natAt r 2, dispatch := ← boolAt r 4,
           seq := ← optAt r 5, bufs, dst := ← optAt r 7 }

/-- What the facts know of an operation: its kind (`HazardBind.OpK`) and its line. -/
def kindOf (lines : HashMap Key Line) (airs : HashMap Key (Option Air)) (pid epoch : Nat) (o : BOp) :
    OpK × Option Line :=
  if o.dispatch then
    let k := (pid, epoch, o.seq.getD 0)
    let l := o.seq.bind fun _ => lines[k]?
    (.dispatch l ((airs[k]?).getD none), l)
  else (.blit o.dst, none)

def nj (n : Nat) : Json := toJson n
def oj : Option Nat → Json
  | some n => toJson n
  | none => .null

/-- The trace rows and questions of request `j` with the facts of its operations `ops` (image
`pid`, `epoch`) filled in, plus `may_write` (including pointer-forming targets) and the pair codes. -/
def fill (j : Json) (ops : List BOp) (lines : HashMap Key Line) (airs : HashMap Key (Option Air))
    (pid epoch : Nat) : Json × Json × Json := Id.run do
  let ks := ops.map fun o => (o, kindOf lines airs pid epoch o)
  -- `trace.may_write` feeds `CmdOrderFast.trackedEdges`: stay conservative for Metal's automatic
  -- hazard tracking (do not invent tracked edges for pointer-fixup-only writes).
  let mwTracked := ks.flatMap fun (o, k, _) => o.bufs.filterMap fun (u, b) =>
    if opTrackedMayWrite k u b then some (Json.arr #[nj o.n, nj u]) else none
  let mwAll := ks.flatMap fun (o, k, _) => o.bufs.filterMap fun (u, b) =>
    if opMayWrite k u b then some (Json.arr #[nj o.n, nj u]) else none
  let fences := ks.filterMap fun (o, _, l) => do
    let l ← l
    let (upd, f, v) ← fenceOf l o.bufs
    pure (o, upd, f, v)
  let mlx := fences.map fun (o, upd, f, v) => Json.arr #[nj o.enc, .bool upd, oj f, oj v, nj o.n]
  let fops := fences.filterMap fun (o, _, f, _) => f.map fun u => Json.arr #[nj o.n, nj u]
  let modes := ks.flatMap fun (o, k, _) => o.bufs.filterMap fun (u, b) =>
    let c := raceMode k u b
    if c != 3 then some (Json.arr #[nj o.n, nj u, nj c]) else none
  let trace := ((j.getObjValD "trace").setObjVal! "may_write" (.arr mwTracked.toArray)).setObjVal! "mlx" (.arr mlx.toArray)
  let mut j := (j.setObjVal! "trace" trace).setObjVal! "fence_ops" (.arr fops.toArray)
  if let .obj _ := j.getObjValD "pairs" then
    j := j.setObjVal! "pairs" ((j.getObjValD "pairs").setObjVal! "modes" (.arr modes.toArray))
  -- the bindings of the unwritten-read walk's rows, by `n`
  let byN : HashMap Nat (BOp × OpK × Option Line) := HashMap.ofList (ks.map fun (o, k, l) => (o.n, (o, k, l)))
  if let .arr ws := j.getObjValD "unwritten_walk" then
    let ws := ws.map fun w => Id.run do
      let .arr rows := w.getObjValD "ops" | return w
      let rows := rows.map fun r => Id.run do
        let .arr (a : Array Json) := r | return r
        let some (o, k, l) := ((a[6]? : Option Json).bind (·.getNat?.toOption)).bind (byN[·]?) | return r
        let binds : Array Json := match (a[3]? : Option Json) with
          | some (.arr bs) => bs.filterMap fun b => do
            let u ← (b.getArrVal? 0).toOption.bind (·.getNat?.toOption)
            let bid := ((o.bufs.lookup u).getD "\x00")
            let na := match k, l with
              | .dispatch _ ai, some l => noAccess l ai bid
              | _, _ => false
            pure (Json.arr #[nj u, .bool na, .bool (opMayWrite k u bid)])
          | _ => #[]
        let kind : Json := match (a[2]? : Option Json) with
          | some (.str "line") | some (.str "dispatch") => Json.str (if l.isSome then "line" else "dispatch")
          | some x => x
          | none => .null
        return .arr ((a.set! 2 kind).set! 3 (.arr binds))
      return w.setObjVal! "ops" (.arr rows)
    j := j.setObjVal! "unwritten_walk" (.arr ws)
  return (j, .arr mwAll.toArray, .arr modes.toArray)

/-- Is the command buffer of `o` known and never committed (`order._uncommitted`)? -/
def uncommitted (trace : Json) (cb : Nat) : Bool :=
  match trace.getObjValD "cbs" with
  | .arr cs => cs.any fun c => (natAt c 0).toOption == some cb && (c.getArrVal? 2).toOption == some .null
  | _ => false

/-- The answer to `unwritten_outputs`. -/
def outputsAnswer (trace : Json) (ops : List BOp) (lines : HashMap Key Line)
    (airs : HashMap Key (Option Air)) (pid epoch : Nat) : Json :=
  .arr (ops.flatMap fun o =>
    match kindOf lines airs pid epoch o with
    | (.dispatch _ a, some l) =>
      if uncommitted trace o.cb then [] else
      -- Python's `{bid: uid for uid, bid in op.bufs.items()}`: the last uid of a buffer
      let uidOf (b : String) : Option Nat := (o.bufs.reverse.find? (·.2 == b)).map (·.1)
      (outputs l a).filterMap fun x => (uidOf x.bid).map fun u =>
        Json.arr #[nj o.n, nj u, .str x.bid, toJson x.index, toJson x.lo, toJson x.hi,
          match x.ty with | some t => .str t | none => .null]
    | _ => []).toArray

/-- The answer to `untaint`. -/
def untaintAnswer (keys : List Key) (lines : HashMap Key Line) (airs : HashMap Key (Option Air)) : Json :=
  .arr (keys.flatMap fun (p, e, s) =>
    match lines[(p, e, s)]? with
    | none => []
    | some l =>
      let peer (q : Int) : Option (Line × Option Air) :=
        if q < 0 then none else (lines[(p, e, q.toNat)]?).map fun x => (x, (airs[(p, e, q.toNat)]?).getD none)
      let one (kind : Nat) (bs : List Bind) : List Json :=
        (bs.zipIdx.filterMap fun (b, i) => (untaint b peer).map fun (n, keep) =>
          Json.arr #[nj p, nj e, nj s, nj kind, nj i, toJson n, .bool keep, .str b.bid])
      one 0 l.buffers ++ one 1 l.resources).toArray

def asked (j : Json) (k : String) : Bool := !(j.getObjValD k).isNull

/-- Request `j` with the facts filled in (`fill`) and the answers to `unwritten_outputs` and
`untaint`; `ev`: the recording and the trace `withEvents` read (its image `pid`, `epoch`).
Nothing changes in a request without `kernel_air` (one that gives the rows itself). -/
def request (c : Cache) (j : Json) (ev : Option (String × TraceAcc × Nat × Nat)) :
    IO (Json × List (String × Json)) := do
  let ke ← match j.getObjValD "kernel_extents" with
    | .str rec => pure [("kernel_extents", ← kernelExtents c rec)]
    | _ => pure []
  if !asked j "kernel_air" then return (j, ke)
  let airs ← kernelAir c j
  let mut j := j
  let mut out := []
  let given ← givenLines j
  -- the trace's operations and lines: from the recording, or as Python built them (tests)
  let tr ← match ev with
    | some (rec, t, pid, epoch) => pure (some (opsOfAcc t, imageLines (← readLines c rec) pid epoch, pid, epoch))
    | none =>
      if asked j "trace" then
        let im := j.getObjValD "image"
        let (pid, epoch) ← IO.ofExcept (do pure (← natAt im 0, ← natAt im 1) : Except String _)
        pure (some (← IO.ofExcept (opsOfRows (j.getObjValD "trace")), given, pid, epoch))
      else pure none
  if let some (ops, lines, pid, epoch) := tr then
    let (j', mwAll, modes) := fill j ops lines airs pid epoch
    j := j'
    if asked j "binding_rows" then
      let tr := j.getObjValD "trace"
      out := out ++ [("binding_rows", Json.mkObj [("may_write", mwAll),
        ("mlx", tr.getObjValD "mlx"), ("fence_ops", j.getObjValD "fence_ops"),
        ("modes", modes)])]
    if asked j "unwritten_outputs" then
      out := out ++ [("unwritten_outputs", outputsAnswer (j.getObjValD "trace") ops lines airs pid epoch)]
  if asked j "untaint" then
    let u := j.getObjValD "untaint"
    let lines ← match u.getObjValD "rec" with
      | .str rec => readLines c rec
      | _ => pure given
    let keys := match u.getObjValD "keys" with
      | .arr ks => ks.toList.filterMap fun k => (do pure (← natAt k 0, ← natAt k 1, ← natAt k 2) : Except String _).toOption
      | _ => []
    out := out ++ [("untaint", untaintAnswer keys lines airs)]
  return (j, ke ++ out)

end AIRLean.HazardBindRead
