import AIRLean.Rec.Recording

/-!
# The ordering trace of each process image

`REC.events.jsonl` read as `airlean/hazard/trace.py` (`load_traces`) and
`airlean/hazard/lean.py` (`lean_trace`) read it, so that `hazardcheck` takes the command
buffers, encoders, operations, barriers, fences, events, host synchronisation and the
indirect-command-buffer execute calls (`icb_calls`, from the dispatch events' `icb_call`) of a
process from the recording and not from Python. The rows have `lean_trace`'s JSON form (the input of
`HazardCheck.parseTrace`), without `may_write` and `mlx`, which come from the AIR; with them the
context `HazardRules.Ctx` reads from the events: the blits, whether the process created a
Metal 4 queue, and whether the guard made a system call fail (EFAULT).

As in Python, the events of an image are taken in `n` order (a stable sort), a later `cb` or
`enc` line with the same id replaces the earlier one's fields, and a barrier counts only after
its encoder's line. Unlike Python, such an id is listed once per line that creates it, so the
trace shows that it repeats (`CmdOrder.wfB` / `keysUniqueB` are false and hazardcheck decides
nothing on it). The gaps in an image's `n` are found as Python finds them (`missingRuns`).
Fields Python needs are refused when missing or of another type, as
`load_traces` or hazardcheck refuse them there; fields Python ignores are ignored. The reader
also keeps what `Rec/Api.lean` and `Rec/Observe.lean` read further: each operation's buffer ids,
`seq`, pipeline limits and the uids a blit moves bytes of, the command buffers' `unretained`
flags and error statuses, the `release`, `concurrent` and `host_access` events, and the meta
file's validation messages, census and late residency (`metaImages`). Nothing here is proved:
`tests/lean/test_lean_rec_read.py` compares the rows with Python's.
-/

namespace AIRLean.Rec
open Lean Std

/-- Python's truth value of a JSON value. -/
def truthy : Json → Bool
  | .null => false
  | .bool b => b
  | .num n => n.mantissa != 0
  | .str s => !s.isEmpty
  | .arr a => !a.isEmpty
  | .obj o => !o.isEmpty

structure CbRow where
  q : Nat
  commit : Option Nat := none
  enqueue : Option Nat := none
  complete : Option Nat := none
  host : Option Nat := none
  /-- its line says `unretained` 1 (`apicheck.table`) -/
  unretained : Bool := false
  /-- the status, error code and domain of its first completion or host wait, or of a later one
  with status Error (`_load_traces`; read by `gpu_error.check_gpu_errors`) -/
  status : Json := .null
  code : Json := .null
  domain : Json := .str ""
  mtl4 : Bool := false

/-- A GPU operation as `trace.Op` keeps it, for the Metal API table and the hazard observations
(`Rec/Api.lean`, `Rec/Observe.lean`). -/
structure OpRow where
  n : Nat
  cb : Nat
  /-- Python's `kind == "dispatch"`: a dispatch line, or a blit whose `op` is "dispatch" -/
  dispatch : Bool
  /-- the dispatch line's `seq` -/
  seq : Option Nat
  /-- uid → buffer id; a later pair of one uid replaces the earlier one (`Op.bufs`) -/
  bufs : Array (Nat × Json)
  /-- a blit: the uids it copies from or to with a range that is not empty -/
  moved : Array Nat := #[]
  /-- a dispatch: its pipeline's limits (`pso`: `max_threads`, `static_tg`) -/
  pso : Json := .null
  /-- a blit: the uid it writes (`Op.writes`) -/
  dst : Option Nat := none

/-- The buffer id `op` binds uid `u` at (Python's `op.bufs.get(u)`). -/
def OpRow.bid? (op : OpRow) (u : Nat) : Option Json := (op.bufs.find? (·.1 == u)).map (·.2)

def setBuf (bs : Array (Nat × Json)) (u : Nat) (b : Json) : Array (Nat × Json) :=
  match bs.findIdx? (·.1 == u) with
  | some i => bs.set! i (u, b)
  | none => bs.push (u, b)

/-- JSON 1 or true (Python's `== 1`). -/
def isOne : Json → Bool
  | .num n => n.exponent == 0 && n.mantissa == 1
  | .bool b => b
  | _ => false

structure EncRow where
  cb : Nat
  n : Nat
  compute : Bool
  concurrent : Bool
  mtl4 : Bool := false
  ml : Bool := false

/-- The trace of one image while its events are read. -/
structure TraceAcc where
  /-- command buffer ids, once per `cb` line (and per encoder of an unknown one) -/
  cbIds : Array Nat := #[]
  cbs : HashMap Nat CbRow := {}
  encIds : Array Nat := #[]
  encs : HashMap Nat EncRow := {}
  ops : Array Json := #[]
  blits : Array Nat := #[]
  /-- uid → its last `buffer` line says untracked -/
  untracked : HashMap Nat Bool := {}
  /-- uid → non-buffer-backed texture resource (`tex: true`) -/
  textures : HashMap Nat Bool := {}
  /-- uid → physical range `[uid, heap_uid, heap_type, gpu_addr, heap_offset, len, aliasable, untracked]` -/
  bufRanges : HashMap Nat (Nat × Nat × Nat × Nat × Nat × Bool × Bool) := {}
  barriers : Array Json := #[]
  qBarriers : Array Json := #[]
  fenceUpdates : Array Json := #[]
  fenceWaits : Array Json := #[]
  signals : Array Json := #[]
  waits : Array Json := #[]
  qSignals : Array Json := #[]
  qWaits : Array Json := #[]
  hostEvents : Array Json := #[]
  hostSignals : Array Json := #[]
  mtl4 : Bool := false
  efault : Bool := false
  opaquePass : Bool := false
  /-- every operation, in `n` order -/
  opRows : Array OpRow := #[]
  /-- the `release` and `concurrent` events (`Trace.api`) -/
  api : Array (Nat × Json) := #[]
  /-- the guard's traps (`host_access` events) -/
  traps : Array (Nat × Json) := #[]
  /-- each indirect command buffer call (`icb_call` on a dispatch event): its encoder and the
  `n` of its first and last command, in the order the calls first appear -/
  calls : Array (Nat × Nat × Nat) := #[]
  /-- (call, encoder) → its index in `calls` -/
  callIx : HashMap (Nat × Nat) Nat := {}

def field (e : Json) (k : String) : Json := (get? e k).getD .null

def nj (n : Nat) : Json := toJson n

def oj : Option Nat → Json
  | some n => toJson n
  | none => .null

/-- The pair `[x, u]` of a `bufs`, `dst`, `src` or `resources` entry. -/
def pair (w k : String) : Json → Except String (Json × Json)
  | .arr #[a, b] => pure (a, b)
  | _ => throw s!"{w}: {k} is not a pair"

/-- `uids` with `u` added at the end unless present (a dict's keys in insertion order). -/
def addUid (uids : Array Nat) (u : Nat) : Array Nat := if uids.contains u then uids else uids.push u

/-- Add the event `e` (number `n`) to the trace (`trace._load_traces`). -/
def TraceAcc.step (w : String) (t : TraceAcc) (n : Nat) (e : Json) : Except String TraceAcc := do
  let req k := asNat w k (field e k)
  let opt k := match get? e k with | some (.num x) => (asNat w k (.num x)).toOption | _ => none
  let optNatD k := match get? e k with | none | some .null => pure 0 | some v => asNat w k v
  match get? e "ev" with
  | some (.str "cb") =>
    let cb ← req "cb"
    let q ← optNatD "q"
    return { t with cbIds := t.cbIds.push cb,
                    cbs := t.cbs.insert cb { q, unretained := isOne (field e "unretained"),
                                             mtl4 := truthy (field e "mtl4") } }
  | some (.str "enc") =>
    let enc ← req "enc"
    let cb ← natD w e "cb" 0
    let m4 := truthy (field e "mtl4")
    let r : EncRow := ⟨cb, n, get? e "kind" == some (.str "compute"), truthy (field e "concurrent"),
                       m4, get? e "kind" == some (.str "ml")⟩
    let t := if t.cbs.contains cb then t
      else { t with cbIds := t.cbIds.push cb, cbs := t.cbs.insert cb { q := 0, mtl4 := m4 } }
    return { t with encIds := t.encIds.push enc, encs := t.encs.insert enc r }
  | some (.str "buffer") =>
    let uid ← req "uid"
    let untr := get? e "hazard" == some (.str "untracked")
    let huid ← optNatD "heap_uid"
    let htype ← optNatD "heap_type"
    let addr ← optNatD "gpu_addr"
    let hoff ← optNatD "heap_offset"
    let blen ← optNatD "len"
    let prev := t.bufRanges.get? uid
    let prevAlias := (prev.map (·.2.2.2.2.2.1)).getD false
    let alias := prevAlias || truthy (field e "aliasable")
    let (hu, ht, ad, ho, ln) := match prev with
      | some (phu, pht, pad, pho, pln, _, _) =>
        (if huid != 0 then huid else phu,
         if htype != 0 then htype else pht,
         if addr != 0 then addr else pad,
         if hoff != 0 then hoff else pho,
         if blen != 0 then blen else pln)
      | none => (huid, htype, addr, hoff, blen)
    let ranges := if hu != 0 || ht != 0 || ad != 0 || ho != 0 || ln != 0 || alias then
        t.bufRanges.insert uid (hu, ht, ad, ho, ln, alias, untr)
      else t.bufRanges
    let texs := if truthy (field e "tex") then t.textures.insert uid true else t.textures
    return { t with untracked := t.untracked.insert uid untr, bufRanges := ranges, textures := texs }
  | some (.str "aliasable") =>
    let uid ← req "uid"
    let huid ← optNatD "heap_uid"
    let ranges := match t.bufRanges.get? uid with
      | some (hu, ht, ad, ho, ln, _, un) =>
        t.bufRanges.insert uid (if hu != 0 then hu else huid, ht, ad, ho, ln, true, un)
      | none =>
        t.bufRanges.insert uid (huid, 0, 0, 0, 0, true, t.untracked.getD uid false)
    return { t with bufRanges := ranges }
  | some (.str "dispatch") =>
    let mut uids := #[]
    let mut bufs := #[]
    for b in ← arrD w e "bufs" do
      let (bid, u) ← pair w "bufs" b
      if truthy u then
        let u ← asNat w "bufs" u
        uids := addUid uids u
        bufs := setBuf bufs u bid
    let cb ← natD w e "cb" 0
    let enc ← natD w e "enc" 0
    let t := { t with ops := t.ops.push (.arr #[nj n, nj enc, nj cb, .arr (uids.map nj), nj (1 <<< 27)]),
                      opRows := t.opRows.push { n, cb, dispatch := true, seq := opt "seq", bufs,
                                                pso := field e "pso" } }
    match get? e "icb_call" with
    | none | some .null => return t
    | some v =>
      let k := (← asNat w "icb_call" v, enc)
      match t.callIx.get? k with
      | some i => return { t with calls := t.calls.modify i fun (e', lo, _) => (e', lo, n) }
      | none => return { t with calls := t.calls.push (enc, n, n), callIx := t.callIx.insert k t.calls.size }
  | some (.str "blit") =>
    let mut uids := #[]
    let mut bufs := #[]
    let mut wr := none
    let dst := field e "dst"
    if truthy dst then
      let (bid, u) ← pair w "dst" dst
      if truthy u then
        let u ← asNat w "dst" u
        uids := addUid uids u
        bufs := setBuf bufs u bid
        wr := some u
    let s := field e "src"
    if truthy s then
      let (bid, u) ← pair w "src" s
      if truthy u then
        let u ← asNat w "src" u
        uids := addUid uids u
        bufs := setBuf bufs u bid
    let cb ← natD w e "cb" 0
    let disp := get? e "op" == some (.str "dispatch")
    let stage : Nat := if disp then (1 <<< 27) else (1 <<< 28)
    let row := Json.arr #[nj n, nj (← natD w e "enc" 0), nj cb, .arr (uids.map nj), nj stage]
    -- `size` > 0: the ranges `[off, off + size)` are not empty
    let moved := match get? e "size" with | some (.num x) => if x.mantissa > 0 then uids else #[] | _ => #[]
    return { t with ops := t.ops.push row, blits := if disp then t.blits else t.blits.push n,
                    opRows := t.opRows.push { n, cb, dispatch := disp, seq := none, bufs, moved, dst := wr } }
  | some (.str "indirect_read") =>
    let mut uids := #[]
    let mut bufs := #[]
    let s := field e "src"
    if truthy s then
      let (bid, u) ← pair w "src" s
      if truthy u then
        let u ← asNat w "src" u
        uids := addUid uids u
        bufs := setBuf bufs u bid
    let cb ← natD w e "cb" 0
    let enc ← natD w e "enc" 0
    let row := Json.arr #[nj n, nj enc, nj cb, .arr (uids.map nj), nj (1 <<< 27)]
    let moved := match get? e "size" with | some (.num x) => if x.mantissa > 0 then uids else #[] | _ => #[]
    return { t with ops := t.ops.push row,
                    opRows := t.opRows.push { n, cb, dispatch := false, seq := none, bufs, moved, dst := none } }
  | some (.str "barrier") =>
    let some enc := opt "enc" | return t
    unless t.encs.contains enc do return t
    let hasM4 := (get? e "after").any (· != .null) || (get? e "before").any (· != .null) ||
      (get? e "vis").any (· != .null)
    if hasM4 then
      let after ← optNatD "after"
      let before ← optNatD "before"
      let vis ← optNatD "vis"
      return { t with barriers := t.barriers.push (.arr #[nj enc, nj n, .bool false, .arr #[],
                                                          .bool true, nj after, nj before, nj vis]) }
    else
      let res ← match get? e "resources" with
        | none | some .null => pure none
        | some (.arr a) => some <$> a.mapM fun r => do asNat w "resources" (← pair w "resources" r).2
        | some _ => throw s!"{w}: resources is not a list"
      let scope ← optNatD "scope"
      let all := res.isNone && scope % 2 == 1
      let allTex := res.isNone && (scope / 2) % 2 == 1
      let us := ((res.getD #[]).toList.eraseDups.mergeSort (· ≤ ·)).toArray
      let row := if allTex then
          Json.arr #[nj enc, nj n, .bool all, .arr (us.map nj), .bool false, nj 0, nj 0, nj 0, .bool true]
        else
          Json.arr #[nj enc, nj n, .bool all, .arr (us.map nj)]
      return { t with barriers := t.barriers.push row }
  | some (.str "q_barrier") =>
    let enc ← req "enc"
    unless t.encs.contains enc do return t
    let isProd ← match get? e "kind" with
      | some (.str "consumer") => pure false
      | some (.str "producer") => pure true
      | _ => throw s!"{w}: q_barrier kind is not consumer or producer"
    let cb ← optNatD "cb"
    let after ← optNatD "after"
    let before ← optNatD "before"
    let vis ← optNatD "vis"
    return { t with qBarriers := t.qBarriers.push (.arr #[nj enc, nj cb, nj n, .bool isProd,
                                                          nj after, nj before, nj vis]) }
  | some (.str "fence_update") =>
    let enc ← req "enc"
    let fence ← req "fence"
    let row : Json ← match get? e "stages" with
      | none | some .null => pure (.arr #[nj n, nj enc, nj fence])
      | some v => do pure (.arr #[nj n, nj enc, nj fence, nj (← asNat w "stages" v)])
    return { t with fenceUpdates := t.fenceUpdates.push row }
  | some (.str "fence_wait") =>
    let enc ← req "enc"
    let fence ← req "fence"
    let row : Json ← match get? e "stages" with
      | none | some .null => pure (.arr #[nj n, nj enc, nj fence])
      | some v => do pure (.arr #[nj n, nj enc, nj fence, nj (← asNat w "stages" v)])
    return { t with fenceWaits := t.fenceWaits.push row }
  | some (.str "signal") =>
    return { t with signals := t.signals.push (.arr #[nj n, nj (← req "cb"), nj (← req "event"), nj (← natD w e "value" 0)]) }
  | some (.str "wait") =>
    return { t with waits := t.waits.push (.arr #[nj n, nj (← req "cb"), nj (← req "event"), nj (← natD w e "value" 0)]) }
  | some (.str "q_signal") =>
    return { t with qSignals := t.qSignals.push (.arr #[nj n, nj (← req "q"), nj (← req "event"), nj (← optNatD "value")]) }
  | some (.str "q_wait") =>
    return { t with qWaits := t.qWaits.push (.arr #[nj n, nj (← req "q"), nj (← req "event"), nj (← optNatD "value")]) }
  | some (.str "host_event") =>
    return { t with hostEvents := t.hostEvents.push (.arr #[nj n, nj (← req "event"), nj (← natD w e "value" 0)]) }
  | some (.str "host_signal") =>
    return { t with hostSignals := t.hostSignals.push (.arr #[nj n, nj (← req "event"), nj (← natD w e "value" 0)]) }
  | some (.str ev) =>
    if ev == "commit" || ev == "enqueue" || ev == "complete" || ev == "host_wait" then
      let some cb := opt "cb" | return t
      let some c := t.cbs.get? cb | return t
      let set (o : Option Nat) := o.getD n
      let c ← match ev with
        | "commit" => do
          let q ← optNatD "q"
          pure { c with commit := some (set c.commit), q := if c.q == 0 && q != 0 then q else c.q }
        | "enqueue" => pure { c with enqueue := some (set c.enqueue) }
        | "complete" => pure { c with complete := some (set c.complete) }
        | _ => pure { c with host := some (set c.host) }
      let st := field e "status"
      let isError := match st with | .num x => x.exponent == 0 && x.mantissa == 5 | _ => false
      let c := if (ev == "complete" || ev == "host_wait") && (c.status == .null || isError) then
          let newCode := field e "code"
          let newDom := field e "domain"
          { c with status := st,
                   code := if newCode != .null then newCode else c.code,
                   domain := if truthy newDom then newDom else c.domain }
        else c
      return { t with cbs := t.cbs.insert cb c }
    else if ev == "host_access" then
      -- `load_traces` refuses a trap without these fields
      let _ ← req "uid"
      let _ ← req "off"
      if (get? e "write").isNone then throw s!"{w}: host_access has no write"
      match field e "cbs" with
      | .arr cs => for c in cs do let _ ← asNat w "cbs" (← pair w "cbs" c).1
      | v => if truthy v then throw s!"{w}: cbs is not a list"
      return { t with traps := t.traps.push (n, e) }
    else if ev == "guard_efault" then return { t with efault := true }
    else if ev == "mtl4" then return { t with mtl4 := true }
    else if ev == "opaque_pass" || ev == "ml_dispatch" then return { t with opaquePass := true }
    else if ev == "release" || ev == "concurrent" || ev == "allocator_reset" then return { t with api := t.api.push (n, e) }
    else return t
  | _ => return t

/-- The rows of the trace (`lean_trace`'s keys but `may_write` and `mlx`) and the context
read from the events (`blits`, `mtl4`, `efault`). -/
def TraceAcc.json (t : TraceAcc) : Json :=
  let cb (i : Nat) : Json := match t.cbs.get? i with
    | some c => .arr #[nj i, nj c.q, oj c.commit, oj c.host, oj c.complete, oj c.enqueue, .bool c.mtl4]
    | none => .null
  let enc (i : Nat) : Json := match t.encs.get? i with
    | some r => .arr #[nj i, nj r.cb, nj r.n, .bool r.compute, .bool r.concurrent, .bool r.mtl4]
    | none => .null
  let untr := (t.untracked.toList.filterMap fun (u, b) => if b then some u else none).mergeSort (· ≤ ·)
  let texs := (t.textures.toList.filterMap fun (u, b) => if b then some u else none).mergeSort (· ≤ ·)
  let branges := ((t.bufRanges.toList.filter fun (_, hu, _) => hu != 0).mergeSort (fun a b => a.1 ≤ b.1)).map fun (u, hu, ht, ad, ho, ln, al, un) =>
    Json.arr #[nj u, nj hu, nj ht, nj ad, nj ho, nj ln, .bool al, .bool un]
  Json.mkObj ([("cbs", .arr (t.cbIds.map cb)), ("encs", .arr (t.encIds.map enc)), ("ops", .arr t.ops),
    ("untracked", .arr (untr.map nj).toArray), ("buf_ranges", .arr branges.toArray), ("barriers", .arr t.barriers),
    ("q_barriers", .arr t.qBarriers),
    ("fence_updates", .arr t.fenceUpdates), ("fence_waits", .arr t.fenceWaits),
    ("signals", .arr t.signals), ("waits", .arr t.waits),
    ("q_signals", .arr t.qSignals), ("q_waits", .arr t.qWaits),
    ("host_events", .arr t.hostEvents),
    ("host_signals", .arr t.hostSignals), ("blits", .arr (t.blits.map nj)), ("mtl4", .bool t.mtl4),
    ("efault", .bool t.efault), ("opaque", .bool t.opaquePass),
    ("icb_calls", .arr (t.calls.map fun (e, lo, hi) => .arr #[nj e, nj lo, nj hi]))] ++
    if texs.isEmpty then [] else [("textures", .arr (texs.map nj).toArray)])

/-- The runs `[a, b]` of the integers from `lo` (none: the first of `seen`) to the last of the
sorted list `seen` that are not in it (`airlean/record/reader.py` `missing`). -/
def missingRuns : List Nat → Option Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc.reverse
  | v :: vs, nxt, acc =>
    let acc := match nxt with | some x => if v > x then (x, v - 1) :: acc else acc | none => acc
    missingRuns vs (some (match nxt with | some x => max x (v + 1) | none => v + 1)) acc

/-- What the meta file says about a process image for the trace and the Metal API rules
(`airlean/record/reader.py` `meta_images`): its number of start lines, the `n` of the event lines the recorder
could not write (`lost_n`), the messages of its "api-validation" notes (`validation`), the
`census` of its last exit line (none after an exec line) and the seqs of its "late-residency"
notes (`late_residency`). -/
structure MetaImage where
  starts : Nat := 0
  lostN : List Nat := []
  validation : Array String := #[]
  census : Option Json := none
  late : Array Nat := #[]

/-- The meta lines `meta_images` reads past its start, exit, exec and invalid cases: notes, and
the marks of a rotated recording or the torch hook. -/
def noteLike (j : Json) : Bool :=
  match get? j "phase", get? j "label" with
  | some (.str "note"), _ => true
  | some (.str "mark"), some (.str l) => l.startsWith "airlean:rotated " || l.startsWith "airlean:lib "
  | _, _ => false

def metaImages (rec : String) (notes : IO.Ref (Array String)) : IO (HashMap Image MetaImage) := do
  let p := rec ++ ".meta.jsonl"
  if !(← System.FilePath.pathExists p) then return {}
  forLines p notes {} fun m no _ _ j => do
    let k ← lift (imageOf s!"{p}:{no}" j)
    let im := m.getD k {}
    match get? j "phase" with
    | some (.str "start") => return m.insert k { im with starts := im.starts + 1 }
    | some (.str "exit") => return m.insert k { im with census := some (field j "census") }
    | some (.str "exec") => return m.insert k { im with census := none }
    | _ => pure ()
    if !noteLike j then return m
    match get? j "what", get? j "file", get? j "n", get? j "message" with
    | some (.str "write-failed"), some (.str "events"), some (.num n), _ =>
      if n.exponent == 0 && n.mantissa ≥ 0 then return m.insert k { im with lostN := n.mantissa.toNat :: im.lostN }
      else return m
    | some (.str "api-validation"), _, _, some (.str msg) =>
      return m.insert k { im with validation := im.validation.push msg }
    | some (.str "late-residency"), _, _, _ =>
      match get? j "seqs" with
      | some (.arr xs) => return m.insert k { im with late := im.late ++ xs.filterMap fun
          | .num x => if x.exponent == 0 && x.mantissa ≥ 0 then some x.mantissa.toNat else none
          | _ => none }
      | _ => return m
    | _, _, _, _ => return m

/-- One process image of a recording's events: its trace, the runs `[a, b]` of `n` missing from
its events (`Trace.lost`; from 0 in an image with one start line; a line the recorder said it
could not write is not missing) and its API-validation messages. -/
structure ImageRead where
  acc : TraceAcc
  lost : List (Nat × Nat)
  validation : Array String

/-- Every process image of recording `rec` with events, by (pid, epoch). -/
def readImages (rec : String) (notes : IO.Ref (Array String)) : IO (Array (Image × ImageRead)) := do
  let w := rec ++ ".events.jsonl"
  let byImage ← forEvents rec notes ({} : HashMap Image (Array (Nat × Json))) fun m e => do
    let k ← lift (imageOf w e)
    let n ← lift (natD w e "n" 0)
    return m.alter k fun l => some ((l.getD #[]).push (n, e))
  let ims ← if byImage.isEmpty then pure {} else metaImages rec notes
  let ranges ← if byImage.isEmpty then pure {} else readIcbRanges rec none notes
  let images := byImage.toList.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  images.toArray.mapM fun (k, evs) => do
    let sorted := evs.toList.mergeSort fun a b => a.1 ≤ b.1
    -- the events of indirect commands not known to have run (`icbEventKept`) are left out; they
    -- still count in `n`
    let kept ← lift (sorted.filterM fun (_, e) => icbEventKept ranges w e)
    let t ← lift (kept.foldlM (fun t (n, e) => t.step w n e) ({} : TraceAcc))
    let im := ims.getD k {}
    let seen := (sorted.map (·.1) ++ im.lostN).mergeSort (· ≤ ·)
    return (k, ⟨t, missingRuns seen (if im.starts == 1 then some 0 else none) [], im.validation⟩)

def lostJson (l : List (Nat × Nat)) : Json := .arr (l.map fun (a, b) => .arr #[nj a, nj b]).toArray

/-- The trace rows of every process image of `rec` (`TraceAcc.json`) with `lost`. -/
def readTraces (rec : String) (notes : IO.Ref (Array String)) : IO (Array (Image × Json)) := do
  return (← readImages rec notes).map fun (k, r) => (k, r.acc.json.setObjVal! "lost" (lostJson r.lost))

end AIRLean.Rec
