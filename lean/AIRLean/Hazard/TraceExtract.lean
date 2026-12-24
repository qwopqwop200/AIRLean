import Lean.Data.Json
import AIRLean.Hazard.Ivs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.Remanence
import AIRLean.Hazard.FrameRing
import AIRLean.Hazard.HazardRules
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Py

/-!
# Pure-Lean JSONL Hazard Trace Extractor & Summary Builder

Directly parses raw `.events.jsonl` trace events in Lean 4 (without Python trace-walking loops)
and extracts:
1. Multi-hop dispatch/blit/heap/indirect-arg provenance chains for `AIRLean.Hazard.Remanence`
2. Frame-epoch (`present_epoch`) & ring-slot (`frame % K`) reuse pairs for `AIRLean.Hazard.FrameRing`
3. Host `MTLCommandBufferStatusError` code classification & encoder attribution (`gpu_error`)
4. Launch grid/threadgroup/tgmem limit violations (`launch`)
5. Recording-level hardware/hazard assumption summaries (`assumptions`)

All functions are total (zero `partial def`, zero `sorry`, standard 3 axioms only).

Headline theorems:
* `extractRemanence_empty_clean`
* `extractFrameRing_single_frame_no_reuse`
* `classifyGpuError_timeout_never_definite`
* `checkLaunchLimits_exceed_detected`
-/

namespace AIRLean.Hazard.TraceExtract

open Lean
open AIRLean.Hazard.Ivs
open AIRLean.HeapAlias
open AIRLean.Hazard.Remanence
open AIRLean.Hazard.FrameRing
open AIRLean.HazardRules
open AIRLean.Verdict (get get? int? truthy)

/-! ## Interval & JSON helpers -/

/-- Build a canonical `Ivs` from an arbitrary list of `(lo, hi)` runs. -/
def ivsFromRuns (runs : List Iv) : Ivs :=
  runs.foldl (fun acc iv => Ivs.insert acc iv.1 iv.2) Ivs.empty

theorem wf_ivsFromRuns (runs : List Iv) : WF (ivsFromRuns runs) := by
  unfold ivsFromRuns
  suffices ∀ (l : List Iv) (acc : Ivs), WF acc →
      WF (l.foldl (fun a iv => Ivs.insert a iv.1 iv.2) acc)
    from this runs Ivs.empty wf_empty
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons iv rest ih => intro acc h; exact ih _ (wf_insert h iv.1 iv.2)

/-- Total number of bytes covered by canonical interval list `xs`. -/
def ivsByteCount (xs : Ivs) : Nat :=
  xs.foldl (fun acc iv => acc + (iv.2 - iv.1)) 0

/-- Render a tier as its canonical lowercase string. -/
def tierStr : Tier → String
  | .none => "none"
  | .suspect => "suspect"
  | .definite => "definite"
  | .confirmed => "confirmed"

private def jNat? (j : Json) : Option Nat :=
  match int? j with
  | some i => if i ≥ 0 then some i.toNat else none
  | none => none

private def jNatD (j : Json) (k : String) (d : Nat) : Nat :=
  (jNat? (get j k)).getD d

private def jOptNat (j : Json) (k : String) : Option Nat :=
  jNat? (get j k)

private def jStrD (j : Json) (k : String) (d : String) : String :=
  match get j k with
  | .str s => s
  | _ => d

private def jBoolD (j : Json) (k : String) (d : Bool) : Bool :=
  match get j k with
  | .bool b => b
  | .null => d
  | v => truthy v

private def jIvsToJson (xs : Ivs) : Json :=
  .arr (xs.map fun (lo, hi) => Json.arr #[.num lo, .num hi]).toArray

private def jOptNatToJson : Option Nat → Json
  | some n => .num n
  | none => .null

private def jOptStrToJson : Option String → Json
  | some s => .str s
  | none => .null

private def parseIvJson (j : Json) : Option Iv :=
  match j with
  | .arr #[a, b] => do
    let lo ← jNat? a
    let hi ← jNat? b
    some (lo, hi)
  | .obj _ => do
    let lo ← jOptNat j "lo"
    let hi ← jOptNat j "hi"
    some (lo, hi)
  | _ => none

private def parseIvsJson (j : Json) : Ivs :=
  match j with
  | .arr a => ivsFromRuns (a.toList.filterMap parseIvJson)
  | _ => []

private def parseDim3 (j : Json) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match j with
  | .arr a =>
    let xs := a.toList.filterMap jNat?
    match xs with
    | [x] => (x, 1, 1)
    | [x, y] => (x, y, 1)
    | x :: y :: z :: _ => (x, y, z)
    | [] => d
  | _ => d

/-! ## Parsed trace representation (mirrors `airlean/hazard/trace.py`) -/

/-- Recorded buffer metadata from `buffer` and `aliasable` events. -/
structure BufferInfo where
  uid : Nat
  n : Nat := 0
  heapUid : Nat := 0
  heapType : Nat := 0
  gpuAddr : Nat := 0
  heapOffset : Nat := 0
  len : Nat := 0
  aliasable : Bool := false
  untracked : Bool := false
  uninit : Bool := false
  tex : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Convert `BufferInfo` to `AIRLean.HeapAlias.BufRange`. -/
def BufferInfo.toBufRange (b : BufferInfo) : BufRange :=
  { uid := b.uid
    heapUid := b.heapUid
    heapType := b.heapType
    addr := b.gpuAddr
    heapOff := b.heapOffset
    len := b.len
    aliasable := b.aliasable
    untracked := b.untracked }

/-- Serialize `BufRange` matching `HeapBufRange.to_rpc` in `remanence.py`. -/
def bufRangeToJson (r : BufRange) : Json :=
  Json.mkObj [
    ("uid", .num r.uid),
    ("heap_uid", .num r.heapUid),
    ("heap_type", .num r.heapType),
    ("addr", .num r.addr),
    ("heap_off", .num r.heapOff),
    ("len", .num r.len),
    ("aliasable", .bool r.aliasable),
    ("untracked", .bool r.untracked)
  ]

/-- Encoder execution info attached to a failed command buffer (`MTLCommandBufferEncoderInfoErrorKey`). -/
structure EncoderErrorInfo where
  state : Nat
  label : String := ""
  signposts : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- Command buffer lifecycle record from `cb`, `commit`, `enqueue`, `complete`, `host_wait`. -/
structure CbInfo where
  cb : Nat
  q : Nat := 0
  n : Nat := 0
  commit : Option Nat := none
  enqueue : Option Nat := none
  complete : Option Nat := none
  host : Option Nat := none
  status : Option Nat := none
  error : String := ""
  domain : String := ""
  code : Option Nat := none
  unretained : Bool := false
  mtl4 : Bool := false
  encoderInfo : List EncoderErrorInfo := []
  deriving Repr, DecidableEq, Inhabited

/-- One GPU operation in a trace (`dispatch`, `copy`, `fill`, `indirect_args`, `icb_range`, `icb_exec`). -/
structure TraceOp where
  n : Nat
  pid : Nat := 0
  enc : Nat := 0
  cb : Nat := 0
  kind : String
  seq : Option Nat := none
  kernel : String := ""
  bufs : List (Nat × String) := []
  reads : List (Nat × List Iv) := []
  writes : List (Nat × List Iv) := []
  maxThreads : Nat := 0
  staticTg : Nat := 0
  dynamicTg : Option Nat := none
  tpt : Option (Nat × Nat × Nat) := none
  grid : Option (Nat × Nat × Nat) := none
  dispatchKind : String := "threads"
  icbCall : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Shared-event signal or wait record `(n, cb, event, value)`. -/
structure EventSyncRec where
  n : Nat
  cb : Option Nat
  event : Nat
  value : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Guard-mode host access trap (`host_access`). -/
structure HostAccessRec where
  n : Nat
  uid : Nat
  off : Nat
  write : Bool
  tid : Option Nat := none
  cbs : List (Nat × Option Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- Parsed ordering trace of a single process image. -/
structure ParsedTrace where
  pid : Nat := 0
  epoch : Nat := 0
  buffers : List BufferInfo := []
  cbs : List CbInfo := []
  ops : List TraceOp := []
  signals : List EventSyncRec := []
  waits : List EventSyncRec := []
  hostAccesses : List HostAccessRec := []
  guardEfaults : List Nat := []
  opaquePasses : List (Nat × Nat × String) := []
  frameSlots : List FrameSlotUse := []
  mtl4 : Bool := false
  eventCount : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Empty trace (no buffers, no ops, no command buffers). -/
def ParsedTrace.empty : ParsedTrace := {}

/-! ## JSONL Trace Parser -/

private def upsertBuffer (bs : List BufferInfo) (b : BufferInfo) : List BufferInfo :=
  match bs with
  | [] => [b]
  | cur :: rest =>
    if cur.uid == b.uid then
      let merged : BufferInfo := {
        uid := b.uid
        n := if b.n != 0 then b.n else cur.n
        heapUid := if b.heapUid != 0 then b.heapUid else cur.heapUid
        heapType := if b.heapType != 0 then b.heapType else cur.heapType
        gpuAddr := if b.gpuAddr != 0 then b.gpuAddr else cur.gpuAddr
        heapOffset := if b.heapOffset != 0 then b.heapOffset else cur.heapOffset
        len := if b.len != 0 then b.len else cur.len
        aliasable := cur.aliasable || b.aliasable
        untracked := b.untracked
        uninit := cur.uninit || b.uninit
        tex := cur.tex || b.tex
      }
      merged :: rest
    else
      cur :: upsertBuffer rest b

private def markAliasable (bs : List BufferInfo) (uid heapUid n : Nat) : List BufferInfo :=
  match bs with
  | [] => [{ uid, n, heapUid, aliasable := true }]
  | cur :: rest =>
    if cur.uid == uid then
      { cur with
        aliasable := true
        heapUid := if cur.heapUid != 0 then cur.heapUid else heapUid } :: rest
    else
      cur :: markAliasable rest uid heapUid n

private def upsertCb (cbs : List CbInfo) (cbId : Nat) (f : Option CbInfo → CbInfo) : List CbInfo :=
  match cbs with
  | [] => [f none]
  | cur :: rest =>
    if cur.cb == cbId then f (some cur) :: rest
    else cur :: upsertCb rest cbId f

private def parsePairUidBid (j : Json) : Option (Nat × String) :=
  match j with
  | .arr #[bidJ, uidJ] => do
    let uid ← jNat? uidJ
    if uid == 0 then none
    else
      let bid := match bidJ with
        | .str s => s
        | .num n => toString n
        | _ => ""
      some (uid, bid)
  | _ => none

private def parseEncoderInfoList (j : Json) : List EncoderErrorInfo :=
  match j with
  | .arr a => a.toList.filterMap fun item =>
    match jOptNat item "state" with
    | some st =>
      let label := jStrD item "label" ""
      let signposts := match get item "signposts" with
        | .arr sp => sp.toList.filterMap fun | .str s => some s | _ => none
        | _ => []
      some { state := st, label, signposts }
    | none => none
  | _ => []

private def parseTgMemSum (j : Json) : Option Nat :=
  match j with
  | .num _ => jNat? j
  | .obj o =>
    some (o.toList.foldl (fun acc (_, v) => acc + (jNat? v).getD 0) 0)
  | _ => none

/-- Ingest one parsed JSON event object into `ParsedTrace` (mirrors `trace._load_traces`). -/
def ingestEvent (t : ParsedTrace) (e : Json) : ParsedTrace :=
  let n := jNatD e "n" t.eventCount
  let pid := jNatD e "pid" t.pid
  let epoch := jNatD e "epoch" t.epoch
  let t := { t with pid := if t.eventCount == 0 then pid else t.pid,
                    epoch := if t.eventCount == 0 then epoch else t.epoch,
                    eventCount := t.eventCount + 1 }
  match jStrD e "ev" "" with
  | "cb" =>
    match jOptNat e "cb" with
    | some cbId =>
      let q := jNatD e "q" 0
      let unret := jBoolD e "unretained" false
      let m4 := jBoolD e "mtl4" false
      { t with cbs := upsertCb t.cbs cbId fun _ =>
          { cb := cbId, q, n, unretained := unret, mtl4 := m4 } }
    | none => t
  | "enc" =>
    let cbId := jNatD e "cb" 0
    let m4 := jBoolD e "mtl4" false
    let cbs := if t.cbs.any (·.cb == cbId) then t.cbs
      else t.cbs ++ [{ cb := cbId, n, mtl4 := m4 }]
    { t with cbs }
  | "buffer" =>
    match jOptNat e "uid" with
    | some uid =>
      let blen := match jOptNat e "len" with
        | some l => l
        | none => jNatD e "length" 0
      let b : BufferInfo := {
        uid
        n
        heapUid := jNatD e "heap_uid" 0
        heapType := jNatD e "heap_type" 0
        gpuAddr := jNatD e "gpu_addr" 0
        heapOffset := jNatD e "heap_offset" 0
        len := blen
        aliasable := jBoolD e "aliasable" false
        untracked := jStrD e "hazard" "" == "untracked"
        uninit := jBoolD e "uninit" false
        tex := jBoolD e "tex" false
      }
      { t with buffers := upsertBuffer t.buffers b }
    | none => t
  | "aliasable" =>
    match jOptNat e "uid" with
    | some uid =>
      let huid := jNatD e "heap_uid" 0
      { t with buffers := markAliasable t.buffers uid huid n }
    | none => t
  | "dispatch" =>
    let bufs := match get e "bufs" with
      | .arr a => a.toList.filterMap parsePairUidBid
      | _ => []
    let pso := get e "pso"
    let maxThreads := match jOptNat pso "max_threads" with
      | some m => m
      | none => jNatD e "max_threads" 0
    let staticTg := match jOptNat pso "static_tg" with
      | some s => s
      | none => jNatD e "static_tg" 0
    let dynamicTg := match get e "dynamic_tg" with
      | .null => parseTgMemSum (get e "threadgroup_memory")
      | v => jNat? v
    let tpt := match get e "threads_per_threadgroup" with
      | .null => match get e "threadgroup" with
        | .null => match get e "tpt" with
          | .null => none
          | v => some (parseDim3 v (1, 1, 1))
        | v => some (parseDim3 v (1, 1, 1))
      | v => some (parseDim3 v (1, 1, 1))
    let grid := match get e "grid" with
      | .null => none
      | v => some (parseDim3 v (1, 1, 1))
    let op : TraceOp := {
      n, pid
      enc := jNatD e "enc" 0
      cb := jNatD e "cb" 0
      kind := "dispatch"
      seq := jOptNat e "seq"
      kernel := jStrD e "kernel" ""
      bufs
      maxThreads, staticTg, dynamicTg, tpt, grid
      dispatchKind := jStrD e "dispatch_kind" "threads"
      icbCall := jOptNat e "icb_call"
    }
    { t with ops := t.ops ++ [op] }
  | "blit" =>
    let opKind := jStrD e "op" "copy"
    let sz := jNatD e "size" 0
    let dstOff := jNatD e "dst_off" 0
    let srcOff := jNatD e "src_off" 0
    let dstPair := parsePairUidBid (get e "dst")
    let srcPair := parsePairUidBid (get e "src")
    let bufs := (dstPair.toList) ++ (srcPair.toList)
    let writes := match dstPair with
      | some (uid, _) => [(uid, [(dstOff, dstOff + sz)])]
      | none => []
    let reads := match srcPair with
      | some (uid, _) => [(uid, [(srcOff, srcOff + sz)])]
      | none => []
    let op : TraceOp := {
      n, pid
      enc := jNatD e "enc" 0
      cb := jNatD e "cb" 0
      kind := opKind
      bufs, reads, writes
    }
    { t with ops := t.ops ++ [op] }
  | "indirect_read" =>
    let opKind := jStrD e "op" "indirect_args"
    let sz := jNatD e "size" 0
    let srcOff := jNatD e "src_off" 0
    let srcPair := parsePairUidBid (get e "src")
    let bufs := srcPair.toList
    let reads := match srcPair with
      | some (uid, _) => [(uid, [(srcOff, srcOff + sz)])]
      | none => []
    let op : TraceOp := {
      n, pid
      enc := jNatD e "enc" 0
      cb := jNatD e "cb" 0
      kind := opKind
      bufs, reads
    }
    { t with ops := t.ops ++ [op] }
  | "signal" =>
    let rec_ : EventSyncRec := {
      n, cb := jOptNat e "cb", event := jNatD e "event" 0, value := jNatD e "value" 0
    }
    { t with signals := t.signals ++ [rec_] }
  | "wait" =>
    let rec_ : EventSyncRec := {
      n, cb := jOptNat e "cb", event := jNatD e "event" 0, value := jNatD e "value" 0
    }
    { t with waits := t.waits ++ [rec_] }
  | "commit" =>
    match jOptNat e "cb" with
    | some cbId =>
      let qOpt := jOptNat e "q"
      { t with cbs := upsertCb t.cbs cbId fun prev =>
          let cur := prev.getD { cb := cbId, n }
          let q' := match qOpt with
            | some qv => if cur.q == 0 && qv != 0 then qv else cur.q
            | none => cur.q
          { cur with commit := cur.commit.orElse (fun _ => some n), q := q' } }
    | none => t
  | "enqueue" =>
    match jOptNat e "cb" with
    | some cbId =>
      { t with cbs := upsertCb t.cbs cbId fun prev =>
          let cur := prev.getD { cb := cbId, n }
          { cur with enqueue := cur.enqueue.orElse (fun _ => some n) } }
    | none => t
  | "complete" | "host_wait" =>
    let isComplete := jStrD e "ev" "" == "complete"
    match jOptNat e "cb" with
    | some cbId =>
      let stOpt := jOptNat e "status"
      let errStr := jStrD e "error" ""
      let domStr := jStrD e "domain" ""
      let codeOpt := jOptNat e "code"
      let encInfo := parseEncoderInfoList (get e "encoder_info")
      { t with cbs := upsertCb t.cbs cbId fun prev =>
          let cur := prev.getD { cb := cbId, n }
          let updateErr := cur.status.isNone || stOpt == some 5
          let cur := if updateErr then
            { cur with
              status := stOpt
              error := if errStr.isEmpty then cur.error else errStr
              domain := if domStr.isEmpty then cur.domain else domStr
              code := if codeOpt.isSome then codeOpt else cur.code
              encoderInfo := if encInfo.isEmpty then cur.encoderInfo else encInfo }
          else cur
          if isComplete then
            { cur with complete := cur.complete.orElse (fun _ => some n) }
          else
            { cur with host := cur.host.orElse (fun _ => some n) } }
    | none => t
  | "host_access" =>
    match jOptNat e "uid", jOptNat e "off" with
    | some uid, some off =>
      let cbs := match get e "cbs" with
        | .arr a => a.toList.filterMap fun item =>
          match item with
          | .arr #[cbJ, stJ] => (jNat? cbJ).map fun cbId => (cbId, jNat? stJ)
          | _ => none
        | _ => []
      let h : HostAccessRec := {
        n, uid, off
        write := jBoolD e "write" false
        tid := jOptNat e "tid"
        cbs
      }
      { t with hostAccesses := t.hostAccesses ++ [h] }
    | _, _ => t
  | "guard_efault" =>
    { t with guardEfaults := t.guardEfaults ++ [n] }
  | "mtl4" =>
    { t with mtl4 := true }
  | "opaque_pass" =>
    { t with opaquePasses := t.opaquePasses ++ [(n, jNatD e "cb" 0, jStrD e "kind" "unknown")] }
  | "frame_slot" =>
    let slot : FrameSlotUse := {
      frameIdx := jNatD e "frame_idx" 0
      ringSize := jNatD e "ring_size" 0
      cbId := jNatD e "cb_id" (jNatD e "cb" 0)
      bufUid := jNatD e "buf_uid" (jNatD e "uid" 0)
      presentEpoch := jNatD e "present_epoch" 0
      gpuReadIvs := parseIvsJson (get e "gpu_read_ivs")
      cpuWriteIvs := parseIvsJson (get e "cpu_write_ivs")
      isCpuWrite := jBoolD e "is_cpu_write" false
    }
    { t with frameSlots := t.frameSlots ++ [slot] }
  | _ => t

/-- Parse a list of JSON event objects into a `ParsedTrace` (sorting by `n` first, as `trace.py` does). -/
def parseTraceEvents (events : List Json) : ParsedTrace :=
  let indexed := events.zipIdx
  let sorted := indexed.mergeSort fun (e1, i1) (e2, i2) =>
    let n1 := jNatD e1 "n" i1
    let n2 := jNatD e2 "n" i2
    n1 < n2 || (n1 == n2 && i1 ≤ i2)
  sorted.foldl (fun acc (e, _) => ingestEvent acc e) ParsedTrace.empty

/-- Parse raw JSONL text (one JSON event per non-empty line) into a `ParsedTrace`. -/
def parseTraceJsonl (jsonl : String) : Except String ParsedTrace := do
  let lines := (jsonl.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
  let mut evs : List Json := []
  let mut lineNo : Nat := 1
  for line in lines do
    match AIRLean.Verdict.JsonLax.parse line with
    | .ok j => evs := evs ++ [j]
    | .error err => throw s!"jsonl line {lineNo}: {err}"
    lineNo := lineNo + 1
  pure (parseTraceEvents evs)

/-! ## 1. Multi-hop Remanence & Indirect-Args Chain Extractor -/

/-- One obligation extracted from a trace for `remanence-chain` or `indirect-unwritten-read`,
together with its Lean-decided tier (`AIRLean.Hazard.Remanence`). -/
structure RemanenceObligation where
  kind : String
  consumerOpN : Nat
  consumerUid : Nat
  consumedRanges : Ivs
  remainingDirty : Ivs
  chain : List HopStep
  exactChain : Bool
  provenOrigin : Bool
  indirectSize : Option Nat := none
  tier : Tier := .suspect
  deriving Repr

/-- Serialize one `HopStep` matching `HopStepRecord.to_rpc` in `remanence.py` and `wavecheck`. -/
def hopStepToJson : HopStep → Json
  | .allocUninit opN uid len => Json.mkObj [
      ("kind", .str "alloc_uninit"), ("op_n", .num opN), ("uid", .num uid), ("len", .num len)]
  | .dispatchWrite opN uid written => Json.mkObj [
      ("kind", .str "dispatch_write"), ("op_n", .num opN), ("uid", .num uid),
      ("written", jIvsToJson written)]
  | .blitFill opN uid lo hi => Json.mkObj [
      ("kind", .str "blit_fill"), ("op_n", .num opN), ("uid", .num uid),
      ("lo", .num lo), ("hi", .num hi)]
  | .blitCopy opN srcUid dstUid srcOff dstOff size => Json.mkObj [
      ("kind", .str "blit_copy"), ("op_n", .num opN), ("src_uid", .num srcUid),
      ("dst_uid", .num dstUid), ("src_off", .num srcOff), ("dst_off", .num dstOff),
      ("size", .num size)]
  | .heapAlias opN rPrior rNew => Json.mkObj [
      ("kind", .str "heap_alias"), ("op_n", .num opN),
      ("prior", bufRangeToJson rPrior), ("new", bufRangeToJson rNew)]

/-- Serialize `RemanenceObligation` matching `RemanenceObligation.to_lean_payload` + `tier`. -/
def remanenceObligationToJson (ob : RemanenceObligation) : Json :=
  Json.mkObj [
    ("kind", .str ob.kind),
    ("tier", .str (tierStr ob.tier)),
    ("consumer_op_n", .num ob.consumerOpN),
    ("consumer_uid", .num ob.consumerUid),
    ("consumed", jIvsToJson ob.consumedRanges),
    ("remaining_dirty", jIvsToJson ob.remainingDirty),
    ("dirty_bytes", .num (ivsByteCount ob.remainingDirty)),
    ("exact_chain", .bool ob.exactChain),
    ("proven_origin", .bool ob.provenOrigin),
    ("indirect_size", jOptNatToJson ob.indirectSize),
    ("chain", .arr (ob.chain.map hopStepToJson).toArray)
  ]

private def lookupBoolMap (m : List (Nat × Bool)) (k : Nat) (d : Bool) : Bool :=
  (m.lookup k).getD d

private def setBoolMap (m : List (Nat × Bool)) (k : Nat) (v : Bool) : List (Nat × Bool) :=
  (k, v) :: m.filter (fun p => p.1 != k)

private def lookupOpMap (m : List (Nat × List (Nat × List Iv))) (opN : Nat) : List (Nat × List Iv) :=
  (m.lookup opN).getD []

private structure RemState where
  dirty : RemMap := []
  proven : List (Nat × Bool) := []
  exact : List (Nat × Bool) := []
  hops : List HopStep := []
  obs : List RemanenceObligation := []

private def seedHeapAliasesGo (bufs : List (BufferInfo × BufRange)) (st : RemState) : RemState :=
  match bufs with
  | [] => st
  | (_, rp) :: rest =>
    let st' := rest.foldl (fun acc (bn, rn) =>
      match aliasOverlap rp rn with
      | some ov =>
        let curDirty := lookupIvs acc.dirty rn.uid
        let nextDirty := setIvs acc.dirty rn.uid (Ivs.insert curDirty ov.offB (ov.offB + ov.span))
        let nextProven := setBoolMap acc.proven rn.uid (lookupBoolMap acc.proven rn.uid false || ov.exact)
        let nextExact := setBoolMap acc.exact rn.uid (lookupBoolMap acc.exact rn.uid true && ov.exact)
        { acc with
          dirty := nextDirty
          proven := nextProven
          exact := nextExact
          hops := acc.hops ++ [.heapAlias bn.n rp rn] }
      | none => acc) st
    seedHeapAliasesGo rest st'

private def stepRemOp (writtenByOp readByOp : List (Nat × List (Nat × List Iv)))
    (exactOps : Option (List Nat)) (st : RemState) (op : TraceOp) : RemState :=
  if op.kind == "fill" then
    op.writes.foldl (fun acc (uid, runs) =>
      let w := ivsFromRuns runs
      let nextDirty := setIvs acc.dirty uid (clearIvs (lookupIvs acc.dirty uid) w)
      let fillHops := w.map fun (a, b) => HopStep.blitFill op.n uid a b
      { acc with dirty := nextDirty, hops := acc.hops ++ fillHops }) st
  else if op.kind == "copy" then
    match op.reads, op.writes with
    | (su, (slo, shi) :: _) :: _, (du, (dlo, dhi) :: _) :: _ =>
      let sz := min (shi - slo) (dhi - dlo)
      if sz > 0 then
        let copied := shiftSlice (lookupIvs st.dirty su) slo dlo sz
        let dstCleared := Ivs.subtract (lookupIvs st.dirty du) dlo (dlo + sz)
        let nextDirty := setIvs st.dirty du (Ivs.union dstCleared copied)
        let (nextProven, nextExact) :=
          if !copied.isEmpty then
            (setBoolMap st.proven du (lookupBoolMap st.proven du false || lookupBoolMap st.proven su false),
             setBoolMap st.exact du (lookupBoolMap st.exact du true && lookupBoolMap st.exact su true))
          else (st.proven, st.exact)
        { st with
          dirty := nextDirty
          proven := nextProven
          exact := nextExact
          hops := st.hops ++ [.blitCopy op.n su du slo dlo sz] }
      else st
    | _, _ => st
  else if op.kind == "indirect_args" || op.kind == "icb_range" then
    let opEx := match exactOps with | none => true | some xs => xs.contains op.n
    op.reads.foldl (fun acc (uid, runs) =>
      runs.foldl (fun acc2 (lo, hi) =>
        let sz := hi - lo
        if validIndirectSize sz then
          let cons := Ivs.singleton lo hi
          let rem := Ivs.inter (lookupIvs acc2.dirty uid) cons
          if !rem.isEmpty then
            let exChain := lookupBoolMap acc2.exact uid false && opEx
            let prov := lookupBoolMap acc2.proven uid false
            let t := indirectUnwrittenTier [] acc2.hops uid lo sz exChain
            let ob : RemanenceObligation := {
              kind := "indirect-unwritten-read"
              consumerOpN := op.n
              consumerUid := uid
              consumedRanges := cons
              remainingDirty := rem
              chain := acc2.hops
              exactChain := exChain
              provenOrigin := prov
              indirectSize := some sz
              tier := t
            }
            { acc2 with obs := acc2.obs ++ [ob] }
          else acc2
        else acc2) acc) st
  else if op.kind == "dispatch" then
    let opEx := match exactOps with | none => true | some xs => xs.contains op.n
    let stReads := (lookupOpMap readByOp op.n).foldl (fun acc (uid, runs) =>
      let cons := ivsFromRuns runs
      let rem := Ivs.inter (lookupIvs acc.dirty uid) cons
      if !rem.isEmpty then
        let exChain := lookupBoolMap acc.exact uid false && opEx
        let prov := lookupBoolMap acc.proven uid false
        let t := remanenceTier [] acc.hops uid cons exChain prov
        let ob : RemanenceObligation := {
          kind := "remanence-chain"
          consumerOpN := op.n
          consumerUid := uid
          consumedRanges := cons
          remainingDirty := rem
          chain := acc.hops
          exactChain := exChain
          provenOrigin := prov
          indirectSize := none
          tier := t
        }
        { acc with obs := acc.obs ++ [ob] }
      else acc) st
    (lookupOpMap writtenByOp op.n).foldl (fun acc (uid, runs) =>
      let w := ivsFromRuns runs
      let nextDirty := setIvs acc.dirty uid (clearIvs (lookupIvs acc.dirty uid) w)
      { acc with dirty := nextDirty, hops := acc.hops ++ [.dispatchWrite op.n uid w] }) stReads
  else st

/-- Pure Lean extraction of multi-hop remanence and indirect-args obligations from a `ParsedTrace`
(mirrors `extract_remanence_obligations` in `airlean/hazard/remanence.py`, with Lean-decided tiers). -/
def extractRemanence (trace : ParsedTrace)
    (writtenByOp : List (Nat × List (Nat × List Iv)) := [])
    (readByOp : List (Nat × List (Nat × List Iv)) := [])
    (uninitUids : List Nat := [])
    (exactOps : Option (List Nat) := none) : List RemanenceObligation :=
  let sortedBufs := trace.buffers.mergeSort fun a b => a.uid ≤ b.uid
  let st0 : RemState := sortedBufs.foldl (fun acc b =>
    if (uninitUids.contains b.uid || b.uninit) && b.len > 0 then
      { acc with
        dirty := setIvs acc.dirty b.uid (Ivs.singleton 0 b.len)
        proven := setBoolMap acc.proven b.uid true
        exact := setBoolMap acc.exact b.uid true
        hops := acc.hops ++ [.allocUninit b.n b.uid b.len] }
    else acc) {}
  let heapPairs := (sortedBufs.filter fun b => b.heapUid > 0 && b.len > 0)
    |>.mergeSort (fun a b => a.n < b.n || (a.n == b.n && a.uid ≤ b.uid))
    |>.map (fun b => (b, b.toBufRange))
  let st1 := seedHeapAliasesGo heapPairs st0
  let sortedOps := trace.ops.mergeSort fun a b => a.n ≤ b.n
  let stFinal := sortedOps.foldl (stepRemOp writtenByOp readByOp exactOps) st1
  stFinal.obs

/-- **Headline Theorem**: an empty trace yields zero remanence / indirect-args obligations. -/
theorem extractRemanence_empty_clean
    (writtenByOp : List (Nat × List (Nat × List Iv)))
    (readByOp : List (Nat × List (Nat × List Iv)))
    (uninitUids : List Nat)
    (exactOps : Option (List Nat)) :
    extractRemanence ParsedTrace.empty writtenByOp readByOp uninitUids exactOps = [] := by
  unfold extractRemanence ParsedTrace.empty
  simp [seedHeapAliasesGo]

/-! ## 2. Frame-Epoch & Ring-Slot Reuse Extractor -/

/-- One extracted frame-ring slot-reuse obligation with its Lean-decided tier (`FrameRing`). -/
structure FrameRingObligation where
  oldUse : FrameSlotUse
  newUse : FrameSlotUse
  overlapRanges : Ivs
  byteDiffs : List CpuByteDiff
  syncEdges : List SyncEdge
  tier : Tier
  deriving Repr

/-- Serialize `SyncEdgeKind` matching `frame_ring.py` / `wavecheck`. -/
def syncEdgeKindStr : SyncEdgeKind → String
  | .completionHandler => "completionHandler"
  | .waitUntilCompleted => "waitUntilCompleted"
  | .semaphoreSignalWait => "semaphoreSignalWait"
  | .sharedEvent => "sharedEvent"

/-- Serialize `SyncEdge` matching `SyncEdge.to_rpc`. -/
def syncEdgeToJson (e : SyncEdge) : Json :=
  Json.mkObj [
    ("src_cb", .num e.srcCb),
    ("dst_cb", .num e.dstCb),
    ("kind", .str (syncEdgeKindStr e.kind)),
    ("verified", .bool e.verified)
  ]

/-- Serialize `FrameSlotUse` matching `FrameSlotRecord.to_rpc`. -/
def frameSlotToJson (u : FrameSlotUse) : Json :=
  Json.mkObj [
    ("frame_idx", .num u.frameIdx),
    ("ring_size", .num u.ringSize),
    ("cb_id", .num u.cbId),
    ("buf_uid", .num u.bufUid),
    ("present_epoch", .num u.presentEpoch),
    ("gpu_read_ivs", jIvsToJson u.gpuReadIvs),
    ("cpu_write_ivs", jIvsToJson u.cpuWriteIvs),
    ("is_cpu_write", .bool u.isCpuWrite)
  ]

/-- Serialize `CpuByteDiff` matching `FrameRingObligation.to_lean_payload`. -/
def cpuByteDiffToJson (d : CpuByteDiff) : Json :=
  Json.mkObj [
    ("byte_off", .num d.byteOff),
    ("cpu_pre_val", .num d.cpuPreVal.toNat),
    ("cpu_post_val", .num d.cpuPostVal.toNat),
    ("exact_gpu_read", .bool d.exactGpuRead)
  ]

/-- Serialize `FrameRingObligation` matching `FrameRingObligation.to_lean_payload` + `tier`. -/
def frameRingObligationToJson (ob : FrameRingObligation) : Json :=
  let slot := if ob.oldUse.ringSize > 0 then ringSlot ob.oldUse.frameIdx ob.oldUse.ringSize else 0
  let hasDiff := ob.byteDiffs.any fun d => d.exactGpuRead && d.cpuPreVal != d.cpuPostVal
  Json.mkObj [
    ("tier", .str (tierStr ob.tier)),
    ("slot", .num slot),
    ("overlap_ranges", jIvsToJson ob.overlapRanges),
    ("has_differing_byte", .bool hasDiff),
    ("old_use", frameSlotToJson ob.oldUse),
    ("new_use", frameSlotToJson ob.newUse),
    ("edges", .arr (ob.syncEdges.map syncEdgeToJson).toArray),
    ("diffs", .arr (ob.byteDiffs.map cpuByteDiffToJson).toArray)
  ]

/-- Extract verified completion, host-wait, and shared-event synchronization edges from `trace`
(mirrors `extract_sync_edges` in `airlean/hazard/frame_ring.py`). -/
def extractSyncEdges (trace : ParsedTrace) (extraEdges : List SyncEdge := []) : List SyncEdge :=
  let cbEdges := trace.cbs.flatMap fun ca =>
    let firstDone? : Option (Nat × SyncEdgeKind) :=
      match ca.host, ca.complete with
      | some h, some c =>
        if h ≤ c then some (h, .waitUntilCompleted) else some (c, .completionHandler)
      | some h, none => some (h, .waitUntilCompleted)
      | none, some c => some (c, .completionHandler)
      | none, none => none
    match firstDone? with
    | none => []
    | some (firstDone, kind) =>
      trace.cbs.filterMap fun cb =>
        match cb.commit with
        | some cm =>
          if ca.cb != cb.cb && firstDone < cm then
            some { srcCb := ca.cb, dstCb := cb.cb, kind, verified := true }
          else none
        | none => none
  let evEdges := trace.signals.flatMap fun sg =>
    match sg.cb with
    | none => []
    | some cbA =>
      trace.waits.filterMap fun wt =>
        match wt.cb with
        | none => none
        | some cbB =>
          if cbA != cbB && sg.event == wt.event && sg.value ≥ wt.value then
            some { srcCb := cbA, dstCb := cbB, kind := .sharedEvent, verified := true }
          else none
  extraEdges ++ cbEdges ++ evEdges

/-- Compute differing CPU pre/post byte offsets within the overlapping GPU-read / CPU-write ranges
(mirrors `compute_cpu_byte_diffs` in `airlean/hazard/frame_ring.py`). -/
def computeCpuByteDiffs (pre post : ByteArray) (gpuReadRuns : List Iv)
    (cpuWriteRuns? : Option (List Iv) := none) (exactGpuRead : Bool := true)
    (maxDiffs : Nat := 64) : List CpuByteDiff :=
  let lim := min pre.size post.size
  let rIvs := ivsFromRuns gpuReadRuns
  let target := match cpuWriteRuns? with
    | some ws => Ivs.inter rIvs (ivsFromRuns ws)
    | none => rIvs
  let rec scanRange (off remaining : Nat) (acc : List CpuByteDiff) : List CpuByteDiff :=
    match remaining with
    | 0 => acc
    | rem + 1 =>
      if acc.length ≥ maxDiffs then acc
      else if h1 : off < pre.size then
        if h2 : off < post.size then
          let bPre := pre[off]
          let bPost := post[off]
          let acc' := if bPre != bPost then
            acc ++ [{ byteOff := off, cpuPreVal := bPre, cpuPostVal := bPost, exactGpuRead }]
          else acc
          scanRange (off + 1) rem acc'
        else acc
      else acc
  target.foldl (fun acc (lo, hi) =>
    if acc.length ≥ maxDiffs then acc
    else
      let endOff := min lim hi
      if lo < endOff then scanRange lo (endOff - lo) acc else acc) []

private def slotKey (u : FrameSlotUse) : Nat × Nat × Nat :=
  (u.bufUid, u.ringSize, ringSlot u.frameIdx u.ringSize)

private def slotKeyLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

private def slotUseLe (a b : FrameSlotUse) : Bool :=
  a.frameIdx < b.frameIdx ||
    (a.frameIdx == b.frameIdx &&
      (a.presentEpoch < b.presentEpoch ||
        (a.presentEpoch == b.presentEpoch && a.cbId ≤ b.cbId)))

private def collectGroupKeys (slots : List FrameSlotUse) : List (Nat × Nat × Nat) :=
  let raw := slots.foldl (fun acc u =>
    let k := slotKey u
    if acc.contains k then acc else k :: acc) []
  raw.mergeSort slotKeyLe

private def extractGroupPairs (edges : List SyncEdge)
    (diffsByKey : List ((Nat × Nat) × List CpuByteDiff)) :
    List FrameSlotUse → List FrameRingObligation
  | [] => []
  | oldU :: rest =>
    let here := rest.filterMap fun newU =>
      if oldU.frameIdx < newU.frameIdx && oldU.cbId != newU.cbId && newU.isCpuWrite then
        let ov := Ivs.inter oldU.gpuReadIvs newU.cpuWriteIvs
        if ov.isEmpty then none
        else if orderedBeforeB edges oldU.cbId newU.cbId then none
        else
          let diffs := (diffsByKey.lookup (newU.cbId, newU.bufUid)).getD []
          let tier := frameRingTier edges oldU newU diffs
          some { oldUse := oldU, newUse := newU, overlapRanges := ov,
                 byteDiffs := diffs, syncEdges := edges, tier }
      else none
    here ++ extractGroupPairs edges diffsByKey rest

/-- Pure Lean extraction of frame-epoch & ring-slot reuse obligations (mirrors
`extract_frame_ring_obligations` in `airlean/hazard/frame_ring.py`). -/
def extractFrameRing (trace : ParsedTrace) (slots : List FrameSlotUse)
    (extraEdges : List SyncEdge := [])
    (diffsByKey : List ((Nat × Nat) × List CpuByteDiff) := []) : List FrameRingObligation :=
  let edges := extractSyncEdges trace extraEdges
  let normSlots := slots.filterMap fun r =>
    if r.ringSize > 0 then
      some { r with gpuReadIvs := ivsFromRuns r.gpuReadIvs, cpuWriteIvs := ivsFromRuns r.cpuWriteIvs }
    else none
  let keys := collectGroupKeys normSlots
  keys.flatMap fun k =>
    let grp := (normSlots.filter fun u => slotKey u == k).mergeSort slotUseLe
    extractGroupPairs edges diffsByKey grp

private theorem extractGroupPairs_eq_nil_of_same_frame (edges : List SyncEdge)
    (diffsByKey : List ((Nat × Nat) × List CpuByteDiff)) (f : Nat) :
    ∀ (grp : List FrameSlotUse), (∀ u ∈ grp, u.frameIdx = f) →
      extractGroupPairs edges diffsByKey grp = []
  | [], _ => rfl
  | oldU :: rest, hall => by
    have hOld : oldU.frameIdx = f := hall oldU List.mem_cons_self
    have hRest : ∀ u ∈ rest, u.frameIdx = f := fun u hu => hall u (List.mem_cons_of_mem _ hu)
    unfold extractGroupPairs
    dsimp only
    have hHere : rest.filterMap (fun newU =>
        if oldU.frameIdx < newU.frameIdx && oldU.cbId != newU.cbId && newU.isCpuWrite then
          let ov := Ivs.inter oldU.gpuReadIvs newU.cpuWriteIvs
          if ov.isEmpty then none
          else if orderedBeforeB edges oldU.cbId newU.cbId then none
          else
            let diffs := (diffsByKey.lookup (newU.cbId, newU.bufUid)).getD []
            let tier := frameRingTier edges oldU newU diffs
            some ({ oldUse := oldU, newUse := newU, overlapRanges := ov,
                    byteDiffs := diffs, syncEdges := edges, tier } : FrameRingObligation)
        else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro newU hmem
      have hNew : newU.frameIdx = f := hRest newU hmem
      simp [hOld, hNew]
    rw [hHere, List.nil_append]
    exact extractGroupPairs_eq_nil_of_same_frame edges diffsByKey f rest hRest

private theorem mem_mergeSort_frame (le : FrameSlotUse → FrameSlotUse → Bool)
    (l : List FrameSlotUse) (u : FrameSlotUse) (h : u ∈ l.mergeSort le) : u ∈ l :=
  (List.mem_mergeSort (le := le)).mp h

/-- **Headline Theorem**: when every recorded ring-slot use belongs to a single frame `f`
(including any 0-slot or 1-slot trace), no cross-frame slot reuse obligation is ever emitted. -/
theorem extractFrameRing_single_frame_no_reuse (trace : ParsedTrace) (slots : List FrameSlotUse)
    (extraEdges : List SyncEdge) (diffsByKey : List ((Nat × Nat) × List CpuByteDiff))
    (f : Nat) (hsingle : ∀ s ∈ slots, s.frameIdx = f) :
    extractFrameRing trace slots extraEdges diffsByKey = [] := by
  unfold extractFrameRing
  rw [List.flatMap_eq_nil_iff]
  intro k _
  apply extractGroupPairs_eq_nil_of_same_frame _ _ f
  intro u hu
  have h1 := mem_mergeSort_frame slotUseLe _ u hu
  have h2 := (List.mem_filter.mp h1).1
  rw [List.mem_filterMap] at h2
  obtain ⟨s, hsMem, hsEq⟩ := h2
  split at hsEq
  · injection hsEq with hEq
    subst hEq
    exact hsingle s hsMem
  · cases hsEq

/-! ## 3. Host `MTLCommandBufferStatusError` Classification (`gpu_error`) -/

/-- Readable error class of a failed command buffer's `MTLCommandBufferError` code
(mirrors `_error_class` in `airlean/hazard/gpu_error.py`). -/
def gpuErrorClass (domain : String) (code : Option Nat) : String :=
  if domain == "MTLCommandBufferErrorDomain" || domain.isEmpty then
    match code with
    | some 0 => "none"
    | some 1 => "internal"
    | some 2 => "timeout"
    | some 3 => "page fault"
    | some 4 => "access revoked"
    | some 7 => "not permitted"
    | some 8 => "out of memory"
    | some 9 => "invalid resource"
    | some 10 => "memoryless"
    | some 11 => "device removed"
    | some 12 => "stack overflow"
    | _ => "unknown class"
  else
    "unknown class"

/-- Whether the error domain is `MTLCommandBufferErrorDomain` (or empty/omitted). -/
def isGpuErrorDomainOk (domain : String) : Bool :=
  domain == "MTLCommandBufferErrorDomain" || domain.isEmpty

/-- Whether `code` is in `HazardRules.programCodes` (`{3, 9, 10, 12}`). -/
def isProgramErrorCode (code : Nat) : Bool :=
  HazardRules.programCodes.contains code

/-- Classification result for a single failed command buffer. -/
structure GpuErrorClassification where
  cb : Nat
  code : Option Nat
  domain : String
  domainOk : Bool
  programCaused : Bool
  errorClass : String
  laterOps : Nat
  tier : Tier
  deriving Repr, DecidableEq

/-- Classify one `MTLCommandBufferStatusError` command buffer using `HazardRules.programCodes`.
Matches `HazardRules.gpuErrorTier`: `.confirmed` iff `laterOps > 0`, domain is valid, and code is
a program-caused error (`{3, 9, 10, 12}`); otherwise `.suspect`. Never `.definite`. -/
def classifyGpuError (cb : Nat) (code : Option Nat) (domain : String) (laterOps : Nat) :
    GpuErrorClassification :=
  let domOk := isGpuErrorDomainOk domain
  let prog := domOk && code.any isProgramErrorCode
  let cls := gpuErrorClass domain code
  let tier := if laterOps > 0 && prog then Tier.confirmed else Tier.suspect
  { cb, code, domain, domainOk := domOk, programCaused := prog,
    errorClass := cls, laterOps, tier }

/-- **Headline Theorem**: `MTLCommandBufferErrorTimeout` (code `2`) is never classified as
`.definite` or `.confirmed` (it is strictly `.suspect`, since timeouts can arise from machine load
or driver state). -/
theorem classifyGpuError_timeout_never_definite (cb : Nat) (domain : String) (laterOps : Nat) :
    (classifyGpuError cb (some 2) domain laterOps).tier ≠ .definite ∧
    (classifyGpuError cb (some 2) domain laterOps).tier ≠ .confirmed := by
  unfold classifyGpuError isProgramErrorCode HazardRules.programCodes
  simp

/-- Attributed dispatch entry from `MTLCommandBufferEncoderInfoErrorKey`. -/
structure AttributedDispatch where
  seq : Nat
  kernel : String
  encoder : Nat
  state : String
  label : String
  deriving Repr, DecidableEq

/-- Full GPU-error finding record extracted from a trace. -/
structure GpuErrorRecord where
  classification : GpuErrorClassification
  pid : Nat
  epoch : Nat
  error : String
  kernel : String
  dispatchCount : Nat
  kernels : List String
  attributed : List AttributedDispatch
  deriving Repr, DecidableEq

private def encoderStateName : Nat → String
  | 0 => "unknown"
  | 1 => "completed"
  | 2 => "faulted"
  | 3 => "affected"
  | 4 => "pending"
  | n => toString n

private def parseTrailingNat (prefix_ s : String) : Option Nat :=
  if s.startsWith prefix_ then
    ((s.drop prefix_.length).toString).toNat?
  else none

private def attributeDispatches (c : CbInfo) (ops : List TraceOp)
    (kernelBySeq : List (Nat × String)) : List AttributedDispatch :=
  let dispatches := ops.filter (·.kind == "dispatch")
  let findDisp (s : Nat) : Option TraceOp := dispatches.find? (·.seq == some s)
  let init : List AttributedDispatch × List AttributedDispatch × List Nat := ([], [], [])
  let (faulted, affected, _) := c.encoderInfo.foldl (fun (flt, aff, seen) info =>
    if info.state != 2 && info.state != 3 then (flt, aff, seen)
    else
      let stateName := encoderStateName info.state
      let spSeqs := info.signposts.filterMap fun sp =>
        match parseTrailingNat "airlean:seq:" sp with
        | some s => if (findDisp s).isSome then some s else none
        | none => none
      let matchedSeqs :=
        if !spSeqs.isEmpty then spSeqs
        else match parseTrailingNat "airlean:enc:" info.label with
          | some eid => (dispatches.filter (·.enc == eid)).filterMap (·.seq)
          | none => []
      matchedSeqs.foldl (fun (fAcc, aAcc, sAcc) s =>
        if sAcc.contains s then (fAcc, aAcc, sAcc)
        else
          match findDisp s with
          | none => (fAcc, aAcc, sAcc)
          | some op =>
            let kern := (kernelBySeq.lookup s).getD op.kernel
            let entry : AttributedDispatch := {
              seq := s, kernel := kern, encoder := op.enc, state := stateName, label := info.label
            }
            if info.state == 2 then (fAcc ++ [entry], aAcc, s :: sAcc)
            else (fAcc, aAcc ++ [entry], s :: sAcc)) (flt, aff, seen)) init
  if !faulted.isEmpty then faulted else affected

private def dedupSortStrings (xs : List String) : List String :=
  let unique := xs.foldl (fun acc s => if s.isEmpty || acc.contains s then acc else s :: acc) []
  unique.mergeSort (· ≤ ·)

/-- Extract and classify all `MTLCommandBufferStatusError` (status 5) command buffers from a trace
(mirrors `check_gpu_errors` in `airlean/hazard/gpu_error.py`). -/
def extractGpuErrors (trace : ParsedTrace) (kernelBySeq : List (Nat × String) := []) :
    List GpuErrorRecord :=
  trace.cbs.filterMap fun c =>
    if c.status != some 5 then none
    else
      let cbOps := trace.ops.filter (·.cb == c.cb)
      let uids := cbOps.flatMap (fun op => op.bufs.map (·.1))
      let failN? : Option Nat :=
        match c.complete, c.host with
        | some a, some b => some (min a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      let laterOps := match failN? with
        | none => 0
        | some fn =>
          (trace.ops.filter fun op =>
            op.n > fn && op.cb != c.cb && op.bufs.any (fun p => uids.contains p.1)).length
      let disps := cbOps.filter (·.kind == "dispatch")
      let kerns := dedupSortStrings (disps.map fun op =>
        match op.seq with
        | some s => (kernelBySeq.lookup s).getD op.kernel
        | none => op.kernel)
      let kern := match kerns with
        | [k] => k
        | _ => "<command buffer>"
      let attrib := attributeDispatches c cbOps kernelBySeq
      let cls := classifyGpuError c.cb c.code c.domain laterOps
      some {
        classification := cls
        pid := trace.pid
        epoch := trace.epoch
        error := c.error
        kernel := kern
        dispatchCount := disps.length
        kernels := kerns
        attributed := attrib
      }

/-- Serialize `GpuErrorClassification` to JSON. -/
def gpuErrorClassToJson (c : GpuErrorClassification) : Json :=
  Json.mkObj [
    ("cb", .num c.cb),
    ("code", jOptNatToJson c.code),
    ("domain", .str c.domain),
    ("domain_ok", .bool c.domainOk),
    ("program_caused", .bool c.programCaused),
    ("error_class", .str c.errorClass),
    ("later_ops", .num c.laterOps),
    ("tier", .str (tierStr c.tier))
  ]

/-- Serialize `GpuErrorRecord` to JSON. -/
def gpuErrorRecordToJson (r : GpuErrorRecord) : Json :=
  let attribJson := r.attributed.map fun a => Json.mkObj [
    ("seq", .num a.seq), ("kernel", .str a.kernel), ("encoder", .num a.encoder),
    ("state", .str a.state), ("label", .str a.label)
  ]
  Json.mkObj [
    ("kind", .str "gpu-error"),
    ("rule", .str "gpu-error"),
    ("tier", .str (tierStr r.classification.tier)),
    ("cb", .num r.classification.cb),
    ("pid", .num r.pid),
    ("epoch", .num r.epoch),
    ("kernel", .str r.kernel),
    ("error", .str r.error),
    ("error_code", jOptNatToJson r.classification.code),
    ("domain", .str r.classification.domain),
    ("domain_ok", .bool r.classification.domainOk),
    ("program_caused", .bool r.classification.programCaused),
    ("error_class", .str r.classification.errorClass),
    ("later_ops", .num r.classification.laterOps),
    ("dispatch_count", .num r.dispatchCount),
    ("kernels", .arr (r.kernels.map Json.str).toArray),
    ("attributed_dispatches", .arr attribJson.toArray)
  ]

/-! ## 4. Launch Grid / Threadgroup / Threadgroup-Memory Limit Checker (`launch`) -/

/-- Grid axis wrap ceiling (`2^32`, matching `assumptions.GRID_AXIS_WRAP`). -/
def gridAxisWrap : Nat := 4294967296

/-- Input specification for checking one dispatch's launch limits. -/
structure LaunchCheckInput where
  kernel : String := ""
  seq : Nat := 0
  opN : Nat := 0
  tpt : Nat × Nat × Nat := (1, 1, 1)
  maxThreads : Nat := 0
  grid : Nat × Nat × Nat := (1, 1, 1)
  dispatchKind : String := "threads"
  staticTg : Nat := 0
  dynamicTg : Option Nat := none
  tgLimit : Nat := HazardRules.tgWorks
  deriving Repr, DecidableEq, Inhabited

/-- One launch-limit violation detected in pure Lean. -/
structure LaunchViolation where
  rule : String
  what : String
  tier : Tier
  kernel : String
  seq : Nat
  opN : Nat
  observed : Nat
  limit : Nat
  apiLimit : Option Nat := none
  deriving Repr, DecidableEq

/-- Check threadgroup thread count, threadgroup memory, and 32-bit grid-axis wrap limits directly
via `AIRLean.HazardRules.Launch`. -/
def checkLaunchLimits (spec : LaunchCheckInput) : List LaunchViolation :=
  let isGrid := spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups"
  let l : HazardRules.Launch := {
    tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2]
    maxTotal := spec.maxThreads
    grid := isGrid
    static := spec.staticTg
    dynamic := spec.dynamicTg
    tgLimit := spec.tgLimit
  }
  let vThreads :=
    match l.threadsTier with
    | .none => []
    | t => [{
        rule := "launch-threads"
        what := "threads-per-threadgroup"
        tier := t
        kernel := spec.kernel
        seq := spec.seq
        opN := spec.opN
        observed := l.threads
        limit := l.limit
      }]
  let vTg :=
    match l.tgTier, spec.dynamicTg with
    | .none, _ => []
    | t, some d => [{
        rule := "launch-tg-memory"
        what := "threadgroup-memory"
        tier := t
        kernel := spec.kernel
        seq := spec.seq
        opN := spec.opN
        observed := spec.staticTg + d
        limit := spec.tgLimit
        apiLimit := some HazardRules.tgApi
      }]
    | _, none => []
  let maxGridAxis := max spec.grid.1 (max spec.grid.2.1 spec.grid.2.2)
  let vGrid :=
    if spec.dispatchKind == "threads" && maxGridAxis ≥ gridAxisWrap then
      [{
        rule := "grid-axis-wrap"
        what := "grid-axis-wrap"
        tier := .definite
        kernel := spec.kernel
        seq := spec.seq
        opN := spec.opN
        observed := maxGridAxis
        limit := gridAxisWrap
      }]
    else []
  vThreads ++ vTg ++ vGrid

/-- **Headline Theorem**: any grid/threadgroups launch whose threadgroup thread count
`tpt.x * tpt.y * tpt.z` exceeds the effective pipeline/device limit (`min maxThreads 1024`, or
`1024` when `maxThreads = 0`) is guaranteed to be detected with rule `"launch-threads"` and tier
`.definite`. -/
theorem checkLaunchLimits_exceed_detected (spec : LaunchCheckInput)
    (hgrid : spec.dispatchKind = "threads" ∨ spec.dispatchKind = "threadgroups")
    (hexceed : (if spec.maxThreads = 0 then HazardRules.maxThreads
                else min spec.maxThreads HazardRules.maxThreads) <
               spec.tpt.1 * spec.tpt.2.1 * spec.tpt.2.2) :
    ∃ v ∈ checkLaunchLimits spec, v.rule = "launch-threads" ∧ v.tier = .definite := by
  unfold checkLaunchLimits
  have hisGrid : (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups") = true := by
    rcases hgrid with h | h <;> simp [h]
  have htTier : ({
      tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2]
      maxTotal := spec.maxThreads
      grid := (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups")
      static := spec.staticTg
      dynamic := spec.dynamicTg
      tgLimit := spec.tgLimit : HazardRules.Launch }).threadsTier = .definite := by
    unfold HazardRules.Launch.threadsTier HazardRules.Launch.threads HazardRules.Launch.limit
    simp [hisGrid, hexceed]
  dsimp only
  rw [htTier]
  refine ⟨{
    rule := "launch-threads"
    what := "threads-per-threadgroup"
    tier := .definite
    kernel := spec.kernel
    seq := spec.seq
    opN := spec.opN
    observed := ({
      tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2]
      maxTotal := spec.maxThreads
      grid := (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups")
      static := spec.staticTg
      dynamic := spec.dynamicTg
      tgLimit := spec.tgLimit : HazardRules.Launch }).threads
    limit := ({
      tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2]
      maxTotal := spec.maxThreads
      grid := (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups")
      static := spec.staticTg
      dynamic := spec.dynamicTg
      tgLimit := spec.tgLimit : HazardRules.Launch }).limit
  }, ?_, rfl, rfl⟩
  simp

/-- Extract launch-limit violations across all dispatch operations in a `ParsedTrace`. -/
def extractLaunchViolations (trace : ParsedTrace) (tgWorks : Nat := HazardRules.tgWorks) :
    List LaunchViolation :=
  trace.ops.flatMap fun op =>
    if op.kind != "dispatch" then []
    else
      match op.tpt with
      | none =>
        match op.dynamicTg with
        | none => []
        | some _ =>
          checkLaunchLimits {
            kernel := op.kernel, seq := op.seq.getD 0, opN := op.n,
            tpt := (1, 1, 1), maxThreads := op.maxThreads,
            grid := op.grid.getD (1, 1, 1), dispatchKind := op.dispatchKind,
            staticTg := op.staticTg, dynamicTg := op.dynamicTg, tgLimit := tgWorks
          }
      | some tpt =>
        checkLaunchLimits {
          kernel := op.kernel, seq := op.seq.getD 0, opN := op.n,
          tpt, maxThreads := op.maxThreads,
          grid := op.grid.getD (1, 1, 1), dispatchKind := op.dispatchKind,
          staticTg := op.staticTg, dynamicTg := op.dynamicTg, tgLimit := tgWorks
        }

/-- Serialize `LaunchViolation` to JSON. -/
def launchViolationToJson (v : LaunchViolation) : Json :=
  Json.mkObj [
    ("kind", .str "launch-limit"),
    ("rule", .str v.rule),
    ("what", .str v.what),
    ("tier", .str (tierStr v.tier)),
    ("kernel", .str v.kernel),
    ("seq", .num v.seq),
    ("op_n", .num v.opN),
    ("observed", .num v.observed),
    ("limit", .num v.limit),
    ("api_limit", jOptNatToJson v.apiLimit)
  ]

/-! ## 5. Recording-Level Hazard Assumptions Summary (`assumptions`) -/

/-- Canonical hardware assumption constants (mirrors `airlean/hazard/assumptions.py`). -/
def hardwareAssumptionConstantsJson : Json :=
  Json.mkObj [
    ("SIMD_WIDTH", .num 32),
    ("MAX_THREADS_PER_THREADGROUP", .num HazardRules.maxThreads),
    ("TG_MEMORY_API_LIMIT", .num HazardRules.tgApi),
    ("TG_MEMORY_WORKS", .num HazardRules.tgWorks),
    ("UDIV_CONST_WRONG_FROM", .num 4294967168),
    ("GRID_AXIS_WRAP", .num gridAxisWrap)
  ]

/-- Look up a validated hardware profile from `AIRLean.Verdict.testedProfiles`. -/
def lookupHwProfile (gpuFamily macos macosBuild gpu : String) :
    Option AIRLean.Verdict.HardwareProfile :=
  let fam := AIRLean.Verdict.normFamily gpuFamily
  let os := AIRLean.Verdict.normMacos macos
  let bld := AIRLean.Verdict.normBuild macosBuild
  let chp := AIRLean.Verdict.normChip gpu
  AIRLean.Verdict.testedProfiles.find? fun p =>
    (bld.isEmpty || p.osBuild.toUpper == bld) &&
    (fam.isEmpty || p.family == fam) &&
    (os.isEmpty || p.macos == os) &&
    (chp.isEmpty || p.chip == chp)

/-- Recording-level hazard & hardware assumption summary. -/
structure HazardAssumptionsSummary where
  profileId : Option String
  simdWidth : Nat
  maxThreads : Nat
  tgMemoryApiLimit : Nat
  tgMemoryWorks : Nat
  gridAxisWrap : Nat
  hasMtl4 : Bool
  hasGuardEfault : Bool
  hasOpaquePasses : Bool
  hasHostAccesses : Bool
  hasGpuErrors : Bool
  hasUntrackedBuffers : Bool
  hasAliasableHeaps : Bool
  opCount : Nat
  cbCount : Nat
  bufferCount : Nat
  triggeredAssumptions : List (String × String)
  deriving Repr, DecidableEq

/-- Build a recording-level hazard assumption summary from `trace` and optional host profile hints. -/
def buildHazardAssumptions (trace : ParsedTrace)
    (gpuFamily macos macosBuild gpu : String := "") : HazardAssumptionsSummary :=
  let prof? :=
    if gpuFamily.isEmpty && macos.isEmpty && macosBuild.isEmpty && gpu.isEmpty then none
    else lookupHwProfile gpuFamily macos macosBuild gpu
  let tgWorks := match prof? with
    | some p =>
      if p.verifiedRules.contains "launch-tg-memory" && p.tgMemoryWorks > 0 then p.tgMemoryWorks.toNat
      else HazardRules.tgWorks
    | none => HazardRules.tgWorks
  let hasGuardEfault := !trace.guardEfaults.isEmpty
  let hasOpaque := !trace.opaquePasses.isEmpty
  let hasHost := !trace.hostAccesses.isEmpty
  let hasGpuErr := trace.cbs.any (·.status == some 5)
  let hasUntr := trace.buffers.any (·.untracked)
  let hasAlias := trace.buffers.any (·.aliasable)
  let triggered : List (String × String) :=
    [("A-CMD", if trace.mtl4 || hasOpaque then "unknown" else "triggered"),
     ("A-LAUNCH-LIMITS", "triggered"),
     ("A-MEASURED", if prof?.isSome then "triggered" else "unknown")] ++
    (if hasHost then [("A-OBS", if hasGuardEfault then "violated" else "triggered")] else []) ++
    (if hasGpuErr then [("A-GPU-OBSERVATION", "triggered")] else [])
  { profileId := prof?.map (·.id)
    simdWidth := 32
    maxThreads := HazardRules.maxThreads
    tgMemoryApiLimit := HazardRules.tgApi
    tgMemoryWorks := tgWorks
    gridAxisWrap := gridAxisWrap
    hasMtl4 := trace.mtl4
    hasGuardEfault := hasGuardEfault
    hasOpaquePasses := hasOpaque
    hasHostAccesses := hasHost
    hasGpuErrors := hasGpuErr
    hasUntrackedBuffers := hasUntr
    hasAliasableHeaps := hasAlias
    opCount := trace.ops.length
    cbCount := trace.cbs.length
    bufferCount := trace.buffers.length
    triggeredAssumptions := triggered }

/-- Serialize `HazardAssumptionsSummary` to JSON. -/
def hazardAssumptionsToJson (s : HazardAssumptionsSummary) : Json :=
  Json.mkObj [
    ("profile_id", jOptStrToJson s.profileId),
    ("simd_width", .num s.simdWidth),
    ("max_threads_per_threadgroup", .num s.maxThreads),
    ("tg_memory_api_limit", .num s.tgMemoryApiLimit),
    ("tg_memory_works", .num s.tgMemoryWorks),
    ("grid_axis_wrap", .num s.gridAxisWrap),
    ("has_mtl4", .bool s.hasMtl4),
    ("has_guard_efault", .bool s.hasGuardEfault),
    ("has_opaque_passes", .bool s.hasOpaquePasses),
    ("has_host_accesses", .bool s.hasHostAccesses),
    ("has_gpu_errors", .bool s.hasGpuErrors),
    ("has_untracked_buffers", .bool s.hasUntrackedBuffers),
    ("has_aliasable_heaps", .bool s.hasAliasableHeaps),
    ("op_count", .num s.opCount),
    ("cb_count", .num s.cbCount),
    ("buffer_count", .num s.bufferCount),
    ("triggered_assumptions", .arr (s.triggeredAssumptions.map fun (id, st) =>
      Json.mkObj [("id", .str id), ("state", .str st)]).toArray),
    ("known_assumption_ids_count", .num AIRLean.Verdict.Assumptions.registry.length)
  ]

end AIRLean.Hazard.TraceExtract
