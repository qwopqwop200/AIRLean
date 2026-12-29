import AIRLean.JsonUtil
import AIRLean.Hazard.IvsDefs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.RemanenceDefs
import AIRLean.Hazard.FrameRing
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.RenderPassCheckDefs
import AIRLean.Hazard.RaytraceCheckDefs
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Py

/-!
# Pure-Lean JSONL Hazard Trace Extractor & Summary Builder

Parses `.events.jsonl` traces natively in Lean 4 and extracts:
1. Multi-hop remanence / indirect-arg obligations (`extractRemanence`)
2. Frame-epoch & ring-slot reuse obligations (`extractFrameRing`)
3. Host `MTLCommandBufferStatusError` classification & attribution (`extractGpuErrors`)
4. Launch grid/threadgroup/tgmem limit violations (`extractLaunchViolations`)
5. Recording-level hardware/hazard assumption summaries (`buildHazardAssumptions`)
-/

namespace AIRLean.Hazard.TraceExtract

open Lean AIRLean.JsonUtil AIRLean.Hazard.Ivs AIRLean.HeapAlias AIRLean.Hazard.Remanence
open AIRLean.Hazard.FrameRing AIRLean.HazardRules
open AIRLean.Hazard.RenderPassCheck
open AIRLean.Hazard.RaytraceCheck
open AIRLean.Verdict (truthy)

/-! ## Interval & JSON helpers -/

def ivsFromRuns (runs : List Iv) : Ivs := runs.foldl (fun acc iv => Ivs.insert acc iv.1 iv.2) Ivs.empty
def ivsByteCount (xs : Ivs) : Nat := xs.foldl (fun acc iv => acc + (iv.2 - iv.1)) 0

def tierStr : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

private def jTruthy (j : Json) (k : String) (d : Bool := false) : Bool :=
  match jGet j k with | .null => d | v => truthy v

private def jArrMap {α : Type} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray
private def jIvsToJson (xs : Ivs) : Json := jArrMap (fun (lo, hi) => Json.arr #[.num lo, .num hi]) xs

private def parseIvJson : Json → Option Iv
  | .arr #[a, b] => do pure (← asNat? a, ← asNat? b)
  | j@(.obj _) => do pure (← jNat? j "lo", ← jNat? j "hi")
  | _ => none

private def parseIvsJson (j : Json) : Ivs := ivsFromRuns ((asArr? j).getD [] |>.filterMap parseIvJson)

private def parseDim3 (j : Json) (d : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match asNatList j with
  | [x] => (x, 1, 1) | [x, y] => (x, y, 1) | x :: y :: z :: _ => (x, y, z) | [] => d

private def upsertBy {α : Type} (key : α → Nat) (k : Nat) (f : Option α → α) : List α → List α
  | [] => [f none]
  | x :: xs => if key x == k then f (some x) :: xs else x :: upsertBy key k f xs

private def nz (a b : Nat) : Nat := if a != 0 then a else b

/-! ## Parsed trace representation -/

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

def BufferInfo.toBufRange (b : BufferInfo) : BufRange :=
  { uid := b.uid, heapUid := b.heapUid, heapType := b.heapType, addr := b.gpuAddr,
    heapOff := b.heapOffset, len := b.len, aliasable := b.aliasable, untracked := b.untracked }

def bufRangeToJson (r : BufRange) : Json :=
  Json.mkObj [("uid", .num r.uid), ("heap_uid", .num r.heapUid), ("heap_type", .num r.heapType),
    ("addr", .num r.addr), ("heap_off", .num r.heapOff), ("len", .num r.len),
    ("aliasable", .bool r.aliasable), ("untracked", .bool r.untracked)]

structure EncoderErrorInfo where
  state : Nat
  label : String := ""
  signposts : List String := []
  deriving Repr, DecidableEq, Inhabited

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

structure EventSyncRec where
  n : Nat
  cb : Option Nat
  event : Nat
  value : Nat
  deriving Repr, DecidableEq, Inhabited

structure HostAccessRec where
  n : Nat
  uid : Nat
  off : Nat
  write : Bool
  tid : Option Nat := none
  cbs : List (Nat × Option Nat) := []
  deriving Repr, DecidableEq, Inhabited

structure QBarrier where
  cb : Nat
  enc : Nat
  n : Nat
  isProducer : Bool
  after : Nat
  before : Nat
  vis : Nat
  deriving Repr, DecidableEq, Inhabited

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
  renderPasses : List RenderPassInfo := []
  renderFenceUpds : List (Nat × Nat × Nat × Nat) := []
  renderFenceWaits : List (Nat × Nat × Nat × Nat) := []
  accelOps : List AccelOpInfo := []
  ifts : List IftInfo := []
  iftAccs : List IftAccessInfo := []
  rtDispatchReads : List RtDispatchRead := []
  rtBarriers : List (Nat × Nat × Nat × Bool × Bool) := []
  qBarriers : List QBarrier := []
  mtl4 : Bool := false
  eventCount : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def ParsedTrace.empty : ParsedTrace := {}

/-! ## JSONL Trace Parser -/

private def upsertBuffer (bs : List BufferInfo) (b : BufferInfo) : List BufferInfo :=
  upsertBy (·.uid) b.uid (fun
    | none => b
    | some cur =>
      { uid := b.uid, n := nz b.n cur.n, heapUid := nz b.heapUid cur.heapUid,
        heapType := nz b.heapType cur.heapType, gpuAddr := nz b.gpuAddr cur.gpuAddr,
        heapOffset := nz b.heapOffset cur.heapOffset, len := nz b.len cur.len,
        aliasable := cur.aliasable || b.aliasable, untracked := b.untracked,
        uninit := cur.uninit || b.uninit, tex := cur.tex || b.tex }) bs

private def markAliasable (bs : List BufferInfo) (uid heapUid n : Nat) : List BufferInfo :=
  upsertBy (·.uid) uid (fun
    | none => { uid, n, heapUid, aliasable := true }
    | some cur => { cur with aliasable := true, heapUid := nz cur.heapUid heapUid }) bs

private def parsePairUidBid : Json → Option (Nat × String)
  | .arr #[bidJ, uidJ] => do
    let uid ← asNat? uidJ
    if uid == 0 then none
    else some (uid, match bidJ with | .str s => s | .num n => toString n | _ => "")
  | _ => none

private def parseEncoderInfoList (j : Json) : List EncoderErrorInfo :=
  (asArr? j).getD [] |>.filterMap fun item =>
    (jNat? item "state").map fun st =>
      { state := st, label := jStr item "label", signposts := jStrList item "signposts" }

private def parseTgMemSum : Json → Option Nat
  | j@(.num _) => asNat? j
  | .obj o => some (o.toList.foldl (fun acc (_, v) => acc + (asNat? v).getD 0) 0)
  | _ => none

private def parseNatArrayField (j : Json) (ks : List String) : List Nat :=
  match jFirst? j ks with
  | some v => asNatList v
  | none => []

private def jNatFirst? (j : Json) (ks : List String) : Option Nat :=
  (jFirst? j ks).bind asNat?

private def parseAttachmentJson (j : Json) : Option AttachmentInfo :=
  (jNat? j "uid").map fun uid =>
    { uid
      slot := jStr j "slot"
      loadAction := (jNatFirst? j ["load_action", "loadAction"]).getD 0
      storeAction := (jNatFirst? j ["store_action", "storeAction"]).getD 0
      storageMode := (jNatFirst? j ["storage_mode", "storageMode"]).getD 0
      resolveUid := (jNatFirst? j ["resolve_uid", "resolveUid"]).getD 0
      sampleCount := (jNatFirst? j ["sample_count", "sampleCount"]).getD 1
      level := (jNat? j "level").getD 0
      slice := (jNat? j "slice").getD 0 }

private def mergeAttachmentJson (cur : AttachmentInfo) (j : Json) : AttachmentInfo :=
  { uid := (jNat? j "uid").getD cur.uid
    slot := match jStr? j "slot" with | some s => if s.isEmpty then cur.slot else s | none => cur.slot
    loadAction := (jNatFirst? j ["load_action", "loadAction"]).getD cur.loadAction
    storeAction := (jNatFirst? j ["store_action", "storeAction"]).getD cur.storeAction
    storageMode := (jNatFirst? j ["storage_mode", "storageMode"]).getD cur.storageMode
    resolveUid := (jNatFirst? j ["resolve_uid", "resolveUid"]).getD cur.resolveUid
    sampleCount := (jNatFirst? j ["sample_count", "sampleCount"]).getD cur.sampleCount
    level := (jNat? j "level").getD cur.level
    slice := (jNat? j "slice").getD cur.slice }

private def parseReadTexRefJson (j : Json) : Option ReadTexRef :=
  (jNat? j "uid").map fun uid =>
    { uid
      levelLo := jNat j "level_lo" (jNat j "levelLo" 0)
      levelHi := jNat j "level_hi" (jNat j "levelHi" 1)
      sliceLo := jNat j "slice_lo" (jNat j "sliceLo" 0)
      sliceHi := jNat j "slice_hi" (jNat j "sliceHi" 1) }

private def mtlStageVertex : Nat := 1 <<< 0
private def mtlStageFragment : Nat := 1 <<< 1
private def mtlStageTile : Nat := 1 <<< 2
private def mtlStageObject : Nat := 1 <<< 3
private def mtlStageMesh : Nat := 1 <<< 4
private def mtlStageDispatch : Nat := 1 <<< 27
private def mtlStageBlit : Nat := 1 <<< 28
private def mtlStageAccel : Nat := 1 <<< 29

private def mtlStageRenderMask : Nat :=
  mtlStageVertex ||| mtlStageFragment ||| mtlStageTile ||| mtlStageObject ||| mtlStageMesh

private def mtl4VisOk (vis : Nat) : Bool := (vis &&& 3) != 0

private def mtl4BarrierRenderToCompute (after before vis : Nat) : Bool :=
  mtl4VisOk vis && (after &&& mtlStageRenderMask != 0) && (before &&& mtlStageDispatch != 0)

private def mtl4BarrierAccelToAccel (after before vis : Nat) : Bool :=
  mtl4VisOk vis && (after &&& mtlStageAccel != 0) && (before &&& mtlStageAccel != 0)

private def mtl4BarrierAccelToUse (after before vis : Nat) : Bool :=
  mtl4VisOk vis && (after &&& mtlStageAccel != 0) &&
  (before &&& (mtlStageDispatch ||| mtlStageRenderMask) != 0)

private def upsertAttachmentJson (cur : List AttachmentInfo) (j : Json) : List AttachmentInfo :=
  let slot := jStr j "slot"
  if slot.isEmpty then
    match parseAttachmentJson j with
    | some att => cur ++ [att]
    | none => cur
  else
    let rec go : List AttachmentInfo → List AttachmentInfo
      | [] =>
        match parseAttachmentJson j with
        | some att => [att]
        | none => []
      | a :: rest =>
        if a.slot == slot then mergeAttachmentJson a j :: rest
        else a :: go rest
    go cur

private def upsertRenderPass (ps : List RenderPassInfo) (cb enc n : Nat)
    (f : RenderPassInfo → RenderPassInfo) : List RenderPassInfo :=
  match ps with
  | [] => [f { cb, enc, n }]
  | p :: rest =>
    if p.cb == cb && p.enc == enc then f p :: rest
    else p :: upsertRenderPass rest cb enc n f

private def upsertIft (ifts : List IftInfo) (info : IftInfo) : List IftInfo :=
  upsertBy (·.uid) info.uid (fun
    | none => info
    | some cur =>
      { uid := info.uid
        capacity := if info.capacity > 0 then info.capacity else cur.capacity
        setSlots := cur.setSlots ++ info.setSlots }) ifts

private def recordIftSlot (ifts : List IftInfo) (uid slot : Nat) : List IftInfo :=
  ifts.map fun info =>
    if info.uid == uid then
      if info.setSlots.contains slot then info else { info with setSlots := info.setSlots ++ [slot] }
    else info

/-- Ingest one parsed JSON event object into `ParsedTrace`. -/
def ingestEvent (t : ParsedTrace) (e : Json) : ParsedTrace :=
  let n := jNat e "n" t.eventCount
  let pid := jNat e "pid" t.pid
  let epoch := jNat e "epoch" t.epoch
  let t := { t with pid := if t.eventCount == 0 then pid else t.pid,
                    epoch := if t.eventCount == 0 then epoch else t.epoch,
                    eventCount := t.eventCount + 1 }
  let ev := jStr e "ev"
  let updCb (f : Option CbInfo → CbInfo) : ParsedTrace :=
    match jNat? e "cb" with
    | some cbId => { t with cbs := upsertBy (·.cb) cbId f t.cbs }
    | none => t
  let updCbCur (f : CbInfo → CbInfo) : ParsedTrace :=
    match jNat? e "cb" with
    | some cbId => { t with cbs := upsertBy (·.cb) cbId (fun prev => f (prev.getD { cb := cbId, n })) t.cbs }
    | none => t
  match ev with
  | "cb" => updCb fun _ =>
      { cb := jNat e "cb", q := jNat e "q", n, unretained := jTruthy e "unretained", mtl4 := jTruthy e "mtl4" }
  | "enc" =>
    let cbId := jNat e "cb"
    let cbs := if t.cbs.any (·.cb == cbId) then t.cbs else t.cbs ++ [{ cb := cbId, n, mtl4 := jTruthy e "mtl4" }]
    { t with cbs }
  | "buffer" =>
    match jNat? e "uid" with
    | some uid =>
      { t with buffers := upsertBuffer t.buffers {
          uid, n, heapUid := jNat e "heap_uid", heapType := jNat e "heap_type",
          gpuAddr := jNat e "gpu_addr", heapOffset := jNat e "heap_offset",
          len := jNat e "len" (jNat e "length"), aliasable := jTruthy e "aliasable",
          untracked := jStr e "hazard" == "untracked", uninit := jTruthy e "uninit",
          tex := jTruthy e "tex" } }
    | none => t
  | "aliasable" =>
    match jNat? e "uid" with
    | some uid => { t with buffers := markAliasable t.buffers uid (jNat e "heap_uid") n }
    | none => t
  | "dispatch" =>
    let pso := jGet e "pso"
    let dynamicTg := match jGet e "dynamic_tg" with
      | .null => parseTgMemSum (jGet e "threadgroup_memory") | v => asNat? v
    let cbId := jNat e "cb"
    let encId := jNat e "enc"
    let seq? := jNat? e "seq"
    let kern := jStr e "kernel"
    let op : TraceOp := {
      n, pid, enc := encId, cb := cbId, kind := "dispatch",
      seq := seq?, kernel := kern,
      bufs := (jArr e "bufs").filterMap parsePairUidBid,
      maxThreads := jNat pso "max_threads" (jNat e "max_threads"),
      staticTg := jNat pso "static_tg" (jNat e "static_tg"), dynamicTg,
      tpt := (jFirst? e ["threads_per_threadgroup", "threadgroup", "tpt"]).map (parseDim3 · (1, 1, 1)),
      grid := (jFirst? e ["grid"]).map (parseDim3 · (1, 1, 1)),
      dispatchKind := jStr e "dispatch_kind" "threads", icbCall := jNat? e "icb_call" }
    let accelUids := parseNatArrayField e ["accel_uids", "accels"]
    let untrackedAccelUids := parseNatArrayField e ["untracked_accel_uids", "untracked_uids"]
    let rtReads' :=
      if accelUids.isEmpty then t.rtDispatchReads
      else t.rtDispatchReads ++ [{
        n, cb := cbId, enc := encId, seq := seq?, kernel := kern,
        accelUids, untrackedUids := untrackedAccelUids }]
    { t with ops := t.ops ++ [op], rtDispatchReads := rtReads' }
  | "render_pass" =>
    let cbId := jNat e "cb"
    let encId := jNat e "enc"
    let rawAtts := jArr e "attachments"
    { t with renderPasses := upsertRenderPass t.renderPasses cbId encId n fun cur =>
        { cur with attachments := rawAtts.foldl upsertAttachmentJson cur.attachments } }
  | "render_draw" =>
    let cbId := jNat e "cb"
    let encId := jNat e "enc"
    let readRanges := match jFirst? e ["read_tex_ranges", "readTexRanges"] with
      | some v => ((asArr? v).getD []).filterMap parseReadTexRefJson
      | none => []
    let colorMask := match jFirst? e ["color_write_mask", "colorWriteMask"] with
      | some v => (asNat? v).getD 0xFF
      | none => 0xFF
    let draw : RenderDrawInfo := {
      n, seq := jNat? e "seq", kernel := jStr e "kernel",
      readTexs := parseNatArrayField e ["read_texs", "readTexs", "textures_read"],
      writeTexs := parseNatArrayField e ["write_texs", "writeTexs", "textures_written"],
      bufs := parseNatArrayField e ["bufs", "buffers"],
      readTexRanges := readRanges,
      colorWriteMask := colorMask }
    { t with renderPasses := upsertRenderPass t.renderPasses cbId encId n fun cur =>
        { cur with draws := cur.draws ++ [draw] } }
  | "render_barrier" =>
    let cbId := jNat e "cb"
    let encId := jNat e "enc"
    let scopeBits := jNat e "scope" 0
    let scopeBufs := jTruthy e "scope_buffers" || jTruthy e "scopeBuffers" || (scopeBits &&& 1 != 0)
    let scopeTexs := jTruthy e "scope_textures" || jTruthy e "scopeTextures" || (scopeBits &&& 2 != 0)
    let scopeRts := jTruthy e "scope_render_targets" || jTruthy e "scopeRenderTargets" || (scopeBits &&& 4 != 0)
    let br : RenderBarrierInfo := {
      n, scopeRenderTargets := scopeRts, scopeTextures := scopeTexs, scopeBuffers := scopeBufs,
      res := parseNatArrayField e ["res", "resources"] }
    { t with
        renderPasses := upsertRenderPass t.renderPasses cbId encId n fun cur =>
          { cur with barriers := cur.barriers ++ [br] },
        rtBarriers := t.rtBarriers ++ [(cbId, encId, n, scopeBufs, scopeBufs)] }
  | "barrier" =>
    let (covAccelAccel, covAccelUse) := match jNat? e "scope" with
      | some sc =>
        let ok := (sc &&& 1) != 0
        (ok, ok)
      | none =>
        if (jGet? e "after").isSome || (jGet? e "before").isSome || (jGet? e "vis").isSome then
          let after := jNat e "after" 0
          let before := jNat e "before" 0
          let vis := jNat e "vis" 0
          (mtl4BarrierAccelToAccel after before vis, mtl4BarrierAccelToUse after before vis)
        else if (jGet? e "scope_buffers").isSome || (jGet? e "scopeBuffers").isSome then
          let ok := jTruthy e "scope_buffers" || jTruthy e "scopeBuffers"
          (ok, ok)
        else (true, true)
    { t with rtBarriers := t.rtBarriers ++ [(jNat e "cb", jNat e "enc", n, covAccelAccel, covAccelUse)] }
  | "q_barrier" =>
    let cbId := jNat e "cb"
    let encId := jNat e "enc"
    let isProducer := jStr e "kind" == "producer"
    let qb : QBarrier := {
      cb := cbId, enc := encId, n, isProducer,
      after := jNat e "after" 0, before := jNat e "before" 0, vis := jNat e "vis" 0
    }
    { t with qBarriers := t.qBarriers ++ [qb] }
  | "fence_upd" | "fence_update" =>
    { t with renderFenceUpds := t.renderFenceUpds ++ [(jNat e "cb", jNat e "enc", jNat e "fence", n)] }
  | "fence_wait" =>
    { t with renderFenceWaits := t.renderFenceWaits ++ [(jNat e "cb", jNat e "enc", jNat e "fence", n)] }
  | "accel_op" =>
    let legacyUntracked := jTruthy e "untracked" || jStr e "hazard" == "untracked"
    let accelUntracked := match jFirst? e ["accel_untracked", "accelUntracked"] with
      | some v => truthy v
      | none => legacyUntracked
    let scratchUntracked := match jFirst? e ["scratch_untracked", "scratchUntracked"] with
      | some v => truthy v
      | none => legacyUntracked
    let aop : AccelOpInfo := {
      n, cb := jNat e "cb", enc := jNat e "enc", op := jStr e "op" "build",
      accelUid := jNat e "accel_uid" (jNat e "accelUid" (jNat e "uid")),
      srcUid := jNat e "src_uid" (jNat e "srcUid"),
      scratchUid := jNat e "scratch_uid" (jNat e "scratchUid"),
      scratchOff := jNat e "scratch_off" (jNat e "scratchOff"),
      scratchLen := jNat e "scratch_len" (jNat e "scratchLen"),
      refUids := parseNatArrayField e ["ref_uids", "refUids", "refs"],
      accelUntracked, scratchUntracked }
    { t with accelOps := t.accelOps ++ [aop] }
  | "ift_create" =>
    match jNat? e "uid" <|> jNat? e "ift_uid" with
    | some uid =>
      let info : IftInfo := {
        uid, capacity := jNat e "capacity" (jNat e "max_count" (jNat e "size")),
        setSlots := parseNatArrayField e ["set_slots", "setSlots"] }
      { t with ifts := upsertIft t.ifts info }
    | none => t
  | "ift_set" =>
    let uid := jNat e "ift_uid" (jNat e "iftUid" (jNat e "uid"))
    let slot := jNat e "slot" (jNat e "index")
    let acc : IftAccessInfo := {
      n, cb := jNat e "cb", enc := jNat e "enc", seq := jNat? e "seq",
      kernel := jStr e "kernel", iftUid := uid, slot }
    { t with iftAccs := t.iftAccs ++ [acc], ifts := recordIftSlot t.ifts uid slot }
  | "blit" | "indirect_read" =>
    let isBlit := ev == "blit"
    let sz := jNat e "size"
    let srcOff := jNat e "src_off"; let srcPair := parsePairUidBid (jGet e "src")
    let dstOff := jNat e "dst_off"; let dstPair := if isBlit then parsePairUidBid (jGet e "dst") else none
    let mkRange (off : Nat) (p : Option (Nat × String)) :=
      match p with | some (uid, _) => [(uid, [(off, off + sz)])] | none => []
    let op : TraceOp := {
      n, pid, enc := jNat e "enc", cb := jNat e "cb",
      kind := jStr e "op" (if isBlit then "copy" else "indirect_args"),
      bufs := dstPair.toList ++ srcPair.toList, reads := mkRange srcOff srcPair, writes := mkRange dstOff dstPair }
    { t with ops := t.ops ++ [op] }
  | "signal" | "wait" =>
    let rec_ : EventSyncRec := { n, cb := jNat? e "cb", event := jNat e "event", value := jNat e "value" }
    if ev == "signal" then { t with signals := t.signals ++ [rec_] } else { t with waits := t.waits ++ [rec_] }
  | "commit" =>
    let qOpt := jNat? e "q"
    updCbCur fun cur =>
      let q' := match qOpt with | some qv => if cur.q == 0 && qv != 0 then qv else cur.q | none => cur.q
      { cur with commit := cur.commit.orElse (fun _ => some n), q := q' }
  | "enqueue" => updCbCur fun cur => { cur with enqueue := cur.enqueue.orElse (fun _ => some n) }
  | "complete" | "host_wait" =>
    let isComplete := ev == "complete"
    let stOpt := jNat? e "status"; let errStr := jStr e "error"; let domStr := jStr e "domain"
    let codeOpt := jNat? e "code"; let encInfo := parseEncoderInfoList (jGet e "encoder_info")
    updCbCur fun cur =>
      let cur := if cur.status.isNone || stOpt == some 5 then
        { cur with status := stOpt, error := if errStr.isEmpty then cur.error else errStr,
                   domain := if domStr.isEmpty then cur.domain else domStr,
                   code := if codeOpt.isSome then codeOpt else cur.code,
                   encoderInfo := if encInfo.isEmpty then cur.encoderInfo else encInfo }
      else cur
      if isComplete then { cur with complete := cur.complete.orElse (fun _ => some n) }
      else { cur with host := cur.host.orElse (fun _ => some n) }
  | "host_access" =>
    match jNat? e "uid", jNat? e "off" with
    | some uid, some off =>
      let cbs := (jArr e "cbs").filterMap fun
        | .arr #[cbJ, stJ] => (asNat? cbJ).map (·, asNat? stJ) | _ => none
      { t with hostAccesses := t.hostAccesses ++ [{ n, uid, off, write := jTruthy e "write", tid := jNat? e "tid", cbs }] }
    | _, _ => t
  | "guard_efault" => { t with guardEfaults := t.guardEfaults ++ [n] }
  | "mtl4" => { t with mtl4 := true }
  | "opaque_pass" => { t with opaquePasses := t.opaquePasses ++ [(n, jNat e "cb", jStr e "kind" "unknown")] }
  | "frame_slot" =>
    { t with frameSlots := t.frameSlots ++ [{
        frameIdx := jNat e "frame_idx", ringSize := jNat e "ring_size",
        cbId := jNat e "cb_id" (jNat e "cb"), bufUid := jNat e "buf_uid" (jNat e "uid"),
        presentEpoch := jNat e "present_epoch", gpuReadIvs := parseIvsJson (jGet e "gpu_read_ivs"),
        cpuWriteIvs := parseIvsJson (jGet e "cpu_write_ivs"), isCpuWrite := jTruthy e "is_cpu_write" }] }
  | _ => t

def parseTraceEvents (events : List Json) : ParsedTrace :=
  let sorted := events.zipIdx.mergeSort fun (e1, i1) (e2, i2) =>
    let n1 := jNat e1 "n" i1; let n2 := jNat e2 "n" i2
    n1 < n2 || (n1 == n2 && i1 ≤ i2)
  sorted.foldl (fun acc (e, _) => ingestEvent acc e) ParsedTrace.empty

def parseTraceJsonl (jsonl : String) : Except String ParsedTrace := do
  let lines := (jsonl.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let evs ← lines.zipIdx.mapM fun (line, idx) =>
    match AIRLean.Verdict.JsonLax.parse line with
    | .ok j => .ok j
    | .error err => .error s!"jsonl line {idx + 1}: {err}"
  pure (parseTraceEvents evs)

/-! ## 1. Multi-hop Remanence & Indirect-Args Chain Extractor -/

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

def hopStepToJson : HopStep → Json
  | .allocUninit opN uid len => Json.mkObj [("kind", .str "alloc_uninit"), ("op_n", .num opN), ("uid", .num uid), ("len", .num len)]
  | .dispatchWrite opN uid written => Json.mkObj [("kind", .str "dispatch_write"), ("op_n", .num opN), ("uid", .num uid), ("written", jIvsToJson written)]
  | .blitFill opN uid lo hi => Json.mkObj [("kind", .str "blit_fill"), ("op_n", .num opN), ("uid", .num uid), ("lo", .num lo), ("hi", .num hi)]
  | .blitCopy opN srcUid dstUid srcOff dstOff size => Json.mkObj [("kind", .str "blit_copy"), ("op_n", .num opN),
      ("src_uid", .num srcUid), ("dst_uid", .num dstUid), ("src_off", .num srcOff), ("dst_off", .num dstOff), ("size", .num size)]
  | .heapAlias opN rPrior rNew => Json.mkObj [("kind", .str "heap_alias"), ("op_n", .num opN), ("prior", bufRangeToJson rPrior), ("new", bufRangeToJson rNew)]

def remanenceObligationToJson (ob : RemanenceObligation) : Json :=
  Json.mkObj [("kind", .str ob.kind), ("tier", .str (tierStr ob.tier)), ("consumer_op_n", .num ob.consumerOpN),
    ("consumer_uid", .num ob.consumerUid), ("consumed", jIvsToJson ob.consumedRanges),
    ("remaining_dirty", jIvsToJson ob.remainingDirty), ("dirty_bytes", .num (ivsByteCount ob.remainingDirty)),
    ("exact_chain", .bool ob.exactChain), ("proven_origin", .bool ob.provenOrigin),
    ("indirect_size", jOptNat ob.indirectSize), ("chain", jArrMap hopStepToJson ob.chain)]

private def lookupBoolMap (m : List (Nat × Bool)) (k : Nat) (d : Bool) : Bool := (m.lookup k).getD d
private def setBoolMap (m : List (Nat × Bool)) (k : Nat) (v : Bool) : List (Nat × Bool) := (k, v) :: m.filter (·.1 != k)
private def lookupOpMap (m : List (Nat × List (Nat × List Iv))) (opN : Nat) : List (Nat × List Iv) := (m.lookup opN).getD []

private structure RemState where
  dirty : RemMap := []
  proven : List (Nat × Bool) := []
  exact : List (Nat × Bool) := []
  hops : List HopStep := []
  obs : List RemanenceObligation := []

private def propagateFlags (st : RemState) (uid : Nat) (provVal exVal : Bool) :
    List (Nat × Bool) × List (Nat × Bool) :=
  (setBoolMap st.proven uid (lookupBoolMap st.proven uid false || provVal),
   setBoolMap st.exact uid (lookupBoolMap st.exact uid true && exVal))

private def clearDirtyHop (acc : RemState) (uid : Nat) (w : Ivs) (newHops : List HopStep) : RemState :=
  { acc with dirty := setIvs acc.dirty uid (clearIvs (lookupIvs acc.dirty uid) w), hops := acc.hops ++ newHops }

private def recordRemOb (kind : String) (opN uid : Nat) (cons : Ivs) (opEx : Bool)
    (indirectSize : Option Nat) (tierFn : List HopStep → Bool → Bool → Tier) (acc : RemState) : RemState :=
  let rem := Ivs.inter (lookupIvs acc.dirty uid) cons
  if rem.isEmpty then acc
  else
    let exChain := lookupBoolMap acc.exact uid false && opEx
    let prov := lookupBoolMap acc.proven uid false
    { acc with obs := acc.obs ++ [{
        kind, consumerOpN := opN, consumerUid := uid, consumedRanges := cons, remainingDirty := rem,
        chain := acc.hops, exactChain := exChain, provenOrigin := prov, indirectSize,
        tier := tierFn acc.hops exChain prov }] }

private def seedHeapAliasesGo : List (BufferInfo × BufRange) → RemState → RemState
  | [], st => st
  | (_, rp) :: rest, st =>
    let st' := rest.foldl (fun acc (bn, rn) =>
      match aliasOverlap rp rn with
      | some ov =>
        let (proven, exact) := propagateFlags acc rn.uid ov.exact ov.exact
        { acc with dirty := setIvs acc.dirty rn.uid (Ivs.insert (lookupIvs acc.dirty rn.uid) ov.offB (ov.offB + ov.span)),
                   proven, exact, hops := acc.hops ++ [.heapAlias bn.n rp rn] }
      | none => acc) st
    seedHeapAliasesGo rest st'

private def stepRemOp (writtenByOp readByOp : List (Nat × List (Nat × List Iv)))
    (exactOps : Option (List Nat)) (st : RemState) (op : TraceOp) : RemState :=
  let opEx := (exactOps.map (·.contains op.n)).getD true
  if op.kind == "fill" then
    op.writes.foldl (fun acc (uid, runs) =>
      let w := ivsFromRuns runs
      clearDirtyHop acc uid w (w.map fun (a, b) => .blitFill op.n uid a b)) st
  else if op.kind == "copy" then
    match op.reads, op.writes with
    | (su, (slo, shi) :: _) :: _, (du, (dlo, dhi) :: _) :: _ =>
      let sz := min (shi - slo) (dhi - dlo)
      if sz > 0 then
        let copied := shiftSlice (lookupIvs st.dirty su) slo dlo sz
        let nextDirty := setIvs st.dirty du (Ivs.union (Ivs.subtract (lookupIvs st.dirty du) dlo (dlo + sz)) copied)
        let (proven, exact) := if !copied.isEmpty then
          propagateFlags st du (lookupBoolMap st.proven su false) (lookupBoolMap st.exact su true)
        else (st.proven, st.exact)
        { st with dirty := nextDirty, proven, exact, hops := st.hops ++ [.blitCopy op.n su du slo dlo sz] }
      else st
    | _, _ => st
  else if op.kind == "indirect_args" || op.kind == "icb_range" then
    op.reads.foldl (fun acc (uid, runs) =>
      runs.foldl (fun acc2 (lo, hi) =>
        let sz := hi - lo
        if validIndirectSize sz then
          recordRemOb "indirect-unwritten-read" op.n uid (Ivs.singleton lo hi) opEx (some sz)
            (fun hops ex _ => indirectUnwrittenTier [] hops uid lo sz ex) acc2
        else acc2) acc) st
  else if op.kind == "dispatch" then
    let stReads := (lookupOpMap readByOp op.n).foldl (fun acc (uid, runs) =>
      let cons := ivsFromRuns runs
      recordRemOb "remanence-chain" op.n uid cons opEx none
        (fun hops ex prov => remanenceTier [] hops uid cons ex prov) acc) st
    (lookupOpMap writtenByOp op.n).foldl (fun acc (uid, runs) =>
      let w := ivsFromRuns runs
      clearDirtyHop acc uid w [.dispatchWrite op.n uid w]) stReads
  else st

def extractRemanence (trace : ParsedTrace)
    (writtenByOp : List (Nat × List (Nat × List Iv)) := [])
    (readByOp : List (Nat × List (Nat × List Iv)) := [])
    (uninitUids : List Nat := []) (exactOps : Option (List Nat) := none) : List RemanenceObligation :=
  let sortedBufs := trace.buffers.mergeSort (·.uid ≤ ·.uid)
  let st0 : RemState := sortedBufs.foldl (fun acc b =>
    if (uninitUids.contains b.uid || b.uninit) && b.len > 0 then
      { acc with dirty := setIvs acc.dirty b.uid (Ivs.singleton 0 b.len),
                 proven := setBoolMap acc.proven b.uid true, exact := setBoolMap acc.exact b.uid true,
                 hops := acc.hops ++ [.allocUninit b.n b.uid b.len] }
    else acc) {}
  let heapPairs := (sortedBufs.filter fun b => b.heapUid > 0 && b.len > 0)
    |>.mergeSort (fun a b => a.n < b.n || (a.n == b.n && a.uid ≤ b.uid))
    |>.map (fun b => (b, b.toBufRange))
  let st1 := seedHeapAliasesGo heapPairs st0
  ((trace.ops.mergeSort (·.n ≤ ·.n)).foldl (stepRemOp writtenByOp readByOp exactOps) st1).obs

theorem extractRemanence_empty_clean
    (writtenByOp : List (Nat × List (Nat × List Iv)))
    (readByOp : List (Nat × List (Nat × List Iv)))
    (uninitUids : List Nat) (exactOps : Option (List Nat)) :
    extractRemanence ParsedTrace.empty writtenByOp readByOp uninitUids exactOps = [] := by
  simp [extractRemanence, ParsedTrace.empty, seedHeapAliasesGo]

/-! ## 2. Frame-Epoch & Ring-Slot Reuse Extractor -/

structure FrameRingObligation where
  oldUse : FrameSlotUse
  newUse : FrameSlotUse
  overlapRanges : Ivs
  byteDiffs : List CpuByteDiff
  syncEdges : List SyncEdge
  tier : Tier
  deriving Repr

def syncEdgeKindStr : SyncEdgeKind → String
  | .completionHandler => "completionHandler" | .waitUntilCompleted => "waitUntilCompleted"
  | .semaphoreSignalWait => "semaphoreSignalWait" | .sharedEvent => "sharedEvent"

def syncEdgeToJson (e : SyncEdge) : Json :=
  Json.mkObj [("src_cb", .num e.srcCb), ("dst_cb", .num e.dstCb),
    ("kind", .str (syncEdgeKindStr e.kind)), ("verified", .bool e.verified)]

def frameSlotToJson (u : FrameSlotUse) : Json :=
  Json.mkObj [("frame_idx", .num u.frameIdx), ("ring_size", .num u.ringSize), ("cb_id", .num u.cbId),
    ("buf_uid", .num u.bufUid), ("present_epoch", .num u.presentEpoch),
    ("gpu_read_ivs", jIvsToJson u.gpuReadIvs), ("cpu_write_ivs", jIvsToJson u.cpuWriteIvs),
    ("is_cpu_write", .bool u.isCpuWrite)]

def cpuByteDiffToJson (d : CpuByteDiff) : Json :=
  Json.mkObj [("byte_off", .num d.byteOff), ("cpu_pre_val", .num d.cpuPreVal.toNat),
    ("cpu_post_val", .num d.cpuPostVal.toNat), ("exact_gpu_read", .bool d.exactGpuRead)]

def frameRingObligationToJson (ob : FrameRingObligation) : Json :=
  let slot := if ob.oldUse.ringSize > 0 then ringSlot ob.oldUse.frameIdx ob.oldUse.ringSize else 0
  let hasDiff := ob.byteDiffs.any fun d => d.exactGpuRead && d.cpuPreVal != d.cpuPostVal
  Json.mkObj [("tier", .str (tierStr ob.tier)), ("slot", .num slot),
    ("overlap_ranges", jIvsToJson ob.overlapRanges), ("has_differing_byte", .bool hasDiff),
    ("old_use", frameSlotToJson ob.oldUse), ("new_use", frameSlotToJson ob.newUse),
    ("edges", jArrMap syncEdgeToJson ob.syncEdges), ("diffs", jArrMap cpuByteDiffToJson ob.byteDiffs)]

def extractSyncEdges (trace : ParsedTrace) (extraEdges : List SyncEdge := []) : List SyncEdge :=
  let cbEdges := trace.cbs.flatMap fun ca =>
    let firstDone? : Option (Nat × SyncEdgeKind) :=
      match ca.host, ca.complete with
      | some h, some c => if h ≤ c then some (h, .waitUntilCompleted) else some (c, .completionHandler)
      | some h, none => some (h, .waitUntilCompleted)
      | none, some c => some (c, .completionHandler)
      | none, none => none
    match firstDone? with
    | none => []
    | some (firstDone, kind) =>
      trace.cbs.filterMap fun cb =>
        cb.commit.bind fun cm =>
          if ca.cb != cb.cb && firstDone < cm then some { srcCb := ca.cb, dstCb := cb.cb, kind, verified := true } else none
  let evEdges := trace.signals.flatMap fun sg =>
    match sg.cb with
    | none => []
    | some cbA =>
      trace.waits.filterMap fun wt =>
        wt.cb.bind fun cbB =>
          if cbA != cbB && sg.event == wt.event && sg.value ≥ wt.value then
            some { srcCb := cbA, dstCb := cbB, kind := .sharedEvent, verified := true }
          else none
  extraEdges ++ cbEdges ++ evEdges

def computeCpuByteDiffs (pre post : ByteArray) (gpuReadRuns : List Iv)
    (cpuWriteRuns? : Option (List Iv) := none) (exactGpuRead : Bool := true)
    (maxDiffs : Nat := 64) : List CpuByteDiff :=
  let lim := min pre.size post.size
  let rIvs := ivsFromRuns gpuReadRuns
  let target := match cpuWriteRuns? with | some ws => Ivs.inter rIvs (ivsFromRuns ws) | none => rIvs
  let rec scanRange (off : Nat) : Nat → List CpuByteDiff → List CpuByteDiff
    | 0, acc => acc
    | rem + 1, acc =>
      if acc.length ≥ maxDiffs then acc
      else if h1 : off < pre.size then
        if h2 : off < post.size then
          let bPre := pre[off]; let bPost := post[off]
          scanRange (off + 1) rem (if bPre != bPost then acc ++ [{ byteOff := off, cpuPreVal := bPre, cpuPostVal := bPost, exactGpuRead }] else acc)
        else acc
      else acc
  target.foldl (fun acc (lo, hi) =>
    let endOff := min lim hi
    if acc.length ≥ maxDiffs || !(lo < endOff) then acc else scanRange lo (endOff - lo) acc) []

private def slotKey (u : FrameSlotUse) : Nat × Nat × Nat := (u.bufUid, u.ringSize, ringSlot u.frameIdx u.ringSize)
private def slotKeyLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))
private def slotUseLe (a b : FrameSlotUse) : Bool :=
  a.frameIdx < b.frameIdx || (a.frameIdx == b.frameIdx &&
    (a.presentEpoch < b.presentEpoch || (a.presentEpoch == b.presentEpoch && a.cbId ≤ b.cbId)))

private def collectGroupKeys (slots : List FrameSlotUse) : List (Nat × Nat × Nat) :=
  (slots.foldl (fun acc u => let k := slotKey u; if acc.contains k then acc else k :: acc) []).mergeSort slotKeyLe

private def extractGroupPairs (edges : List SyncEdge) (diffsByKey : List ((Nat × Nat) × List CpuByteDiff)) :
    List FrameSlotUse → List FrameRingObligation
  | [] => []
  | oldU :: rest =>
    let here := rest.filterMap fun newU =>
      if oldU.frameIdx < newU.frameIdx && oldU.cbId != newU.cbId && newU.isCpuWrite then
        let ov := Ivs.inter oldU.gpuReadIvs newU.cpuWriteIvs
        if ov.isEmpty || orderedBeforeB edges oldU.cbId newU.cbId then none
        else
          let diffs := (diffsByKey.lookup (newU.cbId, newU.bufUid)).getD []
          some { oldUse := oldU, newUse := newU, overlapRanges := ov, byteDiffs := diffs,
                 syncEdges := edges, tier := frameRingTier edges oldU newU diffs }
      else none
    here ++ extractGroupPairs edges diffsByKey rest

def extractFrameRing (trace : ParsedTrace) (slots : List FrameSlotUse)
    (extraEdges : List SyncEdge := []) (diffsByKey : List ((Nat × Nat) × List CpuByteDiff) := []) :
    List FrameRingObligation :=
  let edges := extractSyncEdges trace extraEdges
  let normSlots := slots.filterMap fun r =>
    if r.ringSize > 0 then some { r with gpuReadIvs := ivsFromRuns r.gpuReadIvs, cpuWriteIvs := ivsFromRuns r.cpuWriteIvs } else none
  (collectGroupKeys normSlots).flatMap fun k =>
    extractGroupPairs edges diffsByKey ((normSlots.filter (slotKey · == k)).mergeSort slotUseLe)

private theorem extractGroupPairs_eq_nil_of_same_frame (edges : List SyncEdge)
    (diffsByKey : List ((Nat × Nat) × List CpuByteDiff)) (f : Nat) :
    ∀ (grp : List FrameSlotUse), (∀ u ∈ grp, u.frameIdx = f) →
      extractGroupPairs edges diffsByKey grp = []
  | [], _ => rfl
  | oldU :: rest, hall => by
    have hOld : oldU.frameIdx = f := hall oldU List.mem_cons_self
    have hRest : ∀ u ∈ rest, u.frameIdx = f := fun u hu => hall u (List.mem_cons_of_mem _ hu)
    simp only [extractGroupPairs, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
    exact ⟨fun newU hmem => by simp [hOld, hRest newU hmem], extractGroupPairs_eq_nil_of_same_frame edges diffsByKey f rest hRest⟩

theorem extractFrameRing_single_frame_no_reuse (trace : ParsedTrace) (slots : List FrameSlotUse)
    (extraEdges : List SyncEdge) (diffsByKey : List ((Nat × Nat) × List CpuByteDiff))
    (f : Nat) (hsingle : ∀ s ∈ slots, s.frameIdx = f) :
    extractFrameRing trace slots extraEdges diffsByKey = [] := by
  unfold extractFrameRing; rw [List.flatMap_eq_nil_iff]; intro k _
  apply extractGroupPairs_eq_nil_of_same_frame _ _ f; intro u hu
  have h2 := (List.mem_filter.mp ((List.mem_mergeSort (le := slotUseLe)).mp hu)).1
  obtain ⟨s, hsMem, hsEq⟩ := List.mem_filterMap.mp h2
  split at hsEq <;> cases hsEq
  exact hsingle s hsMem

/-! ## 3. Host `MTLCommandBufferStatusError` Classification (`gpu_error`) -/

def isGpuErrorDomainOk (domain : String) : Bool :=
  domain == "MTLCommandBufferErrorDomain" || domain.isEmpty

private def gpuErrorClasses : List (Nat × String) :=
  [(0, "none"), (1, "internal"), (2, "timeout"), (3, "page fault"), (4, "access revoked"),
   (7, "not permitted"), (8, "out of memory"), (9, "invalid resource"), (10, "memoryless"),
   (11, "device removed"), (12, "stack overflow")]

def gpuErrorClass (domain : String) (code : Option Nat) : String :=
  (if isGpuErrorDomainOk domain then code.bind (fun c => gpuErrorClasses.lookup c) else none).getD "unknown class"

def isProgramErrorCode (code : Nat) : Bool := HazardRules.programCodes.contains code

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

def classifyGpuError (cb : Nat) (code : Option Nat) (domain : String) (laterOps : Nat) :
    GpuErrorClassification :=
  let domOk := isGpuErrorDomainOk domain
  let prog := domOk && code.any isProgramErrorCode
  { cb, code, domain, domainOk := domOk, programCaused := prog,
    errorClass := gpuErrorClass domain code, laterOps,
    tier := if laterOps > 0 && prog then .confirmed else .suspect }

theorem classifyGpuError_timeout_never_definite (cb : Nat) (domain : String) (laterOps : Nat) :
    (classifyGpuError cb (some 2) domain laterOps).tier ≠ .definite ∧
    (classifyGpuError cb (some 2) domain laterOps).tier ≠ .confirmed := by
  simp [classifyGpuError, isProgramErrorCode, HazardRules.programCodes]

structure AttributedDispatch where
  seq : Nat
  kernel : String
  encoder : Nat
  state : String
  label : String
  deriving Repr, DecidableEq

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

private def encoderStateName (n : Nat) : String :=
  (#["unknown", "completed", "faulted", "affected", "pending"][n]?).getD (toString n)

private def parseTrailingNat (prefix_ s : String) : Option Nat :=
  if s.startsWith prefix_ then ((s.drop prefix_.length).toString).toNat? else none

private def resolveKernel (kernelBySeq : List (Nat × String)) (seq : Nat) (fallback : String) : String :=
  (kernelBySeq.lookup seq).getD fallback

private def attributeDispatches (c : CbInfo) (ops : List TraceOp)
    (kernelBySeq : List (Nat × String)) : List AttributedDispatch :=
  let dispatches := ops.filter (·.kind == "dispatch")
  let findDisp (s : Nat) := dispatches.find? (·.seq == some s)
  let (faulted, affected, _) := c.encoderInfo.foldl (fun (flt, aff, seen) info =>
    if info.state != 2 && info.state != 3 then (flt, aff, seen)
    else
      let stateName := encoderStateName info.state
      let spSeqs := info.signposts.filterMap fun sp =>
        (parseTrailingNat "airlean:seq:" sp).bind fun s => if (findDisp s).isSome then some s else none
      let matchedSeqs := if !spSeqs.isEmpty then spSeqs
        else match parseTrailingNat "airlean:enc:" info.label with
          | some eid => (dispatches.filter (·.enc == eid)).filterMap (·.seq) | none => []
      matchedSeqs.foldl (fun (fAcc, aAcc, sAcc) s =>
        if sAcc.contains s then (fAcc, aAcc, sAcc)
        else match findDisp s with
          | none => (fAcc, aAcc, sAcc)
          | some op =>
            let entry : AttributedDispatch :=
              { seq := s, kernel := resolveKernel kernelBySeq s op.kernel, encoder := op.enc, state := stateName, label := info.label }
            if info.state == 2 then (fAcc ++ [entry], aAcc, s :: sAcc) else (fAcc, aAcc ++ [entry], s :: sAcc))
        (flt, aff, seen)) (([] : List AttributedDispatch), ([] : List AttributedDispatch), ([] : List Nat))
  if !faulted.isEmpty then faulted else affected

private def dedupSortStrings (xs : List String) : List String :=
  (xs.foldl (fun acc s => if s.isEmpty || acc.contains s then acc else s :: acc) []).mergeSort (· ≤ ·)

def extractGpuErrors (trace : ParsedTrace) (kernelBySeq : List (Nat × String) := []) : List GpuErrorRecord :=
  trace.cbs.filterMap fun c =>
    if c.status != some 5 then none
    else
      let cbOps := trace.ops.filter (·.cb == c.cb)
      let uids := cbOps.flatMap (·.bufs.map (·.1))
      let laterOps := match (c.complete.toList ++ c.host.toList).min? with
        | none => 0
        | some fn => (trace.ops.filter fun op => op.n > fn && op.cb != c.cb && op.bufs.any (uids.contains ·.1)).length
      let disps := cbOps.filter (·.kind == "dispatch")
      let kerns := dedupSortStrings (disps.map fun op => (op.seq.map (resolveKernel kernelBySeq · op.kernel)).getD op.kernel)
      some { classification := classifyGpuError c.cb c.code c.domain laterOps,
             pid := trace.pid, epoch := trace.epoch, error := c.error,
             kernel := match kerns with | [k] => k | _ => "<command buffer>",
             dispatchCount := disps.length, kernels := kerns, attributed := attributeDispatches c cbOps kernelBySeq }

private def gpuErrorClassFields (c : GpuErrorClassification) (codeKey : String) : List (String × Json) :=
  [("cb", .num c.cb), (codeKey, jOptNat c.code), ("domain", .str c.domain), ("domain_ok", .bool c.domainOk),
   ("program_caused", .bool c.programCaused), ("error_class", .str c.errorClass),
   ("later_ops", .num c.laterOps), ("tier", .str (tierStr c.tier))]

def gpuErrorClassToJson (c : GpuErrorClassification) : Json := Json.mkObj (gpuErrorClassFields c "code")

def gpuErrorRecordToJson (r : GpuErrorRecord) : Json :=
  Json.mkObj ([("kind", .str "gpu-error"), ("rule", .str "gpu-error"), ("pid", .num r.pid),
    ("epoch", .num r.epoch), ("kernel", .str r.kernel), ("error", .str r.error),
    ("dispatch_count", .num r.dispatchCount), ("kernels", jStrArr r.kernels),
    ("attributed_dispatches", jArrMap (fun a => Json.mkObj [("seq", .num a.seq), ("kernel", .str a.kernel),
      ("encoder", .num a.encoder), ("state", .str a.state), ("label", .str a.label)]) r.attributed)] ++
    gpuErrorClassFields r.classification "error_code")

/-! ## 4. Launch Grid / Threadgroup / Threadgroup-Memory Limit Checker (`launch`) -/

def gridAxisWrap : Nat := 4294967296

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
  tpt : Option (Nat × Nat × Nat) := none
  grid : Option (Nat × Nat × Nat) := none
  dispatchKind : String := "threads"
  maxThreads : Nat := 0
  staticTg : Nat := 0
  dynamicTg : Nat := 0
  deriving Repr, DecidableEq

def checkLaunchLimits (spec : LaunchCheckInput) : List LaunchViolation :=
  let l : HazardRules.Launch := {
    tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2], maxTotal := spec.maxThreads,
    grid := spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups",
    static := spec.staticTg, dynamic := spec.dynamicTg, tgLimit := spec.tgLimit }
  let mkV (rule what : String) (tier : Tier) (observed limit : Nat) (apiLimit : Option Nat := none) : LaunchViolation :=
    { rule, what, tier, kernel := spec.kernel, seq := spec.seq, opN := spec.opN, observed, limit, apiLimit,
      tpt := some spec.tpt, grid := some spec.grid, dispatchKind := spec.dispatchKind,
      maxThreads := spec.maxThreads, staticTg := spec.staticTg, dynamicTg := spec.dynamicTg.getD 0 }
  let vThreads := match l.threadsTier with | .none => [] | t => [mkV "launch-threads" "threads-per-threadgroup" t l.threads l.limit]
  let vTg := match l.tgTier, spec.dynamicTg with
    | .none, _ | _, none => []
    | t, some d => [mkV "launch-tg-memory" "threadgroup-memory" t (spec.staticTg + d) spec.tgLimit (some HazardRules.tgApi)]
  let dimsPositive := spec.grid.1 > 0 && spec.grid.2.1 > 0 && spec.grid.2.2 > 0 &&
    spec.tpt.1 > 0 && spec.tpt.2.1 > 0 && spec.tpt.2.2 > 0
  let maxGridAxis :=
    if spec.dispatchKind == "threads" then
      max spec.grid.1 (max spec.grid.2.1 spec.grid.2.2)
    else if spec.dispatchKind == "threadgroups" then
      max (spec.grid.1 * spec.tpt.1) (max (spec.grid.2.1 * spec.tpt.2.1) (spec.grid.2.2 * spec.tpt.2.2))
    else 0
  let vGrid := if dimsPositive && (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups") &&
      maxGridAxis ≥ gridAxisWrap then
    [mkV "grid-axis-wrap" "grid-axis-wrap" .definite maxGridAxis gridAxisWrap] else []
  vThreads ++ vTg ++ vGrid

theorem checkLaunchLimits_exceed_detected (spec : LaunchCheckInput)
    (hgrid : spec.dispatchKind = "threads" ∨ spec.dispatchKind = "threadgroups")
    (hexceed : (if spec.maxThreads = 0 then HazardRules.maxThreads
                else min spec.maxThreads HazardRules.maxThreads) <
               spec.tpt.1 * spec.tpt.2.1 * spec.tpt.2.2) :
    ∃ v ∈ checkLaunchLimits spec, v.rule = "launch-threads" ∧ v.tier = .definite := by
  have hisGrid : (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups") = true := by
    rcases hgrid with h | h <;> simp [h]
  unfold checkLaunchLimits
  dsimp only
  have ht : HazardRules.Launch.threadsTier
      { tpt := [spec.tpt.1, spec.tpt.2.1, spec.tpt.2.2], maxTotal := spec.maxThreads,
        grid := (spec.dispatchKind == "threads" || spec.dispatchKind == "threadgroups"),
        static := spec.staticTg, dynamic := spec.dynamicTg, tgLimit := spec.tgLimit } = .definite := by
    simp [HazardRules.Launch.threadsTier, HazardRules.Launch.threads, HazardRules.Launch.limit, hisGrid, hexceed]
  rw [ht]; exact ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), rfl, rfl⟩

def extractLaunchViolations (trace : ParsedTrace) (tgWorks : Nat := HazardRules.tgWorks) : List LaunchViolation :=
  trace.ops.flatMap fun op =>
    if op.kind != "dispatch" || (op.tpt.isNone && op.dynamicTg.isNone) then []
    else checkLaunchLimits {
      kernel := op.kernel, seq := op.seq.getD 0, opN := op.n, tpt := op.tpt.getD (1, 1, 1),
      maxThreads := op.maxThreads, grid := op.grid.getD (1, 1, 1), dispatchKind := op.dispatchKind,
      staticTg := op.staticTg, dynamicTg := op.dynamicTg, tgLimit := tgWorks }

def launchViolationToJson (v : LaunchViolation) : Json :=
  Json.mkObj [("kind", .str "launch-limit"), ("rule", .str v.rule), ("what", .str v.what),
    ("tier", .str (tierStr v.tier)), ("kernel", .str v.kernel), ("seq", .num v.seq), ("op_n", .num v.opN),
    ("observed", .num v.observed), ("limit", .num v.limit), ("api_limit", jOptNat v.apiLimit)]

/-! ## 5. Render Pass & Raytracing Spec Hazard Extractors -/

private def untrackedBufferUids (t : ParsedTrace) : List Nat :=
  t.buffers.filterMap fun b => if b.untracked then some b.uid else none

private def fenceSyncPairs (t : ParsedTrace) : List (Nat × Nat × Nat) :=
  t.renderFenceUpds.flatMap fun (cb1, enc1, f1, n1) =>
    if f1 == 0 then []
    else t.renderFenceWaits.filterMap fun (cb2, enc2, f2, n2) =>
      if cb1 == cb2 && f1 == f2 && enc1 != enc2 && n1 < n2 then some (cb1, enc1, enc2) else none

private def traceEncoderPoints (t : ParsedTrace) : List (Nat × Nat × Nat) :=
  (t.ops.map fun o => (o.cb, o.enc, o.n)) ++
  (t.renderPasses.flatMap fun p => (p.cb, p.enc, p.n) :: p.draws.map fun d => (p.cb, p.enc, d.n)) ++
  (t.accelOps.map fun a => (a.cb, a.enc, a.n)) ++
  (t.rtDispatchReads.map fun d => (d.cb, d.enc, d.n)) ++
  (t.iftAccs.map fun a => (a.cb, a.enc, a.n))

private def dedupTriples (xs : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def eventSyncPairs (t : ParsedTrace) : List (Nat × Nat × Nat) :=
  let pts := traceEncoderPoints t
  let raw := t.signals.flatMap fun sig =>
    match sig.cb with
    | none => []
    | some cb =>
      t.waits.flatMap fun wt =>
        if wt.cb == some cb && sig.event != 0 && sig.event == wt.event && sig.n < wt.n && sig.value >= wt.value then
          let beforeEncs := (pts.filterMap fun (pcb, penc, pn) =>
            if pcb == cb && pn < sig.n then some penc else none).eraseDups
          let afterEncs := (pts.filterMap fun (pcb, penc, pn) =>
            if pcb == cb && pn > wt.n then some penc else none).eraseDups
          beforeEncs.flatMap fun e1 =>
            afterEncs.filterMap fun e2 =>
              if e1 != e2 then some (cb, e1, e2) else none
        else []
  dedupTriples raw

private def qBarrierSyncPairsFor (t : ParsedTrace) (stageOk : Nat → Nat → Nat → Bool)
    (prodCb prodEnc prodN consEnc consN : Nat) : List (Nat × Nat × Nat) :=
  let pts := traceEncoderPoints t
  let raw := t.qBarriers.flatMap fun qb =>
    if qb.cb != prodCb || !stageOk qb.after qb.before qb.vis then []
    else if qb.isProducer then
      let beforeEncs := (pts.filterMap fun (pcb, penc, pn) =>
        if pcb == qb.cb && pn < qb.n && (penc != prodEnc || prodN < qb.n) then some penc else none).eraseDups
      let afterEncs := (pts.filterMap fun (pcb, penc, pn) =>
        if pcb == qb.cb && qb.n < pn && penc != qb.enc && (penc != consEnc || qb.n < consN) then some penc else none).eraseDups
      beforeEncs.flatMap fun e1 =>
        afterEncs.filterMap fun e2 =>
          if e1 != e2 then some (qb.cb, e1, e2) else none
    else
      if qb.enc == consEnc && !(qb.n < consN) then []
      else
        let hasAfterInEnc := pts.any fun (pcb, penc, pn) =>
          pcb == qb.cb && penc == qb.enc && qb.n < pn
        if !hasAfterInEnc then []
        else
          let beforeEncs := (pts.filterMap fun (pcb, penc, pn) =>
            if pcb == qb.cb && pn < qb.n && (penc != prodEnc || prodN < qb.n) then some penc else none).eraseDups
          beforeEncs.filterMap fun e1 =>
            if e1 != qb.enc then some (qb.cb, e1, qb.enc) else none
  dedupTriples raw

private def renderComputeQBarrierSyncs (t : ParsedTrace) (p : RenderPassInfo) (c : ComputeTouchInfo) :
    List SyncEdgeInfo :=
  if p.cb != c.cb then []
  else
    (qBarrierSyncPairsFor t mtl4BarrierRenderToCompute p.cb p.enc p.n c.enc c.n).map fun (cb, fromEnc, toEnc) =>
      { cb, fromEnc, toEnc }

private def fillKernelFromSeq (kernelBySeq : List (Nat × String)) (seq? : Option Nat) (k : String) : String :=
  if !k.isEmpty then k
  else match seq? with
    | some s => resolveKernel kernelBySeq s ""
    | none => ""

/-- Extract deterministic render-pass attachment, feedback-loop, and render-to-compute
    synchronization hazards via `AIRLean.Hazard.RenderPassCheck.checkRenderPasses`. -/
def extractRenderPassHazards (t : ParsedTrace) (kernelBySeq : List (Nat × String) := []) : List RenderFinding :=
  let untracked := untrackedBufferUids t
  let passes : List RenderPassInfo := t.renderPasses.map fun p =>
    { p with draws := p.draws.map fun d => { d with kernel := fillKernelFromSeq kernelBySeq d.seq d.kernel } }
  let computes : List ComputeTouchInfo := t.ops.filterMap fun op =>
    if op.kind != "dispatch" then none
    else
      let res := op.bufs.map Prod.fst
      let untrackedRes := res.filter (untracked.contains ·)
      some { cb := op.cb, enc := op.enc, n := op.n, seq := op.seq,
             kernel := fillKernelFromSeq kernelBySeq op.seq op.kernel, res, untrackedRes }
  let baseSyncs : List SyncEdgeInfo := (dedupTriples (fenceSyncPairs t ++ eventSyncPairs t)).map fun (cb, fromEnc, toEnc) =>
    { cb, fromEnc, toEnc }
  let passOnly := RenderPassCheck.checkRenderPasses passes [] baseSyncs
  let rcFindings := passes.flatMap fun p =>
    computes.flatMap fun c =>
      let syncs := baseSyncs ++ renderComputeQBarrierSyncs t p c
      RenderPassCheck.checkRenderComputeHazards [p] [c] syncs
  passOnly ++ rcFindings

/-- Extract deterministic raytracing scratch-buffer, BLAS/TLAS, and IFT slot hazards via
    `AIRLean.Hazard.RaytraceCheck.checkRaytrace`. -/
def extractRaytraceHazards (t : ParsedTrace) (kernelBySeq : List (Nat × String) := []) : List RtFinding :=
  let untracked := untrackedBufferUids t
  let ops : List AccelOpInfo := t.accelOps.map fun op =>
    { op with
      accelUntracked := op.accelUntracked || (op.accelUid != 0 && untracked.contains op.accelUid)
      scratchUntracked := op.scratchUntracked || (op.scratchUid != 0 && untracked.contains op.scratchUid) }
  let reads : List RtDispatchRead := t.rtDispatchReads.map fun d =>
    let extra := d.accelUids.filter fun u => untracked.contains u && !d.untrackedUids.contains u
    { d with kernel := fillKernelFromSeq kernelBySeq d.seq d.kernel, untrackedUids := d.untrackedUids ++ extra }
  let iftAccs : List IftAccessInfo := t.iftAccs.map fun acc =>
    { acc with kernel := fillKernelFromSeq kernelBySeq acc.seq acc.kernel }
  let baseCross : List RtSyncEdge :=
    (dedupTriples (fenceSyncPairs t ++ eventSyncPairs t)).map fun (cb, fromEnc, toEnc) =>
      { cb, fromEnc, toEnc, n := 0, scopeBuffers := true }
  let accelAccelBars : List RtSyncEdge := t.rtBarriers.map fun (cb, enc, bn, aa, _) =>
    { cb, fromEnc := enc, toEnc := enc, n := bn, scopeBuffers := aa }
  let accelUseBars : List RtSyncEdge := t.rtBarriers.map fun (cb, enc, bn, _, au) =>
    { cb, fromEnc := enc, toEnc := enc, n := bn, scopeBuffers := au }
  let mkQbSyncs (stageOk : Nat → Nat → Nat → Bool) (cb e1 n1 e2 n2 : Nat) : List RtSyncEdge :=
    (qBarrierSyncPairsFor t stageOk cb e1 n1 e2 n2).map fun (c, fromEnc, toEnc) =>
      { cb := c, fromEnc, toEnc, n := 0, scopeBuffers := true }
  let scratchFs := ops.flatMap fun a =>
    ops.filterMap fun b =>
      let syncs := baseCross ++ mkQbSyncs mtl4BarrierAccelToAccel a.cb a.enc a.n b.enc b.n ++ accelAccelBars
      if RaytraceCheck.isScratchRace syncs a b then some (RaytraceCheck.mkScratchRaceFinding a b) else none
  let blasTlasFs := ops.flatMap fun blas =>
    ops.filterMap fun tlas =>
      let syncs := baseCross ++ mkQbSyncs mtl4BarrierAccelToAccel blas.cb blas.enc blas.n tlas.enc tlas.n ++ accelAccelBars
      if RaytraceCheck.isBlasTlasHazard syncs blas tlas then some (RaytraceCheck.mkBlasTlasFinding blas tlas) else none
  let dispatchFs := ops.flatMap fun op =>
    reads.filterMap fun d =>
      let syncs := baseCross ++ mkQbSyncs mtl4BarrierAccelToUse op.cb op.enc op.n d.enc d.n ++ accelUseBars
      if RaytraceCheck.isBlasDispatchHazard syncs op d then some (RaytraceCheck.mkBlasDispatchFinding op d) else none
  scratchFs ++ blasTlasFs ++ dispatchFs ++ RaytraceCheck.checkIftSlotOobs t.ifts iftAccs

/-! ## 6. Recording-Level Hazard Assumptions Summary (`assumptions`) -/

def hardwareAssumptionConstantsJson : Json :=
  Json.mkObj [("SIMD_WIDTH", .num 32), ("MAX_THREADS_PER_THREADGROUP", .num HazardRules.maxThreads),
    ("TG_MEMORY_API_LIMIT", .num HazardRules.tgApi), ("TG_MEMORY_WORKS", .num HazardRules.tgWorks),
    ("UDIV_CONST_WRONG_FROM", .num 4294967168), ("GRID_AXIS_WRAP", .num gridAxisWrap)]

def lookupHwProfile (gpuFamily macos macosBuild gpu : String) : Option AIRLean.Verdict.HardwareProfile :=
  let fam := AIRLean.Verdict.normFamily gpuFamily; let os := AIRLean.Verdict.normMacos macos
  let bld := AIRLean.Verdict.normBuild macosBuild; let chp := AIRLean.Verdict.normChip gpu
  AIRLean.Verdict.testedProfiles.find? fun p =>
    (bld.isEmpty || p.osBuild.toUpper == bld) && (fam.isEmpty || p.family == fam) &&
    (os.isEmpty || p.macos == os) && (chp.isEmpty || p.chip == chp)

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

def buildHazardAssumptions (trace : ParsedTrace)
    (gpuFamily macos macosBuild gpu : String := "") : HazardAssumptionsSummary :=
  let prof? := if gpuFamily.isEmpty && macos.isEmpty && macosBuild.isEmpty && gpu.isEmpty then none
    else lookupHwProfile gpuFamily macos macosBuild gpu
  let tgWorks := match prof? with
    | some p => if p.verifiedRules.contains "launch-tg-memory" && p.tgMemoryWorks > 0 then p.tgMemoryWorks.toNat else HazardRules.tgWorks
    | none => HazardRules.tgWorks
  let hasGuardEfault := !trace.guardEfaults.isEmpty; let hasOpaque := !trace.opaquePasses.isEmpty
  let hasHost := !trace.hostAccesses.isEmpty; let hasGpuErr := trace.cbs.any (·.status == some 5)
  let triggered :=
    [("A-CMD", if trace.mtl4 || hasOpaque then "unknown" else "triggered"),
     ("A-LAUNCH-LIMITS", "triggered"), ("A-MEASURED", if prof?.isSome then "triggered" else "unknown")] ++
    (if hasHost then [("A-OBS", if hasGuardEfault then "violated" else "triggered")] else []) ++
    (if hasGpuErr then [("A-GPU-OBSERVATION", "triggered")] else [])
  { profileId := prof?.map (·.id), simdWidth := 32, maxThreads := HazardRules.maxThreads,
    tgMemoryApiLimit := HazardRules.tgApi, tgMemoryWorks := tgWorks, gridAxisWrap,
    hasMtl4 := trace.mtl4, hasGuardEfault, hasOpaquePasses := hasOpaque, hasHostAccesses := hasHost,
    hasGpuErrors := hasGpuErr, hasUntrackedBuffers := trace.buffers.any (·.untracked),
    hasAliasableHeaps := trace.buffers.any (·.aliasable), opCount := trace.ops.length,
    cbCount := trace.cbs.length, bufferCount := trace.buffers.length, triggeredAssumptions := triggered }

def hazardAssumptionsToJson (s : HazardAssumptionsSummary) : Json :=
  Json.mkObj [("profile_id", jOptStr s.profileId), ("simd_width", .num s.simdWidth),
    ("max_threads_per_threadgroup", .num s.maxThreads), ("tg_memory_api_limit", .num s.tgMemoryApiLimit),
    ("tg_memory_works", .num s.tgMemoryWorks), ("grid_axis_wrap", .num s.gridAxisWrap),
    ("has_mtl4", .bool s.hasMtl4), ("has_guard_efault", .bool s.hasGuardEfault),
    ("has_opaque_passes", .bool s.hasOpaquePasses), ("has_host_accesses", .bool s.hasHostAccesses),
    ("has_gpu_errors", .bool s.hasGpuErrors), ("has_untracked_buffers", .bool s.hasUntrackedBuffers),
    ("has_aliasable_heaps", .bool s.hasAliasableHeaps), ("op_count", .num s.opCount),
    ("cb_count", .num s.cbCount), ("buffer_count", .num s.bufferCount),
    ("triggered_assumptions", jArrMap (fun (id, st) => Json.mkObj [("id", .str id), ("state", .str st)]) s.triggeredAssumptions),
    ("known_assumption_ids_count", .num AIRLean.Verdict.Assumptions.registry.length)]

end AIRLean.Hazard.TraceExtract
