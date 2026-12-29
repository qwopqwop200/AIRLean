/-!
# Metal Render Pass & Render-Compute Hazard Checks — runtime definitions

Lightweight pure deterministic spec checks for Metal render pass attachments,
within-pass feedback loops, and untracked render-to-compute synchronization hazards.
Proof obligations live in `AIRLean.Hazard.RenderPassCheck`.
-/

namespace AIRLean.Hazard.RenderPassCheck

/-- Render pass attachment descriptor extracted from a recorded `MTLRenderPassDescriptor`.
`loadAction`: `0` = DontCare, `1` = Load, `2` = Clear.
`storeAction`: `0` = DontCare, `1` = Store, `2` = MultisampleResolve,
`3` = StoreAndMultisampleResolve.
`storageMode`: `0` = Shared, `1` = Managed, `2` = Private, `3` = Memoryless.
`level` / `slice`: attached mipmap level and array slice (non-zero indicates a subresource view). -/
structure AttachmentInfo where
  uid : Nat
  slot : String := ""
  loadAction : Nat := 0
  storeAction : Nat := 0
  storageMode : Nat := 0
  resolveUid : Nat := 0
  sampleCount : Nat := 1
  level : Nat := 0
  slice : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Subresource range of a texture bound for reading by a draw call. -/
structure ReadTexRef where
  uid : Nat
  levelLo : Nat := 0
  levelHi : Nat := 1
  sliceLo : Nat := 0
  sliceHi : Nat := 1
  deriving Repr, DecidableEq, Inhabited

/-- Draw call inside a render pass encoder. -/
structure RenderDrawInfo where
  n : Nat
  seq : Option Nat := none
  kernel : String := ""
  readTexs : List Nat := []
  writeTexs : List Nat := []
  bufs : List Nat := []
  readTexRanges : List ReadTexRef := []
  colorWriteMask : Nat := 0xFF
  deriving Repr, DecidableEq, Inhabited

/-- Intra-pass memory barrier (`memoryBarrierWithScope:` / `memoryBarrierWithResources:`). -/
structure RenderBarrierInfo where
  n : Nat
  scopeRenderTargets : Bool := false
  scopeTextures : Bool := false
  scopeBuffers : Bool := false
  res : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Recorded render pass encoder with its attachments, draws, and intra-pass barriers. -/
structure RenderPassInfo where
  cb : Nat
  enc : Nat
  n : Nat
  attachments : List AttachmentInfo := []
  draws : List RenderDrawInfo := []
  barriers : List RenderBarrierInfo := []
  deriving Repr, DecidableEq, Inhabited

/-- Recorded compute dispatch resource touch. -/
structure ComputeTouchInfo where
  cb : Nat
  enc : Nat
  n : Nat
  seq : Option Nat := none
  kernel : String := ""
  res : List Nat := []
  untrackedRes : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Explicit fence or `MTLEvent` synchronization edge between two encoders in a command buffer. -/
structure SyncEdgeInfo where
  cb : Nat
  fromEnc : Nat
  toEnc : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Finding emitted by the render pass and render-compute spec checker. -/
structure RenderFinding where
  kind : String
  rule : String
  cb : Nat
  enc : Nat
  seq : Option Nat := none
  kernel : String := ""
  resourceUid : Nat
  message : String
  deriving Repr, DecidableEq, Inhabited

/-- Structural deduplication for resource UID lists, preserving first-seen order. -/
def dedupNatsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | u :: rest =>
    if seen.contains u then dedupNatsAux seen rest
    else u :: dedupNatsAux (u :: seen) rest

/-- Deduplicate a list of resource UIDs, preserving first-seen order. -/
def dedupNats (xs : List Nat) : List Nat :=
  dedupNatsAux [] xs

/-- Rule 1: Memoryless attachment (`storageMode == 3`) cannot use `Load` (`loadAction == 1`),
`Store` (`storeAction == 1`), or `StoreAndMultisampleResolve` (`storeAction == 3`). -/
def isMemorylessBad (a : AttachmentInfo) : Bool :=
  a.uid != 0 && a.storageMode == 3 &&
    (a.loadAction == 1 || a.storeAction == 1 || a.storeAction == 3)

/-- Rule 2: MSAA resolve texture misconfiguration:
- multisampled attachment resolving into itself (`sampleCount > 1`, `resolveUid == uid != 0`)
  with an active resolve store action (`storeAction == 2 || storeAction == 3`);
- resolve store action (`2` or `3`) with no resolve texture (`resolveUid == 0`);
- single-sampled attachment (`sampleCount == 1`) with a non-zero resolve texture AND an active
  resolve store action (`storeAction == 2 || storeAction == 3`). -/
def isMsaaResolveBad (a : AttachmentInfo) : Bool :=
  a.uid != 0 &&
    ((a.sampleCount > 1 && a.resolveUid != 0 && a.resolveUid == a.uid &&
        (a.storeAction == 2 || a.storeAction == 3)) ||
     ((a.storeAction == 2 || a.storeAction == 3) && a.resolveUid == 0) ||
     (a.sampleCount == 1 && a.resolveUid != 0 && (a.storeAction == 2 || a.storeAction == 3)))

/-- True iff color attachment `slot` (e.g. `"color0"`..`"color7"`) has a non-zero write mask
in `mask`. Non-color slots return `false`. -/
def colorSlotWritable (mask : Nat) (slot : String) : Bool :=
  if !slot.startsWith "color" then false
  else
    let suffix := (slot.drop 5).toString
    if suffix.isEmpty then mask != 0
    else match suffix.toNat? with
      | some idx => ((mask >>> idx) &&& 1) == 1
      | none => mask != 0

/-- True iff draw `d` reads a texture subresource overlapping attachment `a`.
When exact `readTexRanges` are present, requires matching `uid` and overlapping `(level, slice)`.
Otherwise falls back to `a.level == 0 && a.slice == 0 && d.readTexs.contains a.uid`. -/
def drawReadsAttachment (d : RenderDrawInfo) (a : AttachmentInfo) : Bool :=
  if !d.readTexRanges.isEmpty then
    d.readTexRanges.any fun r =>
      r.uid == a.uid && r.levelLo <= a.level && a.level < r.levelHi &&
        r.sliceLo <= a.slice && a.slice < r.sliceHi
  else
    a.level == 0 && a.slice == 0 && d.readTexs.contains a.uid

/-- True iff some barrier in `barriers` precedes `drawN` and covers render targets, textures,
or specifically resource `uid`. -/
def hasPassBarrierFor (barriers : List RenderBarrierInfo) (drawN uid : Nat) : Bool :=
  barriers.any fun br =>
    br.n < drawN && (br.scopeRenderTargets || br.scopeTextures || br.res.contains uid)

/-- Rule 3: Draw `d` in render pass `p` samples a subresource of texture `u` overlapping a
writable color attachment (`colorSlotWritable d.colorWriteMask a.slot`) of `p` without a
preceding intra-pass barrier covering `u`. -/
def isFeedbackLoop (p : RenderPassInfo) (d : RenderDrawInfo) (u : Nat) : Bool :=
  u != 0 &&
    p.attachments.any (fun a =>
      a.uid == u && colorSlotWritable d.colorWriteMask a.slot && drawReadsAttachment d a) &&
    !hasPassBarrierFor p.barriers d.n u

/-- Resource UIDs stored out of attachment `a` at the end of a render pass. -/
def attachmentStoredUids (a : AttachmentInfo) : List Nat :=
  (if a.uid != 0 && (a.storeAction == 1 || a.storeAction == 3) then [a.uid] else []) ++
  (if a.resolveUid != 0 && (a.storeAction == 2 || a.storeAction == 3) then [a.resolveUid] else [])

/-- All resource UIDs stored by attachments of render pass `p`. -/
def storedAttachmentUids (p : RenderPassInfo) : List Nat :=
  p.attachments.flatMap attachmentStoredUids

/-- Expand reachable encoders by one hop along `SyncEdgeInfo` edges (fences / `MTLEvent`s) in `cb`. -/
def syncStep (syncs : List SyncEdgeInfo) (cb : Nat) (reached : List Nat) : List Nat :=
  syncs.foldl (fun acc s =>
    if s.cb == cb && acc.contains s.fromEnc && !acc.contains s.toEnc then s.toEnc :: acc
    else acc) reached

/-- Fuel-bounded transitive closure over `SyncEdgeInfo` edges in `cb` (zero `partial def`). -/
def syncReachLoop (syncs : List SyncEdgeInfo) (cb : Nat) : Nat → List Nat → List Nat
  | 0, reached => reached
  | fuel + 1, reached =>
    let next := syncStep syncs cb reached
    if next.length == reached.length then next
    else syncReachLoop syncs cb fuel next

/-- True iff encoder `e2` is transitively reachable from encoder `e1` via one or more fence or
`MTLEvent` `SyncEdgeInfo` edges in command buffer `cb` (supports multi-hop chains `e1 -> e' -> e2`). -/
def hasSyncBetween (syncs : List SyncEdgeInfo) (cb e1 e2 : Nat) : Bool :=
  let first := dedupNats (syncs.filterMap fun s =>
    if s.cb == cb && s.fromEnc == e1 then some s.toEnc else none)
  if first.isEmpty then false
  else (syncReachLoop syncs cb (syncs.length + 1) first).contains e2

/-- Rule 4: Compute dispatch `c` in a later encoder of the same command buffer accesses an
untracked resource `u` stored by render pass `p` without a transitive synchronization path. -/
def isRenderComputeHazard (syncs : List SyncEdgeInfo) (p : RenderPassInfo)
    (c : ComputeTouchInfo) (u : Nat) : Bool :=
  u != 0 && p.cb == c.cb && p.n < c.n && p.enc != c.enc &&
    (storedAttachmentUids p).contains u && c.res.contains u && c.untrackedRes.contains u &&
    !hasSyncBetween syncs p.cb p.enc c.enc

def mkMemorylessFinding (p : RenderPassInfo) (a : AttachmentInfo) : RenderFinding :=
  { kind := "memoryless-load-store"
    rule := "memoryless-load-store"
    cb := p.cb
    enc := p.enc
    seq := none
    kernel := ""
    resourceUid := a.uid
    message := s!"Memoryless attachment {a.slot} (uid={a.uid}) uses loadAction={a.loadAction} storeAction={a.storeAction}" }

def mkMsaaResolveFinding (p : RenderPassInfo) (a : AttachmentInfo) : RenderFinding :=
  { kind := "msaa-resolve-conflict"
    rule := "msaa-resolve-conflict"
    cb := p.cb
    enc := p.enc
    seq := none
    kernel := ""
    resourceUid := a.uid
    message := s!"MSAA resolve misconfiguration on attachment {a.slot} (uid={a.uid}, resolveUid={a.resolveUid}, sampleCount={a.sampleCount}, storeAction={a.storeAction})" }

def mkFeedbackLoopFinding (p : RenderPassInfo) (d : RenderDrawInfo) (u : Nat) : RenderFinding :=
  { kind := "render-feedback-loop"
    rule := "render-feedback-loop"
    cb := p.cb
    enc := p.enc
    seq := d.seq
    kernel := d.kernel
    resourceUid := u
    message := s!"Render pass draw reads attachment texture uid={u} without an intervening memory barrier" }

def mkRenderComputeFinding (p : RenderPassInfo) (c : ComputeTouchInfo) (u : Nat) : RenderFinding :=
  { kind := "render-compute-barrier"
    rule := "render-compute-barrier"
    cb := c.cb
    enc := c.enc
    seq := c.seq
    kernel := c.kernel
    resourceUid := u
    message := s!"Compute encoder {c.enc} accesses untracked render-stored resource uid={u} from render encoder {p.enc} without synchronization" }

/-- Check all attachments of a render pass for memoryless load/store violations. -/
def checkPassMemoryless (p : RenderPassInfo) : List RenderFinding :=
  p.attachments.flatMap fun a =>
    if isMemorylessBad a then [mkMemorylessFinding p a] else []

/-- Check all attachments of a render pass for MSAA resolve conflicts. -/
def checkPassMsaaResolve (p : RenderPassInfo) : List RenderFinding :=
  p.attachments.flatMap fun a =>
    if isMsaaResolveBad a then [mkMsaaResolveFinding p a] else []

/-- Check all draws of a render pass for unbarriered attachment feedback loops. -/
def checkPassFeedbackLoops (p : RenderPassInfo) : List RenderFinding :=
  p.draws.flatMap fun d =>
    (dedupNats (d.readTexRanges.map (·.uid) ++ d.readTexs)).flatMap fun u =>
      if isFeedbackLoop p d u then [mkFeedbackLoopFinding p d u] else []

/-- Check all render-pass / compute-touch pairs for untracked render-to-compute hazards. -/
def checkRenderComputeHazards (passes : List RenderPassInfo) (computes : List ComputeTouchInfo)
    (syncs : List SyncEdgeInfo) : List RenderFinding :=
  passes.flatMap fun p =>
    let stored := dedupNats (storedAttachmentUids p)
    computes.flatMap fun c =>
      stored.flatMap fun u =>
        if isRenderComputeHazard syncs p c u then [mkRenderComputeFinding p c u] else []

/-- Top-level deterministic checker for Metal render pass and render-to-compute spec violations. -/
def checkRenderPasses (passes : List RenderPassInfo) (computes : List ComputeTouchInfo)
    (syncs : List SyncEdgeInfo) : List RenderFinding :=
  passes.flatMap checkPassMemoryless ++
  passes.flatMap checkPassMsaaResolve ++
  passes.flatMap checkPassFeedbackLoops ++
  checkRenderComputeHazards passes computes syncs

end AIRLean.Hazard.RenderPassCheck
