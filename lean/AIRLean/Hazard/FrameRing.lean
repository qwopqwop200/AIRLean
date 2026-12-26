import AIRLean.Hazard.IvsDefs
import AIRLean.Hazard.HazardRules

/-!
# Timing-Independent Frame-Epoch & Triple-Buffering Ring-Buffer Slot-Reuse Verifier

Models multi-frame ring-buffer slots `slot = frameIdx % K`, `presentDrawable` epochs,
completion/semaphore/shared-event synchronization edges between command buffers, and pre/post CPU
byte-diff promotion (`cpuPreVal != cpuPostVal`) on exact GPU-read bytes.

Runtime definitions live here (importing only `IvsDefs`); soundness proofs live in
`AIRLean.Hazard.FrameRingProofs`.
-/

namespace AIRLean.Hazard.FrameRing
open AIRLean.Hazard.Ivs
open AIRLean.HazardRules

/-! ## Ring-buffer and synchronization model -/

/-- Ring slot index for frame `frameIdx` in a `K`-buffered ring (`slot = frameIdx % K`). -/
def ringSlot (frameIdx k : Nat) : Nat := frameIdx % k

/-- Kind of host/GPU synchronization edge ordering `srcCb` before `dstCb`. -/
inductive SyncEdgeKind where
  | completionHandler
  | waitUntilCompleted
  | semaphoreSignalWait
  | sharedEvent
  deriving DecidableEq, Repr

/-- A synchronization edge asserting `srcCb` completed before `dstCb` (or the host write feeding
`dstCb`) began. Only edges with `verified = true` participate in ordering suppression. -/
structure SyncEdge where
  srcCb : Nat
  dstCb : Nat
  kind : SyncEdgeKind
  verified : Bool
  deriving DecidableEq, Repr

/-- One frame's use of a ring-buffer slot. -/
structure FrameSlotUse where
  frameIdx : Nat
  ringSize : Nat
  cbId : Nat
  bufUid : Nat
  presentEpoch : Nat
  gpuReadIvs : Ivs
  cpuWriteIvs : Ivs
  isCpuWrite : Bool
  deriving DecidableEq, Repr

/-- Pre/post CPU-write byte observation at offset `byteOff` inside the ring slot. -/
structure CpuByteDiff where
  byteOff : Nat
  cpuPreVal : UInt8
  cpuPostVal : UInt8
  exactGpuRead : Bool
  deriving DecidableEq, Repr

/-! ## Transitive sync-edge ordering (`cb_old` ordered before `cb_new`) -/

/-- Direct verified synchronization edge from `a` to `b`. -/
def DirectSync (edges : List SyncEdge) (a b : Nat) : Prop :=
  ∃ e ∈ edges, e.verified = true ∧ e.srcCb = a ∧ e.dstCb = b

/-- Reflexive-transitive closure of `DirectSync`. -/
inductive SyncReach (edges : List SyncEdge) : Nat → Nat → Prop
  | refl (x : Nat) : SyncReach edges x x
  | step {x y z : Nat} : SyncReach edges x y → DirectSync edges y z → SyncReach edges x z

/-- Transitive (1+ step) closure of `DirectSync`. -/
inductive SyncOrder (edges : List SyncEdge) : Nat → Nat → Prop
  | single {x y : Nat} : DirectSync edges x y → SyncOrder edges x y
  | tail {x y z : Nat} : SyncOrder edges x y → DirectSync edges y z → SyncOrder edges x z

/-- One BFS expansion step over verified sync edges. -/
def syncStep (edges : List SyncEdge) (frontier : List Nat) : List Nat :=
  let next := edges.filterMap fun e =>
    if e.verified && frontier.contains e.srcCb && !frontier.contains e.dstCb then some e.dstCb
    else none
  frontier ++ next

/-- Bounded transitive reachability closure (structurally recursive, no `partial def`). -/
def syncClosureGo (edges : List SyncEdge) : Nat → List Nat → List Nat
  | 0, cur => cur
  | k + 1, cur =>
    let cur' := syncStep edges cur
    if cur'.length == cur.length then cur else syncClosureGo edges k cur'

/-- Decidable check whether a verified completion/semaphore/event edge chain of length ≥ 1 orders
`cbOld` before `cbNew`. -/
def orderedBeforeB (edges : List SyncEdge) (cbOld cbNew : Nat) : Bool :=
  let init := edges.filterMap fun e =>
    if e.verified && e.srcCb == cbOld then some e.dstCb else none
  (syncClosureGo edges edges.length init).contains cbNew

/-! ## Verdict rules -/

/-- Whether `oldUse` and `newUse` reuse the same ring slot across distinct frames `frameIdx % K`. -/
def sameRingSlot (oldUse newUse : FrameSlotUse) : Bool :=
  decide (0 < oldUse.ringSize) &&
    oldUse.ringSize == newUse.ringSize &&
    oldUse.bufUid == newUse.bufUid &&
    oldUse.cbId != newUse.cbId &&
    decide (oldUse.frameIdx < newUse.frameIdx) &&
    ringSlot oldUse.frameIdx oldUse.ringSize == ringSlot newUse.frameIdx newUse.ringSize

/-- Whether `d` witnesses a differing pre/post CPU byte value on an exact GPU-read byte inside both
the old GPU-read range and the new CPU-write range. -/
def validDiffWitness (oldUse newUse : FrameSlotUse) (d : CpuByteDiff) : Bool :=
  d.exactGpuRead &&
    d.cpuPreVal != d.cpuPostVal &&
    Ivs.contains oldUse.gpuReadIvs d.byteOff &&
    Ivs.contains newUse.cpuWriteIvs d.byteOff

/-- Frame-epoch ring-buffer slot-reuse tier decision. -/
def frameRingTier (edges : List SyncEdge) (oldUse newUse : FrameSlotUse)
    (diffs : List CpuByteDiff) : Tier :=
  if !sameRingSlot oldUse newUse then .none
  else if !newUse.isCpuWrite then .none
  else if orderedBeforeB edges oldUse.cbId newUse.cbId then .none
  else if !Ivs.overlaps oldUse.gpuReadIvs newUse.cpuWriteIvs then .none
  else if diffs.any (validDiffWitness oldUse newUse) then .definite
  else .suspect

/-- Standalone single-byte pre/post CPU-write byte-diff promotion rule. -/
def cpuWriteDiffTier (unordered : Bool) (d : CpuByteDiff) : Tier :=
  if !unordered then .none
  else if d.exactGpuRead && d.cpuPreVal != d.cpuPostVal then .definite
  else .suspect

end AIRLean.Hazard.FrameRing
