import AIRLean.Hazard.IvsDefs
import AIRLean.Hazard.HazardRules

/-!
# Timing-Independent Frame-Epoch & Ring-Buffer Slot-Reuse Verifier (`AIRLean.Hazard.FrameRing`)
-/

namespace AIRLean.Hazard.FrameRing
open AIRLean.Hazard.Ivs AIRLean.HazardRules

def ringSlot (frameIdx k : Nat) : Nat := frameIdx % k

inductive SyncEdgeKind where
  | completionHandler | waitUntilCompleted | semaphoreSignalWait | sharedEvent
  deriving DecidableEq, Repr

structure SyncEdge where
  srcCb : Nat
  dstCb : Nat
  kind : SyncEdgeKind
  verified : Bool
  deriving DecidableEq, Repr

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

structure CpuByteDiff where
  byteOff : Nat
  cpuPreVal : UInt8
  cpuPostVal : UInt8
  exactGpuRead : Bool
  deriving DecidableEq, Repr

def DirectSync (edges : List SyncEdge) (a b : Nat) : Prop :=
  ∃ e ∈ edges, e.verified = true ∧ e.srcCb = a ∧ e.dstCb = b

def syncStep (edges : List SyncEdge) (frontier : List Nat) : List Nat :=
  frontier ++ edges.filterMap fun e =>
    if e.verified && frontier.contains e.srcCb && !frontier.contains e.dstCb then some e.dstCb else none

def syncClosureGo (edges : List SyncEdge) : Nat → List Nat → List Nat
  | 0, cur => cur
  | k + 1, cur =>
    let cur' := syncStep edges cur
    if cur'.length == cur.length then cur else syncClosureGo edges k cur'

def orderedBeforeB (edges : List SyncEdge) (cbOld cbNew : Nat) : Bool :=
  (syncClosureGo edges edges.length
    (edges.filterMap fun e => if e.verified && e.srcCb == cbOld then some e.dstCb else none)).contains cbNew

def sameRingSlot (oldUse newUse : FrameSlotUse) : Bool :=
  decide (0 < oldUse.ringSize) && oldUse.ringSize == newUse.ringSize &&
    oldUse.bufUid == newUse.bufUid && oldUse.cbId != newUse.cbId &&
    decide (oldUse.frameIdx < newUse.frameIdx) &&
    ringSlot oldUse.frameIdx oldUse.ringSize == ringSlot newUse.frameIdx newUse.ringSize

def validDiffWitness (oldUse newUse : FrameSlotUse) (d : CpuByteDiff) : Bool :=
  d.exactGpuRead && d.cpuPreVal != d.cpuPostVal &&
    Ivs.contains oldUse.gpuReadIvs d.byteOff && Ivs.contains newUse.cpuWriteIvs d.byteOff

def frameRingTier (edges : List SyncEdge) (oldUse newUse : FrameSlotUse) (diffs : List CpuByteDiff) : Tier :=
  if !sameRingSlot oldUse newUse || !newUse.isCpuWrite ||
     orderedBeforeB edges oldUse.cbId newUse.cbId ||
     !Ivs.overlaps oldUse.gpuReadIvs newUse.cpuWriteIvs then .none
  else if diffs.any (validDiffWitness oldUse newUse) then .definite else .suspect

def cpuWriteDiffTier (unordered : Bool) (d : CpuByteDiff) : Tier :=
  if !unordered then .none
  else if d.exactGpuRead && d.cpuPreVal != d.cpuPostVal then .definite else .suspect

end AIRLean.Hazard.FrameRing
