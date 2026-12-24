import AIRLean.Hazard.Ivs
import AIRLean.Hazard.HazardRules

/-!
# Timing-Independent Frame-Epoch & Triple-Buffering Ring-Buffer Slot-Reuse Verifier

Models multi-frame ring-buffer slots `slot = frameIdx % K`, `presentDrawable` epochs,
completion/semaphore/shared-event synchronization edges between command buffers, and pre/post CPU
byte-diff promotion (`cpuPreVal != cpuPostVal`) on exact GPU-read bytes.

Zero-FP guarantees:
* Synchronized slot reuse (where a verified completion, semaphore, or shared-event chain orders
  `cb_old` before `cb_new`) produces `.none`.
* Disjoint GPU-read vs CPU-write byte intervals produce `.none`.
* An unchanged CPU byte (`cpuPreVal == cpuPostVal`) NEVER promotes to `DEFINITE`.

Headline theorems:
* `frameRing_reuse_sound`
* `cpuWriteDiff_definite_sound`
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

theorem directSync_implies_orderedBeforeB {edges : List SyncEdge} {a b : Nat}
    (h : DirectSync edges a b) : orderedBeforeB edges a b = true := by
  unfold orderedBeforeB
  obtain ⟨e, he, hver, rfl, rfl⟩ := h
  have hmem0 : e.dstCb ∈ edges.filterMap (fun e' =>
      if e'.verified && e'.srcCb == e.srcCb then some e'.dstCb else none) := by
    rw [List.mem_filterMap]
    exact ⟨e, he, by simp [hver]⟩
  have hmono : ∀ (k : Nat) (cur : List Nat), e.dstCb ∈ cur → e.dstCb ∈ syncClosureGo edges k cur := by
    intro k
    induction k with
    | zero => intro cur hc; exact hc
    | succ k ih =>
      intro cur hc
      unfold syncClosureGo
      dsimp only
      split
      · exact hc
      · apply ih
        unfold syncStep
        exact List.mem_append_left _ hc
  exact List.contains_iff_mem.mpr (hmono edges.length _ hmem0)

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

/-- Frame-epoch ring-buffer slot-reuse tier decision:
* `.none` when not a same-slot cross-frame reuse, or a verified completion/semaphore/event edge
  orders `oldUse.cbId` before `newUse.cbId`, or the GPU-read and CPU-write byte ranges are disjoint;
* `.definite` when unordered, overlapping, CPU writes the reused slot, and at least one exact
  GPU-read byte has `cpuPreVal != cpuPostVal`;
* `.suspect` when unordered and overlapping without a differing byte diff witness. -/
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

/-! ## Headline soundness theorems -/

/-- **Soundness of frame-ring slot-reuse (`DEFINITE`)**: a `DEFINITE` ring-buffer reuse verdict
implies:
1. Both frames use the same ring slot `frameIdx % K` on the same buffer with `frame_old < frame_new`;
2. No verified completion/semaphore/event edge orders `cb_old` before `cb_new`;
3. The GPU-read and CPU-write byte ranges overlap at a concrete byte;
4. There exists a witness byte `d ∈ diffs` that is an exact GPU read in the overlapping range with
   `d.cpuPreVal ≠ d.cpuPostVal`. -/
theorem frameRing_reuse_sound {edges : List SyncEdge} {oldUse newUse : FrameSlotUse}
    (hOldWF : WF oldUse.gpuReadIvs) (hNewWF : WF newUse.cpuWriteIvs)
    {diffs : List CpuByteDiff}
    (h : frameRingTier edges oldUse newUse diffs = .definite) :
    0 < oldUse.ringSize ∧
      oldUse.ringSize = newUse.ringSize ∧
      oldUse.bufUid = newUse.bufUid ∧
      oldUse.frameIdx < newUse.frameIdx ∧
      ringSlot oldUse.frameIdx oldUse.ringSize = ringSlot newUse.frameIdx newUse.ringSize ∧
      orderedBeforeB edges oldUse.cbId newUse.cbId = false ∧
      ¬ DirectSync edges oldUse.cbId newUse.cbId ∧
      (∃ b, mem b oldUse.gpuReadIvs ∧ mem b newUse.cpuWriteIvs) ∧
      (∃ d ∈ diffs, d.exactGpuRead = true ∧ d.cpuPreVal ≠ d.cpuPostVal ∧
        mem d.byteOff oldUse.gpuReadIvs ∧ mem d.byteOff newUse.cpuWriteIvs) := by
  unfold frameRingTier at h
  split at h
  · cases h
  rename_i hsame
  have hsame' : sameRingSlot oldUse newUse = true := by
    cases hs : sameRingSlot oldUse newUse
    · simp [hs] at hsame
    · rfl
  split at h
  · cases h
  split at h
  · cases h
  rename_i hord
  have hord' : orderedBeforeB edges oldUse.cbId newUse.cbId = false := by
    cases ho : orderedBeforeB edges oldUse.cbId newUse.cbId
    · rfl
    · exact absurd ho hord
  split at h
  · cases h
  rename_i hov
  have hov' : Ivs.overlaps oldUse.gpuReadIvs newUse.cpuWriteIvs = true := by
    cases ho : Ivs.overlaps oldUse.gpuReadIvs newUse.cpuWriteIvs
    · simp [ho] at hov
    · rfl
  split at h
  · rename_i hdiff
    unfold sameRingSlot at hsame'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hsame'
    obtain ⟨⟨⟨⟨⟨hK, hEqK⟩, hBuf⟩, _hCb⟩, hLt⟩, hSlot⟩ := hsame'
    have hnoDir : ¬ DirectSync edges oldUse.cbId newUse.cbId := fun hd => by
      have := directSync_implies_orderedBeforeB hd
      rw [hord'] at this
      cases this
    have hovMem : ∃ b, mem b oldUse.gpuReadIvs ∧ mem b newUse.cpuWriteIvs :=
      (overlaps_iff hOldWF hNewWF).mp hov'
    rw [List.any_eq_true] at hdiff
    obtain ⟨d, hdMem, hdOk⟩ := hdiff
    unfold validDiffWitness at hdOk
    simp only [Bool.and_eq_true, bne_iff_ne] at hdOk
    obtain ⟨⟨⟨hex, hne⟩, hc1⟩, hc2⟩ := hdOk
    exact ⟨hK, hEqK, hBuf, hLt, hSlot, hord', hnoDir, hovMem,
      ⟨d, hdMem, hex, hne, (contains_iff ..).mp hc1, (contains_iff ..).mp hc2⟩⟩
  · cases h

/-- **Zero-FP for unchanged CPU writes (`cpuWriteDiff_definite_sound`)**:
1. If `cpuPreVal == cpuPostVal`, `cpuWriteDiffTier` NEVER returns `.definite`.
2. If every byte diff in `diffs` has `cpuPreVal == cpuPostVal`, `frameRingTier` NEVER promotes
   to `.definite`. -/
theorem cpuWriteDiff_definite_sound {unordered : Bool} {d : CpuByteDiff}
    (heq : d.cpuPreVal = d.cpuPostVal) :
    cpuWriteDiffTier unordered d ≠ .definite := by
  unfold cpuWriteDiffTier
  split
  · simp
  · simp [heq]

/-- Unchanged bytes across all `diffs` prevent `frameRingTier` from ever returning `.definite`. -/
theorem frameRing_unchanged_never_definite {edges : List SyncEdge} {oldUse newUse : FrameSlotUse}
    {diffs : List CpuByteDiff} (hall : ∀ d ∈ diffs, d.cpuPreVal = d.cpuPostVal) :
    frameRingTier edges oldUse newUse diffs ≠ .definite := by
  unfold frameRingTier
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  have hany : diffs.any (validDiffWitness oldUse newUse) = false := by
    rw [List.any_eq_false]
    intro d hd
    unfold validDiffWitness
    simp [hall d hd]
  simp [hany]

/-- **Zero-FP for synchronized ring reuse**: a direct verified completion/semaphore/event edge from
`oldUse.cbId` to `newUse.cbId` guarantees `frameRingTier = .none`. -/
theorem frameRing_sync_safe {edges : List SyncEdge} {oldUse newUse : FrameSlotUse}
    {diffs : List CpuByteDiff} (hsync : DirectSync edges oldUse.cbId newUse.cbId) :
    frameRingTier edges oldUse newUse diffs = .none := by
  unfold frameRingTier
  split
  · rfl
  split
  · rfl
  have hord := directSync_implies_orderedBeforeB hsync
  simp [hord]

end AIRLean.Hazard.FrameRing
