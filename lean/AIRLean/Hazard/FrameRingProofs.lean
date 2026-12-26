import AIRLean.Hazard.FrameRing
import AIRLean.Hazard.TraceExtract
import AIRLean.Hazard.Ivs

/-!
# Soundness proofs for `AIRLean.Hazard.FrameRing`

Zero-FP guarantees decoupled from the runtime definitions in `AIRLean.Hazard.FrameRing` so
`AirleanBin` depends only on `IvsDefs` and not the interval proof module `Ivs`.
-/

namespace AIRLean.Hazard.FrameRing
open AIRLean.Hazard.Ivs
open AIRLean.HazardRules

theorem directSync_implies_orderedBeforeB {edges : List SyncEdge} {a b : Nat}
    (h : DirectSync edges a b) : orderedBeforeB edges a b = true := by
  unfold orderedBeforeB
  obtain ⟨e, he, hver, rfl, rfl⟩ := h
  have hmem0 : e.dstCb ∈ edges.filterMap (fun e' =>
      if e'.verified && e'.srcCb == e.srcCb then some e'.dstCb else none) :=
    List.mem_filterMap.mpr ⟨e, he, by simp [hver]⟩
  have hmono : ∀ (k : Nat) (cur : List Nat), e.dstCb ∈ cur → e.dstCb ∈ syncClosureGo edges k cur := by
    intro k; induction k with
    | zero => exact fun _ hc => hc
    | succ k ih =>
      intro cur hc; unfold syncClosureGo; dsimp only
      split
      · exact hc
      · exact ih _ (List.mem_append_left _ hc)
  exact List.contains_iff_mem.mpr (hmono edges.length _ hmem0)

/-- **Soundness of frame-ring slot-reuse (`DEFINITE`)**. -/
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
  have ⟨hsame, hord, hov, hdiff⟩ :
      sameRingSlot oldUse newUse = true ∧
      orderedBeforeB edges oldUse.cbId newUse.cbId = false ∧
      Ivs.overlaps oldUse.gpuReadIvs newUse.cpuWriteIvs = true ∧
      diffs.any (validDiffWitness oldUse newUse) = true := by
    unfold frameRingTier at h; grind
  unfold sameRingSlot at hsame
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hsame
  obtain ⟨⟨⟨⟨⟨hK, hEqK⟩, hBuf⟩, _⟩, hLt⟩, hSlot⟩ := hsame
  obtain ⟨d, hdMem, hdOk⟩ := List.any_eq_true.mp hdiff
  unfold validDiffWitness at hdOk
  simp only [Bool.and_eq_true, bne_iff_ne] at hdOk
  obtain ⟨⟨⟨hex, hne⟩, hc1⟩, hc2⟩ := hdOk
  exact ⟨hK, hEqK, hBuf, hLt, hSlot, hord,
    (fun hd => by rw [directSync_implies_orderedBeforeB hd] at hord; cases hord),
    (overlaps_iff hOldWF hNewWF).mp hov,
    ⟨d, hdMem, hex, hne, (contains_iff ..).mp hc1, (contains_iff ..).mp hc2⟩⟩

/-- **Zero-FP for unchanged CPU writes (`cpuWriteDiff_definite_sound`)**. -/
theorem cpuWriteDiff_definite_sound {unordered : Bool} {d : CpuByteDiff}
    (heq : d.cpuPreVal = d.cpuPostVal) :
    cpuWriteDiffTier unordered d ≠ .definite := by
  unfold cpuWriteDiffTier; grind

/-- Unchanged bytes across all `diffs` prevent `frameRingTier` from ever returning `.definite`. -/
theorem frameRing_unchanged_never_definite {edges : List SyncEdge} {oldUse newUse : FrameSlotUse}
    {diffs : List CpuByteDiff} (hall : ∀ d ∈ diffs, d.cpuPreVal = d.cpuPostVal) :
    frameRingTier edges oldUse newUse diffs ≠ .definite := by
  have hany : diffs.any (validDiffWitness oldUse newUse) = false :=
    List.any_eq_false.mpr fun d hd => by unfold validDiffWitness; simp [hall d hd]
  unfold frameRingTier; grind

/-- **Zero-FP for synchronized ring reuse**: a direct verified sync edge forces `.none`. -/
theorem frameRing_sync_safe {edges : List SyncEdge} {oldUse newUse : FrameSlotUse}
    {diffs : List CpuByteDiff} (hsync : DirectSync edges oldUse.cbId newUse.cbId) :
    frameRingTier edges oldUse newUse diffs = .none := by
  have hord := directSync_implies_orderedBeforeB hsync
  unfold frameRingTier; grind

end AIRLean.Hazard.FrameRing

namespace AIRLean.Hazard.TraceExtract
open AIRLean.Hazard.Ivs

theorem wf_ivsFromRuns (runs : List Iv) : WF (ivsFromRuns runs) := by
  unfold ivsFromRuns
  exact wf_foldl_insert wf_empty

end AIRLean.Hazard.TraceExtract
