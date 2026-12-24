/-!
# Compute↔Render Stage-Exact Ordering, Feedback-Loop & MSAA/Memoryless Verifier
(`AIRLean.Hazard.RenderFeedback`)

Models Metal render pass attachments, memoryless/MSAA resolve rules, and stage-exact
compute↔render synchronization (`MTLStageVertex`, `MTLStageFragment`, `MTLStageDispatch`,
`MTLStageBlit`, `MTLStageObject`, `MTLStageMesh`):

* Detects intra-pass depth/color/stencil feedback loops where the same texture is bound as
  both a writable render attachment and a shader-sampled texture in the same render pass.
* Detects invalid `MTLStorageModeMemoryless` store/load actions (`store`,
  `storeAndMultisampleResolve`, or `load` on a memoryless tile attachment).
* Detects invalid MSAA resolve configurations (missing `resolveTexture`, `sampleCount ≤ 1`
  with resolve store action, or resolving a texture onto itself).
* Verifies stage-exact compute↔render fences/barriers (`afterStages` must intersect producer's
  `MTLStages` and `beforeStages` must intersect consumer's `MTLStages`).
-/

namespace AIRLean.Hazard.RenderFeedback

/-! ## Metal `MTLStages` bitmasks -/

def stageVertex : Nat := 1 <<< 0
def stageFragment : Nat := 1 <<< 1
def stageTile : Nat := 1 <<< 2
def stageObject : Nat := 1 <<< 3
def stageMesh : Nat := 1 <<< 4
def stageDispatch : Nat := 1 <<< 27
def stageBlit : Nat := 1 <<< 28

/-- Render pass attachment slot kind. -/
inductive AttachmentKind where
  | color
  | depth
  | stencil
  deriving Repr, DecidableEq, BEq

/-- `MTLLoadAction` for a render attachment. -/
inductive LoadAction where
  | dontCare
  | load
  | clear
  deriving Repr, DecidableEq, BEq

/-- `MTLStoreAction` for a render attachment. -/
inductive StoreAction where
  | dontCare
  | store
  | multisampleResolve
  | storeAndMultisampleResolve
  | unknown
  deriving Repr, DecidableEq, BEq

/-- `MTLStorageMode` relevant to tile-memory attachment validity. -/
inductive StorageMode where
  | privateMode
  | sharedMode
  | memoryless
  deriving Repr, DecidableEq

/-- One render attachment bound in a `MTLRenderPassDescriptor`. -/
structure Attachment where
  texId : Nat
  kind : AttachmentKind
  loadAction : LoadAction := .clear
  storeAction : StoreAction := .store
  storageMode : StorageMode := .privateMode
  sampleCount : Nat := 1
  resolveTexId? : Option Nat := none
  /-- Whether the pipeline writes to this attachment (always true unless read-only depth/stencil). -/
  writable : Bool := true
  deriving Repr, DecidableEq, BEq

/-- A render pass with its bound attachments and shader-sampled textures. -/
structure RenderPass where
  passId : Nat
  attachments : List Attachment
  sampledTexIds : List Nat := []
  deriving Repr, DecidableEq

/-- A GPU pass operation touching a texture at a specific `MTLStages` bitmask. -/
structure StageOp where
  opId : Nat
  passId : Nat
  pos : Nat
  stageMask : Nat
  texId : Nat
  isWrite : Bool
  deriving Repr, DecidableEq, BEq

/-- A stage-exact fence or barrier ordering `afterStages` in `srcPassId` before
`beforeStages` in `dstPassId`. -/
structure StageBarrier where
  srcPassId : Nat
  dstPassId : Nat
  afterStages : Nat
  beforeStages : Nat
  deriving Repr, DecidableEq, BEq

/-- Whether `b` orders producer `prod` before consumer `cons` with matching stage masks. -/
def StageBarrier.orders (b : StageBarrier) (prod cons : StageOp) : Bool :=
  b.srcPassId == prod.passId &&
  b.dstPassId == cons.passId &&
  (b.afterStages &&& prod.stageMask) != 0 &&
  (b.beforeStages &&& cons.stageMask) != 0

/-- Findings emitted by the render-feedback and stage-ordering verifier. -/
inductive RenderFeedbackFinding where
  | feedbackLoop (passId texId : Nat) (kind : AttachmentKind)
  | memorylessStoreInvalid (passId texId : Nat)
  | memorylessLoadInvalid (passId texId : Nat)
  | msaaResolveInvalid (passId texId : Nat) (reason : String)
  | stageHazard (prodId consId texId : Nat)
  deriving Repr, DecidableEq, BEq

/-- Whether `StoreAction` persists the multisample/color attachment to device memory. -/
def StoreAction.storesAttachment : StoreAction → Bool
  | .store => true
  | .storeAndMultisampleResolve => true
  | _ => false

/-- Whether `StoreAction` performs an MSAA resolve. -/
def StoreAction.resolvesMsaa : StoreAction → Bool
  | .multisampleResolve => true
  | .storeAndMultisampleResolve => true
  | _ => false

/-- Check a single attachment inside `pass` for feedback loops, memoryless errors, and MSAA
resolve misconfigurations. -/
def checkAttachment (pass : RenderPass) (att : Attachment) : List RenderFeedbackFinding :=
  let fb : List RenderFeedbackFinding :=
    if att.writable && pass.sampledTexIds.contains att.texId then
      [.feedbackLoop pass.passId att.texId att.kind]
    else []
  let memStore : List RenderFeedbackFinding :=
    if att.storageMode == .memoryless && att.storeAction.storesAttachment then
      [.memorylessStoreInvalid pass.passId att.texId]
    else []
  let memLoad : List RenderFeedbackFinding :=
    if att.storageMode == .memoryless && att.loadAction == .load then
      [.memorylessLoadInvalid pass.passId att.texId]
    else []
  let msaa : List RenderFeedbackFinding :=
    if att.storeAction.resolvesMsaa then
      if att.sampleCount ≤ 1 then
        [.msaaResolveInvalid pass.passId att.texId "multisampleResolve requires sampleCount > 1"]
      else
        match att.resolveTexId? with
        | none => [.msaaResolveInvalid pass.passId att.texId "missing resolveTexture"]
        | some rtid =>
          if rtid == att.texId then
            [.msaaResolveInvalid pass.passId att.texId "resolveTexture aliases source attachment"]
          else []
    else []
  fb ++ memStore ++ memLoad ++ msaa

/-- Check all attachments of a render pass. -/
def checkRenderPass (pass : RenderPass) : List RenderFeedbackFinding :=
  pass.attachments.flatMap (checkAttachment pass)

/-- Check stage-exact ordering across compute↔render/blit operations touching the same texture. -/
def checkStageHazards (ops : List StageOp) (barriers : List StageBarrier) :
    List RenderFeedbackFinding :=
  ops.flatMap fun prod =>
    ops.filterMap fun cons =>
      if decide (prod.pos < cons.pos) &&
         prod.passId != cons.passId &&
         prod.texId == cons.texId &&
         (prod.isWrite || cons.isWrite) &&
         !(barriers.any fun b => b.orders prod cons) then
        some (.stageHazard prod.opId cons.opId prod.texId)
      else none

/-! ## Soundness Theorems -/

/-- **Feedback-loop detection**: if a writable attachment's texture is simultaneously sampled
in the same render pass, `checkRenderPass` reports `feedbackLoop`. -/
theorem renderFeedback_same_tex_rw_detected
    (pass : RenderPass) (att : Attachment)
    (hatt : att ∈ pass.attachments)
    (hw : att.writable = true)
    (hsamp : pass.sampledTexIds.contains att.texId = true) :
    RenderFeedbackFinding.feedbackLoop pass.passId att.texId att.kind ∈ checkRenderPass pass := by
  unfold checkRenderPass
  rw [List.mem_flatMap]
  refine ⟨att, hatt, ?_⟩
  unfold checkAttachment
  have hmem : att.texId ∈ pass.sampledTexIds := by
    simpa [List.contains_iff_mem] using hsamp
  simp [hw, hmem]

/-- **Memoryless store rejection**: storing a `MTLStorageModeMemoryless` attachment with
`store` or `storeAndMultisampleResolve` is always flagged as `memorylessStoreInvalid`. -/
theorem memoryless_store_invalid
    (pass : RenderPass) (att : Attachment)
    (hatt : att ∈ pass.attachments)
    (hmem : att.storageMode = .memoryless)
    (hstore : att.storeAction.storesAttachment = true) :
    RenderFeedbackFinding.memorylessStoreInvalid pass.passId att.texId ∈ checkRenderPass pass := by
  unfold checkRenderPass
  rw [List.mem_flatMap]
  refine ⟨att, hatt, ?_⟩
  unfold checkAttachment
  simp [hmem, hstore]

/-- **Compute↔Render stage-mask soundness**:
1. A `StageBarrier` orders `prod` before `cons` only when its `afterStages` intersects
   `prod.stageMask` AND its `beforeStages` intersects `cons.stageMask`.
2. If no barrier in `barriers` orders a cross-pass conflicting pair `(prod, cons)` on the same
   texture (`prod.pos < cons.pos`), `checkStageHazards` reports `stageHazard`. -/
theorem renderCompute_stageMask_sound :
    (∀ (b : StageBarrier) (prod cons : StageOp),
      b.orders prod cons = true →
      b.srcPassId = prod.passId ∧
      b.dstPassId = cons.passId ∧
      (b.afterStages &&& prod.stageMask) ≠ 0 ∧
      (b.beforeStages &&& cons.stageMask) ≠ 0) ∧
    (∀ (ops : List StageOp) (barriers : List StageBarrier) (prod cons : StageOp),
      prod ∈ ops → cons ∈ ops →
      prod.pos < cons.pos →
      prod.passId ≠ cons.passId →
      prod.texId = cons.texId →
      (prod.isWrite = true ∨ cons.isWrite = true) →
      (∀ b ∈ barriers, b.orders prod cons = false) →
      RenderFeedbackFinding.stageHazard prod.opId cons.opId prod.texId ∈
        checkStageHazards ops barriers) := by
  constructor
  · intro b prod cons h
    simp only [StageBarrier.orders, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro ops barriers prod cons hp hc hpos hne htex hw hnobar
    have hneB : (prod.passId != cons.passId) = true := bne_iff_ne.mpr hne
    have hwB : (prod.isWrite || cons.isWrite) = true := by
      rcases hw with h | h <;> simp [h]
    have hany : barriers.any (fun b => b.orders prod cons) = false := by
      cases h : barriers.any (fun b => b.orders prod cons)
      · rfl
      · rw [List.any_eq_true] at h
        obtain ⟨b, hb, hbo⟩ := h
        rw [hnobar b hb] at hbo
        cases hbo
    unfold checkStageHazards
    rw [List.mem_flatMap]
    refine ⟨prod, hp, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨cons, hc, ?_⟩
    simp [hpos, hneB, htex, hwB, hany]

end AIRLean.Hazard.RenderFeedback
