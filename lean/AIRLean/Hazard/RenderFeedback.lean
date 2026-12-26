/-!
# Compute↔Render Stage-Exact Ordering, Feedback-Loop & MSAA/Memoryless Verifier

Detects intra-pass feedback loops, invalid `MTLStorageModeMemoryless` load/store actions,
invalid MSAA resolve configurations, and unordered cross-pass compute↔render stage hazards.
-/

namespace AIRLean.Hazard.RenderFeedback

inductive AttachmentKind where
  | color | depth | stencil
  deriving Repr, DecidableEq, BEq

inductive LoadAction where
  | dontCare | load | clear
  deriving Repr, DecidableEq, BEq

inductive StoreAction where
  | dontCare | store | multisampleResolve | storeAndMultisampleResolve | unknown
  deriving Repr, DecidableEq, BEq

inductive StorageMode where
  | privateMode | sharedMode | memoryless
  deriving Repr, DecidableEq

structure Attachment where
  texId : Nat
  kind : AttachmentKind
  loadAction : LoadAction := .clear
  storeAction : StoreAction := .store
  storageMode : StorageMode := .privateMode
  sampleCount : Nat := 1
  resolveTexId? : Option Nat := none
  writable : Bool := true
  deriving Repr, DecidableEq, BEq

structure RenderPass where
  passId : Nat
  attachments : List Attachment
  sampledTexIds : List Nat := []
  deriving Repr, DecidableEq

structure StageOp where
  opId : Nat
  passId : Nat
  pos : Nat
  stageMask : Nat
  texId : Nat
  isWrite : Bool
  deriving Repr, DecidableEq, BEq

structure StageBarrier where
  srcPassId : Nat
  dstPassId : Nat
  afterStages : Nat
  beforeStages : Nat
  deriving Repr, DecidableEq, BEq

def StageBarrier.orders (b : StageBarrier) (prod cons : StageOp) : Bool :=
  b.srcPassId == prod.passId && b.dstPassId == cons.passId &&
  (b.afterStages &&& prod.stageMask) != 0 && (b.beforeStages &&& cons.stageMask) != 0

inductive RenderFeedbackFinding where
  | feedbackLoop (passId texId : Nat) (kind : AttachmentKind)
  | memorylessStoreInvalid (passId texId : Nat)
  | memorylessLoadInvalid (passId texId : Nat)
  | msaaResolveInvalid (passId texId : Nat) (reason : String)
  | stageHazard (prodId consId texId : Nat)
  deriving Repr, DecidableEq, BEq

def StoreAction.storesAttachment : StoreAction → Bool
  | .store | .storeAndMultisampleResolve => true
  | _ => false

def StoreAction.resolvesMsaa : StoreAction → Bool
  | .multisampleResolve | .storeAndMultisampleResolve => true
  | _ => false

def checkAttachment (pass : RenderPass) (att : Attachment) : List RenderFeedbackFinding :=
  (if att.writable && pass.sampledTexIds.contains att.texId then [.feedbackLoop pass.passId att.texId att.kind] else []) ++
  (if att.storageMode == .memoryless && att.storeAction.storesAttachment then [.memorylessStoreInvalid pass.passId att.texId] else []) ++
  (if att.storageMode == .memoryless && att.loadAction == .load then [.memorylessLoadInvalid pass.passId att.texId] else []) ++
  (if !att.storeAction.resolvesMsaa then []
   else if att.sampleCount ≤ 1 then [.msaaResolveInvalid pass.passId att.texId "multisampleResolve requires sampleCount > 1"]
   else match att.resolveTexId? with
     | none => [.msaaResolveInvalid pass.passId att.texId "missing resolveTexture"]
     | some rtid => if rtid == att.texId then [.msaaResolveInvalid pass.passId att.texId "resolveTexture aliases source attachment"] else [])

def checkRenderPass (pass : RenderPass) : List RenderFeedbackFinding :=
  pass.attachments.flatMap (checkAttachment pass)

def checkStageHazards (ops : List StageOp) (barriers : List StageBarrier) : List RenderFeedbackFinding :=
  ops.flatMap fun prod => ops.filterMap fun cons =>
    if decide (prod.pos < cons.pos) && prod.passId != cons.passId && prod.texId == cons.texId &&
       (prod.isWrite || cons.isWrite) && !(barriers.any fun b => b.orders prod cons) then
      some (.stageHazard prod.opId cons.opId prod.texId)
    else none

/-! ## Soundness Theorems -/

theorem renderFeedback_same_tex_rw_detected (pass : RenderPass) (att : Attachment)
    (hatt : att ∈ pass.attachments) (hw : att.writable = true)
    (hsamp : pass.sampledTexIds.contains att.texId = true) :
    RenderFeedbackFinding.feedbackLoop pass.passId att.texId att.kind ∈ checkRenderPass pass :=
  List.mem_flatMap.mpr ⟨att, hatt, by simp [checkAttachment, hw, List.contains_iff_mem.mp hsamp]⟩

theorem memoryless_store_invalid (pass : RenderPass) (att : Attachment)
    (hatt : att ∈ pass.attachments) (hmem : att.storageMode = .memoryless)
    (hstore : att.storeAction.storesAttachment = true) :
    RenderFeedbackFinding.memorylessStoreInvalid pass.passId att.texId ∈ checkRenderPass pass :=
  List.mem_flatMap.mpr ⟨att, hatt, by simp [checkAttachment, hmem, hstore]⟩

theorem renderCompute_stageMask_sound :
    (∀ (b : StageBarrier) (prod cons : StageOp),
      b.orders prod cons = true →
      b.srcPassId = prod.passId ∧ b.dstPassId = cons.passId ∧
      (b.afterStages &&& prod.stageMask) ≠ 0 ∧ (b.beforeStages &&& cons.stageMask) ≠ 0) ∧
    (∀ (ops : List StageOp) (barriers : List StageBarrier) (prod cons : StageOp),
      prod ∈ ops → cons ∈ ops → prod.pos < cons.pos → prod.passId ≠ cons.passId →
      prod.texId = cons.texId → (prod.isWrite = true ∨ cons.isWrite = true) →
      (∀ b ∈ barriers, b.orders prod cons = false) →
      RenderFeedbackFinding.stageHazard prod.opId cons.opId prod.texId ∈ checkStageHazards ops barriers) := by
  refine ⟨fun b prod cons h => ?_, fun ops barriers prod cons hp hc hpos hne htex hw hnobar => ?_⟩
  · simp only [StageBarrier.orders, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · refine List.mem_flatMap.mpr ⟨prod, hp, List.mem_filterMap.mpr ⟨cons, hc, ?_⟩⟩
    have hany : barriers.any (fun b => b.orders prod cons) = false :=
      List.any_eq_false.mpr fun b hb => by simp [hnobar b hb]
    have hwB : (prod.isWrite || cons.isWrite) = true := by rcases hw with h | h <;> simp [h]
    simp [hpos, bne_iff_ne.mpr hne, htex, hwB, hany]

end AIRLean.Hazard.RenderFeedback
