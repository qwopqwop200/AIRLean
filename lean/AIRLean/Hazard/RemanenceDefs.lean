import AIRLean.Hazard.IvsDefs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.HazardRules

/-!
# Multi-Hop Cross-Dispatch Data-Remanence & Indirect-Args Unwritten-Read — runtime definitions

Lightweight runtime definitions decoupled from the proofs in `AIRLean.Hazard.Remanence`.
-/

namespace AIRLean.Hazard.Remanence
open AIRLean.Hazard.Ivs
open AIRLean.HeapAlias
open AIRLean.HazardRules

/-! ## Interval-set helpers -/

/-- Clear every interval in `written` from `dirty`. -/
def clearIvs (dirty written : Ivs) : Ivs :=
  written.foldl (fun acc iv => Ivs.subtract acc iv.1 iv.2) dirty

/-- Shift an interval set `xs` bounded within `[srcOff, srcOff + size)` into `[dstOff, dstOff + size)`
via a blit copy. -/
def shiftSlice (xs : Ivs) (srcOff dstOff size : Nat) : Ivs :=
  let sliced := Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))
  sliced.foldl (fun acc iv => Ivs.insert acc (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) Ivs.empty

/-! ## Multi-hop provenance state & steps -/

/-- Association map from buffer `uid` to its canonical dirty/remanent byte intervals `Ivs`. -/
abbrev RemMap := List (Nat × Ivs)

/-- Lookup the dirty/remanent byte intervals of buffer `uid` (empty if absent). -/
def lookupIvs (m : RemMap) (uid : Nat) : Ivs :=
  match m.lookup uid with
  | some xs => xs
  | none => Ivs.empty

/-- Update buffer `uid`'s dirty/remanent byte intervals in `m`. -/
def setIvs (m : RemMap) (uid : Nat) (xs : Ivs) : RemMap :=
  (uid, xs) :: m.filter (fun p => p.1 != uid)

/-- Every interval set stored in `m` satisfies `Ivs.WF`. -/
def MapWF (m : RemMap) : Prop := ∀ p ∈ m, WF p.2

/-- One step in a cross-dispatch / blit / placement-heap provenance chain. -/
inductive HopStep where
  /-- A freshly allocated uninitialized buffer of `len` bytes. -/
  | allocUninit (opN uid len : Nat)
  /-- A complete exact dispatch write of intervals `written` to buffer `uid`. -/
  | dispatchWrite (opN uid : Nat) (written : Ivs)
  /-- A blit `fillBuffer` clearing `[lo, hi)` on `uid`. -/
  | blitFill (opN uid lo hi : Nat)
  /-- A blit `copyFromBuffer` propagating dirty bytes from `(srcUid, srcOff)` to `(dstUid, dstOff)`. -/
  | blitCopy (opN srcUid dstUid srcOff dstOff size : Nat)
  /-- A `MTLHeap` `makeAliasable` / placement reuse from `rPrior` to `rNew`: when exact physical
      overlap exists (`aliasOverlap rPrior rNew = some ov`, `ov.exact = true`), `[ov.offB, ov.offB + ov.span)`
      on `rNew.uid` carries remanent bytes from `rPrior`. -/
  | heapAlias (opN : Nat) (rPrior rNew : BufRange)
  deriving Repr

/-- Apply one provenance step to the dirty-byte map. -/
def evalStep (m : RemMap) : HopStep → RemMap
  | .allocUninit _ uid len =>
    setIvs m uid (Ivs.singleton 0 len)
  | .dispatchWrite _ uid written =>
    setIvs m uid (clearIvs (lookupIvs m uid) written)
  | .blitFill _ uid lo hi =>
    setIvs m uid (Ivs.subtract (lookupIvs m uid) lo hi)
  | .blitCopy _ srcUid dstUid srcOff dstOff size =>
    let srcDirty := lookupIvs m srcUid
    let dstDirty := lookupIvs m dstUid
    let cleared := Ivs.subtract dstDirty dstOff (dstOff + size)
    let copied := shiftSlice srcDirty srcOff dstOff size
    setIvs m dstUid (Ivs.union cleared copied)
  | .heapAlias _ rPrior rNew =>
    match aliasOverlap rPrior rNew with
    | some ov =>
      if ov.exact then
        let cur := lookupIvs m rNew.uid
        setIvs m rNew.uid (Ivs.insert cur ov.offB (ov.offB + ov.span))
      else m
    | none => m

/-- Evaluate a multi-hop provenance chain in program order. -/
def evalChain (init : RemMap) (chain : List HopStep) : RemMap :=
  chain.foldl evalStep init

/-! ## Decision rules (`remanence_chain` and `indirect_unwritten_read`) -/

/-- Valid byte sizes for Metal GPU-written indirect argument buffers:
- 8 bytes: `MTLIndirectCommandBufferExecutionRange`
- 12 bytes: `MTLDispatchThreadgroupsIndirectArguments`
- 24 bytes: `MTLStageInRegionIndirectArguments` -/
def validIndirectSize (sz : Nat) : Bool :=
  sz == 8 || sz == 12 || sz == 24

/-- Decision rule for `remanence_chain`: returns `.none` when no consumed byte remains dirty,
`.definite` only when an unbroken exact chain (`exactChain = true`) with proven uninit/alias
origin (`provenOrigin = true`) leaves at least one consumed byte dirty, else `.suspect`. -/
def remanenceTier (init : RemMap) (chain : List HopStep) (consumerUid : Nat) (consumed : Ivs)
    (exactChain provenOrigin : Bool) : Tier :=
  let finalDirty := lookupIvs (evalChain init chain) consumerUid
  let rem := Ivs.inter finalDirty consumed
  if rem.isEmpty then .none
  else if exactChain && provenOrigin then .definite
  else .suspect

/-- Decision rule for `indirect_unwritten_read`: checks whether an indirect dispatch arguments or
ICB execution-range buffer `[argsOff, argsOff + argsSize)` (`argsSize ∈ {8, 12, 24}`) still has
at least one unwritten/remanent byte when consumed by an indirect launch. -/
def indirectUnwrittenTier (init : RemMap) (chain : List HopStep) (argsUid argsOff argsSize : Nat)
    (exactChain : Bool) : Tier :=
  if !validIndirectSize argsSize then .none
  else
    let finalDirty := lookupIvs (evalChain init chain) argsUid
    let consumed := Ivs.singleton argsOff (argsOff + argsSize)
    let rem := Ivs.inter finalDirty consumed
    if rem.isEmpty then .none
    else if exactChain then .definite
    else .suspect

end AIRLean.Hazard.Remanence
