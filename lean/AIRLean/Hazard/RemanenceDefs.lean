import AIRLean.Hazard.IvsDefs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.HazardRules

/-!
# Multi-Hop Cross-Dispatch Data-Remanence & Indirect-Args Unwritten-Read — runtime definitions

Lightweight runtime definitions decoupled from the proofs in `AIRLean.Hazard.Remanence`.
-/

namespace AIRLean.Hazard.Remanence
open AIRLean.Hazard.Ivs AIRLean.HeapAlias AIRLean.HazardRules

def clearIvs (dirty written : Ivs) : Ivs :=
  written.foldl (fun acc iv => Ivs.subtract acc iv.1 iv.2) dirty

def shiftSlice (xs : Ivs) (srcOff dstOff size : Nat) : Ivs :=
  let sliced := Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))
  sliced.foldl (fun acc iv => Ivs.insert acc (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) Ivs.empty

abbrev RemMap := List (Nat × Ivs)

def lookupIvs (m : RemMap) (uid : Nat) : Ivs := (m.lookup uid).getD Ivs.empty

def setIvs (m : RemMap) (uid : Nat) (xs : Ivs) : RemMap :=
  (uid, xs) :: m.filter (fun p => p.1 != uid)

inductive HopStep where
  | allocUninit (opN uid len : Nat)
  | dispatchWrite (opN uid : Nat) (written : Ivs)
  | blitFill (opN uid lo hi : Nat)
  | blitCopy (opN srcUid dstUid srcOff dstOff size : Nat)
  | heapAlias (opN : Nat) (rPrior rNew : BufRange)
  deriving Repr

def evalStep (m : RemMap) : HopStep → RemMap
  | .allocUninit _ uid len => setIvs m uid (Ivs.singleton 0 len)
  | .dispatchWrite _ uid written => setIvs m uid (clearIvs (lookupIvs m uid) written)
  | .blitFill _ uid lo hi => setIvs m uid (Ivs.subtract (lookupIvs m uid) lo hi)
  | .blitCopy _ srcUid dstUid srcOff dstOff size =>
    setIvs m dstUid (Ivs.union (Ivs.subtract (lookupIvs m dstUid) dstOff (dstOff + size))
      (shiftSlice (lookupIvs m srcUid) srcOff dstOff size))
  | .heapAlias _ rPrior rNew =>
    match aliasOverlap rPrior rNew with
    | some ov =>
      if ov.exact then setIvs m rNew.uid (Ivs.insert (lookupIvs m rNew.uid) ov.offB (ov.offB + ov.span)) else m
    | none => m

def evalChain (init : RemMap) (chain : List HopStep) : RemMap := chain.foldl evalStep init

/-- Valid byte sizes for Metal GPU-written indirect argument buffers (`8`, `12`, `24`). -/
def validIndirectSize (sz : Nat) : Bool := sz == 8 || sz == 12 || sz == 24

def remanenceTier (init : RemMap) (chain : List HopStep) (consumerUid : Nat) (consumed : Ivs)
    (exactChain provenOrigin : Bool) : Tier :=
  if (Ivs.inter (lookupIvs (evalChain init chain) consumerUid) consumed).isEmpty then .none
  else if exactChain && provenOrigin then .definite
  else .suspect

def indirectUnwrittenTier (init : RemMap) (chain : List HopStep) (argsUid argsOff argsSize : Nat)
    (exactChain : Bool) : Tier :=
  if !validIndirectSize argsSize then .none
  else remanenceTier init chain argsUid (Ivs.singleton argsOff (argsOff + argsSize)) exactChain true

end AIRLean.Hazard.Remanence
