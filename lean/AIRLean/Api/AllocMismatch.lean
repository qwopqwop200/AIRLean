/-!
# Unbounded `Nat` Host Allocation-to-Shader Extent & Indirect Bounds Checker (`AIRLean.Api.AllocMismatch`)
-/

namespace AIRLean.Api.AllocMismatch

/-- Exact 32-bit modulus `2^32` in unbounded `Nat`. -/
def U32_MOD : Nat := 4294967296

structure AllocCheckReq where
  bufferName : String
  allocBytes : Nat
  offset : Nat
  elemSize : Nat
  count : Nat
  staticExtent : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AllocFinding where
  | extentOverflow (bufferName : String) (requiredBytes : Nat) (allocBytes : Nat)
  | indirectRangeOob (bufferName : String) (endByte : Nat) (allocBytes : Nat)
  | wrap32HostAlloc (bufferName : String) (trueBytes : Nat) (wrappedBytes : Nat) (allocBytes : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def requiredExtent (offset elemSize count staticExtent : Nat) : Nat :=
  max (offset + elemSize * count) staticExtent

def checkAllocExtent (req : AllocCheckReq) : Option AllocFinding :=
  let need := requiredExtent req.offset req.elemSize req.count req.staticExtent
  if need > req.allocBytes then some (.extentOverflow req.bufferName need req.allocBytes) else none

def checkIndirectRange (bufferName : String) (allocBytes offset elemSize count : Nat) : Option AllocFinding :=
  let endByte := offset + elemSize * count
  if endByte > allocBytes then some (.indirectRangeOob bufferName endByte allocBytes) else none

def detectWrap32 (bufferName : String) (allocBytes elemSize count : Nat) : Option AllocFinding :=
  let trueBytes := elemSize * count
  let wrapped := trueBytes % U32_MOD
  if trueBytes ≥ U32_MOD && allocBytes == wrapped && allocBytes < trueBytes then
    some (.wrap32HostAlloc bufferName trueBytes wrapped allocBytes)
  else none

def checkAll (req : AllocCheckReq) : List AllocFinding :=
  (detectWrap32 req.bufferName req.allocBytes req.elemSize req.count).toList ++
  (checkAllocExtent req).toList ++
  (checkIndirectRange req.bufferName req.allocBytes req.offset req.elemSize req.count).toList

/-! ## Soundness & Exactness Theorems -/

theorem u32_mod_eq : U32_MOD = 2 ^ 32 := by decide

theorem checkAllocExtent_sound (req : AllocCheckReq) (f : AllocFinding)
    (h : checkAllocExtent req = some f) :
    f = .extentOverflow req.bufferName
          (requiredExtent req.offset req.elemSize req.count req.staticExtent)
          req.allocBytes ∧
    (req.offset + req.elemSize * req.count > req.allocBytes ∨ req.staticExtent > req.allocBytes) := by
  simp only [checkAllocExtent] at h; split at h <;> simp_all [requiredExtent] <;> omega

theorem checkAllocExtent_complete (req : AllocCheckReq)
    (hDyn : req.offset + req.elemSize * req.count ≤ req.allocBytes)
    (hStat : req.staticExtent ≤ req.allocBytes) :
    checkAllocExtent req = none := by
  simp [checkAllocExtent, requiredExtent]; omega

theorem checkIndirectRange_sound (bufferName : String) (allocBytes offset elemSize count : Nat)
    (f : AllocFinding) (h : checkIndirectRange bufferName allocBytes offset elemSize count = some f) :
    f = .indirectRangeOob bufferName (offset + elemSize * count) allocBytes ∧
    offset + elemSize * count > allocBytes := by
  simp only [checkIndirectRange] at h; split at h <;> simp_all

theorem checkIndirectRange_exact_iff (bufferName : String) (allocBytes offset elemSize count : Nat) :
    checkIndirectRange bufferName allocBytes offset elemSize count = none ↔
      offset + elemSize * count ≤ allocBytes := by
  simp only [checkIndirectRange]; split <;> simp_all <;> omega

theorem detectWrap32_sound (bufferName : String) (allocBytes elemSize count : Nat)
    (f : AllocFinding) (h : detectWrap32 bufferName allocBytes elemSize count = some f) :
    f = .wrap32HostAlloc bufferName (elemSize * count) ((elemSize * count) % 2 ^ 32) allocBytes ∧
    elemSize * count ≥ 2 ^ 32 ∧ allocBytes = (elemSize * count) % (2 ^ 32) ∧
    allocBytes < elemSize * count := by
  simp only [detectWrap32, u32_mod_eq] at h; split at h <;> simp_all <;> omega

theorem detectWrap32_below_u32_none (bufferName : String) (allocBytes elemSize count : Nat)
    (hlt : elemSize * count < 2 ^ 32) :
    detectWrap32 bufferName allocBytes elemSize count = none := by
  simp [detectWrap32, u32_mod_eq, show ¬(elemSize * count ≥ 2 ^ 32) by omega]

end AIRLean.Api.AllocMismatch
