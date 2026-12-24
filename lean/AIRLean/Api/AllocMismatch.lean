/-!
# Unbounded `Nat` Host Allocation-to-Shader Extent & Indirect Bounds Checker

Checks Metal buffer allocation sizes against shader-required byte extents and indirect-dispatch
byte ranges in unbounded `Nat` arithmetic (immune to 32-bit and 64-bit integer wraparound), and
detects CWE-190 32-bit host allocation overflow (`elemSize * count >= 2^32` wrapped modulo `2^32`
to `allocBytes`).

## Proved Theorems
* `checkAllocExtent_sound`: every extent-overflow finding proves that either `offset + elemSize * count`
  or `staticExtent` strictly exceeds `allocBytes` in exact `Nat`.
* `checkAllocExtent_complete`: safe allocations produce `none`.
* `checkIndirectRange_sound`: every indirect-range OOB finding proves `offset + elemSize * count > allocBytes`
  in exact `Nat`.
* `checkIndirectRange_exact_iff`: unbounded `Nat` exactness characterization (zero wraparound).
* `detectWrap32_sound`: every 32-bit wrap finding proves `elemSize * count ≥ 2^32`,
  `allocBytes = (elemSize * count) % 2^32`, and `allocBytes < elemSize * count`.
* `detectWrap32_below_u32_none`: no false positives when `elemSize * count < 2^32`.
-/

namespace AIRLean.Api.AllocMismatch

/-- Exact 32-bit modulus `2^32` in unbounded `Nat`. -/
def U32_MOD : Nat := 4294967296

/-- Request for host allocation-to-shader extent verification. -/
structure AllocCheckReq where
  bufferName : String
  allocBytes : Nat
  offset : Nat
  elemSize : Nat
  count : Nat
  staticExtent : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Findings produced by the unbounded `Nat` allocation verifier. -/
inductive AllocFinding where
  | extentOverflow (bufferName : String) (requiredBytes : Nat) (allocBytes : Nat)
  | indirectRangeOob (bufferName : String) (endByte : Nat) (allocBytes : Nat)
  | wrap32HostAlloc (bufferName : String) (trueBytes : Nat) (wrappedBytes : Nat) (allocBytes : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Unbounded `Nat` byte extent required by a shader binding: the maximum of the dynamic
`offset + elemSize * count` range and the kernel's `staticExtent`. -/
def requiredExtent (offset elemSize count staticExtent : Nat) : Nat :=
  max (offset + elemSize * count) staticExtent

/-- Check whether `req.allocBytes` covers both `req.offset + req.elemSize * req.count` and
`req.staticExtent` in exact unbounded `Nat`. -/
def checkAllocExtent (req : AllocCheckReq) : Option AllocFinding :=
  let need := requiredExtent req.offset req.elemSize req.count req.staticExtent
  if need > req.allocBytes then
    some (.extentOverflow req.bufferName need req.allocBytes)
  else
    none

/-- Overflow-free indirect buffer bounds checker in unbounded `Nat`. -/
def checkIndirectRange (bufferName : String) (allocBytes offset elemSize count : Nat) :
    Option AllocFinding :=
  let endByte := offset + elemSize * count
  if endByte > allocBytes then
    some (.indirectRangeOob bufferName endByte allocBytes)
  else
    none

/-- Detect CWE-190 32-bit host allocation overflow where `elemSize * count ≥ 2^32` wrapped modulo
`2^32` into `allocBytes`, causing the host to allocate strictly fewer bytes than required. -/
def detectWrap32 (bufferName : String) (allocBytes elemSize count : Nat) :
    Option AllocFinding :=
  let trueBytes := elemSize * count
  let wrapped := trueBytes % U32_MOD
  if trueBytes ≥ U32_MOD && allocBytes == wrapped && allocBytes < trueBytes then
    some (.wrap32HostAlloc bufferName trueBytes wrapped allocBytes)
  else
    none

/-- Run all allocation checks for a binding request. -/
def checkAll (req : AllocCheckReq) : List AllocFinding :=
  let fWrap := (detectWrap32 req.bufferName req.allocBytes req.elemSize req.count).toList
  let fExt := (checkAllocExtent req).toList
  let fInd := (checkIndirectRange req.bufferName req.allocBytes req.offset req.elemSize req.count).toList
  fWrap ++ fExt ++ fInd

/-! ## Soundness & Exactness Theorems -/

theorem u32_mod_eq : U32_MOD = 2 ^ 32 := by decide

/-- Soundness of `checkAllocExtent`: any reported finding witnesses an exact unbounded `Nat`
extent overrun beyond `req.allocBytes`. -/
theorem checkAllocExtent_sound (req : AllocCheckReq) (f : AllocFinding)
    (h : checkAllocExtent req = some f) :
    f = .extentOverflow req.bufferName
          (requiredExtent req.offset req.elemSize req.count req.staticExtent)
          req.allocBytes ∧
    (req.offset + req.elemSize * req.count > req.allocBytes ∨
     req.staticExtent > req.allocBytes) := by
  unfold checkAllocExtent at h
  dsimp +zetaHave only at h
  split at h
  · rename_i hgt
    injection h with hf
    refine ⟨hf.symm, ?_⟩
    unfold requiredExtent at hgt
    omega
  · cases h

/-- Completeness (zero-FP): when `allocBytes` covers both the dynamic range and static extent,
`checkAllocExtent` returns `none`. -/
theorem checkAllocExtent_complete (req : AllocCheckReq)
    (hDyn : req.offset + req.elemSize * req.count ≤ req.allocBytes)
    (hStat : req.staticExtent ≤ req.allocBytes) :
    checkAllocExtent req = none := by
  unfold checkAllocExtent requiredExtent
  have hle : max (req.offset + req.elemSize * req.count) req.staticExtent ≤ req.allocBytes := by omega
  simp [Nat.not_lt.mpr hle]

/-- Soundness of `checkIndirectRange`: any reported finding proves `offset + elemSize * count > allocBytes`
in unbounded `Nat`. -/
theorem checkIndirectRange_sound (bufferName : String) (allocBytes offset elemSize count : Nat)
    (f : AllocFinding) (h : checkIndirectRange bufferName allocBytes offset elemSize count = some f) :
    f = .indirectRangeOob bufferName (offset + elemSize * count) allocBytes ∧
    offset + elemSize * count > allocBytes := by
  unfold checkIndirectRange at h
  dsimp +zetaHave only at h
  split at h
  · rename_i hgt
    injection h with hf
    exact ⟨hf.symm, hgt⟩
  · cases h

/-- Exactness characterization: `checkIndirectRange` returns `none` iff the unbounded `Nat`
byte range fits inside `allocBytes`. -/
theorem checkIndirectRange_exact_iff (bufferName : String) (allocBytes offset elemSize count : Nat) :
    checkIndirectRange bufferName allocBytes offset elemSize count = none ↔
      offset + elemSize * count ≤ allocBytes := by
  unfold checkIndirectRange
  dsimp +zetaHave only
  split
  · rename_i hgt
    constructor
    · intro h; cases h
    · intro hle; omega
  · rename_i hngt
    constructor
    · intro _; omega
    · intro _; rfl

/-- Soundness of `detectWrap32`: any reported CWE-190 finding proves exact 32-bit overflow
and under-allocation (`elemSize * count ≥ 2^32`, `allocBytes = (elemSize * count) % 2^32`,
and `allocBytes < elemSize * count`). -/
theorem detectWrap32_sound (bufferName : String) (allocBytes elemSize count : Nat)
    (f : AllocFinding) (h : detectWrap32 bufferName allocBytes elemSize count = some f) :
    f = .wrap32HostAlloc bufferName (elemSize * count) ((elemSize * count) % 2 ^ 32) allocBytes ∧
    elemSize * count ≥ 2 ^ 32 ∧
    allocBytes = (elemSize * count) % (2 ^ 32) ∧
    allocBytes < elemSize * count := by
  unfold detectWrap32 at h
  dsimp +zetaHave only at h
  split at h
  · rename_i hcond
    injection h with hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hge, hwrap⟩, hlt⟩
    rw [u32_mod_eq] at hf hge hwrap
    exact ⟨hf.symm, hge, hwrap, hlt⟩
  · cases h

/-- Zero-FP guard: when `elemSize * count < 2^32`, `detectWrap32` never reports a wraparound. -/
theorem detectWrap32_below_u32_none (bufferName : String) (allocBytes elemSize count : Nat)
    (hlt : elemSize * count < 2 ^ 32) :
    detectWrap32 bufferName allocBytes elemSize count = none := by
  unfold detectWrap32
  rw [u32_mod_eq]
  have hnot : ¬ (elemSize * count ≥ 2 ^ 32) := by omega
  simp [hnot]

end AIRLean.Api.AllocMismatch
