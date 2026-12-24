import AIRLean.Api.ApiRules

/-!
# Bindless `MTLArgumentEncoder [[id(N)]]` Slot/Type/Alignment/Usage/Residency & `MTLResidencySet` UAF Verifier

Models every encoded slot `[[id(N)]]` in a Metal argument buffer (`ArgBufSlot`) against compiled
reflection and residency metadata (`ReflectedSlot`):
* Slot kind (`buffer`, `texture`, `sampler`, `accel`, `vft`, `ift`, `constant`), texture type,
  and byte-offset / pointer alignment mismatches;
* Missing `useResource:` / `useHeap:` / `MTLResidencySet` residency;
* Under-declared `MTLResourceUsage` bitmasks (`read = 1`, `write = 2`, `sample = 4`);
* Bindless use-after-free / eviction (`argAccessProven = true ∧ freedOrEvicted = true`).

Zero-FP guarantees:
* Every `DEFINITE` bindless UAF requires `argAccessProven = true` (unused or dead-code slots in an
  argument buffer are never promoted to `DEFINITE`).
* Every `DEFINITE` missing-residency finding requires `censusComplete = true` (grounded in
  `AIRLean.ApiRules.residency_complete`) and `argAccessProven = true`.
* Properly typed, aligned, resident, live slots produce `.none`.

Headline theorems:
* `argBuf_residency_sound`
* `argBuf_uaf_requires_proven_access`
* `argBuf_slotType_sound`
-/

namespace AIRLean.Api.ArgBufCheck
open AIRLean.ApiRules

/-! ## Argument-buffer slot & reflection model -/

/-- Resource/value kind encoded at an argument buffer slot `[[id(N)]]`. -/
inductive ArgKind where
  | buffer
  | texture
  | sampler
  | accel      -- MTLAccelerationStructure
  | vft        -- MTLVisibleFunctionTable
  | ift        -- MTLIntersectionFunctionTable
  | constant   -- inline constant data
  deriving DecidableEq, Repr

/-- Texture dimensionality (`MTLTextureType`) for texture slots. -/
inductive TexType where
  | tex1D
  | tex1DArray
  | tex2D
  | tex2DArray
  | tex2DMultisample
  | texCube
  | texCubeArray
  | tex3D
  | texBuffer
  | any
  deriving DecidableEq, Repr

/-- Whether an `ArgKind` references an indirect GPU resource requiring residency and lifetime
tracking (inline `constant` and embedded `sampler` states do not require heap residency). -/
def ArgKind.needsResidency : ArgKind → Bool
  | .buffer | .texture | .accel | .vft | .ift => true
  | .sampler | .constant => false

/-- `MTLResourceUsage` bit constants. -/
def usageRead : Nat := 1
def usageWrite : Nat := 2
def usageSample : Nat := 4

/-- One encoded slot in a Metal argument buffer (`MTLArgumentEncoder` or direct GPU pointer write). -/
structure ArgBufSlot where
  argbufUid : Nat
  slotIdx : Nat
  byteOff : Nat
  kind : ArgKind
  targetUid : Nat
  align : Nat
  texType : TexType
  resident : Bool
  usageMask : Nat
  freedOrEvicted : Bool
  deriving DecidableEq, Repr

/-- Compiled kernel reflection & residency-census context for slot `slotIdx`. -/
structure ReflectedSlot where
  slotIdx : Nat
  expectedKind : ArgKind
  requiredAlign : Nat
  expectedTexType : TexType
  requiredUsage : Nat
  argAccessProven : Bool
  censusComplete : Bool
  deriving DecidableEq, Repr

/-! ## Decision rules -/

/-- Whether slot `slot` mismatches `refl`'s kind, texture dimensionality, or alignment requirement. -/
def hasKindMismatch (slot : ArgBufSlot) (refl : ReflectedSlot) : Bool :=
  slot.kind != refl.expectedKind

def hasTexTypeMismatch (slot : ArgBufSlot) (refl : ReflectedSlot) : Bool :=
  slot.kind == .texture && refl.expectedKind == .texture &&
    refl.expectedTexType != .any && slot.texType != refl.expectedTexType

def hasAlignMismatch (slot : ArgBufSlot) (refl : ReflectedSlot) : Bool :=
  decide (0 < refl.requiredAlign) &&
    (slot.byteOff % refl.requiredAlign != 0 || slot.align % refl.requiredAlign != 0)

def hasSlotTypeMismatch (slot : ArgBufSlot) (refl : ReflectedSlot) : Bool :=
  hasKindMismatch slot refl || hasTexTypeMismatch slot refl || hasAlignMismatch slot refl

/-- Tier decision for `[[id(N)]]` slot-kind / texture-type / alignment mismatch. -/
def slotTypeMismatchTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  if slot.slotIdx != refl.slotIdx then .none
  else if !hasSlotTypeMismatch slot refl then .none
  else if refl.argAccessProven then .definite
  else .suspect

/-- Tier decision for missing `useResource:` / `useHeap:` / `MTLResidencySet` residency on an
argument-buffer slot. -/
def residencyTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  if slot.slotIdx != refl.slotIdx then .none
  else if !slot.kind.needsResidency || slot.resident then .none
  else if refl.argAccessProven && refl.censusComplete then .definite
  else .suspect

/-- Tier decision for under-declared `MTLResourceUsage` bitmask on a resident slot. -/
def usageTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  if slot.slotIdx != refl.slotIdx then .none
  else if !slot.kind.needsResidency then .none
  else if (slot.usageMask &&& refl.requiredUsage) == refl.requiredUsage then .none
  else if refl.argAccessProven && refl.censusComplete then .definite
  else .suspect

/-- Tier decision for bindless `MTLResidencySet` / argument-buffer use-after-free / eviction. -/
def bindlessUafTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  if slot.slotIdx != refl.slotIdx then .none
  else if !slot.kind.needsResidency || !slot.freedOrEvicted then .none
  else if refl.argAccessProven then .definite
  else .suspect

/-- Combined worst-tier check over one `(slot, refl)` pair. -/
def combineTier (a b : Tier) : Tier :=
  match a, b with
  | .definite, _ | _, .definite => .definite
  | .suspect, _ | _, .suspect => .suspect
  | .none, .none => .none

def checkSlotTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  combineTier (slotTypeMismatchTier slot refl)
    (combineTier (residencyTier slot refl)
      (combineTier (usageTier slot refl) (bindlessUafTier slot refl)))

/-! ## Headline soundness theorems -/

/-- **Soundness of bindless residency check (`argBuf_residency_sound`)**:
1. A `DEFINITE` missing-residency verdict implies matching slot index, a resource kind requiring
   residency, `slot.resident = false`, proven kernel dereference (`argAccessProven = true`), and
   a complete residency census (`censusComplete = true`).
2. Any resident slot (`slot.resident = true`) always produces `.none` (zero false positives). -/
theorem argBuf_residency_sound :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      residencyTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧
      slot.kind.needsResidency = true ∧
      slot.resident = false ∧
      refl.argAccessProven = true ∧
      refl.censusComplete = true) ∧
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      slot.resident = true → residencyTier slot refl = .none) := by
  constructor
  · intro slot refl h
    unfold residencyTier at h
    split at h
    · cases h
    rename_i hidx
    split at h
    · cases h
    rename_i hneed
    split at h
    · rename_i hcond
      have hidx' : slot.slotIdx = refl.slotIdx := by
        cases heq : (slot.slotIdx == refl.slotIdx)
        · simp [bne, heq] at hidx
        · exact beq_iff_eq.mp heq
      have hnr : slot.kind.needsResidency = true ∧ slot.resident = false := by
        cases hn : slot.kind.needsResidency <;> cases hr : slot.resident <;> simp_all
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hidx', hnr.1, hnr.2, hcond.1, hcond.2⟩
    · cases h
  · intro slot refl hres
    unfold residencyTier
    split
    · rfl
    · simp [hres]

/-- **Soundness of bindless UAF (`argBuf_uaf_requires_proven_access`)**:
1. A `DEFINITE` bindless UAF requires `refl.argAccessProven = true`, `slot.freedOrEvicted = true`,
   and `slot.kind.needsResidency = true`.
2. Without proven kernel access (`refl.argAccessProven = false`), `bindlessUafTier` NEVER returns
   `.definite` (zero false positives on dead/unused bindless table entries). -/
theorem argBuf_uaf_requires_proven_access :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      bindlessUafTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧
      slot.kind.needsResidency = true ∧
      slot.freedOrEvicted = true ∧
      refl.argAccessProven = true) ∧
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      refl.argAccessProven = false → bindlessUafTier slot refl ≠ .definite) := by
  constructor
  · intro slot refl h
    unfold bindlessUafTier at h
    split at h
    · cases h
    rename_i hidx
    split at h
    · cases h
    rename_i hlive
    split at h
    · rename_i hacc
      have hidx' : slot.slotIdx = refl.slotIdx := by
        cases heq : (slot.slotIdx == refl.slotIdx)
        · simp [bne, heq] at hidx
        · exact beq_iff_eq.mp heq
      have hnf : slot.kind.needsResidency = true ∧ slot.freedOrEvicted = true := by
        cases hn : slot.kind.needsResidency <;> cases hf : slot.freedOrEvicted <;> simp_all
      exact ⟨hidx', hnf.1, hnf.2, hacc⟩
    · cases h
  · intro slot refl hno
    unfold bindlessUafTier
    split
    · simp
    split
    · simp
    · simp [hno]

/-- **Soundness of `[[id(N)]]` slot-type / texture-type / alignment check (`argBuf_slotType_sound`)**:
1. A `DEFINITE` slot mismatch implies `refl.argAccessProven = true` and at least one concrete
   violation: kind mismatch, texture dimensionality mismatch, or alignment violation.
2. When kind, texture type, and alignment all conform to compiled reflection, `slotTypeMismatchTier`
   returns `.none` (zero false positives). -/
theorem argBuf_slotType_sound :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      slotTypeMismatchTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧
      refl.argAccessProven = true ∧
      (slot.kind ≠ refl.expectedKind ∨
       (slot.kind = .texture ∧ refl.expectedKind = .texture ∧
        refl.expectedTexType ≠ .any ∧ slot.texType ≠ refl.expectedTexType) ∨
       (0 < refl.requiredAlign ∧
        (slot.byteOff % refl.requiredAlign ≠ 0 ∨ slot.align % refl.requiredAlign ≠ 0)))) ∧
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      slot.kind = refl.expectedKind →
      (refl.expectedTexType = .any ∨ slot.texType = refl.expectedTexType) →
      (refl.requiredAlign = 0 ∨
        (slot.byteOff % refl.requiredAlign = 0 ∧ slot.align % refl.requiredAlign = 0)) →
      slotTypeMismatchTier slot refl = .none) := by
  constructor
  · intro slot refl h
    unfold slotTypeMismatchTier at h
    split at h
    · cases h
    rename_i hidx
    split at h
    · cases h
    rename_i hmis
    split at h
    · rename_i hacc
      have hidx' : slot.slotIdx = refl.slotIdx := by
        cases heq : (slot.slotIdx == refl.slotIdx)
        · simp [bne, heq] at hidx
        · exact beq_iff_eq.mp heq
      have hmis' : hasSlotTypeMismatch slot refl = true := by
        cases hm : hasSlotTypeMismatch slot refl
        · simp [hm] at hmis
        · rfl
      refine ⟨hidx', hacc, ?_⟩
      unfold hasSlotTypeMismatch hasKindMismatch hasTexTypeMismatch hasAlignMismatch at hmis'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hmis'
      rcases hmis' with (hk | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨hpos, hal⟩
      · exact Or.inl hk
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
      · exact Or.inr (Or.inr ⟨hpos, hal⟩)
    · cases h
  · intro slot refl hk htex hal
    unfold slotTypeMismatchTier hasSlotTypeMismatch hasKindMismatch hasTexTypeMismatch hasAlignMismatch
    split
    · rfl
    · have h1 : (slot.kind != refl.expectedKind) = false := by simp [hk]
      have h2 : (slot.kind == ArgKind.texture && refl.expectedKind == ArgKind.texture &&
          refl.expectedTexType != TexType.any && slot.texType != refl.expectedTexType) = false := by
        rcases htex with ha | heq
        · simp [ha]
        · simp [heq]
      have h3 : (decide (0 < refl.requiredAlign) &&
          (slot.byteOff % refl.requiredAlign != 0 || slot.align % refl.requiredAlign != 0)) = false := by
        rcases hal with h0 | ⟨hb, ha⟩
        · simp [h0]
        · simp [hb, ha]
      simp [h1, h2, h3]

end AIRLean.Api.ArgBufCheck
