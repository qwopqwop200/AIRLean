import AIRLean.Api.ApiRules

/-!
# Bindless `MTLArgumentEncoder [[id(N)]]` Slot/Type/Alignment/Usage/Residency & `MTLResidencySet` UAF Verifier (`AIRLean.Api.ArgBufCheck`)
-/

namespace AIRLean.Api.ArgBufCheck
open AIRLean.ApiRules

inductive ArgKind where
  | buffer | texture | sampler | accel | vft | ift | constant
  deriving DecidableEq, Repr

inductive TexType where
  | tex1D | tex1DArray | tex2D | tex2DArray | tex2DMultisample
  | texCube | texCubeArray | tex3D | texBuffer | any
  deriving DecidableEq, Repr

def ArgKind.needsResidency : ArgKind → Bool
  | .buffer | .texture | .accel | .vft | .ift => true
  | .sampler | .constant => false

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

private def slotTier (slot : ArgBufSlot) (refl : ReflectedSlot) (skip defOk : Bool) : Tier :=
  if slot.slotIdx != refl.slotIdx || skip then .none else if defOk then .definite else .suspect

def slotTypeMismatchTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  slotTier slot refl (!hasSlotTypeMismatch slot refl) refl.argAccessProven

def residencyTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  slotTier slot refl (!slot.kind.needsResidency || slot.resident) (refl.argAccessProven && refl.censusComplete)

def usageTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  slotTier slot refl (!slot.kind.needsResidency || (slot.usageMask &&& refl.requiredUsage) == refl.requiredUsage)
    (refl.argAccessProven && refl.censusComplete)

def bindlessUafTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  slotTier slot refl (!slot.kind.needsResidency || !slot.freedOrEvicted) refl.argAccessProven

def combineTier : Tier → Tier → Tier
  | .definite, _ | _, .definite => .definite
  | .suspect, _ | _, .suspect => .suspect
  | .none, .none => .none

def checkSlotTier (slot : ArgBufSlot) (refl : ReflectedSlot) : Tier :=
  combineTier (slotTypeMismatchTier slot refl)
    (combineTier (residencyTier slot refl) (combineTier (usageTier slot refl) (bindlessUafTier slot refl)))

/-! ## Headline soundness theorems -/

private theorem slotTier_definite {slot : ArgBufSlot} {refl : ReflectedSlot} {skip defOk : Bool}
    (h : slotTier slot refl skip defOk = .definite) :
    slot.slotIdx = refl.slotIdx ∧ skip = false ∧ defOk = true := by
  unfold slotTier at h; repeat' split at h
  all_goals try cases h
  simp_all

theorem argBuf_residency_sound :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      residencyTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧ slot.kind.needsResidency = true ∧
      slot.resident = false ∧ refl.argAccessProven = true ∧ refl.censusComplete = true) ∧
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      slot.resident = true → residencyTier slot refl = .none) := by
  refine ⟨fun slot refl h => ?_, fun slot refl hres => by simp [residencyTier, slotTier, hres]⟩
  obtain ⟨hidx, hskip, hdef⟩ := slotTier_definite h
  simp_all

theorem argBuf_uaf_requires_proven_access :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      bindlessUafTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧ slot.kind.needsResidency = true ∧
      slot.freedOrEvicted = true ∧ refl.argAccessProven = true) ∧
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      refl.argAccessProven = false → bindlessUafTier slot refl ≠ .definite) := by
  refine ⟨fun slot refl h => ?_, fun slot refl hno => by unfold bindlessUafTier slotTier; split <;> simp [hno]⟩
  obtain ⟨hidx, hskip, hdef⟩ := slotTier_definite h
  simp_all

theorem argBuf_slotType_sound :
    (∀ (slot : ArgBufSlot) (refl : ReflectedSlot),
      slotTypeMismatchTier slot refl = .definite →
      slot.slotIdx = refl.slotIdx ∧ refl.argAccessProven = true ∧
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
    obtain ⟨hidx, hskip, hacc⟩ := slotTier_definite h
    simp only [Bool.not_eq_false', hasSlotTypeMismatch, hasKindMismatch, hasTexTypeMismatch,
      hasAlignMismatch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hskip
    refine ⟨hidx, hacc, ?_⟩
    rcases hskip with (hk | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨hpos, hal⟩
    · exact .inl hk
    · exact .inr (.inl ⟨h1, h2, h3, h4⟩)
    · exact .inr (.inr ⟨hpos, hal⟩)
  · intro slot refl hk htex hal
    have hmis : hasSlotTypeMismatch slot refl = false := by
      unfold hasSlotTypeMismatch hasKindMismatch hasTexTypeMismatch hasAlignMismatch
      rcases htex with ha | heq <;> rcases hal with h0 | ⟨hb, ha'⟩ <;> simp_all
    simp [slotTypeMismatchTier, slotTier, hmis]

end AIRLean.Api.ArgBufCheck
