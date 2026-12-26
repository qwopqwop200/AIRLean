import Lean.Data.Json

/-! WebGPU / Vulkan exact `BitVec 32` bounds-guard completeness auditor (`GuardAudit`). -/

namespace AIRLean.Prove.GuardAudit

open Lean (Json)

inductive GuardKind where
  | minLenMinusOne | clampZeroLenMinusOne | ifUltLen | ifSltLen | ifLenPosThenMin | none
  deriving Repr, DecidableEq, Inhabited

structure GuardAuditSpec where
  accessName           : String := ""
  guard                : GuardKind
  allowZeroLen         : Bool := true
  stride               : UInt32 := 4
  elemBytes            : UInt32 := 4
  maxLen               : UInt32
  bufBytes             : Nat
  hasSideEffectBarrier : Bool := true
  deriving Repr, DecidableEq, Inhabited

inductive GuardDefect where
  | zeroLenUnderflow (witnessIdx : BitVec 32)
  | signedNegativeBypass (witnessIdx : BitVec 32)
  | strideWraparound (witnessIdx : BitVec 32)
  | bufTooSmall (neededBytes bufBytes : Nat)
  | missingSideEffectBarrier
  | unguarded
  deriving Repr, DecidableEq, Inhabited

def evalGuardPass (g : GuardKind) (idx len : BitVec 32) : Bool :=
  match g with
  | .ifUltLen => idx.ult len
  | .ifSltLen => idx.slt len
  | .ifLenPosThenMin => (0#32).ult len
  | .minLenMinusOne | .clampZeroLenMinusOne | .none => true

def evalGuardedIdx (g : GuardKind) (idx len : BitVec 32) : BitVec 32 :=
  match g with
  | .minLenMinusOne | .clampZeroLenMinusOne | .ifLenPosThenMin =>
    let hi := len - 1#32; if idx.ult hi then idx else hi
  | .ifUltLen | .ifSltLen | .none => idx

def byteEnd32 (idx stride elemBytes : BitVec 32) : BitVec 32 := idx * stride + elemBytes

def maxNeededBytes (s : GuardAuditSpec) : Nat :=
  if s.maxLen.toNat == 0 then 0 else (s.maxLen.toNat - 1) * s.stride.toNat + s.elemBytes.toNat

private def checkBufFit (s : GuardAuditSpec) : Option GuardDefect :=
  let needed := maxNeededBytes s
  if s.maxLen.toNat > 0 && needed ≥ 2 ^ 32 then some (.strideWraparound (BitVec.ofNat 32 (s.maxLen.toNat - 1)))
  else if needed > s.bufBytes then some (.bufTooSmall needed s.bufBytes)
  else none

def auditGuard (s : GuardAuditSpec) : Option GuardDefect :=
  if !s.hasSideEffectBarrier then some .missingSideEffectBarrier
  else match s.guard with
    | .none => some .unguarded
    | .ifSltLen => some (.signedNegativeBypass 0xFFFFFFFF#32)
    | .minLenMinusOne | .clampZeroLenMinusOne => if s.allowZeroLen then some (.zeroLenUnderflow 1#32) else checkBufFit s
    | .ifUltLen | .ifLenPosThenMin => checkBufFit s

def checkGuardCompleteB (s : GuardAuditSpec) : Bool := (auditGuard s).isNone

theorem guardAudit_zeroLen_underflow_caught (s : GuardAuditSpec)
    (hbar : s.hasSideEffectBarrier = true) (hzero : s.allowZeroLen = true)
    (hg : s.guard = .minLenMinusOne ∨ s.guard = .clampZeroLenMinusOne) :
    auditGuard s = some (.zeroLenUnderflow 1#32) ∧ checkGuardCompleteB s = false ∧
    (0#32 - 1#32 : BitVec 32) = 0xFFFFFFFF#32 ∧ evalGuardPass s.guard 1#32 0#32 = true ∧
    (evalGuardedIdx s.guard 1#32 0#32).toNat ≥ (0#32 : BitVec 32).toNat + 1 := by
  rcases hg with h | h <;>
    exact ⟨by simp [auditGuard, hbar, h, hzero], by simp [checkGuardCompleteB, auditGuard, hbar, h, hzero],
      by decide, by simp [evalGuardPass, h], by simp only [evalGuardedIdx, h]; decide⟩

theorem guardAudit_signedBypass_caught (s : GuardAuditSpec)
    (hbar : s.hasSideEffectBarrier = true) (hg : s.guard = .ifSltLen) :
    auditGuard s = some (.signedNegativeBypass 0xFFFFFFFF#32) ∧ checkGuardCompleteB s = false ∧
    evalGuardPass .ifSltLen 0xFFFFFFFF#32 1#32 = true ∧
    (evalGuardedIdx .ifSltLen 0xFFFFFFFF#32 1#32).toNat ≥ (1#32 : BitVec 32).toNat :=
  ⟨by simp [auditGuard, hbar, hg], by simp [checkGuardCompleteB, auditGuard, hbar, hg], by decide, by decide⟩

private theorem clamp_sub1_lt_of_pos (idx len : BitVec 32) (hpos : 0 < len.toNat) :
    (if idx.ult (len - 1#32) then idx else (len - 1#32)).toNat < len.toNat := by
  have hlt := len.isLt
  have hsub : (len - 1#32).toNat = len.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show 2 ^ 32 - 1 + len.toNat = (len.toNat - 1) + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split; · rename_i hult; simp only [BitVec.ult, decide_eq_true_eq] at hult; omega
  · omega

private theorem auditGuard_eq_none_bounds {s : GuardAuditSpec} (hnone : auditGuard s = none) :
    s.hasSideEffectBarrier = true ∧ ¬ (s.maxLen.toNat > 0 ∧ maxNeededBytes s ≥ 2 ^ 32) ∧
    ¬ (maxNeededBytes s > s.bufBytes) ∧ s.guard ≠ .none ∧ s.guard ≠ .ifSltLen ∧
    ((s.guard = .minLenMinusOne ∨ s.guard = .clampZeroLenMinusOne) → s.allowZeroLen = false) := by
  have hbar : s.hasSideEffectBarrier = true := by cases hb : s.hasSideEffectBarrier <;> simp_all [auditGuard]
  have hfit : ∀ (h : checkBufFit s = none), ¬ (s.maxLen.toNat > 0 ∧ maxNeededBytes s ≥ 2 ^ 32) ∧ ¬ (maxNeededBytes s > s.bufBytes) := fun h => by
    unfold checkBufFit at h; dsimp only at h; split at h; · cases h
    split at h; · cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *; exact ⟨‹_›, ‹_›⟩
  simp only [auditGuard, hbar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone
  cases hg : s.guard <;> rw [hg] at hnone <;> dsimp only at hnone
  all_goals try cases hnone
  all_goals try (cases haz : s.allowZeroLen <;> rw [haz] at hnone <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnone; all_goals try cases hnone)
  all_goals (obtain ⟨hnw, hbf⟩ := hfit hnone; exact ⟨hbar, hnw, hbf, by simp, by simp, fun h => by rcases h with h | h <;> first | rfl | cases h⟩)

theorem guardAudit_complete_implies_inBounds (s : GuardAuditSpec) (h : checkGuardCompleteB s = true) :
    s.hasSideEffectBarrier = true ∧
    ∀ (idx len : BitVec 32), len.toNat ≤ s.maxLen.toNat → (s.allowZeroLen = false → 0 < len.toNat) →
      evalGuardPass s.guard idx len = true →
      let gIdx := evalGuardedIdx s.guard idx len
      gIdx.toNat < len.toNat ∧ gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32 ∧
      gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes ∧
      (byteEnd32 gIdx s.stride.toBitVec s.elemBytes.toBitVec).toNat = gIdx.toNat * s.stride.toNat + s.elemBytes.toNat := by
  obtain ⟨hbar, hnw, hbf, hneNone, hneSlt, hnoZero⟩ := auditGuard_eq_none_bounds (Option.isNone_iff_eq_none.mp h)
  refine ⟨hbar, fun idx len hlenLe hnz hpass => ?_⟩
  have hlt : (evalGuardedIdx s.guard idx len).toNat < len.toNat := by
    cases hg : s.guard <;> simp only [hg, evalGuardPass, evalGuardedIdx] at hpass ⊢
    · exact clamp_sub1_lt_of_pos idx len (hnz (hnoZero (.inl hg)))
    · exact clamp_sub1_lt_of_pos idx len (hnz (hnoZero (.inr hg)))
    · simpa [BitVec.ult] using hpass
    · exact absurd hg hneSlt
    · exact clamp_sub1_lt_of_pos idx len (by simpa [BitVec.ult] using hpass)
    · exact absurd hg hneNone
  have hneedEq : maxNeededBytes s = (s.maxLen.toNat - 1) * s.stride.toNat + s.elemBytes.toNat := by
    simp [maxNeededBytes, show s.maxLen.toNat ≠ 0 by omega]
  have hmul := Nat.mul_le_mul_right s.stride.toNat (show (evalGuardedIdx s.guard idx len).toNat ≤ s.maxLen.toNat - 1 by omega)
  have hlt32 : (evalGuardedIdx s.guard idx len).toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32 := by omega
  refine ⟨hlt, hlt32, by omega, ?_⟩
  rw [byteEnd32, BitVec.toNat_add, BitVec.toNat_mul]
  change ((evalGuardedIdx s.guard idx len).toNat * s.stride.toNat % 2 ^ 32 + s.elemBytes.toNat) % 2 ^ 32 = _
  have hmulLt : (evalGuardedIdx s.guard idx len).toNat * s.stride.toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hlt32]

def GuardDefect.toJson : GuardDefect → Json
  | .zeroLenUnderflow idx => Json.mkObj [("defect", .str "zero_len_underflow"), ("witness_idx", .num idx.toNat)]
  | .signedNegativeBypass idx => Json.mkObj [("defect", .str "signed_negative_bypass"), ("witness_idx", .num idx.toNat)]
  | .strideWraparound idx => Json.mkObj [("defect", .str "stride_wraparound"), ("witness_idx", .num idx.toNat)]
  | .bufTooSmall needed buf => Json.mkObj [("defect", .str "buf_too_small"), ("needed_bytes", .num needed), ("buf_bytes", .num buf)]
  | .missingSideEffectBarrier => Json.mkObj [("defect", .str "missing_side_effect_barrier")]
  | .unguarded => Json.mkObj [("defect", .str "unguarded")]

def GuardAuditSpec.toJson (s : GuardAuditSpec) : Json :=
  Json.mkObj [("access_name", .str s.accessName), ("complete", .bool (checkGuardCompleteB s)),
    ("defect", (auditGuard s).map GuardDefect.toJson |>.getD .null)]

end AIRLean.Prove.GuardAudit
