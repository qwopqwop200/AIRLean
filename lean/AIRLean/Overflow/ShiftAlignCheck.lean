import AIRLean.Overflow.ShiftAlignCheckDefs
import AIRLean.Overflow.KnownBits

namespace AIRLean.Overflow
open AIRLean.IR

theorem shiftCountOobB_iff (w : Nat) (shAmt : BitVec w) : shiftCountOobB w shAmt = true ↔ shAmt.toNat ≥ w := by
  simp [shiftCountOobB]

theorem knownBits_shiftCount_always_oob {w : Nat} {kb : KnownBits w} {shAmt : BitVec w}
    (hs : KnownBits.Sound kb shAmt) (hmin : kb.uMin ≥ w) : shiftCountOobB w shAmt = true := by
  rw [shiftCountOobB_iff]; have := KnownBits.sound_uMin hs; omega

theorem knownBits_shiftCount_always_safe {w : Nat} {kb : KnownBits w} {shAmt : BitVec w}
    (hs : KnownBits.Sound kb shAmt) (hmax : kb.uMax < w) : shiftCountOobB w shAmt = false := by
  have := KnownBits.sound_uMax hs; simp only [shiftCountOobB, decide_eq_false_iff_not]; omega

theorem loopCounterCanWrap32B_witness (limit stride : Int) (h : loopCounterCanWrap32B limit stride = true) :
    ∃ i : Int, i < limit ∧ i + stride > (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_true_eq] at h; exact ⟨limit - 1, by omega, by omega⟩

theorem loopCounterCanWrap32B_safe (limit stride : Int) (hs : 0 < stride) (hl : 0 < limit)
    (hfalse : loopCounterCanWrap32B limit stride = false) :
    ∀ i : Int, i < limit → i + stride ≤ (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_false_iff_not] at hfalse; intro i hi; omega

theorem alignOkB_iff (addr align : Nat) : alignOkB addr align = true ↔ 0 < align ∧ align ∣ addr := by
  simp only [alignOkB, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

theorem constMutOverlapB_iff (b1 b2 : BufferBinding) :
    constMutOverlapB b1 b2 = true ↔
      b1.isConst ≠ b2.isConst ∧
      ∃ addr : Nat, b1.base ≤ addr ∧ addr < b1.base + b1.size ∧ b2.base ≤ addr ∧ addr < b2.base + b2.size := by
  simp only [constMutOverlapB, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, _, _, _, _⟩; exact ⟨hne, max b1.base b2.base, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hne, addr, _, _, _, _⟩; exact ⟨hne, by omega, by omega, by omega, by omega⟩

theorem privateScopedAtomicB_iff (addrSpace scope : Nat) :
    privateScopedAtomicB addrSpace scope = true ↔ addrSpace = 0 ∧ 1 ≤ scope := by
  simp [privateScopedAtomicB]

end AIRLean.Overflow
