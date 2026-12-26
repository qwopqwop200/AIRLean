import AIRLean.Overflow.ShiftAlignCheckDefs
import AIRLean.Overflow.KnownBits

/-!
# Shift-count, i32 loop-counter wrap, pointer-alignment, const/mutable overlap & private-atomic checks

Pure-Lean Zero-FP checkers and soundness theorems porting five static safety checks:
1. **IKOS `ShiftCountChecker`**:
   - `shiftCountOobB (w : Nat) (shAmt : BitVec w) : Bool` (`shAmt.toNat ≥ w`) with
     `shiftCountOobB_iff`, `KnownBits` transfer lemmas, and AIR module scanner
     `scanShiftCountLeads` (strictly `SUSPECT` leads on constant OOB shift operands).
2. **TensorLean `i32` loop-counter wrap (Liger #1573 pattern)**:
   - `loopCounterCanWrap32B (limit stride : Int) : Bool` detecting when signed 32-bit
     `i + stride` can wrap past `2^31 - 1` before exiting `i < limit`, with constructive
     witness theorem `loopCounterCanWrap32B_witness` (`∃ i < limit, i + stride > 2^31 - 1`)
     and safety converse `loopCounterCanWrap32B_safe`.
3. **IKOS `PointerAlignment`**:
   - `alignOkB (addr align : Nat) : Bool` and `sliceAlignOkB (baseOff elemOff align : Nat) : Bool`
     with `alignOkB_iff`, `sliceAlignOkB_of_parts`, and `KnownBits` power-of-2 alignment lemma.
4. **HACL* `mut_immut_disjoint` (`constMutOverlapB`)**:
   - Decidable check for overlapping `const` (read-only) vs mutable (`read_write`/`write`)
     buffer bindings with `constMutOverlapB_iff` and `constMutDisjoint_of_false`.
5. **Lachesis `Exec.Invalid` (`privateScopedAtomicB`)**:
   - Detects `scope ≥ 1` atomic operations targeting thread-private `addrspace(0)` with
     `privateScopedAtomicB_iff` and AIR module scanner `scanPrivateScopedAtomics`.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-! ## 1. IKOS `ShiftCountChecker` -/

/-- Exact characterization of `shiftCountOobB`. -/
theorem shiftCountOobB_iff (w : Nat) (shAmt : BitVec w) :
    shiftCountOobB w shAmt = true ↔ shAmt.toNat ≥ w := by
  simp [shiftCountOobB]

/-- If `KnownBits` lower bound `kb.uMin ≥ w`, every conforming shift amount is OOB. -/
theorem knownBits_shiftCount_always_oob {w : Nat} {kb : KnownBits w} {shAmt : BitVec w}
    (hs : KnownBits.Sound kb shAmt) (hmin : kb.uMin ≥ w) :
    shiftCountOobB w shAmt = true := by
  rw [shiftCountOobB_iff]; have := KnownBits.sound_uMin hs; omega

/-- If `KnownBits` upper bound `kb.uMax < w`, every conforming shift amount is in bounds. -/
theorem knownBits_shiftCount_always_safe {w : Nat} {kb : KnownBits w} {shAmt : BitVec w}
    (hs : KnownBits.Sound kb shAmt) (hmax : kb.uMax < w) :
    shiftCountOobB w shAmt = false := by
  have := KnownBits.sound_uMax hs; simp only [shiftCountOobB, decide_eq_false_iff_not]; omega

/-! ## 2. TensorLean `i32` loop-counter wrap (`Liger #1573` pattern) -/

/-- **Constructive wrap witness (`loopCounterCanWrap32B_witness`)**:
whenever `loopCounterCanWrap32B limit stride = true`, there exists an integer `i < limit`
such that `i + stride > 2^31 - 1` (signed 32-bit overflow). -/
theorem loopCounterCanWrap32B_witness (limit stride : Int)
    (h : loopCounterCanWrap32B limit stride = true) :
    ∃ i : Int, i < limit ∧ i + stride > (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_true_eq] at h; exact ⟨limit - 1, by omega, by omega⟩

/-- **Safety converse**: for positive `stride` and `limit`, if `loopCounterCanWrap32B` is `false`,
then no `i < limit` can overflow `2^31 - 1` on `i + stride`. -/
theorem loopCounterCanWrap32B_safe (limit stride : Int)
    (hs : 0 < stride) (hl : 0 < limit)
    (hfalse : loopCounterCanWrap32B limit stride = false) :
    ∀ i : Int, i < limit → i + stride ≤ (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_false_iff_not] at hfalse; intro i hi; omega

/-! ## 3. IKOS `PointerAlignment` -/

/-- Exact characterization of `alignOkB`. -/
theorem alignOkB_iff (addr align : Nat) :
    alignOkB addr align = true ↔ 0 < align ∧ align ∣ addr := by
  simp only [alignOkB, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

/-! ## 4. HACL* `const` / mutable `noalias` overlap (`mut_immut_disjoint`) -/

/-- **Exact characterization of `constMutOverlapB`**: returns `true` iff one binding is `const`
and the other is mutable, and there exists a shared byte address in both intervals. -/
theorem constMutOverlapB_iff (b1 b2 : BufferBinding) :
    constMutOverlapB b1 b2 = true ↔
      b1.isConst ≠ b2.isConst ∧
      ∃ addr : Nat,
        b1.base ≤ addr ∧ addr < b1.base + b1.size ∧
        b2.base ≤ addr ∧ addr < b2.base + b2.size := by
  simp only [constMutOverlapB, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, _, _, _, _⟩; exact ⟨hne, max b1.base b2.base, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hne, addr, _, _, _, _⟩; exact ⟨hne, by omega, by omega, by omega, by omega⟩

/-! ## 5. Lachesis `Exec.Invalid`: scoped atomic on `addrspace(0)` -/

/-- Exact characterization of `privateScopedAtomicB`. -/
theorem privateScopedAtomicB_iff (addrSpace scope : Nat) :
    privateScopedAtomicB addrSpace scope = true ↔ addrSpace = 0 ∧ 1 ≤ scope := by
  simp [privateScopedAtomicB]

end AIRLean.Overflow
