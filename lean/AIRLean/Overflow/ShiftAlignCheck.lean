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
  rw [shiftCountOobB_iff]
  have hle := KnownBits.sound_uMin hs
  omega

/-- If `KnownBits` upper bound `kb.uMax < w`, every conforming shift amount is in bounds. -/
theorem knownBits_shiftCount_always_safe {w : Nat} {kb : KnownBits w} {shAmt : BitVec w}
    (hs : KnownBits.Sound kb shAmt) (hmax : kb.uMax < w) :
    shiftCountOobB w shAmt = false := by
  have hle := KnownBits.sound_uMax hs
  simp only [shiftCountOobB, decide_eq_false_iff_not]
  omega

/-- **Soundness of `scanShiftCountLeads`**: every reported lead originates from an actual shift
instruction in `m` with a constant shift operand outside `[0, width)`, and has tier `"SUSPECT"`. -/
theorem scanShiftCountLeads_sound {m : Module} {lead : ShiftCountLead}
    (h : lead ∈ scanShiftCountLeads m) :
    lead.tier = "SUSPECT" ∧
    (lead.amount < 0 ∨ lead.amount ≥ (lead.width : Int)) ∧
    ∃ fn ∈ m.functions, ∃ blk ∈ fn.blocks.toList, ∃ ins ∈ blk.instrs.toList,
      instrShiftCountLead? m fn.name blk.label ins = some lead := by
  simp only [scanShiftCountLeads, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨fn, hfn, blk, hblk, ins, hins, hlead⟩ := h
  have hprop : lead.tier = "SUSPECT" ∧ (lead.amount < 0 ∨ lead.amount ≥ (lead.width : Int)) := by
    unfold instrShiftCountLead? at hlead
    split at hlead
    · split at hlead
      · split at hlead
        · split at hlead
          · injection hlead with heq
            subst heq
            rename_i hcond
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
            exact ⟨rfl, hcond⟩
          · cases hlead
        · cases hlead
      · cases hlead
    · cases hlead
  exact ⟨hprop.1, hprop.2, fn, hfn, blk, hblk, ins, hins, hlead⟩

/-! ## 2. TensorLean `i32` loop-counter wrap (`Liger #1573` pattern) -/

/-- **Constructive wrap witness (`loopCounterCanWrap32B_witness`)**:
whenever `loopCounterCanWrap32B limit stride = true`, there exists an integer `i < limit`
such that `i + stride > 2^31 - 1` (signed 32-bit overflow). -/
theorem loopCounterCanWrap32B_witness (limit stride : Int)
    (h : loopCounterCanWrap32B limit stride = true) :
    ∃ i : Int, i < limit ∧ i + stride > (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_true_eq] at h
  refine ⟨limit - 1, by omega, by omega⟩

/-- Strengthened witness showing `i` is itself a valid non-negative signed 32-bit integer
(`0 ≤ i ≤ 2^31 - 1`) strictly below `limit` whose `i + stride` overflows `2^31 - 1`. -/
theorem loopCounterCanWrap32B_i32_witness (limit stride : Int)
    (h : loopCounterCanWrap32B limit stride = true) :
    ∃ i : Int, 0 ≤ i ∧ i ≤ (2 ^ 31 - 1 : Int) ∧ i < limit ∧ i + stride > (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_true_eq] at h
  by_cases hlim : limit ≤ (2 ^ 31 : Int)
  · refine ⟨limit - 1, by omega, by omega, by omega, by omega⟩
  · refine ⟨(2 ^ 31 - 1 : Int), by omega, by omega, by omega, by omega⟩

/-- **Safety converse**: for positive `stride` and `limit`, if `loopCounterCanWrap32B` is `false`,
then no `i < limit` can overflow `2^31 - 1` on `i + stride`. -/
theorem loopCounterCanWrap32B_safe (limit stride : Int)
    (hs : 0 < stride) (hl : 0 < limit)
    (hfalse : loopCounterCanWrap32B limit stride = false) :
    ∀ i : Int, i < limit → i + stride ≤ (2 ^ 31 - 1 : Int) := by
  simp only [loopCounterCanWrap32B, decide_eq_false_iff_not] at hfalse
  intro i hi
  omega

/-! ## 3. IKOS `PointerAlignment` -/

/-- Exact characterization of `alignOkB`. -/
theorem alignOkB_iff (addr align : Nat) :
    alignOkB addr align = true ↔ 0 < align ∧ align ∣ addr := by
  simp only [alignOkB, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

/-- If both `baseOff` and `elemOff` are `align`-aligned, their sum `baseOff + elemOff` is too. -/
theorem sliceAlignOkB_of_parts {baseOff elemOff align : Nat}
    (hb : alignOkB baseOff align = true) (he : alignOkB elemOff align = true) :
    sliceAlignOkB baseOff elemOff align = true := by
  rw [sliceAlignOkB, alignOkB_iff]
  rw [alignOkB_iff] at hb he
  exact ⟨hb.1, Nat.dvd_add hb.2 he.2⟩

/-- `KnownBits` alignment bridge: if the low `k` bits of `kb` are known zero (`k ≤ w`), then
every conforming `BitVec w` value is aligned to `2 ^ k`. -/
theorem knownBits_alignOk {w k : Nat} {kb : KnownBits w} {x : BitVec w}
    (hkw : k ≤ w) (hs : KnownBits.Sound kb x)
    (hlow : ∀ i < k, kb.zeroMask.getLsbD i = true) :
    alignOkB x.toNat (2 ^ k) = true := by
  rw [alignOkB_iff]
  refine ⟨Nat.two_pow_pos k, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and]
    have hbit := ((KnownBits.sound_iff_bits kb x).mp hs).1 i (Nat.lt_of_lt_of_le hi hkw) (hlow i hi)
    exact hbit
  · simp [hi]

/-! ## 4. HACL* `const` / mutable `noalias` overlap (`mut_immut_disjoint`) -/

/-- **Exact characterization of `constMutOverlapB`**: returns `true` iff one binding is `const`
and the other is mutable, and there exists a shared byte address in both intervals. -/
theorem constMutOverlapB_iff (b1 b2 : BufferBinding) :
    constMutOverlapB b1 b2 = true ↔
      b1.isConst ≠ b2.isConst ∧
      ∃ addr : Nat,
        b1.base ≤ addr ∧ addr < b1.base + b1.size ∧
        b2.base ≤ addr ∧ addr < b2.base + b2.size := by
  unfold constMutOverlapB
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hs1, hs2, h12, h21⟩
    refine ⟨hne, max b1.base b2.base, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hne, addr, h1l, h1u, h2l, h2u⟩
    exact ⟨hne, by omega, by omega, by omega, by omega⟩

/-- If `constMutOverlapB b1 b2 = false` for a `const`/mutable pair, their byte spans are disjoint. -/
theorem constMutDisjoint_of_false {b1 b2 : BufferBinding}
    (hne : b1.isConst ≠ b2.isConst) (hfalse : constMutOverlapB b1 b2 = false) :
    ∀ addr : Nat,
      ¬ (b1.base ≤ addr ∧ addr < b1.base + b1.size ∧
         b2.base ≤ addr ∧ addr < b2.base + b2.size) := by
  intro addr hmem
  have htrue : constMutOverlapB b1 b2 = true :=
    (constMutOverlapB_iff b1 b2).mpr ⟨hne, addr, hmem⟩
  rw [htrue] at hfalse
  cases hfalse

/-- Every pair reported by `checkConstMutBindings` violates `mut_immut_disjoint`. -/
theorem checkConstMutBindings_sound {bs : List BufferBinding} {p : BufferBinding × BufferBinding}
    (h : p ∈ checkConstMutBindings bs) :
    constMutOverlapB p.1 p.2 = true := by
  induction bs with
  | nil => simp [checkConstMutBindings] at h
  | cons b rest ih =>
    simp only [checkConstMutBindings, List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with ⟨b', ⟨_, hov⟩, rfl⟩ | hrest
    · exact hov
    · exact ih hrest

/-! ## 5. Lachesis `Exec.Invalid`: scoped atomic on `addrspace(0)` -/

/-- Exact characterization of `privateScopedAtomicB`. -/
theorem privateScopedAtomicB_iff (addrSpace scope : Nat) :
    privateScopedAtomicB addrSpace scope = true ↔ addrSpace = 0 ∧ 1 ≤ scope := by
  simp [privateScopedAtomicB]

/-- **Soundness of `scanPrivateScopedAtomics`**: every reported lead corresponds to an actual
instruction in `m` satisfying `instrPrivateScopedAtomicB`. -/
theorem scanPrivateScopedAtomics_sound {m : Module} {lead : PrivateScopedAtomicLead}
    (h : lead ∈ scanPrivateScopedAtomics m) :
    lead.tier = "SUSPECT" ∧
    ∃ fn ∈ m.functions, ∃ blk ∈ fn.blocks.toList, ∃ ins ∈ blk.instrs.toList,
      instrPrivateScopedAtomicB ins = true ∧
      lead.func = fn.name ∧ lead.block = blk.label ∧ lead.line = ins.line := by
  simp only [scanPrivateScopedAtomics, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨fn, hfn, blk, hblk, ins, hins, hcond⟩ := h
  split at hcond
  · injection hcond with heq
    subst heq
    exact ⟨rfl, fn, hfn, blk, hblk, ins, hins, ‹_›, rfl, rfl, rfl⟩
  · cases hcond

end AIRLean.Overflow
