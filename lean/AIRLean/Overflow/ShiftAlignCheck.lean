import AIRLean.IR.Syntax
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

/-- Decidable check whether shift amount `shAmt : BitVec w` is out of bounds (`shAmt.toNat ≥ w`),
which produces poison in LLVM/AIR for `shl`/`lshr`/`ashr`. -/
def shiftCountOobB (w : Nat) (shAmt : BitVec w) : Bool :=
  decide (shAmt.toNat ≥ w)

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

/-- Static IR lead for an out-of-bounds constant shift operand (always `SUSPECT` without
reachability proof, preserving Zero-FP). -/
structure ShiftCountLead where
  func : String
  block : String
  line : Nat
  op : BinOp
  width : Nat
  amount : Int
  tier : String := "SUSPECT"
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether `op` is a bit-shift opcode (`shl`, `lshr`, or `ashr`). -/
def isShiftBinOp : BinOp → Bool
  | .shl | .lshr | .ashr => true
  | _ => false

/-- Bit width of an integer or integer-vector element type. -/
def shiftElemBits (m : Module) : Ty → Option Nat
  | .int w => some w
  | .vec _ (.int w) => some w
  | t => match m.resolve t with
    | .int w => some w
    | .vec _ (.int w) => some w
    | _ => none

/-- Check whether an instruction is a shift with a constant OOB shift amount (`c < 0 ∨ c ≥ w`). -/
def instrShiftCountLead? (m : Module) (fnName blkLabel : String) (ins : Instr) :
    Option ShiftCountLead :=
  match ins.op with
  | .bin op _ (.int ty c) =>
    if isShiftBinOp op then
      match shiftElemBits m ty with
      | some w =>
        if c < 0 || c ≥ (w : Int) then
          some { func := fnName, block := blkLabel, line := ins.line, op, width := w, amount := c }
        else
          none
      | none => none
    else none
  | _ => none

/-- Scan all functions and blocks in an AIR `Module` for constant OOB shift leads. -/
def scanShiftCountLeads (m : Module) : List ShiftCountLead :=
  m.functions.flatMap fun fn =>
    fn.blocks.toList.flatMap fun blk =>
      blk.instrs.toList.filterMap (instrShiftCountLead? m fn.name blk.label)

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

/-- Decidable check whether a signed 32-bit loop `for (int i = ...; i < limit; i += stride)`
can wrap past `INT32_MAX = 2^31 - 1` on the increment `i + stride` while `i < limit`. -/
def loopCounterCanWrap32B (limit stride : Int) : Bool :=
  decide (0 < stride ∧ 0 < limit ∧ limit + stride > (2 ^ 31 : Int))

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

/-- Decidable alignment check: positive `align` divides `addr`. -/
def alignOkB (addr align : Nat) : Bool :=
  decide (0 < align ∧ addr % align = 0)

/-- Decidable slice alignment check: `baseOff + elemOff` is aligned to `align`. -/
def sliceAlignOkB (baseOff elemOff align : Nat) : Bool :=
  alignOkB (baseOff + elemOff) align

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

/-- A buffer binding with slot index, byte base address, byte length, and `isConst` flag. -/
structure BufferBinding where
  slot : Nat
  base : Nat
  size : Nat
  isConst : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decidable HACL* `mut_immut_disjoint` violation check: returns `true` iff one binding is
`const` and the other is mutable AND their half-open byte intervals `[base, base + size)` overlap. -/
def constMutOverlapB (b1 b2 : BufferBinding) : Bool :=
  (b1.isConst != b2.isConst) &&
    decide (0 < b1.size ∧ 0 < b2.size ∧ b1.base < b2.base + b2.size ∧ b2.base < b1.base + b1.size)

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

/-- Pairwise scan of buffer bindings returning all overlapping `(const, mutable)` pairs. -/
def checkConstMutBindings : List BufferBinding → List (BufferBinding × BufferBinding)
  | [] => []
  | b :: rest =>
    (rest.filter (constMutOverlapB b)).map (fun b' => (b, b')) ++ checkConstMutBindings rest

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

/-- Decidable check for Lachesis `Exec.Invalid`: an atomic operation with cross-thread
`scope ≥ 1` targeting thread-private `addrspace(0)`. -/
def privateScopedAtomicB (addrSpace scope : Nat) : Bool :=
  decide (addrSpace = 0 ∧ 1 ≤ scope)

/-- Exact characterization of `privateScopedAtomicB`. -/
theorem privateScopedAtomicB_iff (addrSpace scope : Nat) :
    privateScopedAtomicB addrSpace scope = true ↔ addrSpace = 0 ∧ 1 ≤ scope := by
  simp [privateScopedAtomicB]

/-- Extract the pointer address space of a `Value` when its type is `.ptr _ as`. -/
def valuePtrAddrSpace? : Value → Option Nat
  | .local _ (.ptr _ as) | .global _ (.ptr _ as) | .null (.ptr _ as)
  | .undef (.ptr _ as) | .poison (.ptr _ as) | .zero (.ptr _ as)
  | .cexpr (.ptr _ as) _ => some as
  | _ => none

/-- Default synchronization scope for an LLVM/AIR ordering (`0` for `notatomic`, `1` otherwise). -/
def orderingScope : IR.Ordering → Nat
  | .notatomic => 0
  | _ => 1

/-- Check whether an AIR instruction performs a cross-thread scoped atomic on `addrspace(0)`:
covers `atomicrmw`, `cmpxchg`, and `air.atomic.*` intrinsics. -/
def instrPrivateScopedAtomicB (ins : Instr) : Bool :=
  match ins.op with
  | .atomicrmw _ ptr _ ord =>
    match valuePtrAddrSpace? ptr with
    | some as => privateScopedAtomicB as (orderingScope ord)
    | none => false
  | .cmpxchg ptr _ _ succ _ _ =>
    match valuePtrAddrSpace? ptr with
    | some as => privateScopedAtomicB as (orderingScope succ)
    | none => false
  | .call callee _ args _ =>
    if callee.startsWith "air.atomic." then
      match args with
      | ptr :: rest =>
        match valuePtrAddrSpace? ptr with
        | some as =>
          -- Metal `air.atomic.*` passes memory_scope as a trailing i32 (1=device, 2=threadgroup);
          -- if omitted, treat cross-thread atomic call as scope 1.
          let scopeNat : Nat := match rest.reverse with
            | .int _ s :: _ => if s > 0 then s.toNat else 0
            | _ => 1
          privateScopedAtomicB as scopeNat
        | none => false
      | [] => false
    else false
  | _ => false

/-- Lead describing a scoped atomic targeting thread-private `addrspace(0)`. -/
structure PrivateScopedAtomicLead where
  func : String
  block : String
  line : Nat
  tier : String := "SUSPECT"
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Scan an AIR `Module` for cross-thread scoped atomics targeting `addrspace(0)`. -/
def scanPrivateScopedAtomics (m : Module) : List PrivateScopedAtomicLead :=
  m.functions.flatMap fun fn =>
    fn.blocks.toList.flatMap fun blk =>
      blk.instrs.toList.filterMap fun ins =>
        if instrPrivateScopedAtomicB ins then
          some { func := fn.name, block := blk.label, line := ins.line }
        else none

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
