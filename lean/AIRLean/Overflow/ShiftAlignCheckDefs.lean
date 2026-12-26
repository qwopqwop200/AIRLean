import AIRLean.IR.Syntax
import AIRLean.Overflow.KnownBitsDefs

/-!
# Runtime definitions for shift-count, loop-counter wrap, pointer-alignment, const/mutable overlap & private-atomic checks (`Overflow/ShiftAlignCheckDefs`)

Executable checkers and lead scanners decoupled from the soundness theorems in
`AIRLean.Overflow.ShiftAlignCheck` and `AIRLean.Overflow.KnownBits`.
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-! ## 1. IKOS `ShiftCountChecker` -/

/-- Decidable check whether shift amount `shAmt : BitVec w` is out of bounds (`shAmt.toNat ≥ w`),
which produces poison in LLVM/AIR for `shl`/`lshr`/`ashr`. -/
def shiftCountOobB (w : Nat) (shAmt : BitVec w) : Bool :=
  decide (shAmt.toNat ≥ w)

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

/-! ## 2. TensorLean `i32` loop-counter wrap (`Liger #1573` pattern) -/

/-- Decidable check whether a signed 32-bit loop `for (int i = ...; i < limit; i += stride)`
can wrap past `INT32_MAX = 2^31 - 1` on the increment `i + stride` while `i < limit`. -/
def loopCounterCanWrap32B (limit stride : Int) : Bool :=
  decide (0 < stride ∧ 0 < limit ∧ limit + stride > (2 ^ 31 : Int))

/-! ## 3. IKOS `PointerAlignment` -/

/-- Decidable alignment check: positive `align` divides `addr`. -/
def alignOkB (addr align : Nat) : Bool :=
  decide (0 < align ∧ addr % align = 0)

/-- Decidable slice alignment check: `baseOff + elemOff` is aligned to `align`. -/
def sliceAlignOkB (baseOff elemOff align : Nat) : Bool :=
  alignOkB (baseOff + elemOff) align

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

/-- Pairwise scan of buffer bindings returning all overlapping `(const, mutable)` pairs. -/
def checkConstMutBindings : List BufferBinding → List (BufferBinding × BufferBinding)
  | [] => []
  | b :: rest =>
    (rest.filter (constMutOverlapB b)).map (fun b' => (b, b')) ++ checkConstMutBindings rest

/-! ## 5. Lachesis `Exec.Invalid`: scoped atomic on `addrspace(0)` -/

/-- Decidable check for Lachesis `Exec.Invalid`: an atomic operation with cross-thread
`scope ≥ 1` targeting thread-private `addrspace(0)`. -/
def privateScopedAtomicB (addrSpace scope : Nat) : Bool :=
  decide (addrSpace = 0 ∧ 1 ≤ scope)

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

end AIRLean.Overflow
