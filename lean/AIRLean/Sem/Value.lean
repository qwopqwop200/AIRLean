import AIRLean.IR.Syntax

/-!
# Runtime values

The executable value representation shared by the integer (`Sem.Int`), float (`Sem.Float`),
memory (`Sem.Mem`) and evaluator modules. It is built for speed: integers and float bit patterns
live in a `UInt64` with an explicit width, never in `BitVec` or `Nat` on the executable path.
The `BitVec` specifications and the theorems tying them to these functions live next to each
operation (`Sem.Int`, `Sem.Float`).

Monitors (taint, NaN origin, precision) are *not* stored in values: they are a parallel shadow
the evaluator keeps (`Sem.Shadow`, wave 3), so that the plain semantics stays small.
-/

namespace AIRLean.Sem
open AIRLean.IR

/-- A pointer: an allocation id and a byte offset into it. Allocation 0 is the null pointer
(offset 0) and never a live allocation. Offsets are signed: a GEP may step outside an
allocation, which is only a fault when the pointer is used. -/
structure Ptr where
  alloc : Nat
  off : Int
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

def Ptr.null : Ptr := ⟨0, 0⟩

inductive Val where
  /-- An integer of width `w` (1 ≤ w ≤ 64), its bits in the low `w` bits of `bits`, the rest
  zero. -/
  | int (w : Nat) (bits : UInt64)
  /-- A float: the IEEE bit pattern of format `k` in the low bits. -/
  | flt (k : FKind) (bits : UInt64)
  | ptr (as : AddrSpace) (p : Ptr)
  /-- LLVM poison of a scalar type. -/
  | poison (ty : Ty)
  /-- LLVM undef of a scalar type. Each use may observe a different value; the evaluator
  chooses, and a monitor marks the choice as not exact. -/
  | undef (ty : Ty)
  | vec (elems : Array Val)
  /-- Arrays and structs. -/
  | agg (elems : Array Val)
  deriving Repr, Inhabited

/-- Mask of the low `w` bits (`w ≤ 64`). -/
@[inline] def mask (w : Nat) : UInt64 :=
  if w ≥ 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< w.toUInt64) - 1

/-- Why execution stopped at a fault. The evaluator reports the first fault of a thread with
its instruction line; the checkers decide what kind of finding it is. -/
inductive Fault where
  /-- An access of `bytes` bytes at `off` in allocation `alloc` of `size` bytes. -/
  | oob (alloc : Nat) (off : Int) (bytes : Nat) (size : Nat) (write : Bool)
  | nullDeref (write : Bool)
  /-- An access to an allocation that is no longer live (a returned alloca). -/
  | dead (alloc : Nat) (write : Bool)
  /-- A write to read-only `constant` (`addrspace(2)`) memory. -/
  | constWrite (alloc : Nat) (off : Int) (bytes : Nat)
  | divByZero
  /-- `sdiv`/`srem` of the minimum value by -1. -/
  | divOverflow
  | unreachable
  /-- A load of bytes never written (an alloca or threadgroup memory) used where it matters:
  the evaluator only records the read; the uninitialised-use rule decides. -/
  | uninit (alloc : Nat) (off : Int) (bytes : Nat)
  /-- Poison or undef reached a branch condition, an address or a divisor. -/
  | poisonUse (what : String)
  /-- A construct the model does not cover: the checker answers "cannot check". -/
  | unsupported (what : String)
  /-- The step budget ran out: "cannot check (budget)". -/
  | budget
  deriving Repr, Inhabited

/-- The result of one operation: a value, or a fault that stops the thread. -/
abbrev R := Except Fault

/-- A `shufflevector` mask, with how to apply it to operands of `n1` and `n2` lanes (their
types'), prepared once: the result starts as the second operand (`keep = 1`: its lanes stay in
place), the first (`2`) or undef lanes (`0`), and the lanes `sets` (lane, mask entry) are set;
`inRange`: every mask entry is below `n1 + n2`. -/
structure Shuf where
  mask : Array (Option Nat)
  n1 : Nat := 0
  n2 : Nat := 0
  keep : Nat := 0
  sets : Array (Nat × Option Nat) := #[]
  inRange : Bool := false
  deriving Repr, Inhabited

/-- `Shuf.keep` of `mask` for operands of `n1` and `n2` lanes: the last lane says which operand
stays in place. -/
def Shuf.keepOf (mask : Array (Option Nat)) (n1 n2 : Nat) : Nat :=
  let sz := mask.size
  let last := mask[sz - 1]?.getD none
  if sz > 0 && sz == n2 && last == some (n1 + sz - 1) then 1
  else if sz > 0 && sz == n1 && last == some (sz - 1) then 2 else 0

def Shuf.make (mask : Array (Option Nat)) (n1 n2 : Nat) : Shuf :=
  let keep := Shuf.keepOf mask n1 n2
  let sets := (mask.zipIdx).filterMap fun (m, i) => match m with
    | some k => if (keep == 1 && k == n1 + i) || (keep == 2 && k == i) then none else some (i, m)
    | none => if keep == 0 then none else some (i, m)
  { mask, n1, n2, keep, sets, inRange := mask.all fun | some k => k < n1 + n2 | none => true }

end AIRLean.Sem
