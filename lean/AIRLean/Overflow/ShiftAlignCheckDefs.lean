import AIRLean.IR.Syntax
import AIRLean.Overflow.KnownBitsDefs

/-!
# Runtime definitions for shift-count, loop-counter wrap, pointer-alignment, const/mutable overlap & private-atomic checks
-/

namespace AIRLean.Overflow
open AIRLean.IR

def shiftCountOobB (w : Nat) (shAmt : BitVec w) : Bool := decide (shAmt.toNat ≥ w)

structure ShiftCountLead where
  func : String
  block : String
  line : Nat
  op : BinOp
  width : Nat
  amount : Int
  tier : String := "SUSPECT"
  deriving Repr, BEq, DecidableEq, Inhabited

def isShiftBinOp : BinOp → Bool | .shl | .lshr | .ashr => true | _ => false
def shiftElemBits (m : Module) : Ty → Option Nat
  | .int w | .vec _ (.int w) => some w
  | t => match m.resolve t with | .int w | .vec _ (.int w) => some w | _ => none

def instrShiftCountLead? (m : Module) (fnName blkLabel : String) (ins : Instr) : Option ShiftCountLead :=
  match ins.op with
  | .bin op _ (.int ty c) =>
    if isShiftBinOp op then
      (shiftElemBits m ty).bind fun w =>
        if c < 0 || c ≥ (w : Int) then
          some { func := fnName, block := blkLabel, line := ins.line, op, width := w, amount := c }
        else none
    else none
  | _ => none

def scanShiftCountLeads (m : Module) : List ShiftCountLead :=
  m.functions.flatMap fun fn => fn.blocks.toList.flatMap fun blk =>
    blk.instrs.toList.filterMap (instrShiftCountLead? m fn.name blk.label)

def loopCounterCanWrap32B (limit stride : Int) : Bool :=
  decide (0 < stride ∧ 0 < limit ∧ limit + stride > (2 ^ 31 : Int))

def alignOkB (addr align : Nat) : Bool := decide (0 < align ∧ addr % align = 0)
def sliceAlignOkB (baseOff elemOff align : Nat) : Bool := alignOkB (baseOff + elemOff) align

structure BufferBinding where
  slot : Nat
  base : Nat
  size : Nat
  isConst : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def constMutOverlapB (b1 b2 : BufferBinding) : Bool :=
  (b1.isConst != b2.isConst) &&
    decide (0 < b1.size ∧ 0 < b2.size ∧ b1.base < b2.base + b2.size ∧ b2.base < b1.base + b1.size)

def checkConstMutBindings : List BufferBinding → List (BufferBinding × BufferBinding)
  | [] => []
  | b :: rest => (rest.filter (constMutOverlapB b)).map (b, ·) ++ checkConstMutBindings rest

def privateScopedAtomicB (addrSpace scope : Nat) : Bool := decide (addrSpace = 0 ∧ 1 ≤ scope)
def valuePtrAddrSpace? : Value → Option Nat
  | .local _ (.ptr _ as) | .global _ (.ptr _ as) | .null (.ptr _ as)
  | .undef (.ptr _ as) | .poison (.ptr _ as) | .zero (.ptr _ as)
  | .cexpr (.ptr _ as) _ => some as
  | _ => none

def orderingScope : IR.Ordering → Nat | .notatomic => 0 | _ => 1
def instrPrivateScopedAtomicB (ins : Instr) : Bool :=
  let chk (ptr : Value) (sc : Nat) := (valuePtrAddrSpace? ptr).any (privateScopedAtomicB · sc)
  match ins.op with
  | .atomicrmw _ ptr _ ord => chk ptr (orderingScope ord)
  | .cmpxchg ptr _ _ succ _ _ => chk ptr (orderingScope succ)
  | .call callee _ (ptr :: rest) _ =>
    if callee.startsWith "air.atomic." then
      let sc := match rest.reverse with | .int _ s :: _ => if s > 0 then s.toNat else 0 | _ => 1
      chk ptr sc
    else false
  | _ => false

structure PrivateScopedAtomicLead where
  func : String
  block : String
  line : Nat
  tier : String := "SUSPECT"
  deriving Repr, BEq, DecidableEq, Inhabited

def scanPrivateScopedAtomics (m : Module) : List PrivateScopedAtomicLead :=
  m.functions.flatMap fun fn => fn.blocks.toList.flatMap fun blk =>
    blk.instrs.toList.filterMap fun ins =>
      if instrPrivateScopedAtomicB ins then some { func := fn.name, block := blk.label, line := ins.line } else none

end AIRLean.Overflow
