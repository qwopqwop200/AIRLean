import AIRLean.Prove.Dag

/-! Executable definitions for element-wise `BitVec` atomic reduction cells (`AtomicCellDefs`). -/

namespace AIRLean.Prove
open AIRLean.Symb

inductive AtomicRedOp where | add | and | or | xor | umin | umax | smin | smax deriving BEq, Repr, Inhabited

def AtomicRedOp.eval {w : Nat} : AtomicRedOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y | .and, x, y => x &&& y | .or, x, y => x ||| y | .xor, x, y => x ^^^ y
  | .umin, x, y => if x.ult y then x else y | .umax, x, y => if x.ult y then y else x
  | .smin, x, y => if x.slt y then x else y | .smax, x, y => if x.slt y then y else x

def AtomicRedOp.ident (w : Nat) : AtomicRedOp → BitVec w
  | .add | .or | .xor | .umax => BitVec.ofNat w 0
  | .and | .umin => BitVec.allOnes w
  | .smax => BitVec.ofNat w (2 ^ (w - 1))
  | .smin => BitVec.ofNat w (2 ^ (w - 1) - 1)

structure AtomicContrib where
  cond : Arg
  val : Arg
  deriving BEq, Repr, Inhabited

structure ReducedCell where
  width : Nat
  op : AtomicRedOp
  base : Arg
  contribs : List AtomicContrib
  deriving BEq, Repr, Inhabited

def AtomicRedOp.dagApply (d : Dag) (w : Nat) (op : AtomicRedOp) (a b : Arg) : Dag × Arg :=
  match op with
  | .add => d.bin .add w a b | .and => d.bin .and w a b | .or => d.bin .or w a b | .xor => d.bin .xor w a b
  | .umin => let (d, c) := d.cmp .ult w a b; d.ite w c a b
  | .umax => let (d, c) := d.cmp .ult w a b; d.ite w c b a
  | .smin => let (d, c) := d.cmp .slt w a b; d.ite w c a b
  | .smax => let (d, c) := d.cmp .slt w a b; d.ite w c b a

def applyContrib (d : Dag) (w : Nat) (op : AtomicRedOp) (acc : Arg) (c : AtomicContrib) : Dag × Arg :=
  match c.cond with
  | .imm 0 => (d, acc)
  | _ => let (d, next) := op.dagApply d w acc c.val; d.ite w c.cond next acc

def evalReducedCell (d : Dag) (cell : ReducedCell) : Dag × Arg :=
  cell.contribs.foldl (fun (d, acc) c => applyContrib d cell.width cell.op acc c) (d, cell.base)

def foldRed {w : Nat} (op : AtomicRedOp) (base : BitVec w) : List (Bool × BitVec w) → BitVec w
  | [] => base
  | (c, v) :: rest => foldRed op (if c then op.eval base v else base) rest

end AIRLean.Prove
