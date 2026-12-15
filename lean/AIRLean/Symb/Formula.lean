import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# Bit-vector formulas

The formula language `symbcheck` decides: a straight-line program of bit-vector nodes in SSA
form (each node reads only earlier nodes) and a goal, a node of width 1. The query is whether
the goal is 1 for every value of the `var` nodes. Semantics are SMT-LIB QF_BV, the meaning
`airlean/symb/bv.py` gives the engine's terms: `udiv` by zero is all ones, `urem`, `srem` and `smod` by zero the dividend, `sdiv` by zero -1 or 1, shifts by the
width or more give 0 (or the sign for `ashr`).

An operand (`Arg`) is an earlier node or an immediate constant. Every read of an operand names
the width it is read at and truncates or zero-extends the value to it (`setWidth`). For a
program that passes the width check of the parser (`Formula.Prog.typeErrors`) the reads are at
the operand's own width and `setWidth` is the identity; the soundness theorem
(`AIRLean.Symb.holds_of_verify`) does not need that check, only `Prog.wf`.
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide

abbrev PBV := BVExpr.PackedBitVec

/-- Operations. Comparisons give a 1-bit result (1 = true). -/
inductive Op where
  | var
  | const (v : Nat)
  | add | sub | mul | udiv | urem | sdiv | srem | smod | neg
  | and | or | xor | not
  | shl | lshr | ashr
  /-- `a` (width `aw`) zero- or sign-extended (or truncated) to `w` -/
  | zext | sext
  /-- bits `lo .. lo + w - 1` of `a` (width `aw`) -/
  | extract (lo : Nat)
  /-- `a` (width `aw`, the high bits) followed by `b` (width `w - aw`) -/
  | concat
  /-- `if c then a else b` (`c` of width 1) -/
  | ite
  | eq | ult | ule | slt | sle
  deriving Repr, Inhabited, DecidableEq, Hashable

inductive Arg where
  | node (i : Nat)
  | imm (v : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- One node: result width `w`; `aw` is the operand width of comparisons, `zext`, `sext`,
`extract` and the first operand of `concat` (other operations read their operands at `w`). -/
structure Node where
  op : Op
  w : Nat
  aw : Nat := 0
  a : Arg := .imm 0
  b : Arg := .imm 0
  c : Arg := .imm 0
  deriving Repr, Inhabited, DecidableEq, Hashable

structure Prog where
  nodes : Array Node
  goal : Arg

/-- Value of node `i` in a table of values (the 0-width vector past its end). -/
def getA (vals : Array PBV) (i : Nat) : PBV := vals.getD i ⟨0#0⟩

def Arg.val (get : Nat → PBV) (w : Nat) : Arg → BitVec w
  | .node i => (get i).bv.setWidth w
  | .imm v => BitVec.ofNat w v

/-- The value of node `n`, number `k`, given the values `get` of the earlier nodes; `env k` is
the value of a `var` node. -/
def Node.sem (n : Node) (k : Nat) (env : Nat → Nat) (get : Nat → PBV) : BitVec n.w :=
  let x := n.a.val get n.w
  let y := n.b.val get n.w
  let xa := n.a.val get n.aw
  let ya := n.b.val get n.aw
  match n.op with
  | .var => BitVec.ofNat n.w (env k)
  | .const v => BitVec.ofNat n.w v
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .udiv => x.smtUDiv y
  | .urem => x.umod y
  | .sdiv => x.smtSDiv y
  | .srem => x.srem y
  | .smod => x.smod y
  | .neg => -x
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .not => ~~~x
  | .shl => x <<< y
  | .lshr => x >>> y
  | .ashr => x.sshiftRight' y
  | .zext => xa.setWidth n.w
  | .sext => xa.signExtend n.w
  | .extract lo => xa.extractLsb' lo n.w
  | .concat => (xa ++ n.b.val get (n.w - n.aw)).setWidth n.w
  | .ite => bif (n.c.val get 1).getLsbD 0 then x else y
  | .eq => (BitVec.ofBool (xa == ya)).setWidth n.w
  | .ult => (BitVec.ofBool (xa.ult ya)).setWidth n.w
  | .ule => (BitVec.ofBool (xa.ule ya)).setWidth n.w
  | .slt => (BitVec.ofBool (xa.slt ya)).setWidth n.w
  | .sle => (BitVec.ofBool (xa.sle ya)).setWidth n.w

/-- Evaluate the nodes in order, appending each value to `acc`. -/
def run (env : Nat → Nat) : List Node → Array PBV → Array PBV
  | [], acc => acc
  | n :: ns, acc => run env ns (acc.push ⟨n.sem acc.size env (getA acc)⟩)

/-- The values of all nodes. -/
def Prog.vals (p : Prog) (env : Nat → Nat) : Array PBV := run env p.nodes.toList #[]

/-- The goal's bit under `env`. -/
def Prog.goalBit (p : Prog) (env : Nat → Nat) : Bool :=
  (p.goal.val (getA (p.vals env)) 1).getLsbD 0

/-- The goal holds under `env`. -/
def Prog.holds (p : Prog) (env : Nat → Nat) : Prop := p.goalBit env = true

def Arg.before (k : Nat) : Arg → Bool
  | .node i => i < k
  | .imm _ => true

/-- The local width conditions of a node that the encoding relies on. -/
def Node.shapeOK (n : Node) : Bool :=
  match n.op with
  | .zext | .sext | .concat => n.aw ≤ n.w
  | .eq | .ult | .ule | .slt | .sle => n.w == 1
  | _ => true

/-- Well formed: every node reads only earlier nodes, has its local shape, and the goal is an
immediate or a node. -/
def Prog.wf (p : Prog) : Bool :=
  (List.range p.nodes.size).all (fun k =>
    let n := p.nodes[k]!
    n.a.before k && n.b.before k && n.c.before k && n.shapeOK) &&
  p.goal.before p.nodes.size

end AIRLean.Symb
