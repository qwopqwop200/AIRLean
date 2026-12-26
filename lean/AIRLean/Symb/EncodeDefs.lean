import Std.Tactic.BVDecide.Reflect
import AIRLean.Symb.Formula

/-!
# Runtime bit-vector encoding definitions (`Symb/EncodeDefs.lean`)

Runtime definitions for `Prog.encode`, post-lowering IR flavor checks (`checkProgFlavor`),
CNF conversion, LRAT verification (`verifyCnf`), and SAT model decoding (`parseModel`,
`modelVars`), decoupled from the soundness proofs in `AIRLean.Symb.Encode`.
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide Std.Sat

abbrev L := BVLogicalExpr

def Arg.expr (w : Nat) : Arg → BVExpr w
  | .node i => .var i
  | .imm v => .const (BitVec.ofNat w v)

def eqE {w : Nat} (x y : BVExpr w) : L := .literal (.bin x .eq y)

def msbE {w : Nat} (x : BVExpr w) : L := .literal (.getLsbD x (w - 1))

/-- `q` negated when `s` is negative. -/
def condNegE {w : Nat} (s q : BVExpr w) : BVExpr w :=
  let t : BVExpr w := .un (.arithShiftRightConst (w - 1)) s
  .bin (.bin q .xor t) .add (.bin (.un .not t) .add (.const 1#w))

/-- `v = smtUDiv a b` -/
def udivEq {w : Nat} (v a b : BVExpr w) : L :=
  .ite (eqE b (.const 0#w)) (eqE v (.const (BitVec.allOnes w))) (eqE v (.bin a .udiv b))

def sltE {w : Nat} (x y : BVExpr w) : L :=
  .gate .xor (.gate .xor (msbE x) (msbE y)) (.literal (.bin x .ult y))

/-- The constraint of node `n`, number `k`, on variable `k` and the operands. -/
def Node.constraint (n : Node) (k : Nat) : L :=
  let v : BVExpr n.w := .var k
  let x := n.a.expr n.w
  let y := n.b.expr n.w
  let xa := n.a.expr n.aw
  let ya := n.b.expr n.aw
  let r : L → L := .gate .beq (.literal (.getLsbD v 0))
  match n.op with
  | .var => .const true
  | .const c => eqE v (.const (BitVec.ofNat n.w c))
  | .add => eqE v (.bin x .add y)
  | .sub => eqE v (.bin x .add (.bin (.un .not y) .add (.const 1#n.w)))
  | .mul => eqE v (.bin x .mul y)
  | .udiv => udivEq v x y
  | .urem => eqE v (.bin x .umod y)
  | .sdiv =>
    .ite (eqE y (.const 0#n.w)) (eqE v (condNegE x (.const (BitVec.allOnes n.w))))
      (eqE v (condNegE (.bin x .xor y) (.bin (condNegE x x) .udiv (condNegE y y))))
  | .srem => eqE v (condNegE x (.bin (condNegE x x) .umod (condNegE y y)))
  | .smod =>
    let u := .bin (condNegE x x) .umod (condNegE y y)
    let negU := .bin (.un .not u) .add (.const 1#n.w)
    .ite (msbE x)
      (.ite (msbE y) (eqE v negU) (.ite (eqE u (.const 0#n.w)) (eqE v u) (eqE v (.bin y .add negU))))
      (.ite (msbE y) (.ite (eqE u (.const 0#n.w)) (eqE v u) (eqE v (.bin u .add y))) (eqE v u))
  | .neg => eqE v (.bin (.un .not x) .add (.const 1#n.w))
  | .and => eqE v (.bin x .and y)
  | .or => eqE v (.bin x .or y)
  | .xor => eqE v (.bin x .xor y)
  | .not => eqE v (.un .not x)
  | .shl => eqE v (.shiftLeft x y)
  | .lshr => eqE v (.shiftRight x y)
  | .ashr => eqE v (.arithShiftRight x y)
  | .zext =>
    if h : n.aw ≤ n.w then eqE v (.append (.const 0#(n.w - n.aw)) xa (by omega)) else .const true
  | .sext =>
    if h : n.aw ≤ n.w then
      .ite (msbE xa) (eqE v (.append (.const (BitVec.allOnes (n.w - n.aw))) xa (by omega)))
        (eqE v (.append (.const 0#(n.w - n.aw)) xa (by omega)))
    else .const true
  | .extract lo => eqE v (.extract lo n.w xa)
  | .concat =>
    if h : n.aw ≤ n.w then eqE v (.append xa (n.b.expr (n.w - n.aw)) (by omega)) else .const true
  | .ite => .ite (.literal (.getLsbD (n.c.expr 1) 0)) (eqE v x) (eqE v y)
  | .eq => r (.literal (.bin xa .eq ya))
  | .ult => r (.literal (.bin xa .ult ya))
  | .ule => r (.not (.literal (.bin ya .ult xa)))
  | .slt => r (sltE xa ya)
  | .sle => r (.not (sltE ya xa))

/-- Conjunction of `f lo, ..., f (lo + n - 1)` as a balanced tree. -/
def conj (f : Nat → L) (lo n : Nat) : L :=
  if n = 0 then .const true
  else if n = 1 then f lo
  else .gate .and (conj f lo (n / 2)) (conj f (lo + n / 2) (n - n / 2))
termination_by n
decreasing_by all_goals omega

/-- Check that an operand `arg` references only nodes `< k` and, if it is a node, has exact bit
width `expectedW`. -/
def checkArgFlavor (nodes : Array Node) (k expectedW : Nat) : Arg → Bool
  | .imm _ => true
  | .node i => decide (i < k) && (nodes[i]!.w == expectedW)

/-- Post-lowering IR flavor gate for a single bit-vector node (Verus `check_ast_flavor` pattern):
rejects zero-width nodes, out-of-range extracts, width-mismatched operands, non-1-bit comparison /
ITE condition operands, and non-DAG node references fail-closed before CNF encoding. -/
def checkNodeFlavor (nodes : Array Node) (k : Nat) (n : Node) : Bool :=
  decide (0 < n.w) &&
  n.a.before k && n.b.before k && n.c.before k &&
  match n.op with
  | .var | .const _ => true
  | .neg | .not =>
    checkArgFlavor nodes k n.w n.a
  | .add | .sub | .mul | .udiv | .urem | .sdiv | .srem | .smod
  | .and | .or | .xor | .shl | .lshr | .ashr =>
    checkArgFlavor nodes k n.w n.a && checkArgFlavor nodes k n.w n.b
  | .zext | .sext =>
    decide (0 < n.aw) && decide (n.aw ≤ n.w) && checkArgFlavor nodes k n.aw n.a
  | .extract lo =>
    decide (lo + n.w ≤ n.aw) && checkArgFlavor nodes k n.aw n.a
  | .concat =>
    decide (0 < n.aw) && decide (n.aw < n.w) &&
    checkArgFlavor nodes k n.aw n.a && checkArgFlavor nodes k (n.w - n.aw) n.b
  | .ite =>
    checkArgFlavor nodes k 1 n.c &&
    checkArgFlavor nodes k n.w n.a && checkArgFlavor nodes k n.w n.b
  | .eq | .ult | .ule | .slt | .sle =>
    n.w == 1 && decide (0 < n.aw) &&
    checkArgFlavor nodes k n.aw n.a && checkArgFlavor nodes k n.aw n.b

/-- Decidable post-lowering IR flavor gate for a `Prog` (Verus `check_ast_flavor` pattern):
every node passes `checkNodeFlavor` and the goal is a valid 1-bit argument in range. -/
def checkProgFlavor (p : Prog) : Bool :=
  (List.range p.nodes.size).all (fun k => checkNodeFlavor p.nodes k p.nodes[k]!) &&
  p.goal.before p.nodes.size &&
  checkArgFlavor p.nodes p.nodes.size 1 p.goal

/-- Satisfiable iff some environment falsifies the goal (one direction is proved in `Encode.lean`). -/
def Prog.encode (p : Prog) : L :=
  .gate .and (.not (.literal (.getLsbD (p.goal.expr 1) 0)))
    (conj (fun k => (p.nodes[k]!).constraint k) 0 p.nodes.size)

/-- Fail-closed flavor-gated encoding: returns `none` if `p` fails `checkProgFlavor`. -/
def Prog.encodeChecked (p : Prog) : Option L :=
  if checkProgFlavor p then some p.encode else none

def Prog.cnf (p : Prog) : CNF Nat := AIG.toCNF p.encode.bitblast.relabelNat

/-- Lean's verified LRAT checker on a proof in the binary or text LRAT format. -/
def verifyCnf (cnf : CNF Nat) (proof : ByteArray) : Bool :=
  match LRAT.parseLRATProof proof with
  | .ok actions => LRAT.check actions cnf
  | .error _ => false

/-! ## Models -/

/-- The model lines of CaDiCaL's output: literal values by variable (1-based). -/
def parseModel (out : String) : Std.HashMap Nat Bool := Id.run do
  let mut m : Std.HashMap Nat Bool := {}
  for line in out.splitOn "\n" do
    if line.startsWith "v " then
      for tok in (line.drop 2).toString.splitOn " " do
        match tok.toInt? with
        | some l => if l != 0 then m := m.insert l.natAbs (0 < l)
        | none => pure ()
  return m

/-- The `var` values of `nodes` in a model of the CNF of `ent` (`bv_decide`'s layout: AIG nodes
first, then atoms). -/
def modelVars (nodes : Array Node) (ent : AIG.Entrypoint BVBit) (model : Std.HashMap Nat Bool) :
    Nat → Nat := Id.run do
  let (rel, atoms) := ent.relabelNat'
  let size := rel.aig.decls.size
  let mut vals : Array Nat := Array.replicate nodes.size 0
  for k in [0:nodes.size] do
    if let .var := nodes[k]!.op then
      let w := nodes[k]!.w
      let mut v := 0
      for i in [0:w] do
        if h : i < w then
          match atoms[({ w, var := k, idx := ⟨i, h⟩ } : BVBit)]? with
          | some a => if model.getD (a + size + 1) false then v := v ||| (1 <<< i)
          | none => pure ()
      vals := vals.set! k v
  return fun k => vals.getD k 0

end AIRLean.Symb
