import AIRLean.IR.Syntax

/-!
# Runtime definitions for AIR Backward-Slice & CFG Delta-Debugger (`IR/ReduceDefs`)
-/

namespace AIRLean.IR.Reduce
open AIRLean.IR

mutual
/-- SSA local variable names referenced inside a `Value`. -/
def valueUses : Value → List String
  | .local name _ => [name]
  | .agg _ elems => valueListUses elems
  | .cexpr _ e => constExprUses e
  | _ => []

/-- SSA local variable names referenced inside a list of `Value`s. -/
def valueListUses : List Value → List String
  | [] => []
  | v :: vs => valueUses v ++ valueListUses vs

/-- SSA local variable names referenced inside a `ConstExpr`. -/
def constExprUses : ConstExpr → List String
  | .gep _ _ base idxs => valueUses base ++ valueListUses idxs
  | .cast _ v => valueUses v
  | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => valueUses a ++ valueUses b
  | .select c a b => valueUses c ++ valueUses a ++ valueUses b
end

/-- SSA local variable names read by an `Op`. -/
def opUses : Op → List String
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .alloca _ (some a) _
  | .condbr a _ _ | .switch a _ _ | .ret (some a) | .extractvalue a _ => valueUses a
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .store a b _ | .extractelement a b
  | .shufflevector a b _ | .insertvalue a b _ | .atomicrmw _ a b _ => valueUses a ++ valueUses b
  | .select a b c | .insertelement a b c | .cmpxchg a b c _ _ _ => valueUses a ++ valueUses b ++ valueUses c
  | .phi inc => inc.flatMap (valueUses ·.1)
  | .gep _ base idxs => valueUses base ++ valueListUses idxs
  | .call _ _ args _ => valueListUses args
  | .alloca _ none _ | .br _ | .ret none | .unreachable | .fence _ => []

def instrUses (ins : Instr) : List String := opUses ins.op

/-- True iff an `Op` may have observable memory/synchronization/control side effects. -/
def hasSideEffect : Op → Bool
  | .store _ _ _ | .call _ _ _ _ | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _
  | .fence _ | .br _ | .condbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => true
  | _ => false

def fnInstrCount (f : Function) : Nat := f.blocks.toList.foldl (fun acc b => acc + b.instrs.size) 0
def allInstrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)
def addUnique (xs : List String) (x : String) : List String := if xs.contains x then xs else x :: xs
def addAllUnique (xs ys : List String) : List String := ys.foldl addUnique xs

def backwardStep (instrs : List Instr) (needed : List String) : List String :=
  instrs.foldl (fun acc ins =>
    match ins.res with
    | some r => if acc.contains r then addAllUnique acc (instrUses ins) else acc
    | none => acc) needed

def backwardClosure (instrs : List Instr) : Nat → List String → List String
  | 0, needed => needed
  | fuel + 1, needed =>
    let next := backwardStep instrs needed
    if next.length == needed.length then needed else backwardClosure instrs fuel next

/-- Filter an array of instructions while always keeping any index where `keepIdx i ins = true`. -/
def filterInstrsWithIdx (arr : Array Instr) (keepIdx : Nat → Instr → Bool) : Array Instr :=
  go 0 arr.size arr keepIdx #[]
where
  go (i rem : Nat) (arr : Array Instr) (keepIdx : Nat → Instr → Bool) (acc : Array Instr) : Array Instr :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < arr.size then
        let ins := arr[i]
        go (i + 1) r arr keepIdx (if keepIdx i ins then acc.push ins else acc)
      else acc

def sliceSeeds (f : Function) (targetBlock : String) (targetIdx : Nat) : List String :=
  let termSeeds := f.blocks.toList.foldl (fun acc b =>
    (b.instrs.back?.map (addAllUnique acc ∘ instrUses)).getD acc) []
  match (f.blocks.toList.find? (·.label == targetBlock)).bind (·.instrs[targetIdx]?) with
  | some ins =>
    let acc1 := addAllUnique termSeeds (instrUses ins)
    (ins.res.map (addUnique acc1)).getD acc1
  | none => termSeeds

def filterBlocksKeepingLast (f : Function) (keep : Block → Nat → Instr → Bool) : Function :=
  { f with blocks := f.blocks.map fun b =>
      { b with instrs := filterInstrsWithIdx b.instrs fun idx ins => idx == b.instrs.size - 1 || keep b idx ins } }

/-- Backward def-use slice of `f` targeting `(targetBlock, targetIdx)`. -/
def backwardSlice (f : Function) (targetBlock : String) (targetIdx : Nat) : Function :=
  let instrs := allInstrs f
  let needed := backwardClosure instrs (instrs.length + 1) (sliceSeeds f targetBlock targetIdx)
  filterBlocksKeepingLast f fun b idx ins =>
    (b.label == targetBlock && idx == targetIdx) || ins.res.any needed.contains

def allUsedVars (f : Function) : List String :=
  (allInstrs f).foldl (fun acc ins => addAllUnique acc (instrUses ins)) []

/-- Drop unused pure instructions (not in `keepVars`) while retaining block terminators. -/
def elimDeadInstrs (f : Function) (keepVars : List String := []) : Function :=
  let used := addAllUnique (allUsedVars f) keepVars
  filterBlocksKeepingLast f fun _ _ ins =>
    hasSideEffect ins.op || (ins.res.map used.contains).getD true

def simplifyInstrBranch (ins : Instr) : Instr :=
  match ins.op with
  | .condbr c t f =>
    if t == f then { ins with op := .br t }
    else match c with
      | .int _ v => { ins with op := .br (if v == 0 then f else t) }
      | _ => ins
  | _ => ins

def simplifyBranches (f : Function) : Function :=
  { f with blocks := f.blocks.map fun b => { b with instrs := b.instrs.map simplifyInstrBranch } }

inductive ReduceStep where
  | backwardSlice (targetBlock : String) (targetIdx : Nat)
  | elimDead (keepVars : List String)
  | simplifyBranches
  deriving Repr, BEq, Inhabited

def reduceStep (step : ReduceStep) (f : Function) : Function :=
  match step with
  | .backwardSlice blk idx => backwardSlice f blk idx
  | .elimDead keepVars => elimDeadInstrs f keepVars
  | .simplifyBranches => simplifyBranches f

end AIRLean.IR.Reduce
