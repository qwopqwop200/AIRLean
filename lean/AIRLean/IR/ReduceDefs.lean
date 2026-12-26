import AIRLean.IR.Syntax

/-!
# Runtime definitions for AIR Backward-Slice & CFG Delta-Debugger (`IR/ReduceDefs`)

Total, fuel-bounded (zero `partial def`) def-use analysis, backward slicing, dead pure-instruction
elimination, and constant branch simplification decoupled from `AIRLean.IR.WF` and the
preservation/monotonicity proofs in `AIRLean.IR.Reduce`.
-/

namespace AIRLean.IR.Reduce

open AIRLean.IR

/-! ## Def-Use Extraction -/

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
  | .bin _ _ a b => valueUses a ++ valueUses b
  | .icmp _ a b => valueUses a ++ valueUses b
  | .fcmp _ a b => valueUses a ++ valueUses b
  | .select c a b => valueUses c ++ valueUses a ++ valueUses b
end

/-- SSA local variable names read by an `Op`. -/
def opUses : Op → List String
  | .bin _ a b => valueUses a ++ valueUses b
  | .fneg a => valueUses a
  | .freeze a => valueUses a
  | .icmp _ a b => valueUses a ++ valueUses b
  | .fcmp _ a b => valueUses a ++ valueUses b
  | .select c t f => valueUses c ++ valueUses t ++ valueUses f
  | .cast _ v _ => valueUses v
  | .phi inc => inc.flatMap (fun p => valueUses p.1)
  | .gep _ base idxs => valueUses base ++ valueListUses idxs
  | .load _ ptr _ => valueUses ptr
  | .store v ptr _ => valueUses v ++ valueUses ptr
  | .alloca _ (some cnt) _ => valueUses cnt
  | .alloca _ none _ => []
  | .call _ _ args _ => valueListUses args
  | .br _ => []
  | .condbr c _ _ => valueUses c
  | .switch c _ _ => valueUses c
  | .ret (some v) => valueUses v
  | .ret none => []
  | .unreachable => []
  | .extractelement v idx => valueUses v ++ valueUses idx
  | .insertelement v elt idx => valueUses v ++ valueUses elt ++ valueUses idx
  | .shufflevector a b _ => valueUses a ++ valueUses b
  | .extractvalue agg _ => valueUses agg
  | .insertvalue agg elt _ => valueUses agg ++ valueUses elt
  | .atomicrmw _ ptr v _ => valueUses ptr ++ valueUses v
  | .cmpxchg ptr cmp new _ _ _ => valueUses ptr ++ valueUses cmp ++ valueUses new
  | .fence _ => []

/-- SSA local variable names read by an `Instr`. -/
def instrUses (ins : Instr) : List String := opUses ins.op

/-- True iff an `Op` may have observable memory/synchronization/control side effects. -/
def hasSideEffect : Op → Bool
  | .store _ _ _ | .call _ _ _ _ | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _
  | .fence _ | .br _ | .condbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => true
  | _ => false

/-! ## Function Size Metric -/

/-- Total number of instructions across all basic blocks of `f`. -/
def fnInstrCount (f : Function) : Nat :=
  f.blocks.toList.foldl (fun acc b => acc + b.instrs.size) 0

/-! ## Backward Def-Use Slicing -/

/-- Collect all instructions in `f` as a flat list. -/
def allInstrs (f : Function) : List Instr :=
  f.blocks.toList.flatMap (fun b => b.instrs.toList)

/-- Insert `x` into `xs` if not already present. -/
def addUnique (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else x :: xs

/-- Insert all items of `ys` into `xs` uniquely. -/
def addAllUnique (xs ys : List String) : List String :=
  ys.foldl addUnique xs

/-- One backward closure step: for every instruction whose `res` is in `needed`, add its operand
uses into `needed`. -/
def backwardStep (instrs : List Instr) (needed : List String) : List String :=
  instrs.foldl (fun acc ins =>
    match ins.res with
    | some r => if acc.contains r then addAllUnique acc (instrUses ins) else acc
    | none => acc) needed

/-- Fuel-bounded fixpoint of `backwardStep` (structurally terminating on `fuel`). -/
def backwardClosure (instrs : List Instr) : Nat → List String → List String
  | 0, needed => needed
  | fuel + 1, needed =>
    let next := backwardStep instrs needed
    if next.length == needed.length then needed
    else backwardClosure instrs fuel next

/-- Filter an array of instructions while always keeping any index where `keepIdx i ins = true`. -/
def filterInstrsWithIdx (arr : Array Instr) (keepIdx : Nat → Instr → Bool) : Array Instr :=
  go 0 arr.size arr keepIdx #[]
where
  go (i rem : Nat) (arr : Array Instr) (keepIdx : Nat → Instr → Bool) (acc : Array Instr) :
      Array Instr :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < arr.size then
        let ins := arr[i]
        let acc' := if keepIdx i ins then acc.push ins else acc
        go (i + 1) r arr keepIdx acc'
      else acc

/-- Seed SSA variables needed for a backward slice from `(targetBlock, targetIdx)` plus all
terminator conditions (so CFG edges remain valid). -/
def sliceSeeds (f : Function) (targetBlock : String) (targetIdx : Nat) : List String :=
  let termSeeds := f.blocks.toList.foldl (fun acc b =>
    match b.instrs.back? with
    | some term => addAllUnique acc (instrUses term)
    | none => acc) []
  let targetSeeds := match f.blocks.toList.find? (fun b => b.label == targetBlock) with
    | some b =>
      match b.instrs[targetIdx]? with
      | some ins =>
        let acc1 := addAllUnique termSeeds (instrUses ins)
        match ins.res with
        | some r => addUnique acc1 r
        | none => acc1
      | none => termSeeds
    | none => termSeeds
  targetSeeds

/-- Backward def-use slice of `f` targeting instruction index `targetIdx` in block `targetBlock`.
Always preserves:
* the target instruction `(targetBlock, targetIdx)`,
* every block's terminator instruction (last index of each block),
* all instructions defining any SSA value transitively needed by the target or terminators. -/
def backwardSlice (f : Function) (targetBlock : String) (targetIdx : Nat) : Function :=
  let instrs := allInstrs f
  let seeds := sliceSeeds f targetBlock targetIdx
  let needed := backwardClosure instrs (instrs.length + 1) seeds
  let newBlocks := f.blocks.map fun b =>
    let lastIdx := b.instrs.size - 1
    let isTargetBlk := b.label == targetBlock
    let kept := filterInstrsWithIdx b.instrs fun idx ins =>
      (idx == lastIdx) ||
      (isTargetBlk && idx == targetIdx) ||
      (match ins.res with | some r => needed.contains r | none => false)
    { b with instrs := kept }
  { f with blocks := newBlocks }

/-! ## Dead Pure-Instruction Elimination -/

/-- Collect all SSA local names used anywhere in `f`. -/
def allUsedVars (f : Function) : List String :=
  (allInstrs f).foldl (fun acc ins => addAllUnique acc (instrUses ins)) []

/-- Drop pure (side-effect-free, non-terminator) instructions whose result is never used and not
listed in `keepVars`. Always retains each block's final terminator instruction. -/
def elimDeadInstrs (f : Function) (keepVars : List String := []) : Function :=
  let used := addAllUnique (allUsedVars f) keepVars
  let newBlocks := f.blocks.map fun b =>
    let lastIdx := b.instrs.size - 1
    let kept := filterInstrsWithIdx b.instrs fun idx ins =>
      (idx == lastIdx) ||
      hasSideEffect ins.op ||
      (match ins.res with | some r => used.contains r | none => true)
    { b with instrs := kept }
  { f with blocks := newBlocks }

/-! ## Constant Branch Simplification -/

/-- Simplify a single instruction's conditional branch if its condition is an integer constant
or both targets are identical. -/
def simplifyInstrBranch (ins : Instr) : Instr :=
  match ins.op with
  | .condbr c t f =>
    if t == f then
      { ins with op := .br t }
    else
      match c with
      | .int _ v =>
        if v == 0 then { ins with op := .br f }
        else { ins with op := .br t }
      | _ => ins
  | _ => ins

/-- Simplify constant/degenerate conditional branches across all blocks of `f`. -/
def simplifyBranches (f : Function) : Function :=
  { f with blocks := f.blocks.map fun b => { b with instrs := b.instrs.map simplifyInstrBranch } }

/-! ## Unified Reduction Step -/

/-- One verified delta-debugging / slicing reduction step on an `IR.Function`. -/
inductive ReduceStep where
  | backwardSlice (targetBlock : String) (targetIdx : Nat)
  | elimDead (keepVars : List String)
  | simplifyBranches
  deriving Repr, BEq, Inhabited

/-- Apply a single verified reduction step to `f`. -/
def reduceStep (step : ReduceStep) (f : Function) : Function :=
  match step with
  | .backwardSlice blk idx => backwardSlice f blk idx
  | .elimDead keepVars => elimDeadInstrs f keepVars
  | .simplifyBranches => simplifyBranches f

end AIRLean.IR.Reduce
