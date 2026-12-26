import Lean.Data.Json
import AIRLean.Prove.UniversalSafetyDefs

namespace AIRLean.Prove.ExecBudget
open Lean (Json)
open AIRLean.Prove.UniversalSafety

inductive MemSpace where
  | thread | constant | device | threadgroup
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ExitSliceOp where
  | pureArith | readMem (sp : MemSpace) | atomicRmw (sp : MemSpace) | externalCall
  deriving Repr, BEq, DecidableEq, Inhabited

structure ExitSlice where
  loopName : String := ""
  ops      : List ExitSliceOp := []
  deriving Repr, BEq, DecidableEq, Inhabited

def ExitSliceOp.isPure : ExitSliceOp → Bool
  | .pureArith | .readMem .thread | .readMem .constant => true
  | _ => false

def ExitSlice.isPure (s : ExitSlice) : Bool := s.ops.all ExitSliceOp.isPure

inductive LoopTree where
  | leaf (bodyOps : Nat)
  | seq (a b : LoopTree)
  | branch (a b : LoopTree)
  | loop (cert : LoopMeasureCert) (exitSlice : ExitSlice) (body : LoopTree)
  deriving Repr, BEq, DecidableEq, Inhabited

def LoopTree.stepBudget : LoopTree → Nat
  | .leaf n => n
  | .seq a b => a.stepBudget + b.stepBudget
  | .branch a b => Nat.max a.stepBudget b.stepBudget
  | .loop cert _ body => 1 + cert.maxSteps * (1 + body.stepBudget)

def LoopTree.pureExitsB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b | .branch a b => a.pureExitsB && b.pureExitsB
  | .loop _ slice body => slice.isPure && body.pureExitsB

def LoopTree.measuresOkB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b | .branch a b => a.measuresOkB && b.measuresOkB
  | .loop cert _ body => checkLoopTerminatesB cert && body.measuresOkB

def checkExecBudgetB (tree : LoopTree) (maxBudget : Nat) : Bool :=
  tree.pureExitsB && tree.measuresOkB && decide (tree.stepBudget ≤ maxBudget)

def ExitSliceOp.toString : ExitSliceOp → String
  | .pureArith => "pure_arith" | .externalCall => "external_call"
  | .readMem .thread => "read_thread" | .readMem .constant => "read_constant"
  | .readMem .device => "read_device" | .readMem .threadgroup => "read_threadgroup"
  | .atomicRmw .thread => "atomic_thread" | .atomicRmw .constant => "atomic_constant"
  | .atomicRmw .device => "atomic_device" | .atomicRmw .threadgroup => "atomic_threadgroup"

def LoopTree.toJson (tree : LoopTree) (maxBudget : Nat) : Json :=
  Json.mkObj [("step_budget", .num tree.stepBudget), ("max_budget", .num maxBudget),
    ("pure_exits", .bool tree.pureExitsB), ("measures_ok", .bool tree.measuresOkB),
    ("admitted", .bool (checkExecBudgetB tree maxBudget))]

end AIRLean.Prove.ExecBudget
