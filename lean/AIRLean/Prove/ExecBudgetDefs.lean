import Lean.Data.Json
import AIRLean.Prove.UniversalSafetyDefs

/-!
# Runtime Execution-Budget & Pure-Exit Definitions (`Prove/ExecBudgetDefs.lean`)

Executable definitions for `MemSpace`, `ExitSliceOp`, `ExitSlice`, `LoopTree`, `stepBudget`,
`pureExitsB`, `measuresOkB`, `checkExecBudgetB`, and JSON serializers, decoupled from the
soundness proofs in `AIRLean.Prove.ExecBudget`.
-/

namespace AIRLean.Prove.ExecBudget

open Lean (Json)
open AIRLean.Prove.UniversalSafety

/-- Address space of a memory read appearing in a loop exit slice. -/
inductive MemSpace where
  | thread
  | constant
  | device
  | threadgroup
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Operations permitted/forbidden in a loop exit condition's backward data slice. -/
inductive ExitSliceOp where
  | pureArith
  | readMem (sp : MemSpace)
  | atomicRmw (sp : MemSpace)
  | externalCall
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Backward data slice of a loop's exit condition. -/
structure ExitSlice where
  loopName : String := ""
  ops      : List ExitSliceOp := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An exit-slice op is pure iff it does NOT read `device` or `threadgroup` memory, does NOT
perform an atomic RMW, and does NOT invoke an opaque external call. -/
def ExitSliceOp.isPure : ExitSliceOp → Bool
  | .pureArith => true
  | .readMem .thread => true
  | .readMem .constant => true
  | .readMem .device => false
  | .readMem .threadgroup => false
  | .atomicRmw _ => false
  | .externalCall => false

/-- An `ExitSlice` is pure iff every op in its backward slice is pure. -/
def ExitSlice.isPure (s : ExitSlice) : Bool :=
  s.ops.all ExitSliceOp.isPure

/-- Hierarchical structured loop tree of a kernel. -/
inductive LoopTree where
  | leaf (bodyOps : Nat)
  | seq (a b : LoopTree)
  | branch (a b : LoopTree)
  | loop (cert : LoopMeasureCert) (exitSlice : ExitSlice) (body : LoopTree)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Certified hierarchical worst-case step budget `W_total`:
* `leaf n` => `n`
* `seq a b` => `a.stepBudget + b.stepBudget` (`sum` for sequential)
* `branch a b` => `max a.stepBudget b.stepBudget`
* `loop cert _ body` => `1 + cert.maxSteps * (1 + body.stepBudget)` (`mul` for nested loops,
  charging 1 step for the final exit check and `1 + body.stepBudget` per iteration). -/
def LoopTree.stepBudget : LoopTree → Nat
  | .leaf n => n
  | .seq a b => a.stepBudget + b.stepBudget
  | .branch a b => Nat.max a.stepBudget b.stepBudget
  | .loop cert _ body => 1 + cert.maxSteps * (1 + body.stepBudget)

/-- Check that every loop in `tree` has a pure exit slice (no device/threadgroup reads or atomics). -/
def LoopTree.pureExitsB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b => a.pureExitsB && b.pureExitsB
  | .branch a b => a.pureExitsB && b.pureExitsB
  | .loop _ slice body => slice.isPure && body.pureExitsB

/-- Check that every loop in `tree` passes `UniversalSafety.checkLoopTerminatesB`. -/
def LoopTree.measuresOkB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b => a.measuresOkB && b.measuresOkB
  | .branch a b => a.measuresOkB && b.measuresOkB
  | .loop cert _ body => checkLoopTerminatesB cert && body.measuresOkB

/-- **Unified Execution-Budget Admission Gate**:
verifies pure loop exits, well-founded loop termination measures, and `tree.stepBudget ≤ maxBudget`. -/
def checkExecBudgetB (tree : LoopTree) (maxBudget : Nat) : Bool :=
  tree.pureExitsB && tree.measuresOkB && decide (tree.stepBudget ≤ maxBudget)

/-! ## JSON Serialization -/

def ExitSliceOp.toString : ExitSliceOp → String
  | .pureArith => "pure_arith"
  | .readMem .thread => "read_thread"
  | .readMem .constant => "read_constant"
  | .readMem .device => "read_device"
  | .readMem .threadgroup => "read_threadgroup"
  | .atomicRmw .thread => "atomic_thread"
  | .atomicRmw .constant => "atomic_constant"
  | .atomicRmw .device => "atomic_device"
  | .atomicRmw .threadgroup => "atomic_threadgroup"
  | .externalCall => "external_call"

def LoopTree.toJson (tree : LoopTree) (maxBudget : Nat) : Json :=
  Json.mkObj [
    ("step_budget", Json.num tree.stepBudget),
    ("max_budget", Json.num maxBudget),
    ("pure_exits", Json.bool tree.pureExitsB),
    ("measures_ok", Json.bool tree.measuresOkB),
    ("admitted", Json.bool (checkExecBudgetB tree maxBudget))
  ]

end AIRLean.Prove.ExecBudget
