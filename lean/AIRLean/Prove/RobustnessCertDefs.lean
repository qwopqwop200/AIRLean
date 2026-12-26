import Lean.Data.Json
import AIRLean.Prove.GuardAudit
import AIRLean.Prove.ExecBudgetDefs
import AIRLean.Prove.SpinDeadlockDefs

/-! Runtime admission gate definitions for WebGPU / Vulkan translated-AIR robustness (`AIRLean.Prove.RobustnessCert`). -/

namespace AIRLean.Prove.RobustnessCert

open Lean (Json)
open AIRLean.Prove.GuardAudit
open AIRLean.Prove.ExecBudget
open AIRLean.Prove.SpinDeadlock

/-- Combined WebGPU/Vulkan translated-AIR security & robustness admission certificate. -/
structure RobustnessCert where
  kernelName                : String := ""
  guards                    : List GuardAuditSpec
  loopTree                  : LoopTree
  maxStepBudget             : Nat
  spinGraph                 : SpinWaitGraph
  requireSideEffectBarriers : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Structured admission failure reason. -/
inductive RobustnessFailure where
  | guardDefect (accessName : String) (defect : GuardDefect)
  | impureLoopExit
  | loopMeasureInvalid
  | budgetExceeded (computedBudget maxBudget : Nat)
  | spinDeadlockObe
  deriving Repr, DecidableEq, Inhabited

/-- **Unified WebGPU/Vulkan Admission Gate Checker**:
returns `true` iff all bounds guards are complete, the loop tree passes pure-exit and step-budget
verification, and the spin-wait graph is free of OBE deadlocks. -/
def checkRobustnessCertB (c : RobustnessCert) : Bool :=
  c.guards.all checkGuardCompleteB &&
  checkExecBudgetB c.loopTree c.maxStepBudget &&
  !checkObeDeadlockB c.spinGraph &&
  (!c.requireSideEffectBarriers || c.guards.all (·.hasSideEffectBarrier))

/-- Collect every concrete admission failure for reporting/diagnostics. -/
def diagnoseRobustness (c : RobustnessCert) : List RobustnessFailure :=
  let gFails : List RobustnessFailure :=
    c.guards.filterMap fun g =>
      match auditGuard g with
      | some d => some (.guardDefect g.accessName d)
      | none => none
  let exitFail : List RobustnessFailure :=
    if c.loopTree.pureExitsB then [] else [.impureLoopExit]
  let measFail : List RobustnessFailure :=
    if c.loopTree.measuresOkB then [] else [.loopMeasureInvalid]
  let budFail : List RobustnessFailure :=
    if c.loopTree.stepBudget ≤ c.maxStepBudget then []
    else [.budgetExceeded c.loopTree.stepBudget c.maxStepBudget]
  let spinFail : List RobustnessFailure :=
    if checkObeDeadlockB c.spinGraph then [.spinDeadlockObe] else []
  gFails ++ exitFail ++ measFail ++ budFail ++ spinFail

/-! ## JSON Serialization -/

def RobustnessFailure.toJson : RobustnessFailure → Json
  | .guardDefect name d =>
    Json.mkObj [("kind", Json.str "guard_defect"), ("access_name", Json.str name),
      ("detail", d.toJson)]
  | .impureLoopExit =>
    Json.mkObj [("kind", Json.str "impure_loop_exit")]
  | .loopMeasureInvalid =>
    Json.mkObj [("kind", Json.str "loop_measure_invalid")]
  | .budgetExceeded comp maxB =>
    Json.mkObj [("kind", Json.str "budget_exceeded"), ("computed_budget", Json.num comp),
      ("max_budget", Json.num maxB)]
  | .spinDeadlockObe =>
    Json.mkObj [("kind", Json.str "spin_deadlock_obe")]

def RobustnessCert.toJson (c : RobustnessCert) : Json :=
  Json.mkObj [
    ("kernel", Json.str c.kernelName),
    ("admitted", Json.bool (checkRobustnessCertB c)),
    ("step_budget", Json.num c.loopTree.stepBudget),
    ("max_step_budget", Json.num c.maxStepBudget),
    ("obe_deadlock", Json.bool (checkObeDeadlockB c.spinGraph)),
    ("failures", Json.arr ((diagnoseRobustness c).toArray.map RobustnessFailure.toJson))
  ]

end AIRLean.Prove.RobustnessCert
