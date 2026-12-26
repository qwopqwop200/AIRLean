import Lean.Data.Json
import AIRLean.Prove.GuardAudit
import AIRLean.Prove.ExecBudgetDefs
import AIRLean.Prove.SpinDeadlockDefs

namespace AIRLean.Prove.RobustnessCert
open Lean (Json)
open AIRLean.Prove.GuardAudit AIRLean.Prove.ExecBudget AIRLean.Prove.SpinDeadlock

structure RobustnessCert where
  kernelName                : String := ""
  guards                    : List GuardAuditSpec
  loopTree                  : LoopTree
  maxStepBudget             : Nat
  spinGraph                 : SpinWaitGraph
  requireSideEffectBarriers : Bool := true
  deriving Repr, DecidableEq, Inhabited

inductive RobustnessFailure where
  | guardDefect (accessName : String) (defect : GuardDefect)
  | impureLoopExit | loopMeasureInvalid
  | budgetExceeded (computedBudget maxBudget : Nat)
  | spinDeadlockObe
  deriving Repr, DecidableEq, Inhabited

def checkRobustnessCertB (c : RobustnessCert) : Bool :=
  c.guards.all checkGuardCompleteB && checkExecBudgetB c.loopTree c.maxStepBudget &&
  !checkObeDeadlockB c.spinGraph && (!c.requireSideEffectBarriers || c.guards.all (·.hasSideEffectBarrier))

def diagnoseRobustness (c : RobustnessCert) : List RobustnessFailure :=
  (c.guards.filterMap fun g => (auditGuard g).map (.guardDefect g.accessName)) ++
  (if c.loopTree.pureExitsB then [] else [.impureLoopExit]) ++
  (if c.loopTree.measuresOkB then [] else [.loopMeasureInvalid]) ++
  (if c.loopTree.stepBudget ≤ c.maxStepBudget then [] else [.budgetExceeded c.loopTree.stepBudget c.maxStepBudget]) ++
  (if checkObeDeadlockB c.spinGraph then [.spinDeadlockObe] else [])

def RobustnessFailure.toJson : RobustnessFailure → Json
  | .guardDefect name d => Json.mkObj [("kind", .str "guard_defect"), ("access_name", .str name), ("detail", d.toJson)]
  | .impureLoopExit => Json.mkObj [("kind", .str "impure_loop_exit")]
  | .loopMeasureInvalid => Json.mkObj [("kind", .str "loop_measure_invalid")]
  | .budgetExceeded comp maxB =>
    Json.mkObj [("kind", .str "budget_exceeded"), ("computed_budget", .num comp), ("max_budget", .num maxB)]
  | .spinDeadlockObe => Json.mkObj [("kind", .str "spin_deadlock_obe")]

def RobustnessCert.toJson (c : RobustnessCert) : Json :=
  Json.mkObj [("kernel", .str c.kernelName), ("admitted", .bool (checkRobustnessCertB c)),
    ("step_budget", .num c.loopTree.stepBudget), ("max_step_budget", .num c.maxStepBudget),
    ("obe_deadlock", .bool (checkObeDeadlockB c.spinGraph)),
    ("failures", .arr ((diagnoseRobustness c).toArray.map RobustnessFailure.toJson))]

end AIRLean.Prove.RobustnessCert
