import Lean.Data.Json
import AIRLean.Prove.GuardAudit
import AIRLean.Prove.ExecBudget
import AIRLean.Prove.SpinDeadlock

/-!
# WebGPU / Vulkan Translated-AIR Security & Robustness Admission Gate

Composes three machine-checked security pillars into a single decidable admission certificate for
untrusted WebGPU / Vulkan compute shaders translated to Metal AIR (e.g., via Naga or Tint):

1. **Bit-Vector Bounds-Guard Completeness (`GuardAudit.checkGuardCompleteB`)**:
   every buffer access has a complete, zero-length-safe, wrap-free `BitVec 32` bounds guard with
   `sideEffectBarrier` present.
2. **Certified Execution Budget & Pure Loop Exits (`ExecBudget.checkExecBudgetB`)**:
   zero Deathray-style spin loops (`NoSpinExit`) and certified worst-case step bound `≤ maxStepBudget`.
3. **OBE Spin-Deadlock Freedom (`!SpinDeadlock.checkObeDeadlockB`)**:
   no occupancy-bound forward-progress deadlock window across threadgroups.

## Headline Theorem
* `robustnessCert_sound` -- if `checkRobustnessCertB c = true`, then:
  1. Every access guard in `c.guards` satisfies full `BitVec 32` bounds safety, wrap-freedom, and
     `hasSideEffectBarrier = true` (`GuardAudit.guardAudit_complete_implies_inBounds`).
  2. Every loop in `c.loopTree` has pure exit slices (`ExecBudget.NoSpinExit`) and every valid
     execution finishes within `c.maxStepBudget` steps (`ExecBudget.execBudget_step_bound_sound`).
  3. `SpinDeadlock.checkObeDeadlockB c.spinGraph = false`.
  4. `diagnoseRobustness c = []` (zero diagnostic failures).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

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

private theorem filterMap_auditGuard_nil (gs : List GuardAuditSpec)
    (h : ∀ g ∈ gs, checkGuardCompleteB g = true) :
    gs.filterMap (fun g =>
      match auditGuard g with
      | some d => some (RobustnessFailure.guardDefect g.accessName d)
      | none => none) = [] := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg : auditGuard g = none :=
      Option.isNone_iff_eq_none.mp (h g List.mem_cons_self)
    simp only [List.filterMap_cons, hg]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Headline Theorem (`robustnessCert_sound`)**:
if `checkRobustnessCertB c = true`, then EVERY admitted kernel satisfies:
1. Full `BitVec 32` bounds-guard completeness and wrap-freedom on every `g ∈ c.guards`
   (including `g.hasSideEffectBarrier = true`).
2. Pure loop exit slices (`ExecBudget.NoSpinExit c.loopTree`) and certified step bound
   `∀ s, ExecSteps c.loopTree s → s ≤ c.maxStepBudget`.
3. Zero OBE spin-deadlock windows (`checkObeDeadlockB c.spinGraph = false`).
4. `diagnoseRobustness c = []`. -/
theorem robustnessCert_sound (c : RobustnessCert)
    (h : checkRobustnessCertB c = true) :
    (∀ g ∈ c.guards,
      g.hasSideEffectBarrier = true ∧
      ∀ (idx len : BitVec 32),
        len.toNat ≤ g.maxLen.toNat →
        (g.allowZeroLen = false → 0 < len.toNat) →
        evalGuardPass g.guard idx len = true →
        let gIdx := evalGuardedIdx g.guard idx len
        gIdx.toNat < len.toNat ∧
        gIdx.toNat * g.stride.toNat + g.elemBytes.toNat < 2 ^ 32 ∧
        gIdx.toNat * g.stride.toNat + g.elemBytes.toNat ≤ g.bufBytes) ∧
    NoSpinExit c.loopTree ∧
    (∀ s, ExecSteps c.loopTree s → s ≤ c.maxStepBudget) ∧
    checkObeDeadlockB c.spinGraph = false ∧
    diagnoseRobustness c = [] := by
  unfold checkRobustnessCertB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hguards, hbud⟩, hspin⟩, _⟩ := h
  have hbudUnf := hbud
  unfold checkExecBudgetB at hbudUnf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbudUnf
  refine ⟨?_, execBudget_pureExit_noSpin c.loopTree c.maxStepBudget hbud, ?_, hspin, ?_⟩
  · intro g hg
    have ⟨hbar, hall⟩ := guardAudit_complete_implies_inBounds g (hguards g hg)
    refine ⟨hbar, fun idx len hlen hnz hpass => ?_⟩
    have ⟨h1, h2, h3, _⟩ := hall idx len hlen hnz hpass
    exact ⟨h1, h2, h3⟩
  · intro s hex
    exact (execBudget_step_bound_sound c.loopTree c.maxStepBudget hbud s hex).2
  · unfold diagnoseRobustness
    rw [filterMap_auditGuard_nil c.guards hguards, hbudUnf.1.1, hbudUnf.1.2, hspin]
    simp [hbudUnf.2]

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
