import AIRLean.Prove.RobustnessCertDefs
import AIRLean.Prove.ExecBudget

/-! Soundness proofs for WebGPU / Vulkan translated-AIR security & robustness admission gate. -/

namespace AIRLean.Prove.RobustnessCert

open AIRLean.Prove.GuardAudit
open AIRLean.Prove.ExecBudget
open AIRLean.Prove.SpinDeadlock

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
    simp only [hbudUnf.1.1, hbudUnf.1.2, hbudUnf.2, hspin, ↓reduceIte, Bool.false_eq_true, List.append_nil]
    have hfm : ∀ gs : List GuardAuditSpec, (∀ g ∈ gs, checkGuardCompleteB g = true) →
        gs.filterMap (fun g => match auditGuard g with | some d => some (RobustnessFailure.guardDefect g.accessName d) | none => none) = [] := by
      intro gs hgs
      induction gs with
      | nil => rfl
      | cons g rest ih =>
        have hg : auditGuard g = none := Option.isNone_iff_eq_none.mp (hgs g List.mem_cons_self)
        simp only [List.filterMap_cons, hg]
        exact ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    exact hfm c.guards hguards

end AIRLean.Prove.RobustnessCert
