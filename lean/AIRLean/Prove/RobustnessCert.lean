import AIRLean.Prove.RobustnessCertDefs
import AIRLean.Prove.ExecBudget

/-! Soundness proofs for WebGPU / Vulkan translated-AIR security & robustness admission gate. -/

namespace AIRLean.Prove.RobustnessCert
open AIRLean.Prove.GuardAudit AIRLean.Prove.ExecBudget AIRLean.Prove.SpinDeadlock

theorem robustnessCert_sound (c : RobustnessCert) (h : checkRobustnessCertB c = true) :
    (∀ g ∈ c.guards, g.hasSideEffectBarrier = true ∧
      ∀ (idx len : BitVec 32), len.toNat ≤ g.maxLen.toNat → (g.allowZeroLen = false → 0 < len.toNat) →
        evalGuardPass g.guard idx len = true →
        let gIdx := evalGuardedIdx g.guard idx len
        gIdx.toNat < len.toNat ∧ gIdx.toNat * g.stride.toNat + g.elemBytes.toNat < 2 ^ 32 ∧
        gIdx.toNat * g.stride.toNat + g.elemBytes.toNat ≤ g.bufBytes) ∧
    NoSpinExit c.loopTree ∧ (∀ s, ExecSteps c.loopTree s → s ≤ c.maxStepBudget) ∧
    checkObeDeadlockB c.spinGraph = false ∧ diagnoseRobustness c = [] := by
  simp only [checkRobustnessCertB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hguards, hbud⟩, hspin⟩, _⟩ := h
  have hbudUnf := hbud; simp only [checkExecBudgetB, Bool.and_eq_true, decide_eq_true_eq] at hbudUnf
  refine ⟨fun g hg => ?_, execBudget_pureExit_noSpin c.loopTree c.maxStepBudget hbud,
    fun s hex => (execBudget_step_bound_sound c.loopTree c.maxStepBudget hbud s hex).2, hspin, ?_⟩
  · have ⟨hbar, hall⟩ := guardAudit_complete_implies_inBounds g (hguards g hg)
    exact ⟨hbar, fun idx len hlen hnz hpass => let ⟨h1, h2, h3, _⟩ := hall idx len hlen hnz hpass; ⟨h1, h2, h3⟩⟩
  · unfold diagnoseRobustness
    simp only [hbudUnf.1.1, hbudUnf.1.2, hbudUnf.2, hspin, ↓reduceIte, Bool.false_eq_true, List.append_nil]
    exact List.filterMap_eq_nil_iff.mpr fun g hg => by simp [Option.isNone_iff_eq_none.mp (hguards g hg)]

end AIRLean.Prove.RobustnessCert
