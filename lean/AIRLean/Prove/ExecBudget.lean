import AIRLean.Prove.ExecBudgetDefs
import AIRLean.Prove.UniversalSafety

/-! Soundness proofs for pure-exit & hierarchical nested-loop execution-budget prover (`ExecBudgetDefs`). -/

namespace AIRLean.Prove.ExecBudget
open AIRLean.Prove.UniversalSafety

def NoSpinExit : LoopTree → Prop
  | .leaf _ => True
  | .seq a b | .branch a b => NoSpinExit a ∧ NoSpinExit b
  | .loop _ slice body =>
      (∀ op ∈ slice.ops, op ≠ .readMem .device ∧ op ≠ .readMem .threadgroup ∧ (∀ sp, op ≠ .atomicRmw sp) ∧ op ≠ .externalCall) ∧
      NoSpinExit body

private theorem pureExitsB_implies_noSpinExit : ∀ tree : LoopTree, tree.pureExitsB = true → NoSpinExit tree
  | .leaf _, _ => trivial
  | .seq a b, h | .branch a b, h => by
    simp only [LoopTree.pureExitsB, Bool.and_eq_true] at h
    exact ⟨pureExitsB_implies_noSpinExit a h.1, pureExitsB_implies_noSpinExit b h.2⟩
  | .loop _ slice body, h => by
    simp only [LoopTree.pureExitsB, ExitSlice.isPure, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun op hop => ?_, pureExitsB_implies_noSpinExit body h.2⟩
    have hp := h.1 op hop
    cases op <;> try (rename_i sp; cases sp)
    all_goals first | (simp [ExitSliceOp.isPure] at hp; done) | exact ⟨by rintro ⟨⟩, by rintro ⟨⟩, fun _ => by rintro ⟨⟩, by rintro ⟨⟩⟩

theorem execBudget_pureExit_noSpin (tree : LoopTree) (maxBudget : Nat) (h : checkExecBudgetB tree maxBudget = true) :
    NoSpinExit tree := by
  simp only [checkExecBudgetB, Bool.and_eq_true] at h; exact pureExitsB_implies_noSpinExit tree h.1.1

def sumIterSteps (bodySteps : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumIterSteps bodySteps k + (1 + bodySteps k)

private theorem sumIterSteps_le (bodySteps : Nat → Nat) (B : Nat) :
    ∀ k, (∀ j < k, bodySteps j ≤ B) → sumIterSteps bodySteps k ≤ k * (1 + B)
  | 0, _ => by simp [sumIterSteps]
  | k + 1, h => by
    have := sumIterSteps_le bodySteps B k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have := h k (Nat.lt_succ_self k); simp only [sumIterSteps]; rw [Nat.add_mul, Nat.one_mul]; omega

inductive ExecSteps : LoopTree → Nat → Prop where
  | leaf {n s : Nat} (hle : s ≤ n) : ExecSteps (.leaf n) s
  | seq {a b : LoopTree} {s1 s2 : Nat} (ha : ExecSteps a s1) (hb : ExecSteps b s2) : ExecSteps (.seq a b) (s1 + s2)
  | branchL {a b : LoopTree} {s : Nat} (ha : ExecSteps a s) : ExecSteps (.branch a b) s
  | branchR {a b : LoopTree} {s : Nat} (hb : ExecSteps b s) : ExecSteps (.branch a b) s
  | loop {cert : LoopMeasureCert} {slice : ExitSlice} {body : LoopTree}
      (trace : Nat → Int) (k : Nat) (bodySteps : Nat → Nat)
      (hinit : cert.validInit (trace 0))
      (hsteps : ∀ j, ¬ cert.exited (trace j) → cert.validStep (trace j) (trace (j + 1)))
      (hnotExit : ∀ j < k, ¬ cert.exited (trace j)) (hexit : cert.exited (trace k))
      (hbody : ∀ j < k, ExecSteps body (bodySteps j)) :
      ExecSteps (.loop cert slice body) (1 + sumIterSteps bodySteps k)

private theorem execSteps_le_budget : ∀ {tree : LoopTree} {s : Nat}, tree.measuresOkB = true → ExecSteps tree s → s ≤ tree.stepBudget
  | .leaf _, _, _, .leaf hle => hle
  | .seq _ _, _, hm, .seq ha hb => by
    simp only [LoopTree.measuresOkB, Bool.and_eq_true] at hm
    have := execSteps_le_budget hm.1 ha; have := execSteps_le_budget hm.2 hb; simp only [LoopTree.stepBudget]; omega
  | .branch _ _, _, hm, .branchL ha => Nat.le_trans (execSteps_le_budget (Bool.and_eq_true _ _ |>.mp hm).1 ha) (Nat.le_max_left _ _)
  | .branch _ _, _, hm, .branchR hb => Nat.le_trans (execSteps_le_budget (Bool.and_eq_true _ _ |>.mp hm).2 hb) (Nat.le_max_right _ _)
  | .loop cert _ body, _, hm, .loop trace k bodySteps hinit hsteps hnotExit _ hbody => by
    simp only [LoopTree.measuresOkB, Bool.and_eq_true] at hm
    obtain ⟨k0, hk0Le, hk0Exit⟩ := checkLoopTerminatesB_sound cert hm.1 trace hinit hsteps
    have hkLe : k ≤ cert.maxSteps := by by_cases hlt : k0 < k; exact absurd hk0Exit (hnotExit k0 hlt); omega
    have := sumIterSteps_le bodySteps body.stepBudget k (fun j hj => execSteps_le_budget hm.2 (hbody j hj))
    have := Nat.mul_le_mul_right (1 + body.stepBudget) hkLe; simp only [LoopTree.stepBudget]; omega

theorem execBudget_step_bound_sound (tree : LoopTree) (maxBudget : Nat) (h : checkExecBudgetB tree maxBudget = true) :
    ∀ s, ExecSteps tree s → s ≤ tree.stepBudget ∧ s ≤ maxBudget := by
  simp only [checkExecBudgetB, Bool.and_eq_true, decide_eq_true_eq] at h
  intro s hex; have hle := execSteps_le_budget h.1.2 hex; exact ⟨hle, Nat.le_trans hle h.2⟩

end AIRLean.Prove.ExecBudget
