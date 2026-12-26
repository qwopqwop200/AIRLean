import AIRLean.Taint.TaintNI
import AIRLean.Taint.ConstTimeCheckDefs

/-!
# `TaintNI`-Backed Constant-Time Checker with Lean-Verified 2-Run Relational Witnesses

Soundness proofs separating static secret-taint leads (`SUSPECT` only) from Lean-verified 2-run
relational witnesses exhibiting branch, address, or `select`-to-branch divergence under `LowEq`.
-/

namespace AIRLean.Taint.ConstTimeCheck

open AIRLean.TaintNI

/-- Materialize a `TaintNI.St` from finite initial register and memory tables. -/
def toTaintState (rs : List (Nat × Int)) (ms : List (Nat × Int × Int)) : TaintNI.St :=
  ⟨lookupReg rs, lookupMem ms⟩

def CtTwoRunWitness.state1 (w : CtTwoRunWitness) : TaintNI.St := toTaintState w.regs1 w.mem1
def CtTwoRunWitness.state2 (w : CtTwoRunWitness) : TaintNI.St := toTaintState w.regs2 w.mem2

/-- `TaintNI.Tn` marking only allocations in `secretBufs` as tainted. -/
def secretTaint (secretBufs : List Nat) : TaintNI.Tn :=
  ⟨fun _ => false, fun b _ => secretBufs.contains b⟩

/-- Static secret-taint lead without a verified 2-run witness never produces `DEFINITE`. -/
theorem taintOnly_never_definite (lead : CtStaticLead) (k : CtKind) :
    classifyCtFinding (some lead) none ≠ some (.definite, k) := by
  simp [classifyCtFinding]

private theorem find?_public_eq_filter (secretBufs : List Nat) (b : Nat) (o : Int)
    (hpub : secretBufs.contains b = false) :
    ∀ (ms : List (Nat × Int × Int)),
      ms.find? (fun p => p.1 == b && p.2.1 == o) =
      (publicMemEntries secretBufs ms).find? (fun p => p.1 == b && p.2.1 == o)
  | [] => rfl
  | p :: rest => by
    unfold publicMemEntries; simp only [List.filter_cons]
    by_cases hmatch : (p.1 == b && p.2.1 == o) = true
    · have hp1 : p.1 = b := by simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; exact hmatch.1
      have hns : (!secretBufs.contains p.1) = true := by rw [hp1, hpub]; rfl
      simp only [hns, ↓reduceIte, List.find?, hmatch]
    · have hf : (p.1 == b && p.2.1 == o) = false := Bool.eq_false_iff.mpr hmatch
      cases hsec : !secretBufs.contains p.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.find?, hf]
      · exact find?_public_eq_filter secretBufs b o hpub rest
      · exact find?_public_eq_filter secretBufs b o hpub rest

private theorem checkPublicAgreeB_implies_lowEq (w : CtTwoRunWitness)
    (h : checkPublicAgreeB w = true) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 := by
  simp only [checkPublicAgreeB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun r _ => by simp [CtTwoRunWitness.state1, CtTwoRunWitness.state2, toTaintState, h.1],
    fun b o hpub => ?_⟩
  simp only [secretTaint] at hpub
  simp only [CtTwoRunWitness.state1, CtTwoRunWitness.state2, toTaintState, lookupMem]
  rw [find?_public_eq_filter w.secretBufs b o hpub w.mem1,
    find?_public_eq_filter w.secretBufs b o hpub w.mem2, h.2]

private theorem findBranchDiv_sound :
    ∀ (b1 b2 : List (Nat × Bool)) {pc : Nat} {t1 t2 : Bool},
      findBranchDiv b1 b2 = some (pc, t1, t2) →
      t1 ≠ t2 ∧ ∃ idx : Nat, b1[idx]? = some (pc, t1) ∧ b2[idx]? = some (pc, t2)
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [findBranchDiv] at h
  | (pc1, x1) :: r1, (pc2, x2) :: r2, pc, t1, t2, h => by
    unfold findBranchDiv at h; split at h
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc; obtain ⟨rfl, hne⟩ := hc; exact ⟨hne, 0, rfl, rfl⟩
    · obtain ⟨hne, idx, h1, h2⟩ := findBranchDiv_sound r1 r2 h
      exact ⟨hne, idx + 1, h1, h2⟩

private theorem findAddrDiv_sound :
    ∀ (a1 a2 : List (Nat × Nat × Int)) {pc al1 al2 : Nat} {o1 o2 : Int},
      findAddrDiv a1 a2 = some (pc, al1, o1, al2, o2) →
      (al1 ≠ al2 ∨ o1 ≠ o2) ∧
      ∃ idx : Nat, a1[idx]? = some (pc, al1, o1) ∧ a2[idx]? = some (pc, al2, o2)
  | [], _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => by simp [findAddrDiv] at h
  | (pc1, b1, x1) :: r1, (pc2, b2, x2) :: r2, pc, al1, al2, o1, o2, h => by
    unfold findAddrDiv at h; split at h
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hc; obtain ⟨rfl, hne⟩ := hc; exact ⟨hne, 0, rfl, rfl⟩
    · obtain ⟨hne, idx, h1, h2⟩ := findAddrDiv_sound r1 r2 h
      exact ⟨hne, idx + 1, h1, h2⟩

/-- Soundness of `checkBranchLeakWitnessB`: `LowEq` and concrete branch trace divergence. -/
theorem twoRunWitness_branchLeak_sound (w : CtTwoRunWitness)
    {pc : Nat} {t1 t2 : Bool}
    (h : checkBranchLeakWitnessB w = some (pc, t1, t2)) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 ∧
    t1 ≠ t2 ∧
    (∃ idx : Nat, w.obs1.branchTrace[idx]? = some (pc, t1) ∧
      w.obs2.branchTrace[idx]? = some (pc, t2)) ∧
    w.obs1.branchTrace ≠ w.obs2.branchTrace := by
  unfold checkBranchLeakWitnessB at h; split at h
  · rename_i hag
    obtain ⟨hne, idx, h1, h2⟩ := findBranchDiv_sound w.obs1.branchTrace w.obs2.branchTrace h
    exact ⟨checkPublicAgreeB_implies_lowEq w hag, hne, ⟨idx, h1, h2⟩, fun heq => by
      rw [heq] at h1; rw [h1] at h2; simp_all⟩
  · cases h

/-- Soundness of `checkAddrLeakWitnessB`: `LowEq` and concrete address trace divergence. -/
theorem twoRunWitness_addrLeak_sound (w : CtTwoRunWitness)
    {pc a1 a2 : Nat} {o1 o2 : Int}
    (h : checkAddrLeakWitnessB w = some (pc, a1, o1, a2, o2)) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 ∧
    (a1 ≠ a2 ∨ o1 ≠ o2) ∧
    (∃ idx : Nat, w.obs1.addrTrace[idx]? = some (pc, a1, o1) ∧
      w.obs2.addrTrace[idx]? = some (pc, a2, o2)) ∧
    w.obs1.addrTrace ≠ w.obs2.addrTrace := by
  unfold checkAddrLeakWitnessB at h; split at h
  · rename_i hag
    obtain ⟨hne, idx, h1, h2⟩ := findAddrDiv_sound w.obs1.addrTrace w.obs2.addrTrace h
    exact ⟨checkPublicAgreeB_implies_lowEq w hag, hne, ⟨idx, h1, h2⟩, fun heq => by
      rw [heq] at h1; rw [h1] at h2; simp_all⟩
  · cases h

/-- Soundness of `checkSelectRegressionB`. -/
theorem selectRegression_sound (w : SelectRegressionWitness)
    (h : checkSelectRegressionB w = true) :
    w.sourceHasSelect = true ∧
    w.airHasCondBrOnSecret = true ∧
    TaintNI.LowEq (secretTaint w.twoRun.secretBufs) w.twoRun.state1 w.twoRun.state2 ∧
    w.twoRun.obs1.branchTrace ≠ w.twoRun.obs2.branchTrace := by
  simp only [checkSelectRegressionB, Bool.and_eq_true] at h
  rcases hchk : checkBranchLeakWitnessB w.twoRun with _ | ⟨pc, t1, t2⟩
  · simp [hchk] at h
  · have ⟨hlow, _, _, hdiv⟩ := twoRunWitness_branchLeak_sound w.twoRun hchk
    exact ⟨h.1.1, h.1.2, hlow, hdiv⟩

end AIRLean.Taint.ConstTimeCheck
