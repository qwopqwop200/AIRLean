import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.SweepDisjoint
import AIRLean.Symb.DiffBound
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Check.SyncRace

namespace AIRLean.Prove.UniversalSafety
open Lean (Json)
open AIRLean.IR AIRLean.Prove.SweepDisjoint AIRLean.Symb AIRLean.Overflow
open AIRLean.Verdict.BarrierLint AIRLean.Check.Race AIRLean.Check.SyncRace

/-! ## Part 1 — Universal Bounds Safety (OOB-Freedom) -/

theorem checkAffineBoundsB_sound (maxTid maxIter : Nat) (acc : AffineAccess)
    (h : checkAffineBoundsB maxTid maxIter acc = true) :
    ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes := by
  intro tid htid it hit
  have hcond : (maxTid == 0 || maxIter == 0) = false := by simp [show maxTid ≠ 0 by omega, show maxIter ≠ 0 by omega]
  simp only [checkAffineBoundsB, hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right acc.strideTid (show tid ≤ maxTid - 1 by omega)
  have := Nat.mul_le_mul_right acc.strideIter (show it ≤ maxIter - 1 by omega)
  unfold AffineAccess.byteEnd AffineAccess.byteStart at h ⊢; omega

theorem checkAllAffineBoundsB_sound (maxTid maxIter : Nat) (accs : List AffineAccess)
    (h : checkAllAffineBoundsB maxTid maxIter accs = true) :
    ∀ acc ∈ accs, ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes :=
  fun acc hmem => checkAffineBoundsB_sound maxTid maxIter acc ((List.all_eq_true.mp h) acc hmem)

theorem checkAffineAlignB_sound (acc : AffineAccess) (h : checkAffineAlignB acc = true) :
    ∀ tid it : Nat, alignOkB (acc.byteStart tid it) acc.alignBytes = true := by
  intro tid it
  simp only [checkAffineAlignB, Bool.and_eq_true, alignOkB_iff] at h ⊢
  obtain ⟨⟨⟨hb, hst⟩, hsi⟩, ho⟩ := h
  exact ⟨hb.1, Nat.dvd_add (Nat.dvd_add (Nat.dvd_add hb.2 (Nat.dvd_mul_left_of_dvd hst.2 tid))
    (Nat.dvd_mul_left_of_dvd hsi.2 it)) ho.2⟩

theorem checkDiffBoundOobB_sound (c : DiffBoundOobCert) (h : checkDiffBoundOobB c = true) :
    ∀ env : Nat → Int, (∀ dc ∈ c.guardCs.toList, dc.sat env) → env c.addrVar ≤ env c.boundVar := by
  intro env hguards
  by_cases hle : env c.addrVar ≤ env c.boundVar
  · exact hle
  · refine False.elim (checkNegCycleB_not_sat c.allConstraints c.cycle h env fun dc hdc => ?_)
    simp only [DiffBoundOobCert.allConstraints, Array.toList_push, List.mem_append, List.mem_singleton] at hdc
    rcases hdc with hguard | rfl
    · exact hguards dc hguard
    · show env c.boundVar - env c.addrVar ≤ -1; omega

/-! ## Part 2 — Universal Data-Race Freedom (DRF) -/

def DisjointWriteRanges (writes : List ThreadWriteSpec) (t1 t2 : Nat) : Prop :=
  ∀ w1 ∈ writes, ∀ w2 ∈ writes, w1.alloc = w2.alloc → (w1.isWrite = true ∨ w2.isWrite = true) →
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1

private theorem specsDisjointPairB_sound (gridDim : Nat) (w1 w2 : ThreadWriteSpec)
    (h : specsDisjointPairB gridDim w1 w2 = true) {t1 t2 : Nat} (ht1 : t1 < gridDim) (ht2 : t2 < gridDim)
    (hne : t1 ≠ t2) (halloc : w1.alloc = w2.alloc) (hw : w1.isWrite = true ∨ w2.isWrite = true) :
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1 := by
  have hnotBothRead : (!w1.isWrite && !w2.isWrite) = false := by rcases hw with h | h <;> simp [h]
  simp only [specsDisjointPairB, show ¬ gridDim ≤ 1 by omega, show (w1.alloc != w2.alloc) = false by simp [halloc],
    hnotBothRead, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hglob : ∀ (w : ThreadWriteSpec) (t : Nat), t < gridDim → w.byteHi t ≤ w.globalHi gridDim := fun w t ht => by
    simp only [ThreadWriteSpec.globalHi, show (gridDim == 0) = false by simp [show gridDim ≠ 0 by omega],
      Bool.false_eq_true, ↓reduceIte, ThreadWriteSpec.byteHi]
    have := Nat.mul_le_mul_right w.strideTid (show t ≤ gridDim - 1 by omega); omega
  rcases h with (hg1 | hg2) | ⟨⟨hstr, hb1⟩, hb2⟩
  · left; have := hglob w1 t1 ht1; unfold ThreadWriteSpec.byteLo; omega
  · right; have := hglob w2 t2 ht2; unfold ThreadWriteSpec.byteLo; omega
  · unfold ThreadWriteSpec.byteHi ThreadWriteSpec.byteLo
    have hstep : ∀ a b, a < b → a * w1.strideTid + w1.strideTid ≤ b * w1.strideTid := fun a b hab => by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right w1.strideTid hab
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; have := hstep t1 t2 hlt; rw [← hstr]; omega
    · right; have := hstep t2 t1 hgt; rw [← hstr]; omega

theorem checkAffineDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkAffineDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 :=
  fun _ _ ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr =>
    specsDisjointPairB_sound gridDim w1 w2 ((List.all_eq_true.mp ((List.all_eq_true.mp h) w1 hw1)) w2 hw2) ht1 ht2 hne halloc hwr

private theorem mem_expandThreadSpans {gridDim : Nat} {writes : List ThreadWriteSpec}
    {w : ThreadWriteSpec} {t : Nat} (hw : w ∈ writes) (ht : t < gridDim) :
    w.toSpanItem t ∈ expandThreadSpans gridDim writes :=
  List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩

theorem checkSweepDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkSweepDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 :=
  fun t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr =>
    allDisjointSweep_sound h (w1.toSpanItem t1) (mem_expandThreadSpans hw1 ht1) (w2.toSpanItem t2) (mem_expandThreadSpans hw2 ht2) halloc hne hwr

theorem checkUniversalDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkUniversalDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  simp only [checkUniversalDrfB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with haff | ⟨_, hsweep⟩
  · exact checkAffineDrfB_sound gridDim writes haff
  · exact checkSweepDrfB_sound gridDim writes hsweep

def BarrierSeparated (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Prop :=
  w1.addrSpace = w2.addrSpace ∧
  ∃ b ∈ barriers, ((w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ∨ (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) ∧
    flagsCover b.memFlags w1.addrSpace = true

theorem barrierSeparatedB_sound (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec)
    (h : barrierSeparatedB barriers w1 w2 = true) : BarrierSeparated barriers w1 w2 := by
  simp only [barrierSeparatedB, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsp, b, hbMem, hOrd, hCov⟩ := h; exact ⟨hsp, b, hbMem, hOrd, hCov⟩

def EpochDrfPair (writes : List ThreadWriteSpec) (barriers : List BarrierEpochSpec) (t1 t2 : Nat) : Prop :=
  ∀ w1 ∈ writes, ∀ w2 ∈ writes, w1.alloc = w2.alloc → (w1.isWrite = true ∨ w2.isWrite = true) →
    (w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1) ∨ BarrierSeparated barriers w1 w2

theorem checkEpochDrfB_sound (tgSize : Nat) (writes : List ThreadWriteSpec) (barriers : List BarrierEpochSpec)
    (h : checkEpochDrfB tgSize writes barriers = true) :
    ∀ t1 t2, t1 < tgSize → t2 < tgSize → t1 ≠ t2 → EpochDrfPair writes barriers t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp h) w1 hw1)) w2 hw2
  simp only [Bool.or_eq_true] at hpair
  exact hpair.elim (fun hd => .inl (specsDisjointPairB_sound tgSize w1 w2 hd ht1 ht2 hne halloc hwr))
    (fun hb => .inr (barrierSeparatedB_sound barriers w1 w2 hb))

theorem barrierSeparated_implies_barOrd (u : Array SyncItem) (tg : Nat) (barriers : List BarrierEpochSpec)
    (barPos : Nat → Nat) (hbarTrace : ∀ b ∈ barriers, u[barPos b.epoch]? = some (.bar tg b.memFlags none))
    (w1 w2 : ThreadWriteSpec) (i k : Nat) (x y : SyncItem)
    (hx : u[i]? = some x) (hy : u[k]? = some y) (hxtg : x.tg = tg) (hytg : y.tg = tg)
    (hepochOrd : ∀ e, w1.epoch ≤ e → e < w2.epoch → i < barPos e ∧ barPos e < k)
    (hlt : w1.epoch < w2.epoch) (hsep : BarrierSeparated barriers w1 w2) : BarOrd u w1.addrSpace i k := by
  obtain ⟨_, b, hbMem, hbOrd, hcov⟩ := hsep
  have hbe : w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch := hbOrd.elim id (fun _ => by omega)
  obtain ⟨hib, hbk⟩ := hepochOrd b.epoch hbe.1 hbe.2
  have hpart : ∀ s : SyncItem, partAllows none s = true := fun s => by unfold partAllows partAllowsTh; cases s.thread? <;> rfl
  exact ⟨barPos b.epoch, x, y, b.memFlags, none, hib, hbk, hx, hy, by rw [hxtg, hytg],
    by rw [hxtg]; exact hbarTrace b hbMem, hcov, hpart x, hpart y⟩

/-! ## Part 3 — Universal Termination (Well-Founded Ranking Measure + Acyclic CFG) -/

def LoopMeasureCert.exited (cert : LoopMeasureCert) (c : Int) : Prop :=
  match cert.dir with | .ascending => cert.exitBound ≤ c | .descending => c ≤ cert.exitBound

def LoopMeasureCert.validInit (cert : LoopMeasureCert) (c0 : Int) : Prop :=
  match cert.dir with | .ascending => cert.initBound ≤ c0 | .descending => c0 ≤ cert.initBound

def LoopMeasureCert.validStep (cert : LoopMeasureCert) (c c' : Int) : Prop :=
  match cert.dir with | .ascending => c + cert.stepDelta ≤ c' | .descending => c' ≤ c - cert.stepDelta

private def LoopMeasureCert.remaining (cert : LoopMeasureCert) (c : Int) : Int :=
  match cert.dir with | .ascending => cert.exitBound - c | .descending => c - cert.exitBound

private theorem LoopMeasureCert.rank_eq_remaining (cert : LoopMeasureCert) (c : Int) :
    cert.rank c = (cert.remaining c).toNat := by unfold LoopMeasureCert.rank LoopMeasureCert.remaining; cases cert.dir <;> dsimp only <;> split <;> omega

private theorem LoopMeasureCert.exited_iff_remaining (cert : LoopMeasureCert) (c : Int) :
    cert.exited c ↔ cert.remaining c ≤ 0 := by unfold LoopMeasureCert.exited LoopMeasureCert.remaining; cases cert.dir <;> dsimp only <;> omega

private theorem LoopMeasureCert.remaining_step (cert : LoopMeasureCert) {c c' : Int} (h : cert.validStep c c') :
    cert.remaining c' ≤ cert.remaining c - cert.stepDelta := by
  unfold LoopMeasureCert.validStep at h; unfold LoopMeasureCert.remaining; cases hdir : cert.dir <;> simp only [hdir] at h ⊢ <;> omega

private theorem LoopMeasureCert.remaining_init (cert : LoopMeasureCert) {c0 : Int} (h : cert.validInit c0) :
    cert.remaining c0 ≤ cert.remaining cert.initBound := by
  unfold LoopMeasureCert.validInit at h; unfold LoopMeasureCert.remaining; cases hdir : cert.dir <;> simp only [hdir] at h ⊢ <;> omega

private theorem LoopMeasureCert.maxSteps_eq (cert : LoopMeasureCert) :
    cert.maxSteps = cert.stepsFrom cert.initBound := by unfold LoopMeasureCert.maxSteps LoopMeasureCert.stepsFrom LoopMeasureCert.rank; cases cert.dir <;> rfl

theorem LoopMeasureCert.rank_eq_zero_iff_exited (cert : LoopMeasureCert) (c : Int) :
    cert.rank c = 0 ↔ cert.exited c := by rw [cert.rank_eq_remaining, cert.exited_iff_remaining]; omega

theorem checkLoopTerminatesB_wf_decreases (cert : LoopMeasureCert) (h : checkLoopTerminatesB cert = true)
    (c c' : Int) (hne : ¬ cert.exited c) (hstep : cert.validStep c c') : cert.rank c' < cert.rank c := by
  simp only [checkLoopTerminatesB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [cert.rank_eq_remaining, cert.rank_eq_remaining]; rw [cert.exited_iff_remaining] at hne
  have := cert.remaining_step hstep; omega

private theorem loop_terminates_by_steps (cert : LoopMeasureCert) (hpos : 0 < cert.stepDelta) :
    ∀ (m : Nat) (trace : Nat → Int), cert.rank (trace 0) ≤ m * cert.stepDelta.toNat →
      (∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) → ∃ k ≤ m, cert.exited (trace k)
  | 0, trace, hle, _ => ⟨0, Nat.le_refl 0, (cert.rank_eq_zero_iff_exited (trace 0)).mp (by omega)⟩
  | m + 1, trace, hle, hsteps => by
    by_cases hex : cert.exited (trace 0)
    · exact ⟨0, Nat.zero_le _, hex⟩
    · have hle1 : cert.rank (trace 1) ≤ m * cert.stepDelta.toNat := by
        have : cert.remaining (trace 1) ≤ cert.remaining (trace 0) - cert.stepDelta := cert.remaining_step (hsteps 0 hex)
        rw [Nat.add_mul, Nat.one_mul, cert.rank_eq_remaining] at hle; rw [cert.rank_eq_remaining]
        rw [cert.exited_iff_remaining] at hex; omega
      obtain ⟨k', hk', hex'⟩ := loop_terminates_by_steps cert hpos m (fun j => trace (j + 1)) hle1 (fun k => hsteps (k + 1))
      exact ⟨k' + 1, by omega, hex'⟩

private theorem le_ceil_div_mul (span d : Nat) (hd : 0 < d) : span ≤ ((span + d - 1) / d) * d := by
  have hmod := Nat.div_add_mod (span + d - 1) d; have := Nat.mod_lt (span + d - 1) hd; rw [Nat.mul_comm] at hmod; omega

theorem checkLoopTerminatesB_terminates_any_init (cert : LoopMeasureCert) (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int) (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.stepsFrom (trace 0), cert.exited (trace k) := by
  simp only [checkLoopTerminatesB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < cert.stepDelta := h.1.1
  have hsfEq : cert.stepsFrom (trace 0) = (cert.rank (trace 0) + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat := by
    simp only [LoopMeasureCert.stepsFrom, show ¬ cert.stepDelta ≤ 0 by omega, ↓reduceIte]
  exact loop_terminates_by_steps cert hpos (cert.stepsFrom (trace 0)) trace
    (hsfEq ▸ le_ceil_div_mul (cert.rank (trace 0)) cert.stepDelta.toNat (by omega)) hsteps

theorem checkLoopTerminatesB_sound (cert : LoopMeasureCert) (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int) (hinit : cert.validInit (trace 0))
    (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.maxSteps, cert.exited (trace k) := by
  obtain ⟨k, hk, hex⟩ := checkLoopTerminatesB_terminates_any_init cert h trace hsteps
  have hle : cert.stepsFrom (trace 0) ≤ cert.maxSteps := by
    rw [cert.maxSteps_eq]; unfold LoopMeasureCert.stepsFrom; split
    · exact Nat.le_refl 0
    · have := cert.remaining_init hinit
      have hr : cert.rank (trace 0) ≤ cert.rank cert.initBound := by rw [cert.rank_eq_remaining, cert.rank_eq_remaining]; omega
      exact Nat.div_le_div_right (by omega)
  exact ⟨k, Nat.le_trans hk hle, hex⟩

theorem checkLoopTerminatesB_no_i32_wrap (cert : LoopMeasureCert) (h : checkLoopTerminatesB cert = true)
    (hw : cert.bitWidth = 32) (hdir : cert.dir = .ascending) (hl : 0 < cert.exitBound) :
    ∀ c : Int, c < cert.exitBound → c + cert.stepDelta ≤ (2 ^ 31 - 1 : Int) := by
  unfold checkLoopTerminatesB at h
  have hdirEq : (LoopDir.ascending == LoopDir.ascending) = true := rfl
  simp only [hw, hdir, beq_self_eq_true, hdirEq, Bool.true_and, hl, decide_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact loopCounterCanWrap32B_safe cert.exitBound cert.stepDelta h.1.1 hl h.2

def ValidCfgPath (g : CFG.Graph) (path : Nat → Option Nat) : Prop :=
  ∀ k, match path k with
  | none => path (k + 1) = none
  | some b => b < g.size ∧ match path (k + 1) with | none => True | some v => v ∈ (g[b]!).toList

private theorem checkTopoOrderB_spec {g : CFG.Graph} {topo : Array Nat} (htopo : checkTopoOrderB g topo = true) :
    ∀ u < g.size, topo[u]! < g.size ∧ ∀ v ∈ (g[u]!).toList, topo[u]! < topo[v]! := by
  simp only [checkTopoOrderB, Bool.and_eq_true, CFG.allBelow_iff, List.all_eq_true, decide_eq_true_eq] at htopo
  exact fun u hu => ⟨(htopo.2 u hu).1, fun v hv => ((htopo.2 u hu).2 v hv).2⟩

private theorem validCfgPath_rank_ge (g : CFG.Graph) (topo : Array Nat) (htopo : checkTopoOrderB g topo = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) : ∀ k b, path k = some b → k ≤ topo[b]! := by
  have hspec := checkTopoOrderB_spec htopo
  intro k; induction k with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro v hv; have hstep := hpath k
    cases hpk : path k with
    | none => simp_all
    | some u => simp only [hpk, hv] at hstep; have := ih u hpk; have := (hspec u hstep.1).2 v hstep.2; omega

theorem checkTopoOrderB_sound (g : CFG.Graph) (topo : Array Nat) (htopo : checkTopoOrderB g topo = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) : ∃ k ≤ g.size, path k = none := by
  refine ⟨g.size, Nat.le_refl _, ?_⟩
  cases hpg : path g.size with
  | none => rfl
  | some b =>
    have := validCfgPath_rank_ge g topo htopo path hpath g.size b hpg
    have hstep := hpath g.size; rw [hpg] at hstep
    have := (checkTopoOrderB_spec htopo b hstep.1).1; omega

theorem isAcyclicCfgB_sound (g : CFG.Graph) (h : isAcyclicCfgB g = true) : ∃ topo, checkTopoOrderB g topo = true := by
  unfold isAcyclicCfgB at h; cases hco : computeTopoOrder? g with
  | none => rw [hco] at h; cases h
  | some topo => rw [hco] at h; exact ⟨topo, h⟩

theorem acyclicCfg_terminates (fn : IR.Function) (g : CFG.Graph) (hg : CFG.graph fn = some g)
    (hacyc : isAcyclicFuncB fn = true) (path : Nat → Option Nat) (hpath : ValidCfgPath g path) :
    ∃ k ≤ fn.blocks.toList.length, path k = none := by
  unfold isAcyclicFuncB at hacyc; rw [hg] at hacyc; simp only [Bool.and_eq_true, beq_iff_eq] at hacyc
  obtain ⟨topo, htopo⟩ := isAcyclicCfgB_sound g hacyc.2
  obtain ⟨k, hk, hex⟩ := checkTopoOrderB_sound g topo htopo path hpath
  exact ⟨k, by simpa [Array.length_toList, ← hacyc.1] using hk, hex⟩

theorem checkFuncLoopMeasuresB_certs_sound (fn : IR.Function) (certs : List LoopMeasureCert)
    (hext : extractFuncLoopMeasures fn = some certs) (hchk : checkFuncLoopMeasuresB fn = true) :
    ∀ c ∈ certs, checkLoopTerminatesB c = true := by
  unfold checkFuncLoopMeasuresB at hchk; rw [hext] at hchk; exact List.all_eq_true.mp hchk

/-! ## Part 4 — Combined Universal Safety Certificate & Module Analyzer -/

def UniversalOobFree (cert : UniversalSafetyCert) : Prop :=
  (∀ acc ∈ cert.accesses, ∀ tid < cert.gridDim, ∀ it < cert.maxIter, acc.byteEnd tid it ≤ acc.bufBytes) ∧
  (∀ db ∈ cert.diffBounds, ∀ env : Nat → Int, (∀ dc ∈ db.guardCs.toList, dc.sat env) → env db.addrVar ≤ env db.boundVar)

def UniversalDrf (cert : UniversalSafetyCert) : Prop :=
  ∀ t1 t2, t1 < cert.gridDim → t2 < cert.gridDim → t1 ≠ t2 →
    if cert.useEpochDrf then EpochDrfPair cert.writes cert.barriers t1 t2 else DisjointWriteRanges cert.writes t1 t2

def UniversalTerminates (cert : UniversalSafetyCert) : Prop :=
  ∀ l ∈ cert.loops,
    (∀ c c', ¬ l.exited c → l.validStep c c' → l.rank c' < l.rank c) ∧
    (∀ trace : Nat → Int, l.validInit (trace 0) →
      (∀ k, ¬ l.exited (trace k) → l.validStep (trace k) (trace (k + 1))) → ∃ k ≤ l.maxSteps, l.exited (trace k))

theorem checkUniversalSafetyB_sound (cert : UniversalSafetyCert) (h : checkUniversalSafetyB cert = true) :
    UniversalOobFree cert ∧ UniversalDrf cert ∧ UniversalTerminates cert := by
  simp only [checkUniversalSafetyB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨haff, hdb⟩, hdrf⟩, hloops⟩ := h
  refine ⟨⟨checkAllAffineBoundsB_sound cert.gridDim cert.maxIter cert.accesses haff,
           fun db hdbMem => checkDiffBoundOobB_sound db ((List.all_eq_true.mp hdb) db hdbMem)⟩,
          fun t1 t2 ht1 ht2 hne => ?_,
          fun l hlMem => let hlOk := (List.all_eq_true.mp hloops) l hlMem
                         ⟨checkLoopTerminatesB_wf_decreases l hlOk, checkLoopTerminatesB_sound l hlOk⟩⟩
  cases hmode : cert.useEpochDrf
  · simp only [hmode, Bool.false_eq_true, ↓reduceIte] at hdrf ⊢
    exact checkUniversalDrfB_sound cert.gridDim cert.writes hdrf t1 t2 ht1 ht2 hne
  · simp only [hmode, ↓reduceIte] at hdrf ⊢
    exact checkEpochDrfB_sound cert.gridDim cert.writes cert.barriers hdrf t1 t2 ht1 ht2 hne

private theorem mkSafetyReport_safe_sound (kernel : String) (gridDim maxIter : Nat)
    (oobOk drfOk termOk acyclic : Bool) (lintCount : Nat) (unresolvedReasons : List String)
    (cert : UniversalSafetyCert)
    (hsafe : (mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount unresolvedReasons cert).safe = true) :
    ∃ c, (mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount unresolvedReasons cert).cert = some c ∧
      UniversalOobFree c ∧ UniversalDrf c ∧ UniversalTerminates c := by
  unfold mkSafetyReport at hsafe ⊢; dsimp only at hsafe ⊢
  have hcertOk : checkUniversalSafetyB cert = true := by have h := hsafe; simp only [Bool.and_eq_true] at h; exact h.2
  exact ⟨cert, by simp only [hsafe, ↓reduceIte], checkUniversalSafetyB_sound cert hcertOk⟩

theorem analyzeModuleUniversalSafety_safe_sound (m : IR.Module) (kernel : String) (gridDim : Nat)
    (bufSizes : List (Nat × Nat))
    (hsafe : (analyzeModuleUniversalSafety m kernel gridDim bufSizes).safe = true) :
    ∃ c, (analyzeModuleUniversalSafety m kernel gridDim bufSizes).cert = some c ∧
      UniversalOobFree c ∧ UniversalDrf c ∧ UniversalTerminates c := by
  unfold analyzeModuleUniversalSafety at hsafe ⊢
  cases hfn : m.function? kernel with
  | none => simp [hfn] at hsafe
  | some fn =>
    simp only [hfn] at hsafe ⊢
    by_cases hempty : fn.blocks.isEmpty = true
    · simp [hempty] at hsafe
    · simp only [hempty] at hsafe ⊢; exact mkSafetyReport_safe_sound _ _ _ _ _ _ _ _ _ _ hsafe

end AIRLean.Prove.UniversalSafety
