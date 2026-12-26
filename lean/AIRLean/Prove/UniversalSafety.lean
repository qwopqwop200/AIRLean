import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.SweepDisjoint
import AIRLean.Symb.DiffBound
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Check.SyncRace

/-!
# All-Input, All-Thread Universal Safety Prover (`Prove/UniversalSafety.lean`)

Upgrades AIRLean from "no bug on this recorded input" to machine-checked **all-input, all-thread**
universal safety certificates for Apple Metal GPU compute kernels, proving three pillars:

1. **Part 1 — Universal Bounds Safety (OOB-Freedom)**:
   * `AffineAccess` (`bufSlot`, `base`, `strideTid`, `strideIter`, `offset`, `elemBytes`, `bufBytes`)
     and `checkAffineBoundsB` / `checkAllAffineBoundsB`, proved sound for ALL `tid < maxTid` and
     ALL `it < maxIter` (`checkAffineBoundsB_sound`, `checkAllAffineBoundsB_sound`).
   * Alignment preservation `checkAffineAlignB` / `checkAffineAlignB_sound` reusing
     `Overflow.alignOkB` from `Overflow/ShiftAlignCheck.lean`.
   * Certified difference-bound OOB-impossibility `DiffBoundOobCert` / `checkDiffBoundOobB_sound`
     reusing `Symb.checkNegCycleB_unsat` from `Symb/DiffBound.lean`.
   * Conservative IR-level affine access extractor `extractAffineAccesses` over `IR.Module` /
     `IR.Function` / `IR.Block`.

2. **Part 2 — Universal Data-Race Freedom (DRF)**:
   * `ThreadWriteSpec` and `checkUniversalDrfB`: combines O(W²) parametric affine stride-injectivity
     (`checkAffineDrfB`, valid for arbitrarily large `gridDim`) with O(N log N) concrete sweep-line
     disjointness (`checkSweepDrfB` reusing `SweepDisjoint.allDisjointSweep_sound`).
   * `checkUniversalDrfB_sound`: for ALL `t1, t2 < gridDim` with `t1 ≠ t2`, `DisjointWriteRanges`.
   * Barrier-epoch DRF (`BarrierEpochSpec`, `checkEpochDrfB`, `checkEpochDrfB_sound`) reusing
     `Check.Race.flagsCover` and bridged directly to `Check.SyncRace.BarOrd`
     (`barrierSeparated_implies_barOrd`).

3. **Part 3 — Universal Termination (Well-Founded Ranking Measure)**:
   * `LoopMeasureCert` (`dir`, `initBound`, `stepDelta`, `exitBound`, `bitWidth`) with explicit
     well-founded ranking measure `rank : Int → Nat`, tight step bound `maxSteps`, and signed i32
     wrap guard reusing `Overflow.loopCounterCanWrap32B` (`checkLoopTerminatesB_wf_decreases`,
     `checkLoopTerminatesB_sound`, `checkLoopTerminatesB_terminates_any_init`,
     `checkLoopTerminatesB_no_i32_wrap`).
   * Verified topological ordering checker `checkTopoOrderB` + total Kahn sort `computeTopoOrder?`
     + `acyclicCfg_terminates`: every loop-free AIR `IR.Function` terminates in at most
     `fn.blocks.toList.length` steps.
   * IR CFG back-edge loop-measure analyzer `checkFuncLoopMeasuresB` / `extractFuncLoopMeasures`.

4. **Part 4 — Combined Universal Safety Certificate & Module Analyzer**:
   * `UniversalSafetyCert` + `checkUniversalSafetyB` + JSON codec (`toJson` / `ofJson?`).
   * Headline theorem `checkUniversalSafetyB_sound`:
     `checkUniversalSafetyB cert = true → UniversalOobFree cert ∧ UniversalDrf cert ∧ UniversalTerminates cert`.
   * `analyzeModuleUniversalSafety` (JSON-ready summary for `proveCheck --safety-all`) with
     end-to-end soundness theorem `analyzeModuleUniversalSafety_safe_sound`.

All definitions are total (0 `partial def`, 0 `sorry`, 0 `unsafe`, standard 3 axioms only).
-/


namespace AIRLean.Prove.UniversalSafety

open Lean (Json)
open AIRLean.IR
open AIRLean.Prove.SweepDisjoint
open AIRLean.Symb
open AIRLean.Overflow
open AIRLean.Verdict.BarrierLint
open AIRLean.Check.Race
open AIRLean.Check.SyncRace

/-! ============================================================================
    PART 1 — UNIVERSAL BOUNDS SAFETY (OOB-FREEDOM)
    ============================================================================ -/


/-- **Soundness of `checkAffineBoundsB`**: if `checkAffineBoundsB maxTid maxIter acc = true`,
then for EVERY thread `tid < maxTid` and EVERY iteration `it < maxIter`, the access stays
strictly within `[0, acc.bufBytes]` (`acc.byteEnd tid it ≤ acc.bufBytes`). -/
theorem checkAffineBoundsB_sound (maxTid maxIter : Nat) (acc : AffineAccess)
    (h : checkAffineBoundsB maxTid maxIter acc = true) :
    ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes := by
  intro tid htid it hit
  have hcond : (maxTid == 0 || maxIter == 0) = false := by simp [show maxTid ≠ 0 by omega, show maxIter ≠ 0 by omega]
  simp only [checkAffineBoundsB, hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right acc.strideTid (show tid ≤ maxTid - 1 by omega)
  have := Nat.mul_le_mul_right acc.strideIter (show it ≤ maxIter - 1 by omega)
  unfold AffineAccess.byteEnd AffineAccess.byteStart at h ⊢; omega


/-- **Soundness of `checkAllAffineBoundsB`**: every access in `accs` is OOB-free for all
`tid < maxTid` and all `it < maxIter`. -/
theorem checkAllAffineBoundsB_sound (maxTid maxIter : Nat) (accs : List AffineAccess)
    (h : checkAllAffineBoundsB maxTid maxIter accs = true) :
    ∀ acc ∈ accs, ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes :=
  fun acc hmem => checkAffineBoundsB_sound maxTid maxIter acc ((List.all_eq_true.mp h) acc hmem)


/-- **Soundness of `checkAffineAlignB`**: for ALL `tid` and ALL `it`, `acc.byteStart tid it`
is aligned to `acc.alignBytes`. -/
theorem checkAffineAlignB_sound (acc : AffineAccess)
    (h : checkAffineAlignB acc = true) :
    ∀ tid it : Nat, alignOkB (acc.byteStart tid it) acc.alignBytes = true := by
  intro tid it
  simp only [checkAffineAlignB, Bool.and_eq_true, alignOkB_iff] at h ⊢
  obtain ⟨⟨⟨hb, hst⟩, hsi⟩, ho⟩ := h
  exact ⟨hb.1, Nat.dvd_add (Nat.dvd_add (Nat.dvd_add hb.2 (Nat.dvd_mul_left_of_dvd hst.2 tid))
    (Nat.dvd_mul_left_of_dvd hsi.2 it)) ho.2⟩


/-- **Soundness of `checkDiffBoundOobB`**: if `checkDiffBoundOobB c = true`, then for EVERY
integer valuation `env : Nat → Int` satisfying all guard constraints `c.guardCs`, the access
address never exceeds the buffer bound (`env c.addrVar ≤ env c.boundVar`). -/
theorem checkDiffBoundOobB_sound (c : DiffBoundOobCert)
    (h : checkDiffBoundOobB c = true) :
    ∀ env : Nat → Int,
      (∀ dc ∈ c.guardCs.toList, dc.sat env) →
      env c.addrVar ≤ env c.boundVar := by
  intro env hguards
  by_cases hle : env c.addrVar ≤ env c.boundVar
  · exact hle
  · refine False.elim (checkNegCycleB_not_sat c.allConstraints c.cycle h env fun dc hdc => ?_)
    simp only [DiffBoundOobCert.allConstraints, Array.toList_push, List.mem_append, List.mem_singleton] at hdc
    rcases hdc with hguard | rfl
    · exact hguards dc hguard
    · show env c.boundVar - env c.addrVar ≤ -1; omega


/-! ============================================================================
    PART 2 — UNIVERSAL DATA-RACE FREEDOM (DRF)
    ============================================================================ -/


/-- Semantic DRF predicate for a pair of distinct threads `t1, t2`: every pair of specs
`w1, w2 ∈ writes` targeting the same allocation with at least one write accesses strictly
disjoint byte intervals (`[lo, hi)`). -/
def DisjointWriteRanges (writes : List ThreadWriteSpec) (t1 t2 : Nat) : Prop :=
  ∀ w1 ∈ writes, ∀ w2 ∈ writes,
    w1.alloc = w2.alloc →
    (w1.isWrite = true ∨ w2.isWrite = true) →
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1


private theorem specsDisjointPairB_sound (gridDim : Nat) (w1 w2 : ThreadWriteSpec)
    (h : specsDisjointPairB gridDim w1 w2 = true)
    {t1 t2 : Nat} (ht1 : t1 < gridDim) (ht2 : t2 < gridDim) (hne : t1 ≠ t2)
    (halloc : w1.alloc = w2.alloc) (hw : w1.isWrite = true ∨ w2.isWrite = true) :
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1 := by
  have hnotBothRead : (!w1.isWrite && !w2.isWrite) = false := by rcases hw with h | h <;> simp [h]
  simp only [specsDisjointPairB, show ¬ gridDim ≤ 1 by omega, show (w1.alloc != w2.alloc) = false by simp [halloc],
    hnotBothRead, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  have hglob : ∀ (w : ThreadWriteSpec) (t : Nat), t < gridDim → w.byteHi t ≤ w.globalHi gridDim := by
    intro w t ht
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


/-- **Soundness of `checkAffineDrfB`**: parametric O(W²) affine stride-injectivity DRF proof. -/
theorem checkAffineDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkAffineDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have h1 := (List.all_eq_true.mp h) w1 hw1
  have hpair := (List.all_eq_true.mp h1) w2 hw2
  exact specsDisjointPairB_sound gridDim w1 w2 hpair ht1 ht2 hne halloc hwr


private theorem mem_expandThreadSpans {gridDim : Nat} {writes : List ThreadWriteSpec}
    {w : ThreadWriteSpec} {t : Nat} (hw : w ∈ writes) (ht : t < gridDim) :
    w.toSpanItem t ∈ expandThreadSpans gridDim writes := by
  unfold expandThreadSpans
  rw [List.mem_flatMap]
  exact ⟨w, hw, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩


/-- **Soundness of `checkSweepDrfB`**: lifts `SweepDisjoint.allDisjointSweep_sound` to
`DisjointWriteRanges` over all distinct threads `t1, t2 < gridDim`. -/
theorem checkSweepDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkSweepDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have hs1 : w1.toSpanItem t1 ∈ expandThreadSpans gridDim writes := mem_expandThreadSpans hw1 ht1
  have hs2 : w2.toSpanItem t2 ∈ expandThreadSpans gridDim writes := mem_expandThreadSpans hw2 ht2
  exact allDisjointSweep_sound h (w1.toSpanItem t1) hs1 (w2.toSpanItem t2) hs2 halloc hne hwr


/-- **Headline Soundness of `checkUniversalDrfB`**: for ALL distinct threads `t1 ≠ t2` in
`0 .. gridDim - 1`, their access ranges on every shared allocation are strictly disjoint. -/
theorem checkUniversalDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkUniversalDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  unfold checkUniversalDrfB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with haff | ⟨_, hsweep⟩
  · exact checkAffineDrfB_sound gridDim writes haff
  · exact checkSweepDrfB_sound gridDim writes hsweep


/-! ### Barrier-Separated Epoch DRF (`SyncRace` / `flagsCover` bridge) -/


/-- Two accesses `w1, w2` are separated by a valid barrier covering their address space
(`Check.Race.flagsCover b.memFlags w1.addrSpace = true`). -/
def BarrierSeparated (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Prop :=
  w1.addrSpace = w2.addrSpace ∧
  ∃ b ∈ barriers,
    ((w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ∨
     (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) ∧
    flagsCover b.memFlags w1.addrSpace = true


theorem barrierSeparatedB_sound (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec)
    (h : barrierSeparatedB barriers w1 w2 = true) :
    BarrierSeparated barriers w1 w2 := by
  unfold barrierSeparatedB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hsp, b, hbMem, hOrd, hCov⟩ := h
  exact ⟨hsp, b, hbMem, hOrd, hCov⟩


/-- Intra-threadgroup epoch-DRF predicate: for every conflicting pair `(w1, w2)` on the same
allocation with at least one write, either their byte ranges are disjoint OR they are separated
by a valid `flagsCover`-covering barrier. -/
def EpochDrfPair (writes : List ThreadWriteSpec) (barriers : List BarrierEpochSpec)
    (t1 t2 : Nat) : Prop :=
  ∀ w1 ∈ writes, ∀ w2 ∈ writes,
    w1.alloc = w2.alloc →
    (w1.isWrite = true ∨ w2.isWrite = true) →
    (w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1) ∨
    BarrierSeparated barriers w1 w2


/-- **Soundness of `checkEpochDrfB`**: for ALL distinct threads `t1, t2 < tgSize`, every
conflicting access pair is either byte-disjoint or barrier-separated. -/
theorem checkEpochDrfB_sound (tgSize : Nat) (writes : List ThreadWriteSpec)
    (barriers : List BarrierEpochSpec)
    (h : checkEpochDrfB tgSize writes barriers = true) :
    ∀ t1 t2, t1 < tgSize → t2 < tgSize → t1 ≠ t2 → EpochDrfPair writes barriers t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have h1 := (List.all_eq_true.mp h) w1 hw1
  have hpair := (List.all_eq_true.mp h1) w2 hw2
  simp only [Bool.or_eq_true] at hpair
  rcases hpair with hdisj | hbar
  · exact Or.inl (specsDisjointPairB_sound tgSize w1 w2 hdisj ht1 ht2 hne halloc hwr)
  · exact Or.inr (barrierSeparatedB_sound barriers w1 w2 hbar)


/-- **Direct bridge to `Check.SyncRace.BarOrd`**: in any epoch-ordered synchronized trace
`u : Array SyncItem` where every barrier `b ∈ barriers` fires for threadgroup `tg` (with full
threadgroup participation `part = none`) at index `barPos b.epoch` strictly between epoch
`b.epoch` and `b.epoch + 1`, any two accesses `w1, w2` with `w1.epoch < w2.epoch` satisfying
`BarrierSeparated barriers w1 w2` satisfy `Check.SyncRace.BarOrd u w1.addrSpace i k`. -/
theorem barrierSeparated_implies_barOrd
    (u : Array SyncItem) (tg : Nat) (barriers : List BarrierEpochSpec)
    (barPos : Nat → Nat)
    (hbarTrace : ∀ b ∈ barriers, u[barPos b.epoch]? = some (.bar tg b.memFlags none))
    (w1 w2 : ThreadWriteSpec) (i k : Nat) (x y : SyncItem)
    (hx : u[i]? = some x) (hy : u[k]? = some y)
    (hxtg : x.tg = tg) (hytg : y.tg = tg)
    (hepochOrd : ∀ e, w1.epoch ≤ e → e < w2.epoch → i < barPos e ∧ barPos e < k)
    (hlt : w1.epoch < w2.epoch)
    (hsep : BarrierSeparated barriers w1 w2) :
    BarOrd u w1.addrSpace i k := by
  obtain ⟨_, b, hbMem, hbOrd, hcov⟩ := hsep
  have hbe : w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch := by
    rcases hbOrd with h1 | h2
    · exact h1
    · omega
  obtain ⟨hib, hbk⟩ := hepochOrd b.epoch hbe.1 hbe.2
  have hbItem : u[barPos b.epoch]? = some (.bar x.tg b.memFlags none) := by
    rw [hxtg]
    exact hbarTrace b hbMem
  have hpartX : partAllows none x = true := by
    unfold partAllows partAllowsTh; cases x.thread? <;> rfl
  have hpartY : partAllows none y = true := by
    unfold partAllows partAllowsTh; cases y.thread? <;> rfl
  exact ⟨barPos b.epoch, x, y, b.memFlags, none, hib, hbk, hx, hy,
    by rw [hxtg, hytg], hbItem, hcov, hpartX, hpartY⟩


/-! ============================================================================
    PART 3 — UNIVERSAL TERMINATION (WELL-FOUNDED RANKING MEASURE + ACYCLIC CFG)
    ============================================================================ -/


/-- Loop exit condition on the induction counter `c : Int`. -/
def LoopMeasureCert.exited (cert : LoopMeasureCert) (c : Int) : Prop :=
  match cert.dir with
  | .ascending => cert.exitBound ≤ c
  | .descending => c ≤ cert.exitBound


/-- Valid initial counter predicate (`initBound` lower-bounds ascending / upper-bounds descending). -/
def LoopMeasureCert.validInit (cert : LoopMeasureCert) (c0 : Int) : Prop :=
  match cert.dir with
  | .ascending => cert.initBound ≤ c0
  | .descending => c0 ≤ cert.initBound


/-- Valid single loop-iteration counter transition advancing by at least `stepDelta`. -/
def LoopMeasureCert.validStep (cert : LoopMeasureCert) (c c' : Int) : Prop :=
  match cert.dir with
  | .ascending => c + cert.stepDelta ≤ c'
  | .descending => c' ≤ c - cert.stepDelta


private def LoopMeasureCert.remaining (cert : LoopMeasureCert) (c : Int) : Int :=
  match cert.dir with
  | .ascending => cert.exitBound - c
  | .descending => c - cert.exitBound

private theorem LoopMeasureCert.rank_eq_remaining (cert : LoopMeasureCert) (c : Int) :
    cert.rank c = (cert.remaining c).toNat := by
  unfold LoopMeasureCert.rank LoopMeasureCert.remaining
  cases cert.dir <;> dsimp only <;> split <;> omega

private theorem LoopMeasureCert.exited_iff_remaining (cert : LoopMeasureCert) (c : Int) :
    cert.exited c ↔ cert.remaining c ≤ 0 := by
  unfold LoopMeasureCert.exited LoopMeasureCert.remaining
  cases cert.dir <;> dsimp only <;> omega

private theorem LoopMeasureCert.remaining_step (cert : LoopMeasureCert) {c c' : Int}
    (h : cert.validStep c c') : cert.remaining c' ≤ cert.remaining c - cert.stepDelta := by
  unfold LoopMeasureCert.validStep at h; unfold LoopMeasureCert.remaining
  cases hdir : cert.dir <;> simp only [hdir] at h ⊢ <;> omega

private theorem LoopMeasureCert.remaining_init (cert : LoopMeasureCert) {c0 : Int}
    (h : cert.validInit c0) : cert.remaining c0 ≤ cert.remaining cert.initBound := by
  unfold LoopMeasureCert.validInit at h; unfold LoopMeasureCert.remaining
  cases hdir : cert.dir <;> simp only [hdir] at h ⊢ <;> omega

private theorem LoopMeasureCert.maxSteps_eq (cert : LoopMeasureCert) :
    cert.maxSteps = cert.stepsFrom cert.initBound := by
  unfold LoopMeasureCert.maxSteps LoopMeasureCert.stepsFrom LoopMeasureCert.rank
  cases cert.dir <;> rfl

theorem LoopMeasureCert.rank_eq_zero_iff_exited (cert : LoopMeasureCert) (c : Int) :
    cert.rank c = 0 ↔ cert.exited c := by
  rw [cert.rank_eq_remaining, cert.exited_iff_remaining]; omega


/-- **Well-founded ranking decrease**: every non-exited valid step of a checked loop strictly
decreases `cert.rank : Int → Nat`. -/
theorem checkLoopTerminatesB_wf_decreases (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (c c' : Int) (hne : ¬ cert.exited c) (hstep : cert.validStep c c') :
    cert.rank c' < cert.rank c := by
  simp only [checkLoopTerminatesB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [cert.rank_eq_remaining, cert.rank_eq_remaining]
  rw [cert.exited_iff_remaining] at hne
  have := cert.remaining_step hstep; omega


private theorem rank_step_le_mul (cert : LoopMeasureCert) (hpos : 0 < cert.stepDelta)
    {m : Nat} {c c' : Int}
    (hne : ¬ cert.exited c) (hstep : cert.validStep c c')
    (hle : cert.rank c ≤ (m + 1) * cert.stepDelta.toNat) :
    cert.rank c' ≤ m * cert.stepDelta.toNat := by
  rw [Nat.add_mul, Nat.one_mul, cert.rank_eq_remaining] at hle
  rw [cert.rank_eq_remaining]
  rw [cert.exited_iff_remaining] at hne
  have := cert.remaining_step hstep; omega


private theorem loop_terminates_by_steps (cert : LoopMeasureCert) (hpos : 0 < cert.stepDelta) :
    ∀ (m : Nat) (trace : Nat → Int),
      cert.rank (trace 0) ≤ m * cert.stepDelta.toNat →
      (∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) →
      ∃ k ≤ m, cert.exited (trace k)
  | 0, trace, hle, _ =>
    ⟨0, Nat.le_refl 0, (cert.rank_eq_zero_iff_exited (trace 0)).mp (by omega)⟩
  | m + 1, trace, hle, hsteps => by
    by_cases hex : cert.exited (trace 0)
    · exact ⟨0, Nat.zero_le _, hex⟩
    · have hle1 := rank_step_le_mul cert hpos hex (hsteps 0 hex) hle
      obtain ⟨k', hk', hex'⟩ :=
        loop_terminates_by_steps cert hpos m (fun j => trace (j + 1)) hle1 (fun k => hsteps (k + 1))
      exact ⟨k' + 1, by omega, hex'⟩


private theorem le_ceil_div_mul (span d : Nat) (hd : 0 < d) :
    span ≤ ((span + d - 1) / d) * d := by
  have hmod := Nat.div_add_mod (span + d - 1) d
  have := Nat.mod_lt (span + d - 1) hd
  rw [Nat.mul_comm] at hmod; omega


/-- **Universal termination from ANY arbitrary initial state `c0 : Int`** (no `initBound`
assumption required): terminates in at most `cert.stepsFrom (trace 0)` steps. -/
theorem checkLoopTerminatesB_terminates_any_init (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int)
    (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.stepsFrom (trace 0), cert.exited (trace k) := by
  simp only [checkLoopTerminatesB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < cert.stepDelta := h.1.1
  have hsfEq : cert.stepsFrom (trace 0) =
      (cert.rank (trace 0) + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat := by
    simp only [LoopMeasureCert.stepsFrom, show ¬ cert.stepDelta ≤ 0 by omega, ↓reduceIte]
  exact loop_terminates_by_steps cert hpos (cert.stepsFrom (trace 0)) trace
    (hsfEq ▸ le_ceil_div_mul (cert.rank (trace 0)) cert.stepDelta.toNat (by omega)) hsteps


/-- **Headline Soundness of `checkLoopTerminatesB`**: every loop passing `checkLoopTerminatesB`
terminates in at most `cert.maxSteps` iterations for EVERY valid initial state `trace 0` and
EVERY valid step trace. -/
theorem checkLoopTerminatesB_sound (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int)
    (hinit : cert.validInit (trace 0))
    (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.maxSteps, cert.exited (trace k) := by
  obtain ⟨k, hk, hex⟩ := checkLoopTerminatesB_terminates_any_init cert h trace hsteps
  have hle : cert.stepsFrom (trace 0) ≤ cert.maxSteps := by
    rw [cert.maxSteps_eq]; unfold LoopMeasureCert.stepsFrom
    split
    · exact Nat.le_refl 0
    · have := cert.remaining_init hinit
      have hr : cert.rank (trace 0) ≤ cert.rank cert.initBound := by
        rw [cert.rank_eq_remaining, cert.rank_eq_remaining]; omega
      exact Nat.div_le_div_right (by omega)
  exact ⟨k, Nat.le_trans hk hle, hex⟩


/-- **Signed 32-bit loop counter wrap-freedom** (reusing `Overflow.loopCounterCanWrap32B_safe`):
when `checkLoopTerminatesB cert = true` for a 32-bit ascending loop with positive `exitBound`,
no in-loop counter `c < cert.exitBound` can overflow `INT32_MAX = 2^31 - 1` on `c + stepDelta`. -/
theorem checkLoopTerminatesB_no_i32_wrap (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (hw : cert.bitWidth = 32) (hdir : cert.dir = .ascending) (hl : 0 < cert.exitBound) :
    ∀ c : Int, c < cert.exitBound → c + cert.stepDelta ≤ (2 ^ 31 - 1 : Int) := by
  unfold checkLoopTerminatesB at h
  have hdirEq : (LoopDir.ascending == LoopDir.ascending) = true := rfl
  simp only [hw, hdir, beq_self_eq_true, hdirEq, Bool.true_and, hl, decide_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact loopCounterCanWrap32B_safe cert.exitBound cert.stepDelta h.1.1 hl h.2


/-! ### Acyclic CFG Termination (`acyclicCfg_terminates`) -/


/-- A valid block-level execution path `path : Nat → Option Nat` through CFG `g`:
`none` represents a terminated/returned state, and `some b` represents control at block `b < g.size`. -/
def ValidCfgPath (g : CFG.Graph) (path : Nat → Option Nat) : Prop :=
  ∀ k, match path k with
  | none => path (k + 1) = none
  | some b =>
    b < g.size ∧
    match path (k + 1) with
    | none => True
    | some v => v ∈ (g[b]!).toList


private theorem checkTopoOrderB_spec {g : CFG.Graph} {topo : Array Nat}
    (htopo : checkTopoOrderB g topo = true) :
    ∀ u < g.size, topo[u]! < g.size ∧ ∀ v ∈ (g[u]!).toList, topo[u]! < topo[v]! := by
  simp only [checkTopoOrderB, Bool.and_eq_true, CFG.allBelow_iff, List.all_eq_true,
    decide_eq_true_eq] at htopo
  exact fun u hu => ⟨(htopo.2 u hu).1, fun v hv => ((htopo.2 u hu).2 v hv).2⟩


private theorem validCfgPath_rank_ge (g : CFG.Graph) (topo : Array Nat)
    (htopo : checkTopoOrderB g topo = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) :
    ∀ k b, path k = some b → k ≤ topo[b]! := by
  have hspec := checkTopoOrderB_spec htopo
  intro k; induction k with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro v hv
    have hstep := hpath k
    cases hpk : path k with
    | none => simp_all
    | some u =>
      simp only [hpk, hv] at hstep
      have := ih u hpk
      have := (hspec u hstep.1).2 v hstep.2
      omega


/-- **Soundness of `checkTopoOrderB`**: any CFG admitting a verified topological ranking
terminates along EVERY execution path in at most `g.size` steps (`path g.size = none`). -/
theorem checkTopoOrderB_sound (g : CFG.Graph) (topo : Array Nat)
    (htopo : checkTopoOrderB g topo = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) :
    ∃ k ≤ g.size, path k = none := by
  refine ⟨g.size, Nat.le_refl _, ?_⟩
  cases hpg : path g.size with
  | none => rfl
  | some b =>
    have hge := validCfgPath_rank_ge g topo htopo path hpath g.size b hpg
    have hstep := hpath g.size; rw [hpg] at hstep
    have hlt := (checkTopoOrderB_spec htopo b hstep.1).1
    omega


theorem isAcyclicCfgB_sound (g : CFG.Graph) (h : isAcyclicCfgB g = true) :
    ∃ topo, checkTopoOrderB g topo = true := by
  unfold isAcyclicCfgB at h
  cases hco : computeTopoOrder? g with
  | none => rw [hco] at h; cases h
  | some topo =>
    rw [hco] at h
    exact ⟨topo, h⟩


/-- **Headline Acyclic CFG Termination Theorem (`acyclicCfg_terminates`)**:
every loop-free AIR `IR.Function` passing `isAcyclicFuncB` terminates along EVERY valid CFG
execution path in at most `fn.blocks.toList.length` steps! -/
theorem acyclicCfg_terminates (fn : IR.Function) (g : CFG.Graph)
    (hg : CFG.graph fn = some g)
    (hacyc : isAcyclicFuncB fn = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) :
    ∃ k ≤ fn.blocks.toList.length, path k = none := by
  unfold isAcyclicFuncB at hacyc
  rw [hg] at hacyc
  simp only [Bool.and_eq_true, beq_iff_eq] at hacyc
  obtain ⟨hsize, hcfg⟩ := hacyc
  obtain ⟨topo, htopo⟩ := isAcyclicCfgB_sound g hcfg
  obtain ⟨k, hk, hex⟩ := checkTopoOrderB_sound g topo htopo path hpath
  refine ⟨k, ?_, hex⟩
  simpa [Array.length_toList, ← hsize] using hk


/-! ### IR CFG Back-Edge Loop-Measure Analyzer (`checkFuncLoopMeasuresB`) -/


/-- Every `LoopMeasureCert` extracted by `extractFuncLoopMeasures` passes `checkLoopTerminatesB`. -/
theorem checkFuncLoopMeasuresB_certs_sound (fn : IR.Function) (certs : List LoopMeasureCert)
    (hext : extractFuncLoopMeasures fn = some certs)
    (hchk : checkFuncLoopMeasuresB fn = true) :
    ∀ c ∈ certs, checkLoopTerminatesB c = true := by
  unfold checkFuncLoopMeasuresB at hchk
  rw [hext] at hchk
  exact List.all_eq_true.mp hchk


/-! ============================================================================
    IR-LEVEL AFFINE ACCESS & BARRIER EXTRACTOR
    ============================================================================ -/


/-! ============================================================================
    PART 4 — COMBINED UNIVERSAL SAFETY CERTIFICATE, JSON CODEC & MODULE ANALYZER
    ============================================================================ -/


/-- **Pillar 1 (Universal OOB-Freedom)**:
every affine access is within `bufBytes` for ALL threads `tid < gridDim` and ALL iterations
`it < maxIter`, AND every DBM difference-bound obligation holds for ALL integer valuations
`env : Nat → Int` satisfying its guards. -/
def UniversalOobFree (cert : UniversalSafetyCert) : Prop :=
  (∀ acc ∈ cert.accesses, ∀ tid < cert.gridDim, ∀ it < cert.maxIter,
    acc.byteEnd tid it ≤ acc.bufBytes) ∧
  (∀ db ∈ cert.diffBounds, ∀ env : Nat → Int,
    (∀ dc ∈ db.guardCs.toList, dc.sat env) → env db.addrVar ≤ env db.boundVar)


/-- **Pillar 2 (Universal Data-Race Freedom)**:
for ALL distinct threads `t1 ≠ t2` in `0 .. gridDim - 1`, conflicting memory accesses are
either byte-disjoint (`useEpochDrf = false`) or byte-disjoint / barrier-separated
(`useEpochDrf = true`). -/
def UniversalDrf (cert : UniversalSafetyCert) : Prop :=
  ∀ t1 t2, t1 < cert.gridDim → t2 < cert.gridDim → t1 ≠ t2 →
    if cert.useEpochDrf then
      EpochDrfPair cert.writes cert.barriers t1 t2
    else
      DisjointWriteRanges cert.writes t1 t2


/-- **Pillar 3 (Universal Termination)**:
every certified loop has a strictly decreasing well-founded ranking measure `rank : Int → Nat`
and terminates in at most `l.maxSteps` iterations for EVERY valid initial state and step trace. -/
def UniversalTerminates (cert : UniversalSafetyCert) : Prop :=
  ∀ l ∈ cert.loops,
    (∀ c c', ¬ l.exited c → l.validStep c c' → l.rank c' < l.rank c) ∧
    (∀ trace : Nat → Int,
      l.validInit (trace 0) →
      (∀ k, ¬ l.exited (trace k) → l.validStep (trace k) (trace (k + 1))) →
      ∃ k ≤ l.maxSteps, l.exited (trace k))


/-- **HEADLINE THEOREM (`checkUniversalSafetyB_sound`)**:
if `checkUniversalSafetyB cert = true`, then the kernel simultaneously satisfies:
1. `UniversalOobFree cert` (no OOB for ANY thread or ANY iteration or ANY input valuation),
2. `UniversalDrf cert` (no data race between ANY two distinct threads), AND
3. `UniversalTerminates cert` (every loop strictly decreases its well-founded ranking measure
   and terminates within `maxSteps` for EVERY initial state). -/
theorem checkUniversalSafetyB_sound (cert : UniversalSafetyCert)
    (h : checkUniversalSafetyB cert = true) :
    UniversalOobFree cert ∧ UniversalDrf cert ∧ UniversalTerminates cert := by
  unfold checkUniversalSafetyB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨haff, hdb⟩, hdrf⟩, hloops⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨checkAllAffineBoundsB_sound cert.gridDim cert.maxIter cert.accesses haff, ?_⟩
    intro db hdbMem
    exact checkDiffBoundOobB_sound db ((List.all_eq_true.mp hdb) db hdbMem)
  · intro t1 t2 ht1 ht2 hne
    cases hmode : cert.useEpochDrf
    · simp only [hmode, Bool.false_eq_true, ↓reduceIte] at hdrf ⊢
      exact checkUniversalDrfB_sound cert.gridDim cert.writes hdrf t1 t2 ht1 ht2 hne
    · simp only [hmode, ↓reduceIte] at hdrf ⊢
      exact checkEpochDrfB_sound cert.gridDim cert.writes cert.barriers hdrf t1 t2 ht1 ht2 hne
  · intro l hlMem
    have hlOk : checkLoopTerminatesB l = true := (List.all_eq_true.mp hloops) l hlMem
    exact ⟨checkLoopTerminatesB_wf_decreases l hlOk, checkLoopTerminatesB_sound l hlOk⟩


/-! ### JSON Serialization & Deserialization (`toJson` / `ofJson?`) -/


/-! ### End-to-End AIR Module Universal Safety Analyzer (`analyzeModuleUniversalSafety`) -/


private theorem mkSafetyReport_safe_sound
    (kernel : String) (gridDim maxIter : Nat)
    (oobOk drfOk termOk acyclic : Bool) (lintCount : Nat)
    (unresolvedReasons : List String) (cert : UniversalSafetyCert)
    (hsafe : (mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount
      unresolvedReasons cert).safe = true) :
    ∃ c, (mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount
      unresolvedReasons cert).cert = some c ∧
      UniversalOobFree c ∧ UniversalDrf c ∧ UniversalTerminates c := by
  unfold mkSafetyReport at hsafe ⊢
  dsimp only at hsafe ⊢
  have hcertOk : checkUniversalSafetyB cert = true := by
    have h := hsafe
    simp only [Bool.and_eq_true] at h
    exact h.2
  refine ⟨cert, ?_, checkUniversalSafetyB_sound cert hcertOk⟩
  simp only [hsafe, ↓reduceIte]


/-- **End-to-end soundness of `analyzeModuleUniversalSafety`**:
whenever `analyzeModuleUniversalSafety` reports `safe = true`, it produces a certificate `c`
passing `checkUniversalSafetyB`, guaranteeing `UniversalOobFree c ∧ UniversalDrf c ∧ UniversalTerminates c`. -/
theorem analyzeModuleUniversalSafety_safe_sound
    (m : IR.Module) (kernel : String) (gridDim : Nat) (bufSizes : List (Nat × Nat))
    (hsafe : (analyzeModuleUniversalSafety m kernel gridDim bufSizes).safe = true) :
    ∃ c, (analyzeModuleUniversalSafety m kernel gridDim bufSizes).cert = some c ∧
      UniversalOobFree c ∧ UniversalDrf c ∧ UniversalTerminates c := by
  unfold analyzeModuleUniversalSafety at hsafe ⊢
  cases hfn : m.function? kernel with
  | none =>
    simp [hfn] at hsafe
  | some fn =>
    simp only [hfn] at hsafe ⊢
    by_cases hempty : fn.blocks.isEmpty = true
    · simp [hempty] at hsafe
    · simp only [hempty] at hsafe ⊢
      exact mkSafetyReport_safe_sound _ _ _ _ _ _ _ _ _ _ hsafe


end AIRLean.Prove.UniversalSafety
