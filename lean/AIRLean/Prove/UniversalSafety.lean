import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.IR.CFG
import AIRLean.Prove.SweepDisjoint
import AIRLean.Symb.DiffBound
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Verdict.BarrierLint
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

/-- An affine memory access into buffer slot `bufSlot` of total byte size `bufBytes`.
At thread ID `tid` and loop iteration `it`, the access covers the half-open byte interval
`[byteStart tid it, byteEnd tid it)` where
* `byteStart tid it = base + tid * strideTid + it * strideIter + offset`,
* `byteEnd   tid it = byteStart tid it + elemBytes`. -/
structure AffineAccess where
  bufSlot    : Nat := 0
  base       : Nat := 0
  strideTid  : Nat
  strideIter : Nat := 0
  offset     : Nat := 0
  elemBytes  : Nat
  bufBytes   : Nat
  isWrite    : Bool := false
  alignBytes : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Starting byte offset accessed by thread `tid` at loop iteration `it`. -/
def AffineAccess.byteStart (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.base + tid * acc.strideTid + it * acc.strideIter + acc.offset

/-- Exclusive end byte offset accessed by thread `tid` at loop iteration `it`. -/
def AffineAccess.byteEnd (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.byteStart tid it + acc.elemBytes

/-- Decidable universal bounds check for an `AffineAccess` over all `tid < maxTid` and
all `it < maxIter`. Since every coefficient is non-negative (`Nat`), monotonicity attains the
exact maximum at `(maxTid - 1, maxIter - 1)`. -/
def checkAffineBoundsB (maxTid maxIter : Nat) (acc : AffineAccess) : Bool :=
  if maxTid == 0 || maxIter == 0 then true
  else decide (acc.byteEnd (maxTid - 1) (maxIter - 1) ≤ acc.bufBytes)

/-- **Soundness of `checkAffineBoundsB`**: if `checkAffineBoundsB maxTid maxIter acc = true`,
then for EVERY thread `tid < maxTid` and EVERY iteration `it < maxIter`, the access stays
strictly within `[0, acc.bufBytes]` (`acc.byteEnd tid it ≤ acc.bufBytes`). -/
theorem checkAffineBoundsB_sound (maxTid maxIter : Nat) (acc : AffineAccess)
    (h : checkAffineBoundsB maxTid maxIter acc = true) :
    ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes := by
  intro tid htid it hit
  have hmt : maxTid ≠ 0 := by omega
  have hmi : maxIter ≠ 0 := by omega
  have hcond : (maxTid == 0 || maxIter == 0) = false := by
    simp [hmt, hmi]
  unfold checkAffineBoundsB at h
  rw [hcond] at h
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  have htidLe : tid ≤ maxTid - 1 := by omega
  have hitLe : it ≤ maxIter - 1 := by omega
  have hmulTid : tid * acc.strideTid ≤ (maxTid - 1) * acc.strideTid :=
    Nat.mul_le_mul_right acc.strideTid htidLe
  have hmulIter : it * acc.strideIter ≤ (maxIter - 1) * acc.strideIter :=
    Nat.mul_le_mul_right acc.strideIter hitLe
  unfold AffineAccess.byteEnd AffineAccess.byteStart at h ⊢
  omega

/-- Check universal bounds for every access in a list. -/
def checkAllAffineBoundsB (maxTid maxIter : Nat) (accs : List AffineAccess) : Bool :=
  accs.all (checkAffineBoundsB maxTid maxIter)

/-- **Soundness of `checkAllAffineBoundsB`**: every access in `accs` is OOB-free for all
`tid < maxTid` and all `it < maxIter`. -/
theorem checkAllAffineBoundsB_sound (maxTid maxIter : Nat) (accs : List AffineAccess)
    (h : checkAllAffineBoundsB maxTid maxIter accs = true) :
    ∀ acc ∈ accs, ∀ tid < maxTid, ∀ it < maxIter, acc.byteEnd tid it ≤ acc.bufBytes := by
  intro acc hmem
  have hacc : checkAffineBoundsB maxTid maxIter acc = true :=
    (List.all_eq_true.mp h) acc hmem
  exact checkAffineBoundsB_sound maxTid maxIter acc hacc

/-- Decidable universal alignment check reusing `Overflow.alignOkB`: if `base`, `strideTid`,
`strideIter`, and `offset` are all `alignBytes`-aligned (with `alignBytes > 0`), then every
thread and iteration accesses an `alignBytes`-aligned address. -/
def checkAffineAlignB (acc : AffineAccess) : Bool :=
  alignOkB acc.base acc.alignBytes &&
  alignOkB acc.strideTid acc.alignBytes &&
  alignOkB acc.strideIter acc.alignBytes &&
  alignOkB acc.offset acc.alignBytes

/-- **Soundness of `checkAffineAlignB`**: for ALL `tid` and ALL `it`, `acc.byteStart tid it`
is aligned to `acc.alignBytes`. -/
theorem checkAffineAlignB_sound (acc : AffineAccess)
    (h : checkAffineAlignB acc = true) :
    ∀ tid it : Nat, alignOkB (acc.byteStart tid it) acc.alignBytes = true := by
  intro tid it
  unfold checkAffineAlignB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, hst⟩, hsi⟩, ho⟩ := h
  rw [alignOkB_iff] at hb hst hsi ho ⊢
  refine ⟨hb.1, ?_⟩
  unfold AffineAccess.byteStart
  have h1 : acc.alignBytes ∣ tid * acc.strideTid := Nat.dvd_mul_left_of_dvd hst.2 tid
  have h2 : acc.alignBytes ∣ it * acc.strideIter := Nat.dvd_mul_left_of_dvd hsi.2 it
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_add hb.2 h1) h2) ho.2

/-- Certified difference-bound (DBM) OOB-impossibility obligation reusing `Symb/DiffBound.lean`.
`guardCs` are the integer difference constraints implied by path guards and loop bounds;
`addrVar` represents the access end byte address and `boundVar` represents `bufBytes`.
Adding the negated safety edge `boundVar - addrVar ≤ -1` (i.e. `addrVar > boundVar`) and
checking a negative cycle `cycle` proves `env addrVar ≤ env boundVar` for EVERY valuation
`env : Nat → Int` satisfying `guardCs`. -/
structure DiffBoundOobCert where
  guardCs  : Array DiffConstraint
  addrVar  : Nat
  boundVar : Nat
  cycle    : DiffCycleCert
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Constraint system combining `guardCs` with the negated bounds edge `boundVar - addrVar ≤ -1`. -/
def DiffBoundOobCert.allConstraints (c : DiffBoundOobCert) : Array DiffConstraint :=
  c.guardCs.push { lhs := c.boundVar, rhs := c.addrVar, bound := -1 }

/-- Decidable DBM OOB-impossibility checker delegating to `Symb.checkNegCycleB`. -/
def checkDiffBoundOobB (c : DiffBoundOobCert) : Bool :=
  checkNegCycleB c.allConstraints c.cycle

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
  · exfalso
    have hneg : env c.boundVar - env c.addrVar ≤ -1 := by omega
    have hunsat := checkNegCycleB_not_sat c.allConstraints c.cycle h env
    apply hunsat
    intro dc hdc
    unfold DiffBoundOobCert.allConstraints at hdc
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hdc
    rcases hdc with hguard | rfl
    · exact hguards dc hguard
    · exact hneg

/-! ============================================================================
    PART 2 — UNIVERSAL DATA-RACE FREEDOM (DRF)
    ============================================================================ -/

/-- Thread-parameterized memory access specification on allocation `alloc` in address space
`addrSpace` (1 = device, 3 = threadgroup). Thread `t` accesses the byte interval
`[base + t * strideTid, base + t * strideTid + spanBytes)` during barrier epoch `epoch`. -/
structure ThreadWriteSpec where
  alloc      : Nat
  addrSpace  : Nat := 1
  base       : Nat := 0
  strideTid  : Nat
  spanBytes  : Nat
  isWrite    : Bool := true
  epoch      : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lower byte endpoint accessed by thread `t`. -/
def ThreadWriteSpec.byteLo (w : ThreadWriteSpec) (t : Nat) : Nat :=
  w.base + t * w.strideTid

/-- Exclusive upper byte endpoint accessed by thread `t`. -/
def ThreadWriteSpec.byteHi (w : ThreadWriteSpec) (t : Nat) : Nat :=
  w.base + t * w.strideTid + w.spanBytes

/-- Global exclusive upper byte endpoint across all threads `t < gridDim`. -/
def ThreadWriteSpec.globalHi (w : ThreadWriteSpec) (gridDim : Nat) : Nat :=
  if gridDim == 0 then w.base
  else w.base + (gridDim - 1) * w.strideTid + w.spanBytes

/-- Semantic DRF predicate for a pair of distinct threads `t1, t2`: every pair of specs
`w1, w2 ∈ writes` targeting the same allocation with at least one write accesses strictly
disjoint byte intervals (`[lo, hi)`). -/
def DisjointWriteRanges (writes : List ThreadWriteSpec) (t1 t2 : Nat) : Prop :=
  ∀ w1 ∈ writes, ∀ w2 ∈ writes,
    w1.alloc = w2.alloc →
    (w1.isWrite = true ∨ w2.isWrite = true) →
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1

/-- Decidable pairwise parametric disjointness check for two `ThreadWriteSpec`s over `gridDim`:
holds if they target different allocations, are both reads, have non-overlapping global
intervals, or share a thread stride `S` with `w1.base + w1.spanBytes ≤ w2.base + S` and
`w2.base + w2.spanBytes ≤ w1.base + S` (which covers self-injectivity `spanBytes ≤ strideTid`,
same-element read+write, and multi-field AoS struct writes for arbitrarily large `gridDim`!). -/
def specsDisjointPairB (gridDim : Nat) (w1 w2 : ThreadWriteSpec) : Bool :=
  if gridDim ≤ 1 then true
  else if w1.alloc != w2.alloc then true
  else if !w1.isWrite && !w2.isWrite then true
  else
    decide (w1.globalHi gridDim ≤ w2.base) ||
    decide (w2.globalHi gridDim ≤ w1.base) ||
    (w1.strideTid == w2.strideTid &&
      decide (w1.base + w1.spanBytes ≤ w2.base + w1.strideTid) &&
      decide (w2.base + w2.spanBytes ≤ w1.base + w1.strideTid))

private theorem specsDisjointPairB_sound (gridDim : Nat) (w1 w2 : ThreadWriteSpec)
    (h : specsDisjointPairB gridDim w1 w2 = true)
    {t1 t2 : Nat} (ht1 : t1 < gridDim) (ht2 : t2 < gridDim) (hne : t1 ≠ t2)
    (halloc : w1.alloc = w2.alloc) (hw : w1.isWrite = true ∨ w2.isWrite = true) :
    w1.byteHi t1 ≤ w2.byteLo t2 ∨ w2.byteHi t2 ≤ w1.byteLo t1 := by
  have hgt1 : ¬ gridDim ≤ 1 := by omega
  have hgridNe0 : gridDim ≠ 0 := by omega
  unfold specsDisjointPairB at h
  simp only [hgt1, ↓reduceIte] at h
  have hallocEq : (w1.alloc != w2.alloc) = false := by simp [halloc]
  rw [hallocEq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hnotBothRead : (!w1.isWrite && !w2.isWrite) = false := by
    rcases hw with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [hnotBothRead] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (hg1 | hg2) | ⟨⟨hstr, hb1⟩, hb2⟩
  · left
    unfold ThreadWriteSpec.globalHi at hg1
    have h0 : (gridDim == 0) = false := by simp [hgridNe0]
    rw [h0] at hg1
    simp only [Bool.false_eq_true, ↓reduceIte] at hg1
    have hmul : t1 * w1.strideTid ≤ (gridDim - 1) * w1.strideTid :=
      Nat.mul_le_mul_right w1.strideTid (by omega)
    unfold ThreadWriteSpec.byteHi ThreadWriteSpec.byteLo
    omega
  · right
    unfold ThreadWriteSpec.globalHi at hg2
    have h0 : (gridDim == 0) = false := by simp [hgridNe0]
    rw [h0] at hg2
    simp only [Bool.false_eq_true, ↓reduceIte] at hg2
    have hmul : t2 * w2.strideTid ≤ (gridDim - 1) * w2.strideTid :=
      Nat.mul_le_mul_right w2.strideTid (by omega)
    unfold ThreadWriteSpec.byteHi ThreadWriteSpec.byteLo
    omega
  · unfold ThreadWriteSpec.byteHi ThreadWriteSpec.byteLo
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hstep : t1 + 1 ≤ t2 := by omega
      have hmul : (t1 + 1) * w1.strideTid ≤ t2 * w1.strideTid :=
        Nat.mul_le_mul_right w1.strideTid hstep
      have hdist : (t1 + 1) * w1.strideTid = t1 * w1.strideTid + w1.strideTid := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hstr]
      omega
    · right
      have hstep : t2 + 1 ≤ t1 := by omega
      have hmul : (t2 + 1) * w1.strideTid ≤ t1 * w1.strideTid :=
        Nat.mul_le_mul_right w1.strideTid hstep
      have hdist : (t2 + 1) * w1.strideTid = t2 * w1.strideTid + w1.strideTid := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hstr]
      omega

/-- O(W²) parametric affine DRF checker valid for ANY `gridDim` (including huge/unbounded grids). -/
def checkAffineDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 => specsDisjointPairB gridDim w1 w2

/-- **Soundness of `checkAffineDrfB`**: parametric O(W²) affine stride-injectivity DRF proof. -/
theorem checkAffineDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkAffineDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have h1 := (List.all_eq_true.mp h) w1 hw1
  have hpair := (List.all_eq_true.mp h1) w2 hw2
  exact specsDisjointPairB_sound gridDim w1 w2 hpair ht1 ht2 hne halloc hwr

/-- Convert a `(ThreadWriteSpec, tid)` pair into a `SweepDisjoint.SpanItem`. -/
def ThreadWriteSpec.toSpanItem (w : ThreadWriteSpec) (t : Nat) : SpanItem :=
  { alloc := w.alloc, lo := w.byteLo t, hi := w.byteHi t, owner := t, isWrite := w.isWrite }

/-- Expand all `(w, t)` pairs for `w ∈ writes` and `t < gridDim` into concrete `SpanItem`s
for the O(N log N) sweep-line checker `SweepDisjoint.allDisjointSweep`. -/
def expandThreadSpans (gridDim : Nat) (writes : List ThreadWriteSpec) : List SpanItem :=
  writes.flatMap fun w => (List.range gridDim).map fun t => w.toSpanItem t

private theorem mem_expandThreadSpans {gridDim : Nat} {writes : List ThreadWriteSpec}
    {w : ThreadWriteSpec} {t : Nat} (hw : w ∈ writes) (ht : t < gridDim) :
    w.toSpanItem t ∈ expandThreadSpans gridDim writes := by
  unfold expandThreadSpans
  rw [List.mem_flatMap]
  exact ⟨w, hw, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩

/-- Concrete O(N log N) sweep-line DRF checker reusing `SweepDisjoint.allDisjointSweep`. -/
def checkSweepDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  allDisjointSweep (expandThreadSpans gridDim writes)

/-- **Soundness of `checkSweepDrfB`**: lifts `SweepDisjoint.allDisjointSweep_sound` to
`DisjointWriteRanges` over all distinct threads `t1, t2 < gridDim`. -/
theorem checkSweepDrfB_sound (gridDim : Nat) (writes : List ThreadWriteSpec)
    (h : checkSweepDrfB gridDim writes = true) :
    ∀ t1 t2, t1 < gridDim → t2 < gridDim → t1 ≠ t2 → DisjointWriteRanges writes t1 t2 := by
  intro t1 t2 ht1 ht2 hne w1 hw1 w2 hw2 halloc hwr
  have hs1 : w1.toSpanItem t1 ∈ expandThreadSpans gridDim writes := mem_expandThreadSpans hw1 ht1
  have hs2 : w2.toSpanItem t2 ∈ expandThreadSpans gridDim writes := mem_expandThreadSpans hw2 ht2
  exact allDisjointSweep_sound h (w1.toSpanItem t1) hs1 (w2.toSpanItem t2) hs2 halloc hne hwr

/-- Maximum concrete span expansion budget before skipping the concrete sweep fallback. -/
def sweepBudget : Nat := 4096

/-- **Unified Universal DRF Checker**: tries the O(W²) parametric affine checker first (instant
for arbitrary `gridDim`), falling back to the O(N log N) `SweepDisjoint.allDisjointSweep`
concrete sweep checker for irregular multi-stride specs within `sweepBudget`. -/
def checkUniversalDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  checkAffineDrfB gridDim writes ||
  (decide (gridDim * writes.length ≤ sweepBudget) && checkSweepDrfB gridDim writes)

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

/-- A threadgroup barrier separating `epoch` from `epoch + 1`, annotated with Metal `mem_flags`
(bit 0 = `mem_device` for `addrSpace = 1`, bit 1 = `mem_threadgroup` for `addrSpace = 3`,
bit 2 = `mem_texture` for `addrSpace = 4`, checked via `Check.Race.flagsCover`). -/
structure BarrierEpochSpec where
  epoch    : Nat
  memFlags : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Two accesses `w1, w2` are separated by a valid barrier covering their address space
(`Check.Race.flagsCover b.memFlags w1.addrSpace = true`). -/
def BarrierSeparated (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Prop :=
  w1.addrSpace = w2.addrSpace ∧
  ∃ b ∈ barriers,
    ((w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ∨
     (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) ∧
    flagsCover b.memFlags w1.addrSpace = true

/-- Decidable check for `BarrierSeparated`. -/
def barrierSeparatedB (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Bool :=
  (w1.addrSpace == w2.addrSpace) &&
  barriers.any fun b =>
    (decide (w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ||
     decide (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) &&
    flagsCover b.memFlags w1.addrSpace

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

/-- Decidable barrier-epoch DRF checker over a threadgroup of `tgSize` threads. -/
def checkEpochDrfB (tgSize : Nat) (writes : List ThreadWriteSpec)
    (barriers : List BarrierEpochSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 =>
    specsDisjointPairB tgSize w1 w2 || barrierSeparatedB barriers w1 w2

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

/-- Direction of a monotonic loop induction variable. -/
inductive LoopDir where
  | ascending   -- counter starts ≥ initBound, advances by ≥ stepDelta, exits when c ≥ exitBound
  | descending  -- counter starts ≤ initBound, decreases by ≥ stepDelta, exits when c ≤ exitBound
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Ranking-measure termination certificate for a single loop.
When `bitWidth = 32` and `dir = .ascending`, `checkLoopTerminatesB` also checks that the
signed 32-bit increment `c + stepDelta` cannot wrap past `INT32_MAX = 2^31 - 1` using
`Overflow.loopCounterCanWrap32B`. -/
structure LoopMeasureCert where
  loopName  : String := ""
  dir       : LoopDir := .ascending
  initBound : Int
  stepDelta : Int
  exitBound : Int
  bitWidth  : Nat := 64
  deriving Repr, BEq, DecidableEq, Inhabited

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

/-- **Well-founded ranking measure `rank : Int → Nat`** measuring remaining distance to exit. -/
def LoopMeasureCert.rank (cert : LoopMeasureCert) (c : Int) : Nat :=
  match cert.dir with
  | .ascending => if c < cert.exitBound then (cert.exitBound - c).toNat else 0
  | .descending => if cert.exitBound < c then (c - cert.exitBound).toNat else 0

/-- Tight upper bound `⌈span / stepDelta⌉` on iterations from any `validInit` state. -/
def LoopMeasureCert.maxSteps (cert : LoopMeasureCert) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else
    let span : Nat := match cert.dir with
      | .ascending => if cert.initBound < cert.exitBound then (cert.exitBound - cert.initBound).toNat else 0
      | .descending => if cert.exitBound < cert.initBound then (cert.initBound - cert.exitBound).toNat else 0
    (span + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat

/-- Tight upper bound on iterations starting from an arbitrary initial counter `c0 : Int`. -/
def LoopMeasureCert.stepsFrom (cert : LoopMeasureCert) (c0 : Int) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else (cert.rank c0 + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat

/-- Decidable loop termination checker: verifies strictly positive `stepDelta ≥ 1`, positive
`bitWidth`, and (for 32-bit ascending loops with positive bound) no signed i32 wrap via
`Overflow.loopCounterCanWrap32B`. -/
def checkLoopTerminatesB (cert : LoopMeasureCert) : Bool :=
  decide (0 < cert.stepDelta ∧ 0 < cert.bitWidth) &&
  (if cert.bitWidth == 32 && cert.dir == .ascending && decide (0 < cert.exitBound) then
     !loopCounterCanWrap32B cert.exitBound cert.stepDelta
   else true)

theorem LoopMeasureCert.rank_eq_zero_iff_exited (cert : LoopMeasureCert) (c : Int) :
    cert.rank c = 0 ↔ cert.exited c := by
  unfold LoopMeasureCert.rank LoopMeasureCert.exited
  cases cert.dir <;> simp only [] <;> split <;> omega

/-- **Well-founded ranking decrease**: every non-exited valid step of a checked loop strictly
decreases `cert.rank : Int → Nat`. -/
theorem checkLoopTerminatesB_wf_decreases (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (c c' : Int) (hne : ¬ cert.exited c) (hstep : cert.validStep c c') :
    cert.rank c' < cert.rank c := by
  unfold checkLoopTerminatesB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < cert.stepDelta := h.1.1
  unfold LoopMeasureCert.exited at hne
  unfold LoopMeasureCert.validStep at hstep
  unfold LoopMeasureCert.rank
  cases hdir : cert.dir <;> simp only [hdir] at hne hstep ⊢
  · split <;> split <;> omega
  · split <;> split <;> omega

private theorem rank_step_le_mul (cert : LoopMeasureCert) (hpos : 0 < cert.stepDelta)
    {m : Nat} {c c' : Int}
    (hne : ¬ cert.exited c) (hstep : cert.validStep c c')
    (hle : cert.rank c ≤ (m + 1) * cert.stepDelta.toNat) :
    cert.rank c' ≤ m * cert.stepDelta.toNat := by
  have hd : cert.stepDelta = (cert.stepDelta.toNat : Int) := by omega
  have hmul : (m + 1) * cert.stepDelta.toNat = m * cert.stepDelta.toNat + cert.stepDelta.toNat := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul] at hle
  unfold LoopMeasureCert.exited at hne
  unfold LoopMeasureCert.validStep at hstep
  unfold LoopMeasureCert.rank at hle ⊢
  cases hdir : cert.dir <;> simp only [hdir] at hne hstep hle ⊢
  · split at hle
    · split <;> omega
    · omega
  · split at hle
    · split <;> omega
    · omega

private theorem loop_terminates_by_steps (cert : LoopMeasureCert) (hpos : 0 < cert.stepDelta) :
    ∀ (m : Nat) (trace : Nat → Int),
      cert.rank (trace 0) ≤ m * cert.stepDelta.toNat →
      (∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) →
      ∃ k ≤ m, cert.exited (trace k)
  | 0, trace, hle, _ => by
    have hr0 : cert.rank (trace 0) = 0 := by omega
    exact ⟨0, Nat.le_refl 0, (cert.rank_eq_zero_iff_exited (trace 0)).mp hr0⟩
  | m + 1, trace, hle, hsteps => by
    by_cases hex : cert.exited (trace 0)
    · exact ⟨0, Nat.zero_le _, hex⟩
    · have hst0 : cert.validStep (trace 0) (trace 1) := hsteps 0 hex
      have hle1 : cert.rank (trace 1) ≤ m * cert.stepDelta.toNat :=
        rank_step_le_mul cert hpos hex hst0 hle
      have hsteps1 : ∀ k, ¬ cert.exited (trace (k + 1)) →
          cert.validStep (trace (k + 1)) (trace (k + 1 + 1)) :=
        fun k hk => hsteps (k + 1) hk
      obtain ⟨k', hk', hex'⟩ := loop_terminates_by_steps cert hpos m (fun j => trace (j + 1)) hle1 hsteps1
      exact ⟨k' + 1, by omega, hex'⟩

private theorem le_ceil_div_mul (span d : Nat) (hd : 0 < d) :
    span ≤ ((span + d - 1) / d) * d := by
  have hmod := Nat.div_add_mod (span + d - 1) d
  have hlt : (span + d - 1) % d < d := Nat.mod_lt _ hd
  rw [Nat.mul_comm] at hmod
  omega

/-- **Headline Soundness of `checkLoopTerminatesB`**: every loop passing `checkLoopTerminatesB`
terminates in at most `cert.maxSteps` iterations for EVERY valid initial state `trace 0` and
EVERY valid step trace. -/
theorem checkLoopTerminatesB_sound (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int)
    (hinit : cert.validInit (trace 0))
    (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.maxSteps, cert.exited (trace k) := by
  unfold checkLoopTerminatesB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < cert.stepDelta := h.1.1
  have hdPos : 0 < cert.stepDelta.toNat := by omega
  have hnotLe : ¬ cert.stepDelta ≤ 0 := by omega
  let span : Nat := match cert.dir with
    | .ascending => if cert.initBound < cert.exitBound then (cert.exitBound - cert.initBound).toNat else 0
    | .descending => if cert.exitBound < cert.initBound then (cert.initBound - cert.exitBound).toNat else 0
  have hmaxEq : cert.maxSteps = (span + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat := by
    unfold LoopMeasureCert.maxSteps
    simp only [hnotLe, ↓reduceIte, span]
  have hrankLeSpan : cert.rank (trace 0) ≤ span := by
    unfold LoopMeasureCert.validInit at hinit
    unfold LoopMeasureCert.rank
    dsimp only [span]
    cases hdir : cert.dir <;> simp only [hdir] at hinit ⊢
    · split <;> split <;> omega
    · split <;> split <;> omega
  have hle : cert.rank (trace 0) ≤ cert.maxSteps * cert.stepDelta.toNat := by
    rw [hmaxEq]
    exact Nat.le_trans hrankLeSpan (le_ceil_div_mul span cert.stepDelta.toNat hdPos)
  exact loop_terminates_by_steps cert hpos cert.maxSteps trace hle hsteps

/-- **Universal termination from ANY arbitrary initial state `c0 : Int`** (no `initBound`
assumption required): terminates in at most `cert.stepsFrom (trace 0)` steps. -/
theorem checkLoopTerminatesB_terminates_any_init (cert : LoopMeasureCert)
    (h : checkLoopTerminatesB cert = true)
    (trace : Nat → Int)
    (hsteps : ∀ k, ¬ cert.exited (trace k) → cert.validStep (trace k) (trace (k + 1))) :
    ∃ k ≤ cert.stepsFrom (trace 0), cert.exited (trace k) := by
  unfold checkLoopTerminatesB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < cert.stepDelta := h.1.1
  have hdPos : 0 < cert.stepDelta.toNat := by omega
  have hnotLe : ¬ cert.stepDelta ≤ 0 := by omega
  have hsfEq : cert.stepsFrom (trace 0) =
      (cert.rank (trace 0) + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat := by
    unfold LoopMeasureCert.stepsFrom
    simp only [hnotLe, ↓reduceIte]
  have hle : cert.rank (trace 0) ≤ cert.stepsFrom (trace 0) * cert.stepDelta.toNat := by
    rw [hsfEq]
    exact le_ceil_div_mul (cert.rank (trace 0)) cert.stepDelta.toNat hdPos
  exact loop_terminates_by_steps cert hpos (cert.stepsFrom (trace 0)) trace hle hsteps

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

/-- Decidable verifier that `topo : Array Nat` is a valid strict topological ranking of `g`:
`topo.size = g.size`, every `u < g.size` has `topo[u]! < g.size`, and every edge `u → v`
strictly increases rank (`topo[u]! < topo[v]!`). -/
def checkTopoOrderB (g : CFG.Graph) (topo : Array Nat) : Bool :=
  (topo.size == g.size) &&
  CFG.allBelow g.size fun u =>
    decide (topo[u]! < g.size) &&
    (g[u]!).toList.all fun v => decide (v < g.size ∧ topo[u]! < topo[v]!)

private theorem validCfgPath_rank_ge (g : CFG.Graph) (topo : Array Nat)
    (htopo : checkTopoOrderB g topo = true)
    (path : Nat → Option Nat) (hpath : ValidCfgPath g path) :
    ∀ k b, path k = some b → k ≤ topo[b]! := by
  unfold checkTopoOrderB at htopo
  simp only [Bool.and_eq_true, beq_iff_eq, CFG.allBelow_iff, List.all_eq_true,
    decide_eq_true_eq] at htopo
  obtain ⟨_, hall⟩ := htopo
  intro k
  induction k with
  | zero =>
    intro b _
    exact Nat.zero_le _
  | succ k ih =>
    intro v hv
    have hstep := hpath k
    cases hpk : path k with
    | none =>
      rw [hpk] at hstep
      rw [hv] at hstep
      cases hstep
    | some u =>
      rw [hpk, hv] at hstep
      obtain ⟨huLt, hvMem⟩ := hstep
      have hku : k ≤ topo[u]! := ih u hpk
      have huv : topo[u]! < topo[v]! := ((hall u huLt).2 v hvMem).2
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
    exfalso
    have hge : g.size ≤ topo[b]! := validCfgPath_rank_ge g topo htopo path hpath g.size b hpg
    have hstep := hpath g.size
    rw [hpg] at hstep
    unfold checkTopoOrderB at htopo
    simp only [Bool.and_eq_true, CFG.allBelow_iff, decide_eq_true_eq] at htopo
    have hlt : topo[b]! < g.size := (htopo.2 b hstep.1).1
    omega

/-- Total Kahn topological sort (zero `partial def`): returns a candidate `topo : Array Nat`
mapping each block index `u` to its topological rank `0 .. g.size - 1`, or `none` if a cycle
is detected. Always verified by `checkTopoOrderB` before trusting. -/
def computeTopoOrder? (g : CFG.Graph) : Option (Array Nat) := Id.run do
  let n := g.size
  let mut indeg : Array Nat := Array.replicate n 0
  for u in [0:n] do
    for v in g[u]! do
      if v < n then
        indeg := indeg.modify v (· + 1)
  let mut queue : Array Nat := #[]
  for u in [0:n] do
    if indeg[u]! == 0 then
      queue := queue.push u
  let mut head : Nat := 0
  let mut topo : Array Nat := Array.replicate n n
  let mut assigned : Nat := 0
  for _ in [0:n] do
    if head < queue.size then
      let u := queue[head]!
      head := head + 1
      topo := topo.set! u assigned
      assigned := assigned + 1
      for v in g[u]! do
        if v < n then
          let d := indeg[v]! - 1
          indeg := indeg.set! v d
          if d == 0 then
            queue := queue.push v
  if assigned == n then return some topo
  else return none

/-- Decidable check whether CFG `g` is acyclic, verified via `checkTopoOrderB`. -/
def isAcyclicCfgB (g : CFG.Graph) : Bool :=
  match computeTopoOrder? g with
  | some topo => checkTopoOrderB g topo
  | none => false

theorem isAcyclicCfgB_sound (g : CFG.Graph) (h : isAcyclicCfgB g = true) :
    ∃ topo, checkTopoOrderB g topo = true := by
  unfold isAcyclicCfgB at h
  cases hco : computeTopoOrder? g with
  | none => rw [hco] at h; cases h
  | some topo =>
    rw [hco] at h
    exact ⟨topo, h⟩

/-- Decidable check whether an AIR `IR.Function` has an acyclic CFG of size `fn.blocks.size`. -/
def isAcyclicFuncB (fn : IR.Function) : Bool :=
  match CFG.graph fn with
  | some g => (g.size == fn.blocks.size) && isAcyclicCfgB g
  | none => false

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

/-- Whether block `dst` is reachable from block `src` in CFG `g` (total bounded DFS). -/
private def cfgReachable (g : CFG.Graph) (src dst : Nat) : Bool := Id.run do
  let n := g.size
  if src ≥ n || dst ≥ n then return false
  let mut seen := Array.replicate n false
  let mut todo := #[src]
  let mut fuel := n + g.foldl (fun a ss => a + ss.size) 0 + 2
  while h : todo.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := todo[todo.size - 1]
    todo := todo.pop
    if x == dst then return true
    if x ≥ n || seen[x]! then continue
    seen := seen.set! x true
    todo := todo ++ g[x]!
  return false

/-- Remove a list of directed edges `(u, v)` from CFG `g`. -/
private def removeCfgEdges (g : CFG.Graph) (edges : List (Nat × Nat)) : CFG.Graph :=
  (Array.range g.size).map fun u =>
    g[u]!.filter fun v => !edges.contains (u, v)

/-- Collect candidate back-edges `(latch, header)` where `latch` is reachable from `header`
and `header ≤ latch` (standard reverse-postorder / textual loop back-edge order). -/
private def findBackEdges (g : CFG.Graph) : List (Nat × Nat) := Id.run do
  let n := g.size
  let mut out : List (Nat × Nat) := []
  for u in [0:n] do
    for v in g[u]! do
      if v < n && v ≤ u && cfgReachable g v u then
        if !out.contains (u, v) then
          out := out ++ [(u, v)]
  return out

/-- Map SSA local names to their defining instruction in `fn`. -/
private def buildDefMap (fn : IR.Function) : Std.HashMap String Instr := Id.run do
  let mut m : Std.HashMap String Instr := {}
  for blk in fn.blocks do
    for ins in blk.instrs do
      if let some r := ins.res then
        m := m.insert r ins
  return m

/-- Bit width of an integer `Ty`. -/
private def intTyWidth? : Ty → Option Nat
  | .int w => some w
  | _ => none

/-- Attempt to recognize a step update `%next = add/sub %iv, const` (returning `(dir, delta)`
with `delta > 0`). -/
private def matchStepInstr? (defs : Std.HashMap String Instr) (ivName nextName : String) :
    Option (LoopDir × Int) :=
  match defs.get? nextName with
  | none => none
  | some ins =>
    match ins.op with
    | .bin .add (.local n _) (.int _ c) | .bin .add (.int _ c) (.local n _) =>
      if n == ivName then
        if c > 0 then some (.ascending, c)
        else if c < 0 then some (.descending, -c)
        else none
      else none
    | .bin .sub (.local n _) (.int _ c) =>
      if n == ivName then
        if c > 0 then some (.descending, c)
        else if c < 0 then some (.ascending, -c)
        else none
      else none
    | _ => none

/-- Match an exit guard `condbr %cond, tLbl, fLbl` in `blk` where `%cond = icmp pred lhs rhs`
tests `ivName` or `nextName` against a constant bound `exitBound`, and branching to `stayLbl`
(a block inside the loop) enforces termination in direction `dir`. -/
private def matchExitBound? (defs : Std.HashMap String Instr) (blk : Block)
    (ivName nextName : String) (dir : LoopDir) (stepDelta : Int)
    (inLoopLbls : List String) : Option Int :=
  match blk.instrs.back? with
  | some { op := .condbr (.local condName _) tLbl fLbl, .. } =>
    match defs.get? condName with
    | some { op := .icmp pred a b, .. } =>
      let stayOnTrue := inLoopLbls.contains tLbl && !inLoopLbls.contains fLbl
      let stayOnFalse := inLoopLbls.contains fLbl && !inLoopLbls.contains tLbl
      if !stayOnTrue && !stayOnFalse then none
      else
        -- Normalize comparison to `(ivSide, cmpPred, boundVal)` where `cmpPred` holds when STAYING in loop.
        let flipPred : ICmp → ICmp
          | .eq => .eq | .ne => .ne
          | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
          | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle
        let negPred : ICmp → ICmp
          | .eq => .ne | .ne => .eq
          | .ult => .uge | .ule => .ugt | .ugt => .ule | .uge => .ult
          | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt
        let raw? : Option (ICmp × Int) :=
          match a, b with
          | .local n _, .int _ c =>
            if n == ivName || n == nextName then some (pred, c) else none
          | .int _ c, .local n _ =>
            if n == ivName || n == nextName then some (flipPred pred, c) else none
          | _, _ => none
        match raw? with
        | none => none
        | some (p0, bound) =>
          let stayPred := if stayOnTrue then p0 else negPred p0
          match dir, stayPred with
          | .ascending, .ult | .ascending, .slt => some bound
          | .ascending, .ule | .ascending, .sle => some (bound + 1)
          | .ascending, .ne => if stepDelta == 1 then some bound else none
          | .descending, .ugt | .descending, .sgt => some bound
          | .descending, .uge | .descending, .sge => some (bound - 1)
          | .descending, .ne => if stepDelta == 1 then some bound else none
          | _, _ => none
    | _ => none
  | _ => none

/-- Extract a verified `LoopMeasureCert` for back-edge `(latchIdx, headerIdx)` in `fn`, if one
exists. Requires a `phi` induction variable in `headerIdx`, a constant positive-step update
along the back-edge from `latchIdx`, a constant loop-invariant exit bound in `headerIdx` or
`latchIdx`, and `checkLoopTerminatesB cert = true`. -/
private def extractBackEdgeMeasure? (fn : IR.Function) (g : CFG.Graph)
    (defs : Std.HashMap String Instr) (latchIdx headerIdx : Nat) : Option LoopMeasureCert := Id.run do
  let some headerBlk := fn.blocks[headerIdx]? | return none
  let some latchBlk := fn.blocks[latchIdx]? | return none
  -- Blocks belonging to this loop (reachable from header and can reach latch)
  let mut loopLbls : List String := []
  for i in [0:fn.blocks.size] do
    if cfgReachable g headerIdx i && cfgReachable g i latchIdx then
      loopLbls := fn.blocks[i]!.label :: loopLbls
  for ins in headerBlk.instrs do
    let some ivName := ins.res | continue
    let some bw := intTyWidth? ins.ty | continue
    let .phi incoming := ins.op | continue
    -- Find back-edge incoming value from latch and preheader initial value
    let mut backVal? : Option String := none
    let mut initVal? : Option Int := none
    for (v, lbl) in incoming do
      if lbl == latchBlk.label then
        if let .local nextName _ := v then
          backVal? := some nextName
      else
        if let .int _ c := v then
          initVal? := some c
    let some nextName := backVal? | continue
    let some (dir, delta) := matchStepInstr? defs ivName nextName | continue
    let bound? :=
      match matchExitBound? defs headerBlk ivName nextName dir delta loopLbls with
      | some b => some b
      | none => matchExitBound? defs latchBlk ivName nextName dir delta loopLbls
    let some exitBound := bound? | continue
    let some initBound := initVal? | continue
    -- For `ne` guards with step 1, verify counter does not start past exitBound
    let initConsistent := match dir with
      | .ascending => decide (initBound ≤ exitBound)
      | .descending => decide (exitBound ≤ initBound)
    if !initConsistent then continue
    let cert : LoopMeasureCert :=
      { loopName := s!"{fn.name}:{headerBlk.label}<-{latchBlk.label}"
        dir := dir
        initBound := initBound
        stepDelta := delta
        exitBound := exitBound
        bitWidth := bw }
    if checkLoopTerminatesB cert then
      return some cert
  return none

/-- Extract verified loop termination measures for every back-edge of `fn`.
Returns `some []` when `fn` is acyclic, `some certs` when removing all certified back-edges
yields a verified acyclic CFG (`isAcyclicCfgB`), or `none` if any CFG cycle lacks a certified
decreasing ranking measure. -/
def extractFuncLoopMeasures (fn : IR.Function) : Option (List LoopMeasureCert) := do
  let g ← CFG.graph fn
  if g.size != fn.blocks.size then none
  else if isAcyclicCfgB g then some []
  else
    let backEdges := findBackEdges g
    if backEdges.isEmpty then none
    else
      let gCut := removeCfgEdges g backEdges
      if !isAcyclicCfgB gCut then none
      else
        let defs := buildDefMap fn
        let certs? := backEdges.mapM fun (latch, header) =>
          extractBackEdgeMeasure? fn g defs latch header
        certs?

/-- **IR CFG Loop-Measure Termination Checker**: returns `true` iff `fn` has either a verified
acyclic CFG OR every cycle-breaking back-edge has a certified decreasing `LoopMeasureCert`
passing `checkLoopTerminatesB`. -/
def checkFuncLoopMeasuresB (fn : IR.Function) : Bool :=
  match extractFuncLoopMeasures fn with
  | some certs => certs.all checkLoopTerminatesB
  | none => false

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

/-- Exact byte size of simple AIR scalar/vector/array types (total with recursion fuel). -/
def tyByteSizeAux (m : IR.Module) : Nat → Ty → Option Nat
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .int bits => if bits == 0 then none else some ((bits + 7) / 8)
    | .float fk => some (fk.bits / 8)
    | .ptr _ _ => some 8
    | .vec n elem => do
      let eb ← tyByteSizeAux m fuel elem
      some (n * eb)
    | .arr n elem => do
      let eb ← tyByteSizeAux m fuel elem
      some (n * eb)
    | .struct fields _ => do
      let sizes ← fields.mapM (tyByteSizeAux m fuel)
      some (sizes.foldl (· + ·) 0)
    | .named name =>
      match m.types.lookup name with
      | some resolved => tyByteSizeAux m fuel resolved
      | none => none
    | _ => none

/-- Byte size of an AIR type `t` in module `m`. -/
def tyByteSize? (m : IR.Module) (t : Ty) : Option Nat :=
  tyByteSizeAux m 16 t

/-- Symbolic affine integer expression `const + tidCoeff * tid + iterCoeff * it`. -/
private structure SymAff where
  const     : Nat := 0
  tidCoeff  : Nat := 0
  iterCoeff : Nat := 0
  deriving Repr, BEq, Inhabited

private def SymAff.add (a b : SymAff) : SymAff :=
  { const := a.const + b.const
    tidCoeff := a.tidCoeff + b.tidCoeff
    iterCoeff := a.iterCoeff + b.iterCoeff }

private def SymAff.scale (k : Nat) (a : SymAff) : SymAff :=
  { const := k * a.const
    tidCoeff := k * a.tidCoeff
    iterCoeff := k * a.iterCoeff }

/-- Symbolic pointer expression pointing into buffer slot `bufSlot` of `bufBytes` bytes. -/
private structure SymPtr where
  bufSlot   : Nat
  addrSpace : Nat
  bufBytes  : Nat
  byteOff   : SymAff
  deriving Repr, BEq, Inhabited

private def evalSymAff (env : Std.HashMap String SymAff) : Value → Option SymAff
  | .int _ c => if c ≥ 0 then some { const := c.toNat } else none
  | .local n _ => env.get? n
  | _ => none

private def evalSymPtr (penv : Std.HashMap String SymPtr) : Value → Option SymPtr
  | .local n _ => penv.get? n
  | _ => none

/-- Conservative IR-level extractor scanning all loads, stores, atomics, and barriers in `fn`.
Returns `(accesses, writeSpecs, barriers, unresolvedReasons)`.
Any memory instruction whose pointer cannot be resolved to an exact non-negative affine expression
on a known-size buffer is recorded in `unresolvedReasons` (preserving Zero-FP soundness). -/
def extractIrSafetySpecs (m : IR.Module) (fn : IR.Function)
    (bufSizes : List (Nat × Nat)) (maxIter : Nat) :
    List AffineAccess × List ThreadWriteSpec × List BarrierEpochSpec × List String := Id.run do
  let mut affEnv : Std.HashMap String SymAff := {}
  let mut ptrEnv : Std.HashMap String SymPtr := {}
  let mut tidVecNames : Std.HashSet String := {}
  let params := fn.params.toArray
  -- Seed parameters from kernel metadata when available, otherwise positional buffer params
  match m.kernels.find? (·.name == fn.name) with
  | some kinfo =>
    for ka in kinfo.args do
      let some p := params[ka.index]? | continue
      match ka.kind with
      | .builtin =>
        if varyingBuiltins.contains (ka.builtin.getD "") then
          match p.ty with
          | .int _ => affEnv := affEnv.insert p.name { tidCoeff := 1 }
          | .vec _ (.int _) => tidVecNames := tidVecNames.insert p.name
          | _ => pure ()
      | .buffer | .threadgroup =>
        let slot := ka.location.getD ka.index
        let as := ka.addressSpace.getD (match p.ty with | .ptr _ a => a | _ => 1)
        let sz? := match bufSizes.lookup slot with
          | some s => some s
          | none => ka.bufferSize
        if let some sz := sz? then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
      | _ => pure ()
  | none =>
    -- Fallback for standalone IR functions without `!air.kernel` metadata:
    -- `.ptr` params map to buffer slots 0, 1, ... and the first `.int` param named `tid`/`gid` is tid.
    let mut slot : Nat := 0
    for p in fn.params do
      match p.ty with
      | .ptr _ as =>
        if let some sz := bufSizes.lookup slot then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
        slot := slot + 1
      | .int _ =>
        if p.name == "tid" || p.name == "gid" || p.name.startsWith "tid" then
          affEnv := affEnv.insert p.name { tidCoeff := 1 }
      | .vec _ (.int _) =>
        if p.name == "tid" || p.name == "gid" || p.name.startsWith "tid" then
          tidVecNames := tidVecNames.insert p.name
      | _ => pure ()

  -- Seed simple induction-variable phis (`iterCoeff := 1`) with 0 initial value and +1 step
  let defs := buildDefMap fn
  for blk in fn.blocks do
    for ins in blk.instrs do
      let some r := ins.res | continue
      if let .phi incoming := ins.op then
        let hasZeroInit := incoming.any fun (v, _) => match v with | .int _ 0 => true | _ => false
        let stepOpt := incoming.findSome? fun (v, _) =>
          match v with
          | .local nxt _ =>
            match matchStepInstr? defs r nxt with
            | some (.ascending, d) => if d > 0 then some d.toNat else none
            | _ => none
          | _ => none
        if hasZeroInit then
          if let some d := stepOpt then
            affEnv := affEnv.insert r { const := 0, tidCoeff := 0, iterCoeff := d }

  let mut accesses : List AffineAccess := []
  let mut writes : List ThreadWriteSpec := []
  let mut barriers : List BarrierEpochSpec := []
  let mut unresolved : List String := []
  let mut curEpoch : Nat := 0

  for blk in fn.blocks do
    for ins in blk.instrs do
      match ins.op with
      | .extractelement (.local v _) (.int _ 0) =>
        if tidVecNames.contains v then
          if let some r := ins.res then
            affEnv := affEnv.insert r { tidCoeff := 1 }
      | .cast .zext v _ | .cast .sext v _ | .cast .trunc v _ =>
        if let some r := ins.res then
          if let some a := evalSymAff affEnv v then
            affEnv := affEnv.insert r a
      | .cast .bitcast v _ | .cast .addrspacecast v _ =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv v then
            ptrEnv := ptrEnv.insert r p
      | .bin .add a b =>
        if let some r := ins.res then
          if let (some ea, some eb) := (evalSymAff affEnv a, evalSymAff affEnv b) then
            affEnv := affEnv.insert r (ea.add eb)
      | .bin .mul a b =>
        if let some r := ins.res then
          match evalSymAff affEnv a, evalSymAff affEnv b with
          | some ea, some eb =>
            if ea.tidCoeff == 0 && ea.iterCoeff == 0 then
              affEnv := affEnv.insert r (eb.scale ea.const)
            else if eb.tidCoeff == 0 && eb.iterCoeff == 0 then
              affEnv := affEnv.insert r (ea.scale eb.const)
          | _, _ => pure ()
      | .bin .shl a (.int _ sh) =>
        if let some r := ins.res then
          if sh ≥ 0 && sh < 32 then
            if let some ea := evalSymAff affEnv a then
              affEnv := affEnv.insert r (ea.scale (2 ^ sh.toNat))
      | .gep srcTy base idxs =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv base then
            match idxs with
            | [idxVal] =>
              if let (some eb, some idxAff) := (tyByteSize? m srcTy, evalSymAff affEnv idxVal) then
                ptrEnv := ptrEnv.insert r { p with byteOff := p.byteOff.add (idxAff.scale eb) }
            | [.int _ 0, idxVal] =>
              match m.resolve srcTy with
              | .arr _ elemTy | .vec _ elemTy =>
                if let (some eb, some idxAff) := (tyByteSize? m elemTy, evalSymAff affEnv idxVal) then
                  ptrEnv := ptrEnv.insert r { p with byteOff := p.byteOff.add (idxAff.scale eb) }
              | _ => pure ()
            | _ => pure ()
      | .load ty ptr align =>
        match evalSymPtr ptrEnv ptr, tyByteSize? m ty with
        | some p, some eb =>
          let acc : AffineAccess :=
            { bufSlot := p.bufSlot
              base := p.byteOff.const
              strideTid := p.byteOff.tidCoeff
              strideIter := p.byteOff.iterCoeff
              offset := 0
              elemBytes := eb
              bufBytes := p.bufBytes
              isWrite := false
              alignBytes := align.getD 1 }
          accesses := accesses ++ [acc]
          let span := if maxIter == 0 then 0 else (maxIter - 1) * p.byteOff.iterCoeff + eb
          writes := writes ++ [{
            alloc := p.bufSlot
            addrSpace := p.addrSpace
            base := p.byteOff.const
            strideTid := p.byteOff.tidCoeff
            spanBytes := span
            isWrite := false
            epoch := curEpoch }]
        | _, _ =>
          unresolved := unresolved ++ [s!"line {ins.line}: unresolved load address or type size"]
      | .store v ptr align =>
        let vTy : Ty := match v with
          | .local _ t | .global _ t | .int t _ | .float t _ | .null t
          | .undef t | .poison t | .zero t | .agg t _ | .cexpr t _ => t
          | .md _ => .void
        match evalSymPtr ptrEnv ptr, tyByteSize? m vTy with
        | some p, some eb =>
          let acc : AffineAccess :=
            { bufSlot := p.bufSlot
              base := p.byteOff.const
              strideTid := p.byteOff.tidCoeff
              strideIter := p.byteOff.iterCoeff
              offset := 0
              elemBytes := eb
              bufBytes := p.bufBytes
              isWrite := true
              alignBytes := align.getD 1 }
          accesses := accesses ++ [acc]
          let span := if maxIter == 0 then 0 else (maxIter - 1) * p.byteOff.iterCoeff + eb
          writes := writes ++ [{
            alloc := p.bufSlot
            addrSpace := p.addrSpace
            base := p.byteOff.const
            strideTid := p.byteOff.tidCoeff
            spanBytes := span
            isWrite := true
            epoch := curEpoch }]
        | _, _ =>
          unresolved := unresolved ++ [s!"line {ins.line}: unresolved store address or value type size"]
      | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _ =>
        unresolved := unresolved ++ [s!"line {ins.line}: atomic memory operation requires atomic race proof"]
      | .call callee _ args _ =>
        if isBarrierName callee then
          let fl : Nat := match args with
            | .int _ c :: _ => if c ≥ 0 then c.toNat else 0
            | _ => 3
          barriers := barriers ++ [{ epoch := curEpoch, memFlags := fl }]
          curEpoch := curEpoch + 1
      | _ => pure ()
  return (accesses, writes, barriers, unresolved)

/-! ============================================================================
    PART 4 — COMBINED UNIVERSAL SAFETY CERTIFICATE, JSON CODEC & MODULE ANALYZER
    ============================================================================ -/

/-- Complete all-input, all-thread Universal Safety Certificate bundling bounds obligations,
DRF obligations, and loop ranking-measure termination obligations. -/
structure UniversalSafetyCert where
  kernel      : String
  gridDim     : Nat
  maxIter     : Nat
  accesses    : List AffineAccess
  diffBounds  : List DiffBoundOobCert := []
  writes      : List ThreadWriteSpec
  barriers    : List BarrierEpochSpec := []
  useEpochDrf : Bool := false
  loops       : List LoopMeasureCert
  deriving Repr, BEq, DecidableEq, Inhabited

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

/-- **Combined decidable Universal Safety Checker**. -/
def checkUniversalSafetyB (cert : UniversalSafetyCert) : Bool :=
  checkAllAffineBoundsB cert.gridDim cert.maxIter cert.accesses &&
  cert.diffBounds.all checkDiffBoundOobB &&
  (if cert.useEpochDrf then
     checkEpochDrfB cert.gridDim cert.writes cert.barriers
   else
     checkUniversalDrfB cert.gridDim cert.writes) &&
  cert.loops.all checkLoopTerminatesB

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

private def jGetField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

private def jGetNat (j : Json) (k : String) : Except String Nat := do
  let v ← jGetField j k
  v.getNat?

private def jGetNatD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getNat?

private def jGetInt (j : Json) (k : String) : Except String Int := do
  let v ← jGetField j k
  v.getInt?

private def jGetStr (j : Json) (k : String) : Except String String := do
  let v ← jGetField j k
  v.getStr?

private def jGetStrD (j : Json) (k : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getStr?

private def jGetBoolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getBool?

private def jGetArrD (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjVal? k with
  | .error _ => pure #[]
  | .ok .null => pure #[]
  | .ok v => v.getArr?

def AffineAccess.toJson (a : AffineAccess) : Json :=
  Json.mkObj
    [ ("bufSlot", .num a.bufSlot)
    , ("base", .num a.base)
    , ("strideTid", .num a.strideTid)
    , ("strideIter", .num a.strideIter)
    , ("offset", .num a.offset)
    , ("elemBytes", .num a.elemBytes)
    , ("bufBytes", .num a.bufBytes)
    , ("isWrite", .bool a.isWrite)
    , ("alignBytes", .num a.alignBytes) ]

def AffineAccess.ofJson? (j : Json) : Except String AffineAccess := do
  pure
    { bufSlot := ← jGetNatD j "bufSlot" 0
      base := ← jGetNatD j "base" 0
      strideTid := ← jGetNat j "strideTid"
      strideIter := ← jGetNatD j "strideIter" 0
      offset := ← jGetNatD j "offset" 0
      elemBytes := ← jGetNat j "elemBytes"
      bufBytes := ← jGetNat j "bufBytes"
      isWrite := ← jGetBoolD j "isWrite" false
      alignBytes := ← jGetNatD j "alignBytes" 1 }

def DiffConstraint.toJson (c : DiffConstraint) : Json :=
  Json.mkObj [("lhs", .num c.lhs), ("rhs", .num c.rhs), ("bound", .num c.bound)]

def DiffConstraint.ofJson? (j : Json) : Except String DiffConstraint := do
  pure { lhs := ← jGetNat j "lhs", rhs := ← jGetNat j "rhs", bound := ← jGetInt j "bound" }

def DiffBoundOobCert.toJson (c : DiffBoundOobCert) : Json :=
  Json.mkObj
    [ ("guardCs", .arr (c.guardCs.map DiffConstraint.toJson))
    , ("addrVar", .num c.addrVar)
    , ("boundVar", .num c.boundVar)
    , ("cycle", .arr (c.cycle.map fun (i : Nat) => Json.num i).toArray) ]

def DiffBoundOobCert.ofJson? (j : Json) : Except String DiffBoundOobCert := do
  let gArr ← jGetArrD j "guardCs"
  let gs ← gArr.mapM DiffConstraint.ofJson?
  let cycArr ← jGetArrD j "cycle"
  let cyc ← cycArr.toList.mapM Json.getNat?
  pure
    { guardCs := gs
      addrVar := ← jGetNat j "addrVar"
      boundVar := ← jGetNat j "boundVar"
      cycle := cyc }

def ThreadWriteSpec.toJson (w : ThreadWriteSpec) : Json :=
  Json.mkObj
    [ ("alloc", .num w.alloc)
    , ("addrSpace", .num w.addrSpace)
    , ("base", .num w.base)
    , ("strideTid", .num w.strideTid)
    , ("spanBytes", .num w.spanBytes)
    , ("isWrite", .bool w.isWrite)
    , ("epoch", .num w.epoch) ]

def ThreadWriteSpec.ofJson? (j : Json) : Except String ThreadWriteSpec := do
  pure
    { alloc := ← jGetNat j "alloc"
      addrSpace := ← jGetNatD j "addrSpace" 1
      base := ← jGetNatD j "base" 0
      strideTid := ← jGetNat j "strideTid"
      spanBytes := ← jGetNat j "spanBytes"
      isWrite := ← jGetBoolD j "isWrite" true
      epoch := ← jGetNatD j "epoch" 0 }

def BarrierEpochSpec.toJson (b : BarrierEpochSpec) : Json :=
  Json.mkObj [("epoch", .num b.epoch), ("memFlags", .num b.memFlags)]

def BarrierEpochSpec.ofJson? (j : Json) : Except String BarrierEpochSpec := do
  pure { epoch := ← jGetNat j "epoch", memFlags := ← jGetNat j "memFlags" }

def LoopDir.toJson : LoopDir → Json
  | .ascending => .str "ascending"
  | .descending => .str "descending"

def LoopDir.ofJson? : Json → Except String LoopDir
  | .str "ascending" => pure .ascending
  | .str "descending" => pure .descending
  | other => throw s!"expected LoopDir 'ascending' or 'descending', got {other}"

def LoopMeasureCert.toJson (c : LoopMeasureCert) : Json :=
  Json.mkObj
    [ ("loopName", .str c.loopName)
    , ("dir", c.dir.toJson)
    , ("initBound", .num c.initBound)
    , ("stepDelta", .num c.stepDelta)
    , ("exitBound", .num c.exitBound)
    , ("bitWidth", .num c.bitWidth) ]

def LoopMeasureCert.ofJson? (j : Json) : Except String LoopMeasureCert := do
  let dir ← match j.getObjVal? "dir" with
    | .error _ => pure LoopDir.ascending
    | .ok .null => pure LoopDir.ascending
    | .ok v => LoopDir.ofJson? v
  pure
    { loopName := ← jGetStrD j "loopName" ""
      dir := dir
      initBound := ← jGetInt j "initBound"
      stepDelta := ← jGetInt j "stepDelta"
      exitBound := ← jGetInt j "exitBound"
      bitWidth := ← jGetNatD j "bitWidth" 64 }

def UniversalSafetyCert.toJson (cert : UniversalSafetyCert) : Json :=
  Json.mkObj
    [ ("kernel", .str cert.kernel)
    , ("gridDim", .num cert.gridDim)
    , ("maxIter", .num cert.maxIter)
    , ("accesses", .arr (cert.accesses.map AffineAccess.toJson).toArray)
    , ("diffBounds", .arr (cert.diffBounds.map DiffBoundOobCert.toJson).toArray)
    , ("writes", .arr (cert.writes.map ThreadWriteSpec.toJson).toArray)
    , ("barriers", .arr (cert.barriers.map BarrierEpochSpec.toJson).toArray)
    , ("useEpochDrf", .bool cert.useEpochDrf)
    , ("loops", .arr (cert.loops.map LoopMeasureCert.toJson).toArray) ]

def UniversalSafetyCert.ofJson? (j : Json) : Except String UniversalSafetyCert := do
  let accArr ← jGetArrD j "accesses"
  let accs ← accArr.toList.mapM AffineAccess.ofJson?
  let dbArr ← jGetArrD j "diffBounds"
  let dbs ← dbArr.toList.mapM DiffBoundOobCert.ofJson?
  let wrArr ← jGetArrD j "writes"
  let wrs ← wrArr.toList.mapM ThreadWriteSpec.ofJson?
  let barArr ← jGetArrD j "barriers"
  let bars ← barArr.toList.mapM BarrierEpochSpec.ofJson?
  let lpArr ← jGetArrD j "loops"
  let lps ← lpArr.toList.mapM LoopMeasureCert.ofJson?
  pure
    { kernel := ← jGetStr j "kernel"
      gridDim := ← jGetNat j "gridDim"
      maxIter := ← jGetNatD j "maxIter" 1
      accesses := accs
      diffBounds := dbs
      writes := wrs
      barriers := bars
      useEpochDrf := ← jGetBoolD j "useEpochDrf" false
      loops := lps }

/-! ### End-to-End AIR Module Universal Safety Analyzer (`analyzeModuleUniversalSafety`) -/

/-- JSON-ready summary report produced by `analyzeModuleUniversalSafety` for `proveCheck --safety-all`. -/
structure UniversalSafetyReport where
  kernel            : String
  gridDim           : Nat
  maxIter           : Nat
  safe              : Bool
  oobProved         : Bool
  drfProved         : Bool
  terminationProved : Bool
  acyclicCfg        : Bool
  barrierLintLeads  : Nat
  accessCount       : Nat
  writeCount        : Nat
  loopCount         : Nat
  unresolvedReasons : List String
  cert              : Option UniversalSafetyCert
  deriving Repr, BEq

def UniversalSafetyReport.toJson (r : UniversalSafetyReport) : Json :=
  Json.mkObj
    [ ("kernel", .str r.kernel)
    , ("gridDim", .num r.gridDim)
    , ("maxIter", .num r.maxIter)
    , ("safe", .bool r.safe)
    , ("oobProved", .bool r.oobProved)
    , ("drfProved", .bool r.drfProved)
    , ("terminationProved", .bool r.terminationProved)
    , ("acyclicCfg", .bool r.acyclicCfg)
    , ("barrierLintLeads", .num r.barrierLintLeads)
    , ("accessCount", .num r.accessCount)
    , ("writeCount", .num r.writeCount)
    , ("loopCount", .num r.loopCount)
    , ("unresolvedReasons", .arr (r.unresolvedReasons.map Json.str).toArray)
    , ("cert", match r.cert with | some c => c.toJson | none => .null) ]

/-- Build a `UniversalSafetyReport` from a pre-validated certificate and pillar flags. -/
def mkSafetyReport (kernel : String) (gridDim maxIter : Nat)
    (oobOk drfOk termOk acyclic : Bool) (lintCount : Nat)
    (unresolvedReasons : List String) (cert : UniversalSafetyCert) :
    UniversalSafetyReport :=
  let isSafe := oobOk && drfOk && termOk && checkUniversalSafetyB cert
  { kernel := kernel
    gridDim := gridDim
    maxIter := maxIter
    safe := isSafe
    oobProved := oobOk
    drfProved := drfOk
    terminationProved := termOk
    acyclicCfg := acyclic
    barrierLintLeads := lintCount
    accessCount := cert.accesses.length
    writeCount := cert.writes.length
    loopCount := cert.loops.length
    unresolvedReasons := unresolvedReasons
    cert := if isSafe then some cert else none }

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

/-- Analyze a compiled AIR `IR.Module` kernel for all-input, all-thread universal safety
(OOB-freedom + DRF + Termination). Every `safe = true` verdict is backed by an explicit
`UniversalSafetyCert` verified by `checkUniversalSafetyB`. -/
def analyzeModuleUniversalSafety (m : IR.Module) (kernel : String) (gridDim : Nat)
    (bufSizes : List (Nat × Nat)) : UniversalSafetyReport :=
  match m.function? kernel with
  | none =>
    { kernel := kernel
      gridDim := gridDim
      maxIter := 0
      safe := false
      oobProved := false
      drfProved := false
      terminationProved := false
      acyclicCfg := false
      barrierLintLeads := 0
      accessCount := 0
      writeCount := 0
      loopCount := 0
      unresolvedReasons := [s!"kernel '{kernel}' not found in module"]
      cert := none }
  | some fn =>
    if fn.blocks.isEmpty then
      { kernel := kernel
        gridDim := gridDim
        maxIter := 0
        safe := false
        oobProved := false
        drfProved := false
        terminationProved := false
        acyclicCfg := false
        barrierLintLeads := 0
        accessCount := 0
        writeCount := 0
        loopCount := 0
        unresolvedReasons := [s!"kernel '{kernel}' has no body (declaration)"]
        cert := none }
    else
      let acyclic := isAcyclicFuncB fn
      let loopOpt := extractFuncLoopMeasures fn
      let loops := loopOpt.getD []
      let termOk := loopOpt.isSome && loops.all checkLoopTerminatesB
      let maxIter : Nat :=
        if loops.isEmpty then 1
        else loops.foldl (fun acc l => max acc l.maxSteps) 1
      let (accesses, writes, barriers, unresolvedAccesses) :=
        extractIrSafetySpecs m fn bufSizes maxIter
      let lintCount := (AIRLean.Verdict.BarrierLint.leads m kernel).length
      let singleTg : Bool :=
        match m.kernels.find? (·.name == kernel) with
        | some ki =>
          match ki.maxWorkGroupSize with
          | some wg => decide (gridDim ≤ wg)
          | none => false
        | none => false
      let directDrfOk := checkUniversalDrfB gridDim writes
      let useEpoch := !directDrfOk && singleTg && !barriers.isEmpty && (lintCount == 0) &&
        checkEpochDrfB gridDim writes barriers
      let cert : UniversalSafetyCert :=
        { kernel := kernel
          gridDim := gridDim
          maxIter := maxIter
          accesses := accesses
          diffBounds := []
          writes := writes
          barriers := barriers
          useEpochDrf := useEpoch
          loops := loops }
      let oobOk := unresolvedAccesses.isEmpty && checkAllAffineBoundsB gridDim maxIter accesses
      let drfOk := unresolvedAccesses.isEmpty && (directDrfOk || useEpoch)
      let loopReasons := if termOk then [] else ["unresolved CFG cycle without certified ranking measure"]
      let oobReasons := if oobOk || !unresolvedAccesses.isEmpty then [] else ["affine bounds check failed (potential OOB)"]
      let drfReasons := if drfOk || !unresolvedAccesses.isEmpty then [] else ["DRF check failed (potential overlapping cross-thread access)"]
      let allReasons := unresolvedAccesses ++ loopReasons ++ oobReasons ++ drfReasons
      mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount allReasons cert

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
