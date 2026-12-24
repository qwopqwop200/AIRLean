import AIRLean.Model.Epoch
import AIRLean.Model.Phases
import AIRLean.Prove.Run

/-!
# Formally proved redundant-barrier analysis (`RedundantBarrier`)

A threadgroup barrier between two consecutive barrier intervals `(e1, e2)` is *redundant*
(advisory performance fact, never a correctness bug) when merging the two intervals into a
single barrier-free epoch preserves data-race freedom across all threads: no byte written by
thread `i` in `e1[i] ∪ e2[i]` is read, written, or covered by a dynamic read region of any
distinct thread `j` in `e1[j] ∪ e2[j]` (including cross-barrier RAW, WAR, and WAW dependences).

## Concrete decidable checker
* `ThreadFp` — per-thread concrete byte `reads`, `writes`, and dynamic read `regions : List (Nat × Nat)`.
* `IntervalFp` — per-thread footprint array for one barrier interval.
* `mergeThreadFp`, `mergeIntervalFp` — per-thread union across two consecutive intervals.
* `pairDisjointB` — symmetric cross-thread disjointness (no W-R, R-W, W-W, or write-vs-region conflict).
* `intervalRaceFreeB` — checks `pairDisjointB` for every pair `i < j < e.size`.
* `barrierRedundantB` — `e1.size == e2.size && intervalRaceFreeB (mergeIntervalFp e1 e2)`.

## Symbolic DAG obligation builder
* `mergeTSum` — unions `reads`/`wset`/`writes`/`regions`/`obls` and ORs per-byte symbolic guards
  `rcond`/`wcond` across two consecutive `TSum` intervals.
* `barrierRedundantObls` — merges per-thread `TSum`s and delegates to `Prove.raceCheck` (`Run.lean`)
  so SAT/LRAT validity proves the merged interval has zero cross-thread races under every input.

## Headline soundness theorems
* `pairDisjointB_sound` — `pairDisjointB a b = true` implies zero W-R, R-W, W-W, and write-vs-region
  conflicts between `a` and `b`.
* `barrierRedundantB_sound` — `barrierRedundantB e1 e2 = true` implies every distinct pair of threads
  `i ≠ j < e1.size` has zero conflicts across the merged interval `e1[i] ∪ e2[i]` vs `e1[j] ∪ e2[j]`.
* `barrierRedundant_preserves_epoch_raceFree` — bridges `barrierRedundantB e1 e2 = true` directly into
  `AIRLean.Epoch.DRF` (`Model/Epoch.lean`), yielding schedule independence of the barrier-free merged
  epoch (`barrierRedundant_preserves_epoch_final_unique`) and `Phases.RaceFree`
  (`barrierRedundant_preserves_phases_raceFree`).
-/

namespace AIRLean.Prove.RedundantBarrier
open AIRLean.Sem
open AIRLean.Sem.Group (Loc)
open AIRLean.Symb (Arg)
open AIRLean.Prove (DM Dag TSum mergeCondMap raceCheck)
open AIRLean.Epoch
open AIRLean.Phases

/-! ## Concrete interval footprints and decidable checker -/

/-- Per-thread concrete memory footprint within one barrier interval: byte-exact `reads` and
`writes`, plus allocations `(space, alloc)` accessed via dynamic/non-constant read offsets
(`regions`) or dynamic/non-constant write offsets (`writeRegions`, failing closed on any cross-thread
read, write, or region overlap in that allocation). -/
structure ThreadFp where
  reads : List Group.Loc := []
  writes : List Group.Loc := []
  regions : List (Nat × Nat) := []
  writeRegions : List (Nat × Nat) := []
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Per-thread footprints for all threads in one barrier interval. -/
abbrev IntervalFp := Array ThreadFp

/-- Merge one thread's footprints across two consecutive barrier intervals. -/
def mergeThreadFp (a b : ThreadFp) : ThreadFp :=
  { reads := a.reads ++ b.reads
    writes := a.writes ++ b.writes
    regions := a.regions ++ b.regions
    writeRegions := a.writeRegions ++ b.writeRegions }

/-- Merge two consecutive barrier intervals pointwise per thread. -/
def mergeIntervalFp (e1 e2 : IntervalFp) : IntervalFp :=
  Array.ofFn fun (i : Fin (min e1.size e2.size)) =>
    mergeThreadFp
      (e1[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
      (e2[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))

@[simp] theorem mergeIntervalFp_size (e1 e2 : IntervalFp) :
    (mergeIntervalFp e1 e2).size = min e1.size e2.size := by
  simp [mergeIntervalFp]

@[simp] theorem mergeIntervalFp_getElem (e1 e2 : IntervalFp) (i : Nat)
    (hi : i < (mergeIntervalFp e1 e2).size) :
    (mergeIntervalFp e1 e2)[i] =
      mergeThreadFp
        (e1[i]'(Nat.lt_of_lt_of_le (by simpa using hi) (Nat.min_le_left _ _)))
        (e2[i]'(Nat.lt_of_lt_of_le (by simpa using hi) (Nat.min_le_right _ _))) := by
  simp [mergeIntervalFp]

/-- One-sided conflict check: no byte written by `a` (directly in `a.writes` or dynamically in
`a.writeRegions`) is read, written, or covered by a dynamic read/write region of `b`. -/
def writesDisjointFromB (a b : ThreadFp) : Bool :=
  (a.writes.all fun w =>
    !(b.reads.any fun r => r == w) &&
    !(b.writes.any fun w2 => w2 == w) &&
    !(b.regions.any fun (sp, al) => sp == w.space && al == w.alloc) &&
    !(b.writeRegions.any fun (sp, al) => sp == w.space && al == w.alloc)) &&
  (a.writeRegions.all fun (sp, al) =>
    !(b.reads.any fun r => r.space == sp && r.alloc == al) &&
    !(b.writes.any fun w2 => w2.space == sp && w2.alloc == al) &&
    !(b.regions.any fun (sp2, al2) => sp2 == sp && al2 == al) &&
    !(b.writeRegions.any fun (sp2, al2) => sp2 == sp && al2 == al))

/-- Symmetric cross-thread disjointness check: no byte written by `a` (exact or dynamic
`writeRegions`) appears in `b.reads`, `b.writes`, `b.regions`, or `b.writeRegions`, and
symmetrically for `b` against `a`. -/
def pairDisjointB (a b : ThreadFp) : Bool :=
  writesDisjointFromB a b && writesDisjointFromB b a

/-- Every ordered pair of distinct threads `i < j < e.size` in interval `e` satisfies
`pairDisjointB e[i] e[j]`. -/
def intervalRaceFreeB (e : IntervalFp) : Bool :=
  (List.range e.size).all fun i =>
    (List.range (e.size - (i + 1))).all fun d =>
      let j := i + 1 + d
      if h : i < e.size ∧ j < e.size then
        pairDisjointB (e[i]'h.1) (e[j]'h.2)
      else
        true

/-- A barrier separating consecutive intervals `(e1, e2)` is redundant when both intervals have
the same thread count and their pointwise merged interval is race-free. -/
def barrierRedundantB (e1 e2 : IntervalFp) : Bool :=
  e1.size == e2.size && intervalRaceFreeB (mergeIntervalFp e1 e2)

/-- Filter a `ThreadFp` to accesses belonging to address spaces satisfying `inSpace`. -/
def ThreadFp.filterSpace (inSpace : Nat → Bool) (fp : ThreadFp) : ThreadFp :=
  { reads := fp.reads.filter fun l => inSpace l.space
    writes := fp.writes.filter fun l => inSpace l.space
    regions := fp.regions.filter fun p => inSpace p.1
    writeRegions := fp.writeRegions.filter fun p => inSpace p.1 }

/-- Filter an `IntervalFp` to accesses belonging to address spaces satisfying `inSpace`. -/
def IntervalFp.filterSpace (inSpace : Nat → Bool) (e : IntervalFp) : IntervalFp :=
  e.map (ThreadFp.filterSpace inSpace)

/-- Standard Metal `mem_flags` to AIR address-space predicate:
bit 0 (`mem_device = 1`) selects address space 1; bit 1 (`mem_threadgroup = 2`) selects address space 3. -/
def memFlagsMatchSpace (memFlags space : Nat) : Bool :=
  (space == 1 && (memFlags &&& 1) != 0) || (space == 3 && (memFlags &&& 2) != 0)

/-- Per-address-space redundant-barrier check: checks whether merging `(e1, e2)` is conflict-free
on all address spaces matching `inSpace` (e.g., `memFlagsMatchSpace 2` for `mem_threadgroup`,
`memFlagsMatchSpace 1` for `mem_device`, or `fun _ => true` for all spaces). -/
def barrierRedundantForSpaceB (inSpace : Nat → Bool) (e1 e2 : IntervalFp) : Bool :=
  barrierRedundantB (e1.filterSpace inSpace) (e2.filterSpace inSpace)

/-! ## Symbolic `Dag` obligation builder -/

/-- Merge one thread's symbolic summaries across two consecutive barrier intervals:
unions `reads`, `wset`, `writes`, `regions`, and `obls`, and ORs per-byte symbolic guards
`rcond` and `wcond`. -/
def mergeTSum (a b : TSum) : DM TSum := do
  let reads := b.reads.fold (·.insert ·) a.reads
  let wset := b.wset.fold (·.insert ·) a.wset
  let wcond ← mergeCondMap b.wset.toList b.wcond a.wcond
  let rcond ← mergeCondMap b.reads.toList b.rcond a.rcond
  pure { b with
    writes := a.writes ++ b.writes
    reads, wset, wcond, rcond
    regions := a.regions ++ b.regions
    obls := a.obls ++ b.obls }

/-- Build symbolic `Dag` non-overlap obligations proving that the barrier separating two
consecutive intervals `(ts1, ts2)` is redundant. Merges each thread's symbolic summary
(`reads`/`wset`/`regions` unioned, `rcond`/`wcond` OR-ed) and delegates directly to
`Prove.raceCheck` (`Run.lean`). Fails closed (throws) on thread-count mismatch or any
unconditional cross-thread conflict in the merged interval. -/
def barrierRedundantObls (ts1 ts2 : Array TSum) : DM (Array (Arg × String)) := do
  if ts1.size != ts2.size then
    throw s!"redundant-barrier check: interval thread count mismatch ({ts1.size} vs {ts2.size})"
  let merged ← (List.range ts1.size).foldlM (fun acc i => do
    let m ← mergeTSum ts1[i]! ts2[i]!
    pure (acc.push m)) #[]
  raceCheck merged

/-! ## Soundness specifications and proofs -/

/-- Two thread footprints `a` and `b` have no W-R (including dynamic read/write regions), R-W, or
W-W conflict on any byte `l`. -/
def PairConflictFree (a b : ThreadFp) : Prop :=
  (∀ l, (l ∈ a.writes ∨ (l.space, l.alloc) ∈ a.writeRegions) →
    l ∉ b.reads ∧ l ∉ b.writes ∧ (l.space, l.alloc) ∉ b.regions ∧ (l.space, l.alloc) ∉ b.writeRegions) ∧
  (∀ l, (l ∈ b.writes ∨ (l.space, l.alloc) ∈ b.writeRegions) →
    l ∉ a.reads ∧ l ∉ a.writes ∧ (l.space, l.alloc) ∉ a.regions ∧ (l.space, l.alloc) ∉ a.writeRegions)

/-- Per-thread read/write predicates `(R, W)` are conservatively bounded by `IntervalFp` `e`:
every byte read by thread `i` is either in `e[i].reads` or its `(space, alloc)` is in
`e[i].regions`, and every byte written by thread `i` is either in `e[i].writes` or its
`(space, alloc)` is in `e[i].writeRegions`. -/
def IntervalBounded (e : IntervalFp) (R W : Nat → Group.Loc → Prop) : Prop :=
  ∀ i (hi : i < e.size) (l : Group.Loc),
    (R i l → l ∈ e[i].reads ∨ (l.space, l.alloc) ∈ e[i].regions) ∧
    (W i l → l ∈ e[i].writes ∨ (l.space, l.alloc) ∈ e[i].writeRegions)

theorem writesDisjointFromB_sound {a b : ThreadFp} (h : writesDisjointFromB a b = true) :
    ∀ l, (l ∈ a.writes ∨ (l.space, l.alloc) ∈ a.writeRegions) →
      l ∉ b.reads ∧ l ∉ b.writes ∧ (l.space, l.alloc) ∉ b.regions ∧ (l.space, l.alloc) ∉ b.writeRegions := by
  intro l hl
  unfold writesDisjointFromB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hwAll, hwrAll⟩ := h
  rcases hl with hl | hl
  · rw [List.all_eq_true] at hwAll
    have h1 := hwAll l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
    obtain ⟨⟨⟨hr, hw⟩, hreg⟩, hwreg⟩ := h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hmem; exact hr l hmem rfl
    · intro hmem; exact hw l hmem rfl
    · intro hmem; have hneq := hreg (l.space, l.alloc) hmem; simp at hneq
    · intro hmem; have hneq := hwreg (l.space, l.alloc) hmem; simp at hneq
  · rw [List.all_eq_true] at hwrAll
    have h1 := hwrAll (l.space, l.alloc) hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
    obtain ⟨⟨⟨hr, hw⟩, hreg⟩, hwreg⟩ := h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hmem; have hneq := hr l hmem; simp at hneq
    · intro hmem; have hneq := hw l hmem; simp at hneq
    · intro hmem; have hneq := hreg (l.space, l.alloc) hmem; simp at hneq
    · intro hmem; have hneq := hwreg (l.space, l.alloc) hmem; simp at hneq

theorem pairDisjointB_symm {a b : ThreadFp} (h : pairDisjointB a b = true) :
    pairDisjointB b a = true := by
  unfold pairDisjointB at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

/-- **Headline Theorem 1 (`pairDisjointB_sound`).** If `pairDisjointB a b = true`, then no byte
written by `a` is read, written, or covered by a dynamic read region of `b`, and symmetrically
no byte written by `b` is read, written, or covered by a dynamic read region of `a`. -/
theorem pairDisjointB_sound {a b : ThreadFp} (h : pairDisjointB a b = true) :
    PairConflictFree a b := by
  unfold pairDisjointB at h
  rw [Bool.and_eq_true] at h
  exact ⟨writesDisjointFromB_sound h.1, writesDisjointFromB_sound h.2⟩

theorem intervalRaceFreeB_sound {e : IntervalFp} (h : intervalRaceFreeB e = true)
    {i j : Nat} (hi : i < e.size) (hj : j < e.size) (hne : i ≠ j) :
    pairDisjointB e[i] e[j] = true := by
  have hlt : ∀ {u v : Nat} (hu : u < e.size) (hv : v < e.size), u < v →
      pairDisjointB e[u] e[v] = true := by
    intro u v hu hv huv
    unfold intervalRaceFreeB at h
    rw [List.all_eq_true] at h
    have hu' := h u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at hu'
    have hd : v - (u + 1) < e.size - (u + 1) := by omega
    have hpair := hu' (v - (u + 1)) (List.mem_range.mpr hd)
    have hidx : u + 1 + (v - (u + 1)) = v := by omega
    simp only [hidx, hu, hv, and_self, dite_true] at hpair
    exact hpair
  rcases Nat.lt_or_gt_of_ne hne with h1 | h2
  · exact hlt hi hj h1
  · exact pairDisjointB_symm (hlt hj hi h2)

theorem barrierRedundantB_size {e1 e2 : IntervalFp} (h : barrierRedundantB e1 e2 = true) :
    e1.size = e2.size := by
  unfold barrierRedundantB at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- **Headline Theorem 2 (`barrierRedundantB_sound`).** If `barrierRedundantB e1 e2 = true`, then
for every distinct pair of threads `i ≠ j < e1.size`, the merged footprints
`mergeThreadFp e1[i] e2[i]` and `mergeThreadFp e1[j] e2[j]` have zero W-R, R-W, W-W, or
write-vs-region conflicts (including across the removed barrier). -/
theorem barrierRedundantB_sound {e1 e2 : IntervalFp} (h : barrierRedundantB e1 e2 = true)
    {i j : Nat} (hi : i < e1.size) (hj : j < e1.size) (hne : i ≠ j) :
    PairConflictFree
      (mergeThreadFp e1[i] (e2[i]'(barrierRedundantB_size h ▸ hi)))
      (mergeThreadFp e1[j] (e2[j]'(barrierRedundantB_size h ▸ hj))) := by
  have hsz : e1.size = e2.size := barrierRedundantB_size h
  unfold barrierRedundantB at h
  rw [Bool.and_eq_true] at h
  have hrf : intervalRaceFreeB (mergeIntervalFp e1 e2) = true := h.2
  have him : i < (mergeIntervalFp e1 e2).size := by
    rw [mergeIntervalFp_size]; omega
  have hjm : j < (mergeIntervalFp e1 e2).size := by
    rw [mergeIntervalFp_size]; omega
  have hp := intervalRaceFreeB_sound hrf him hjm hne
  have hcf := pairDisjointB_sound hp
  simpa [mergeIntervalFp_getElem] using hcf

/-- **Headline Theorem 3 (`barrierRedundant_preserves_epoch_raceFree`).**
Bridges `barrierRedundantB` directly into `AIRLean.Epoch.DRF` (`Model/Epoch.lean`):
if per-thread read/write predicates `(R1, W1)` and `(R2, W2)` are bounded by `(e1, e2)`,
the merged barrier-free epoch's solo `Epoch.Reads`/`Epoch.Writes` are covered by `(R1 ∨ R2, W1 ∨ W2)`,
and `barrierRedundantB e1 e2 = true`, then the merged execution satisfies `Epoch.DRF`. -/
theorem barrierRedundant_preserves_epoch_raceFree
    {σ V : Type} (step : σ → Epoch.Act σ Group.Loc V)
    (ids : List Nat) (init : Nat → σ) (m0 : Group.Loc → V)
    {e1 e2 : IntervalFp} {R1 W1 R2 W2 : Nat → Group.Loc → Prop}
    (hids : ∀ i ∈ ids, i < e1.size)
    (hb1 : IntervalBounded e1 R1 W1)
    (hb2 : IntervalBounded e2 R2 W2)
    (hMergeR : ∀ i ∈ ids, ∀ l, Epoch.Reads step (init i, m0) l → R1 i l ∨ R2 i l)
    (hMergeW : ∀ i ∈ ids, ∀ l, Epoch.Writes step (init i, m0) l → W1 i l ∨ W2 i l)
    (hred : barrierRedundantB e1 e2 = true) :
    Epoch.DRF step ids init m0 := by
  intro i hi j hj hne l hwi
  have hi1 : i < e1.size := hids i hi
  have hj1 : j < e1.size := hids j hj
  have hsz : e1.size = e2.size := barrierRedundantB_size hred
  have hi2 : i < e2.size := hsz ▸ hi1
  have hj2 : j < e2.size := hsz ▸ hj1
  have hcf := barrierRedundantB_sound hred hi1 hj1 hne
  have hwiM : l ∈ (mergeThreadFp e1[i] (e2[i]'hi2)).writes ∨
      (l.space, l.alloc) ∈ (mergeThreadFp e1[i] (e2[i]'hi2)).writeRegions := by
    simp only [mergeThreadFp, List.mem_append]
    rcases hMergeW i hi l hwi with hw1 | hw2
    · rcases (hb1 i hi1 l).2 hw1 with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases (hb2 i hi2 l).2 hw2 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  obtain ⟨hnr, hnw, hnreg, hnwreg⟩ := hcf.1 l hwiM
  simp only [mergeThreadFp, List.mem_append, not_or] at hnr hnw hnreg hnwreg
  refine ⟨?_, ?_⟩
  · intro hrj
    rcases hMergeR j hj l hrj with hr1 | hr2
    · rcases (hb1 j hj1 l).1 hr1 with h | h
      · exact hnr.1 h
      · exact hnreg.1 h
    · rcases (hb2 j hj2 l).1 hr2 with h | h
      · exact hnr.2 h
      · exact hnreg.2 h
  · intro hwj
    rcases hMergeW j hj l hwj with hw1 | hw2
    · rcases (hb1 j hj1 l).2 hw1 with h | h
      · exact hnw.1 h
      · exact hnwreg.1 h
    · rcases (hb2 j hj2 l).2 hw2 with h | h
      · exact hnw.2 h
      · exact hnwreg.2 h

/-- **Corollary (schedule independence of the barrier-free merged epoch).**
Combines `barrierRedundant_preserves_epoch_raceFree` with `Epoch.final_unique`:
when a barrier is proved redundant by `barrierRedundantB`, any two complete interleavings of
the merged barrier-free epoch end in the exact same thread states and shared memory. -/
theorem barrierRedundant_preserves_epoch_final_unique
    {σ V : Type} (step : σ → Epoch.Act σ Group.Loc V)
    (ids : List Nat) (init : Nat → σ) (m0 : Group.Loc → V)
    {e1 e2 : IntervalFp} {R1 W1 R2 W2 : Nat → Group.Loc → Prop}
    (hids : ∀ i ∈ ids, i < e1.size)
    (hb1 : IntervalBounded e1 R1 W1)
    (hb2 : IntervalBounded e2 R2 W2)
    (hMergeR : ∀ i ∈ ids, ∀ l, Epoch.Reads step (init i, m0) l → R1 i l ∨ R2 i l)
    (hMergeW : ∀ i ∈ ids, ∀ l, Epoch.Writes step (init i, m0) l → W1 i l ∨ W2 i l)
    (hred : barrierRedundantB e1 e2 = true)
    {c d : Epoch.Config σ Group.Loc V Nat}
    (hc : Epoch.Reach step ids (init, m0) c) (hcd : Epoch.Done step ids c)
    (hd : Epoch.Reach step ids (init, m0) d) (hdd : Epoch.Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 :=
  Epoch.final_unique step ids init m0
    (barrierRedundant_preserves_epoch_raceFree step ids init m0 hids hb1 hb2 hMergeR hMergeW hred)
    hc hcd hd hdd

/-- **Bridge into `Model/Phases.lean`.** Analogous lifting for phased kernels with collectives:
when the merged interval's recorded `Phases.HReads`/`Phases.HWrites` are covered by `(R1 ∨ R2, W1 ∨ W2)`
bounded by `(e1, e2)` and `barrierRedundantB e1 e2 = true`, the merged history satisfies
`Phases.RaceFree`. -/
theorem barrierRedundant_preserves_phases_raceFree
    {σ V T C R G : Type} [DecidableEq G]
    (K : Phases.Kernel σ Group.Loc V Nat T C R G)
    (S0 : Nat → σ) (m0 : Group.Loc → V) (H : Nat → List (Phases.Ev V T C Nat))
    {e1 e2 : IntervalFp} {R1 W1 R2 W2 : Nat → Group.Loc → Prop}
    (hids : ∀ i ∈ K.ids, i < e1.size)
    (hb1 : IntervalBounded e1 R1 W1)
    (hb2 : IntervalBounded e2 R2 W2)
    (hMergeR : ∀ i ∈ K.ids, ∀ l, Phases.HReads K S0 m0 i (H i) l → R1 i l ∨ R2 i l)
    (hMergeW : ∀ i ∈ K.ids, ∀ l, Phases.HWrites K S0 m0 i (H i) l → W1 i l ∨ W2 i l)
    (hred : barrierRedundantB e1 e2 = true) :
    Phases.RaceFree K S0 m0 H := by
  intro i hi j hj hne l hwi
  have hi1 : i < e1.size := hids i hi
  have hj1 : j < e1.size := hids j hj
  have hsz : e1.size = e2.size := barrierRedundantB_size hred
  have hi2 : i < e2.size := hsz ▸ hi1
  have hj2 : j < e2.size := hsz ▸ hj1
  have hcf := barrierRedundantB_sound hred hi1 hj1 hne
  have hwiM : l ∈ (mergeThreadFp e1[i] (e2[i]'hi2)).writes ∨
      (l.space, l.alloc) ∈ (mergeThreadFp e1[i] (e2[i]'hi2)).writeRegions := by
    simp only [mergeThreadFp, List.mem_append]
    rcases hMergeW i hi l hwi with hw1 | hw2
    · rcases (hb1 i hi1 l).2 hw1 with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases (hb2 i hi2 l).2 hw2 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  obtain ⟨hnr, hnw, hnreg, hnwreg⟩ := hcf.1 l hwiM
  simp only [mergeThreadFp, List.mem_append, not_or] at hnr hnw hnreg hnwreg
  refine ⟨?_, ?_⟩
  · intro hrj
    rcases hMergeR j hj l hrj with hr1 | hr2
    · rcases (hb1 j hj1 l).1 hr1 with h | h
      · exact hnr.1 h
      · exact hnreg.1 h
    · rcases (hb2 j hj2 l).1 hr2 with h | h
      · exact hnr.2 h
      · exact hnreg.2 h
  · intro hwj
    rcases hMergeW j hj l hwj with hw1 | hw2
    · rcases (hb1 j hj1 l).2 hw1 with h | h
      · exact hnw.1 h
      · exact hnwreg.1 h
    · rcases (hb2 j hj2 l).2 hw2 with h | h
      · exact hnw.2 h
      · exact hnwreg.2 h

theorem barrierRedundantForSpaceB_size {inSpace : Nat → Bool} {e1 e2 : IntervalFp}
    (h : barrierRedundantForSpaceB inSpace e1 e2 = true) : e1.size = e2.size := by
  have hs := barrierRedundantB_size h
  simpa [IntervalFp.filterSpace] using hs

private theorem filterSpace_getElem (inSpace : Nat → Bool) (e : IntervalFp) (i : Nat)
    (hi : i < (e.filterSpace inSpace).size) :
    (e.filterSpace inSpace)[i] = (e[i]'(by simpa [IntervalFp.filterSpace] using hi)).filterSpace inSpace := by
  unfold IntervalFp.filterSpace
  exact Array.getElem_map ..

/-- **Per-address-space soundness (`barrierRedundantForSpaceB_sound`)**: when
`barrierRedundantForSpaceB inSpace e1 e2 = true`, no distinct pair of threads `i ≠ j` has any
read/write/region/writeRegion conflict on any location `l` whose address space satisfies `inSpace`. -/
theorem barrierRedundantForSpaceB_sound {inSpace : Nat → Bool} {e1 e2 : IntervalFp}
    (h : barrierRedundantForSpaceB inSpace e1 e2 = true)
    {i j : Nat} (hi : i < e1.size) (hj : j < e1.size) (hne : i ≠ j)
    {l : Group.Loc} (hsp : inSpace l.space = true) :
    (l ∈ (mergeThreadFp e1[i] (e2[i]'(barrierRedundantForSpaceB_size h ▸ hi))).writes ∨
      (l.space, l.alloc) ∈ (mergeThreadFp e1[i] (e2[i]'(barrierRedundantForSpaceB_size h ▸ hi))).writeRegions) →
    l ∉ (mergeThreadFp e1[j] (e2[j]'(barrierRedundantForSpaceB_size h ▸ hj))).reads ∧
    l ∉ (mergeThreadFp e1[j] (e2[j]'(barrierRedundantForSpaceB_size h ▸ hj))).writes ∧
    (l.space, l.alloc) ∉ (mergeThreadFp e1[j] (e2[j]'(barrierRedundantForSpaceB_size h ▸ hj))).regions ∧
    (l.space, l.alloc) ∉ (mergeThreadFp e1[j] (e2[j]'(barrierRedundantForSpaceB_size h ▸ hj))).writeRegions := by
  have hi' : i < (e1.filterSpace inSpace).size := by simpa [IntervalFp.filterSpace] using hi
  have hj' : j < (e1.filterSpace inSpace).size := by simpa [IntervalFp.filterSpace] using hj
  have hcf := barrierRedundantB_sound h hi' hj' hne
  intro hw
  have hwF : l ∈ (mergeThreadFp (e1.filterSpace inSpace)[i]
        ((e2.filterSpace inSpace)[i]'(barrierRedundantB_size h ▸ hi'))).writes ∨
      (l.space, l.alloc) ∈ (mergeThreadFp (e1.filterSpace inSpace)[i]
        ((e2.filterSpace inSpace)[i]'(barrierRedundantB_size h ▸ hi'))).writeRegions := by
    rw [filterSpace_getElem, filterSpace_getElem]
    simp only [mergeThreadFp, ThreadFp.filterSpace, List.mem_append, List.mem_filter]
    simp only [mergeThreadFp, List.mem_append] at hw
    rcases hw with (h1 | h2) | (h1 | h2)
    · exact Or.inl (Or.inl ⟨h1, hsp⟩)
    · exact Or.inl (Or.inr ⟨h2, hsp⟩)
    · exact Or.inr (Or.inl ⟨h1, hsp⟩)
    · exact Or.inr (Or.inr ⟨h2, hsp⟩)
  obtain ⟨hnr, hnw, hnreg, hnwreg⟩ := hcf.1 l hwF
  rw [filterSpace_getElem, filterSpace_getElem] at hnr hnw hnreg hnwreg
  simp only [mergeThreadFp, ThreadFp.filterSpace, List.mem_append, List.mem_filter, not_or] at hnr hnw hnreg hnwreg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem; simp only [mergeThreadFp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnr.1 ⟨h1, hsp⟩
    · exact hnr.2 ⟨h2, hsp⟩
  · intro hmem; simp only [mergeThreadFp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnw.1 ⟨h1, hsp⟩
    · exact hnw.2 ⟨h2, hsp⟩
  · intro hmem; simp only [mergeThreadFp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnreg.1 ⟨h1, hsp⟩
    · exact hnreg.2 ⟨h2, hsp⟩
  · intro hmem; simp only [mergeThreadFp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnwreg.1 ⟨h1, hsp⟩
    · exact hnwreg.2 ⟨h2, hsp⟩

private theorem list_filter_true {α : Type} : ∀ (xs : List α), xs.filter (fun _ => true) = xs
  | [] => rfl
  | x :: xs => by simp [list_filter_true xs]

theorem barrierRedundantForSpaceB_all (e1 e2 : IntervalFp) :
    barrierRedundantForSpaceB (fun _ => true) e1 e2 = barrierRedundantB e1 e2 := by
  have hf : ∀ e : IntervalFp, e.filterSpace (fun _ => true) = e := by
    intro e
    unfold IntervalFp.filterSpace
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map, ThreadFp.filterSpace, list_filter_true]
  simp [barrierRedundantForSpaceB, hf]

end AIRLean.Prove.RedundantBarrier
