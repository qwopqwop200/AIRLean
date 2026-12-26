import AIRLean.Model.Epoch
import AIRLean.Model.Phases
import AIRLean.Prove.RedundantBarrierDefs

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
  simp only [writesDisjointFromB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_false, beq_iff_eq] at h
  intro l hl
  rcases hl with hl | hl
  · have h1 := h.1 l hl; refine ⟨fun m => h1.1.1.1 l m rfl, fun m => h1.1.1.2 l m rfl,
      fun m => by simpa using h1.1.2 _ m, fun m => by simpa using h1.2 _ m⟩
  · have h1 := h.2 (l.space, l.alloc) hl; refine ⟨fun m => by simpa using h1.1.1.1 l m,
      fun m => by simpa using h1.1.1.2 l m, fun m => by simpa using h1.1.2 _ m,
      fun m => by simpa using h1.2 _ m⟩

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

private theorem barrierRedundant_preserves_abstract_drf
    (ids : List Nat) (Rm Wm : Nat → Group.Loc → Prop)
    {e1 e2 : IntervalFp} {R1 W1 R2 W2 : Nat → Group.Loc → Prop}
    (hids : ∀ i ∈ ids, i < e1.size)
    (hb1 : IntervalBounded e1 R1 W1) (hb2 : IntervalBounded e2 R2 W2)
    (hMergeR : ∀ i ∈ ids, ∀ l, Rm i l → R1 i l ∨ R2 i l)
    (hMergeW : ∀ i ∈ ids, ∀ l, Wm i l → W1 i l ∨ W2 i l)
    (hred : barrierRedundantB e1 e2 = true) :
    ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ l, Wm i l → ¬ Rm j l ∧ ¬ Wm j l := by
  intro i hi j hj hne l hwi
  have hi1 := hids i hi; have hj1 := hids j hj
  have hsz := barrierRedundantB_size hred
  have hcf := barrierRedundantB_sound hred hi1 hj1 hne
  have hwiM : l ∈ (mergeThreadFp e1[i] (e2[i]'(hsz ▸ hi1))).writes ∨
      (l.space, l.alloc) ∈ (mergeThreadFp e1[i] (e2[i]'(hsz ▸ hi1))).writeRegions := by
    simp only [mergeThreadFp, List.mem_append]
    rcases hMergeW i hi l hwi with hw1 | hw2
    · have := (hb1 i hi1 l).2 hw1; grind
    · have := (hb2 i (hsz ▸ hi1) l).2 hw2; grind
  obtain ⟨hnr, hnw, hnreg, hnwreg⟩ := hcf.1 l hwiM
  simp only [mergeThreadFp, List.mem_append, not_or] at hnr hnw hnreg hnwreg
  refine ⟨fun hrj => ?_, fun hwj => ?_⟩
  · rcases hMergeR j hj l hrj with hr1 | hr2
    · have := (hb1 j hj1 l).1 hr1; grind
    · have := (hb2 j (hsz ▸ hj1) l).1 hr2; grind
  · rcases hMergeW j hj l hwj with hw1 | hw2
    · have := (hb1 j hj1 l).2 hw1; grind
    · have := (hb2 j (hsz ▸ hj1) l).2 hw2; grind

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
    Epoch.DRF step ids init m0 :=
  barrierRedundant_preserves_abstract_drf ids
    (fun i l => Epoch.Reads step (init i, m0) l) (fun i l => Epoch.Writes step (init i, m0) l)
    hids hb1 hb2 hMergeR hMergeW hred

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
    Phases.RaceFree K S0 m0 H :=
  barrierRedundant_preserves_abstract_drf K.ids
    (fun i l => Phases.HReads K S0 m0 i (H i) l) (fun i l => Phases.HWrites K S0 m0 i (H i) l)
    hids hb1 hb2 hMergeR hMergeW hred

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
  have hcf := (barrierRedundantB_sound h hi' hj' hne).1 l
  simp only [filterSpace_getElem, mergeThreadFp, ThreadFp.filterSpace, List.mem_append,
    List.mem_filter, not_or] at hcf ⊢
  intro hw; grind

end AIRLean.Prove.RedundantBarrier
