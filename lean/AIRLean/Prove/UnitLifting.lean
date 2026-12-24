import AIRLean.Model.Grid
import AIRLean.Prove.CrossRace

/-!
# Cross-TG parametric affine footprint lifting (`UnitLifting`)

Verifying inter-threadgroup race freedom naively across a grid of `N` threadgroups requires
enumerating `O(N²)` pairs (or running all `N` threadgroups sequentially). When a kernel's
per-threadgroup device memory footprint is bounded by parametric affine intervals
`[base + stride * g, base + stride * g + span)` (plus read-only shared intervals `(alloc, lo, hi)`
that never conflict with other reads), disjointness across *all* `N` threadgroups can be decided
in **O(1) per interval pair** (`intervalsDisjointB`, `unitDisjointB`), independent of `N`.

## Definitions
* `AffineInterval` — `[base + stride * g, base + stride * g + span)` in device allocation `alloc`
  for threadgroup `g`.
* `UnitFootprint` — per-TG affine `reads`, affine `writes`, and read-only shared intervals
  `roShared : Array (Nat × Nat × Nat)`.
* `intervalsDisjointB` — O(1)-per-pair decidable checker for two affine intervals across `0 ..< N`
  (disjoint allocations, empty spans / `N ≤ 1`, disjoint whole-grid hulls, or equal positive stride
  with non-overlapping step condition `a.base + a.span ≤ b.base + stride ∧ b.base + b.span ≤ a.base + stride`).
* `unitDisjointB` — decides cross-TG write-write, write-read, and write-`roShared` disjointness
  for a `UnitFootprint` over a grid of size `N`.

## Headline theorems
* `intervalsDisjointB_sound` — `intervalsDisjointB a b N = true` implies no byte accessed by `a`
  at `g1 < N` is accessed by `b` at any `g2 < N` with `g1 ≠ g2`.
* `unitDisjointB_sound` — `unitDisjointB fp N = true` implies no device byte written by `g1 < N`
  is read (including via `roShared`) or written by any distinct `g2 < N`.
* `unitDisjoint_implies_gridIndep` — lifts `unitDisjointB fp N = true` into `AIRLean.Grid.Indep`
  for any `Grid Nat L δ V` whose per-TG device reads/writes are bounded by `fp`.
* `unitDisjoint_implies_gridDet_of_runFp` — lifts `unitDisjointB fp c.groups.size = true` directly
  into `AIRLean.Prove.grid_det_of_runFp`, yielding full concurrent schedule independence across all
  `c.groups.size` threadgroups from O(1) representative interval checks.
-/

namespace AIRLean.Prove.UnitLifting
open AIRLean.Sem.Group (Loc MTh)
open AIRLean.Prove AIRLean.Grid AIRLean.Phases AIRLean.Epoch AIRLean.Sem

/-- An affine device-memory byte interval `[base + stride * g, base + stride * g + span)`
in allocation `alloc` accessed by threadgroup `g`. -/
structure AffineInterval where
  alloc  : Nat
  base   : Nat
  span   : Nat
  stride : Nat
  deriving Repr, BEq, DecidableEq

/-- Parametric per-threadgroup device footprint:
- `reads`: affine device read intervals parameterized by threadgroup index `g`.
- `writes`: affine device write intervals parameterized by threadgroup index `g`.
- `roShared`: read-only shared intervals `(alloc, lo, hi)` representing `[lo, hi)` in `alloc`
  that may be read concurrently by all threadgroups without conflicting with other reads. -/
structure UnitFootprint where
  reads    : Array AffineInterval := #[]
  writes   : Array AffineInterval := #[]
  roShared : Array (Nat × Nat × Nat) := #[]
  deriving Repr, BEq, DecidableEq

/-- Byte `(alloc, off)` lies in affine interval `iv` for threadgroup `g`. -/
def AffineInterval.containsAt (iv : AffineInterval) (g : Nat) (alloc off : Nat) : Prop :=
  alloc = iv.alloc ∧ iv.base + iv.stride * g ≤ off ∧ off < iv.base + iv.stride * g + iv.span

/-- Byte `(alloc, off)` lies in a read-only shared interval `(a, lo, hi)`. -/
def roSharedContains (s : Nat × Nat × Nat) (alloc off : Nat) : Prop :=
  alloc = s.1 ∧ s.2.1 ≤ off ∧ off < s.2.2

/-- Byte `(alloc, off)` is covered by `fp`'s read footprint (affine reads or read-only shared
intervals) for threadgroup `g`. -/
def UnitFootprint.readsAt (fp : UnitFootprint) (g : Nat) (alloc off : Nat) : Prop :=
  (∃ iv ∈ fp.reads, iv.containsAt g alloc off) ∨
  (∃ s ∈ fp.roShared, roSharedContains s alloc off)

/-- Byte `(alloc, off)` is covered by `fp`'s write footprint for threadgroup `g`. -/
def UnitFootprint.writesAt (fp : UnitFootprint) (g : Nat) (alloc off : Nat) : Prop :=
  ∃ iv ∈ fp.writes, iv.containsAt g alloc off

/-- Exclusive upper bound of `iv` across all threadgroups `0 ≤ g < gridCount`
(when `gridCount ≥ 1`). -/
def AffineInterval.hullHi (iv : AffineInterval) (gridCount : Nat) : Nat :=
  iv.base + iv.stride * (gridCount - 1) + iv.span

/-- Whole-grid hull disjointness for two affine intervals on `0 ≤ g < gridCount`. -/
def hullsDisjointB (a b : AffineInterval) (gridCount : Nat) : Bool :=
  decide (a.hullHi gridCount ≤ b.base) || decide (b.hullHi gridCount ≤ a.base)

/-- O(1)-per-pair decidable checker proving that `a` at `g1` and `b` at `g2` never share a byte
for any distinct `g1 ≠ g2` with `g1 < gridCount` and `g2 < gridCount`. -/
def intervalsDisjointB (a b : AffineInterval) (gridCount : Nat) : Bool :=
  if a.alloc != b.alloc then true
  else if a.span == 0 || b.span == 0 || gridCount ≤ 1 then true
  else if hullsDisjointB a b gridCount then true
  else if a.stride == b.stride && a.stride > 0 then
    decide (a.base + a.span ≤ b.base + a.stride) &&
    decide (b.base + b.span ≤ a.base + a.stride)
  else false

/-- O(1)-per-pair decidable checker proving that affine write interval `w` never overlaps
read-only shared interval `s = (alloc, lo, hi)` for any `g < gridCount`. -/
def intervalSharedDisjointB (w : AffineInterval) (s : Nat × Nat × Nat) (gridCount : Nat) : Bool :=
  let (alloc, lo, hi) := s
  if w.alloc != alloc then true
  else if w.span == 0 || hi ≤ lo || gridCount == 0 then true
  else decide (w.hullHi gridCount ≤ lo) || decide (hi ≤ w.base)

/-- O(|W| * (|W| + |R| + |S|)) decidable cross-TG disjointness checker for `fp` over `gridCount`
threadgroups (independent of `gridCount`):
- Every `(w, w') ∈ fp.writes × fp.writes` satisfies `intervalsDisjointB w w' gridCount`.
- Every `(w, r) ∈ fp.writes × fp.reads` satisfies `intervalsDisjointB w r gridCount`.
- Every `(w, s) ∈ fp.writes × fp.roShared` satisfies `intervalSharedDisjointB w s gridCount`. -/
def unitDisjointB (fp : UnitFootprint) (gridCount : Nat) : Bool :=
  fp.writes.toList.all (fun w =>
    fp.writes.toList.all (fun w' => intervalsDisjointB w w' gridCount) &&
    fp.reads.toList.all (fun r => intervalsDisjointB w r gridCount) &&
    fp.roShared.toList.all (fun s => intervalSharedDisjointB w s gridCount))

/-! ## Soundness proofs -/

/-- Soundness of the O(1) pairwise affine interval disjointness checker:
if `intervalsDisjointB a b N = true`, then no distinct threadgroups `g1 ≠ g2` in `0 ..< N`
can access the same device byte via `a` and `b`. -/
theorem intervalsDisjointB_sound (a b : AffineInterval) (N : Nat)
    (h : intervalsDisjointB a b N = true) :
    ∀ g1 g2, g1 < N → g2 < N → g1 ≠ g2 →
      ∀ alloc off, a.containsAt g1 alloc off → ¬ b.containsAt g2 alloc off := by
  intro g1 g2 hg1 hg2 hne alloc off ⟨haAlloc, haLo, haHi⟩ ⟨hbAlloc, hbLo, hbHi⟩
  unfold intervalsDisjointB at h
  split at h
  · rename_i hneAlloc
    have hAllocNe : a.alloc ≠ b.alloc := by simpa using hneAlloc
    exact hAllocNe (haAlloc.symm.trans hbAlloc)
  · split at h
    · rename_i htriv
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
      rcases htriv with (hza | hzb) | hN
      · omega
      · omega
      · omega
    · split at h
      · rename_i hhull
        have hhull' : a.hullHi N ≤ b.base ∨ b.hullHi N ≤ a.base := by
          simpa [hullsDisjointB] using hhull
        simp only [AffineInterval.hullHi] at hhull'
        have hm1 : a.stride * g1 ≤ a.stride * (N - 1) := Nat.mul_le_mul_left a.stride (by omega)
        have hm2 : b.stride * g2 ≤ b.stride * (N - 1) := Nat.mul_le_mul_left b.stride (by omega)
        rcases hhull' with h1 | h2
        · omega
        · omega
      · split at h
        · rename_i hst
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst h
          obtain ⟨hstrideEq, _⟩ := hst
          obtain ⟨hstepA, hstepB⟩ := h
          rw [← hstrideEq] at hbLo hbHi
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : a.stride * (g1 + 1) ≤ a.stride * g2 :=
              Nat.mul_le_mul_left a.stride hlt
            rw [Nat.mul_succ] at hmul
            omega
          · have hmul : a.stride * (g2 + 1) ≤ a.stride * g1 :=
              Nat.mul_le_mul_left a.stride hgt
            rw [Nat.mul_succ] at hmul
            omega
        · cases h

/-- Soundness of write-vs-read-only-shared interval disjointness. -/
theorem intervalSharedDisjointB_sound (w : AffineInterval) (s : Nat × Nat × Nat) (N : Nat)
    (h : intervalSharedDisjointB w s N = true) :
    ∀ g, g < N → ∀ alloc off, w.containsAt g alloc off → ¬ roSharedContains s alloc off := by
  intro g hg alloc off ⟨hwAlloc, hwLo, hwHi⟩ ⟨hsAlloc, hsLo, hsHi⟩
  rcases s with ⟨sAlloc, lo, hi⟩
  dsimp only [roSharedContains] at hsAlloc hsLo hsHi
  unfold intervalSharedDisjointB at h
  dsimp only at h
  split at h
  · rename_i hneAlloc
    have hAllocNe : w.alloc ≠ sAlloc := by simpa using hneAlloc
    exact hAllocNe (hwAlloc.symm.trans hsAlloc)
  · split at h
    · rename_i htriv
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
      rcases htriv with (hzw | hle) | hN
      · omega
      · omega
      · omega
    · have h' : w.hullHi N ≤ lo ∨ hi ≤ w.base := by
        simpa using h
      simp only [AffineInterval.hullHi] at h'
      have hm : w.stride * g ≤ w.stride * (N - 1) := Nat.mul_le_mul_left w.stride (by omega)
      rcases h' with h1 | h2
      · omega
      · omega

private theorem array_toList_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.toList.all p = true) {x : α} (hx : x ∈ xs) : p x = true :=
  List.all_eq_true.mp h x (Array.mem_def.mp hx)

/-- Soundness of `unitDisjointB`: if `unitDisjointB fp N = true`, then for any two distinct
threadgroups `g1 ≠ g2` with `g1 < N` and `g2 < N`, no device byte written by `g1` is read
(including via `roShared`) or written by `g2`. -/
theorem unitDisjointB_sound (fp : UnitFootprint) (N : Nat)
    (h : unitDisjointB fp N = true) :
    ∀ g1 g2, g1 < N → g2 < N → g1 ≠ g2 →
      ∀ alloc off, fp.writesAt g1 alloc off →
        ¬ fp.readsAt g2 alloc off ∧ ¬ fp.writesAt g2 alloc off := by
  intro g1 g2 hg1 hg2 hne alloc off ⟨w, hwMem, hwAt⟩
  have hwAll := array_toList_all_mem h hwMem
  simp only [Bool.and_eq_true] at hwAll
  obtain ⟨⟨hWW, hWR⟩, hWS⟩ := hwAll
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hrMem, hrAt⟩ | ⟨s, hsMem, hsAt⟩)
    · exact intervalsDisjointB_sound w r N (array_toList_all_mem hWR hrMem) g1 g2 hg1 hg2 hne alloc off
        hwAt hrAt
    · exact intervalSharedDisjointB_sound w s N (array_toList_all_mem hWS hsMem) g1 hg1 alloc off
        hwAt hsAt
  · rintro ⟨w', hw'Mem, hw'At⟩
    exact intervalsDisjointB_sound w w' N (array_toList_all_mem hWW hw'Mem) g1 g2 hg1 hg2 hne alloc off
      hwAt hw'At

/-! ## Lifting into `Grid.Indep` and `CrossRace.grid_det_of_runFp` -/

/-- **O(1) representative lifting into `Grid.Indep`**:
given a grid `Gd` of threadgroups with indices `< N` whose per-TG solo device reads and writes
are bounded by `fp.readsAt g` and `fp.writesAt g`, `unitDisjointB fp N = true` establishes
pairwise `AIRLean.Grid.Indep` across all `N` threadgroups without enumerating `O(N²)` pairs. -/
theorem unitDisjoint_implies_gridIndep {L δ V : Type} [DecidableEq δ]
    (Gd : AIRLean.Grid.Grid Nat L δ V) (L0 : Nat → L) (D0 : δ → V)
    (allocOf offOf : δ → Nat) (fp : UnitFootprint) (N : Nat)
    (htgs : ∀ g ∈ Gd.tgs, g < N)
    (hR : ∀ g < N, ∀ a, AIRLean.Grid.Reads Gd L0 D0 g a → fp.readsAt g (allocOf a) (offOf a))
    (hW : ∀ g < N, ∀ a, AIRLean.Grid.Writes Gd L0 D0 g a → fp.writesAt g (allocOf a) (offOf a))
    (hdisj : unitDisjointB fp N = true) :
    AIRLean.Grid.Indep Gd L0 D0 := by
  intro i hi j hj hij a hwi
  have hiN : i < N := htgs i hi
  have hjN : j < N := htgs j hj
  have hfpW : fp.writesAt i (allocOf a) (offOf a) := hW i hiN a hwi
  have ⟨hnR, hnW⟩ := unitDisjointB_sound fp N hdisj i j hiN hjN hij (allocOf a) (offOf a) hfpW
  exact ⟨fun hrj => hnR (hR j hjN a hrj), fun hwj => hnW (hW j hjN a hwj)⟩

/-- Lifting `unitDisjointB` directly into `AIRLean.Prove.grid_det_of_runFp`: when the per-TG
device footprints `(Rg, Wg)` of a `Ctx` are bounded by `fp`, `unitDisjointB fp c.groups.size = true`
implies full concurrent grid schedule independence across all `c.groups.size` threadgroups. -/
theorem unitDisjoint_implies_gridDet_of_runFp {c : Ctx} (M : Type) [Inhabited M]
    {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    {fp : UnitFootprint}
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!)
    (hms0 : ms 0 = m0)
    (hR : ∀ g < c.groups.size, ∀ a, c.isTg a = false → Rg g a → fp.readsAt g a.alloc a.off)
    (hW : ∀ g < c.groups.size, ∀ a, c.isTg a = false → Wg g a → fp.writesAt g a.alloc a.off)
    (hdisj : unitDisjointB fp c.groups.size = true)
    (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgr : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms g a.1)) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {d : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)}
    (hd : Star (Grid.GStep (c.gridOf M))
      (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d)
    (hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) :
    (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
    ∀ a : DevLoc c.isTg, d.2 a = ms c.groups.size a.1 := by
  refine grid_det_of_runFp M hpos hms0 ?_ tm0 hgr hd hdd
  intro g h hg hh hne a hnt hwg
  have ⟨hnR, hnW⟩ := unitDisjointB_sound fp c.groups.size hdisj g h hg hh hne a.alloc a.off
    (hW g hg a hnt hwg)
  exact ⟨fun hrh => hnR (hR h hh a hnt hrh), fun hwh => hnW (hW h hh a hnt hwh)⟩

end AIRLean.Prove.UnitLifting
