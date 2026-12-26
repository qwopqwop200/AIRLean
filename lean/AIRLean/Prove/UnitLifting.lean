import AIRLean.Model.Grid
import AIRLean.Prove.CrossRace

/-! # Cross-TG parametric affine footprint lifting (`UnitLifting`) -/

namespace AIRLean.Prove.UnitLifting
open AIRLean.Sem.Group (Loc MTh)
open AIRLean.Prove AIRLean.Grid AIRLean.Phases AIRLean.Epoch AIRLean.Sem

structure AffineInterval where
  alloc  : Nat
  base   : Nat
  span   : Nat
  stride : Nat
  deriving Repr, BEq, DecidableEq

structure UnitFootprint where
  reads    : Array AffineInterval := #[]
  writes   : Array AffineInterval := #[]
  roShared : Array (Nat × Nat × Nat) := #[]
  deriving Repr, BEq, DecidableEq

def AffineInterval.containsAt (iv : AffineInterval) (g alloc off : Nat) : Prop :=
  alloc = iv.alloc ∧ iv.base + iv.stride * g ≤ off ∧ off < iv.base + iv.stride * g + iv.span

def roSharedContains (s : Nat × Nat × Nat) (alloc off : Nat) : Prop :=
  alloc = s.1 ∧ s.2.1 ≤ off ∧ off < s.2.2

def UnitFootprint.readsAt (fp : UnitFootprint) (g alloc off : Nat) : Prop :=
  (∃ iv ∈ fp.reads, iv.containsAt g alloc off) ∨ (∃ s ∈ fp.roShared, roSharedContains s alloc off)

def UnitFootprint.writesAt (fp : UnitFootprint) (g alloc off : Nat) : Prop :=
  ∃ iv ∈ fp.writes, iv.containsAt g alloc off

def AffineInterval.hullHi (iv : AffineInterval) (gridCount : Nat) : Nat :=
  iv.base + iv.stride * (gridCount - 1) + iv.span

def hullsDisjointB (a b : AffineInterval) (gridCount : Nat) : Bool :=
  decide (a.hullHi gridCount ≤ b.base) || decide (b.hullHi gridCount ≤ a.base)

def intervalsDisjointB (a b : AffineInterval) (gridCount : Nat) : Bool :=
  if a.alloc != b.alloc then true
  else if a.span == 0 || b.span == 0 || gridCount ≤ 1 then true
  else if hullsDisjointB a b gridCount then true
  else if a.stride == b.stride && a.stride > 0 then
    decide (a.base + a.span ≤ b.base + a.stride) && decide (b.base + b.span ≤ a.base + a.stride)
  else false

def intervalSharedDisjointB (w : AffineInterval) (s : Nat × Nat × Nat) (gridCount : Nat) : Bool :=
  let (alloc, lo, hi) := s
  if w.alloc != alloc then true
  else if w.span == 0 || hi ≤ lo || gridCount == 0 then true
  else decide (w.hullHi gridCount ≤ lo) || decide (hi ≤ w.base)

def unitDisjointB (fp : UnitFootprint) (gridCount : Nat) : Bool :=
  fp.writes.toList.all fun w =>
    fp.writes.toList.all (fun w' => intervalsDisjointB w w' gridCount) &&
    fp.reads.toList.all (fun r => intervalsDisjointB w r gridCount) &&
    fp.roShared.toList.all (fun s => intervalSharedDisjointB w s gridCount)

private theorem hullHi_ge_end (iv : AffineInterval) {g N : Nat} (hg : g < N) :
    iv.base + iv.stride * g + iv.span ≤ iv.hullHi N := by
  have := Nat.mul_le_mul_left iv.stride (show g ≤ N - 1 by omega); simp only [AffineInterval.hullHi]; omega

theorem intervalsDisjointB_sound (a b : AffineInterval) (N : Nat) (h : intervalsDisjointB a b N = true) :
    ∀ g1 g2, g1 < N → g2 < N → g1 ≠ g2 → ∀ alloc off, a.containsAt g1 alloc off → ¬ b.containsAt g2 alloc off := by
  intro g1 g2 hg1 hg2 hne alloc off ⟨haAlloc, haLo, haHi⟩ ⟨hbAlloc, hbLo, hbHi⟩
  unfold intervalsDisjointB at h; split at h
  · rename_i hneAlloc; exact (by simpa using hneAlloc : a.alloc ≠ b.alloc) (haAlloc.symm.trans hbAlloc)
  · split at h
    · rename_i htriv; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv; rcases htriv with (_ | _) | _ <;> omega
    · split at h
      · rename_i hhull; have hhull' : a.hullHi N ≤ b.base ∨ b.hullHi N ≤ a.base := by simpa [hullsDisjointB] using hhull
        have := hullHi_ge_end a hg1; have := hullHi_ge_end b hg2; rcases hhull' with _ | _ <;> omega
      · split at h
        · rename_i hst; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst h; rw [← hst.1] at hbLo hbHi
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> (have hmul := Nat.mul_le_mul_left a.stride (by assumption); rw [Nat.mul_succ] at hmul; omega)
        · cases h

theorem intervalSharedDisjointB_sound (w : AffineInterval) (s : Nat × Nat × Nat) (N : Nat)
    (h : intervalSharedDisjointB w s N = true) :
    ∀ g, g < N → ∀ alloc off, w.containsAt g alloc off → ¬ roSharedContains s alloc off := by
  intro g hg alloc off ⟨hwAlloc, hwLo, hwHi⟩ ⟨hsAlloc, hsLo, hsHi⟩
  rcases s with ⟨sAlloc, lo, hi⟩; dsimp only [roSharedContains] at hsAlloc hsLo hsHi
  unfold intervalSharedDisjointB at h; dsimp only at h; split at h
  · rename_i hneAlloc; exact (by simpa using hneAlloc : w.alloc ≠ sAlloc) (hwAlloc.symm.trans hsAlloc)
  · split at h
    · rename_i htriv; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv; rcases htriv with (_ | _) | _ <;> omega
    · have h' : w.hullHi N ≤ lo ∨ hi ≤ w.base := (by simpa using h); have := hullHi_ge_end w hg; rcases h' with _ | _ <;> omega

private theorem array_toList_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.toList.all p = true) {x : α} (hx : x ∈ xs) : p x = true := List.all_eq_true.mp h x (Array.mem_def.mp hx)

theorem unitDisjointB_sound (fp : UnitFootprint) (N : Nat) (h : unitDisjointB fp N = true) :
    ∀ g1 g2, g1 < N → g2 < N → g1 ≠ g2 → ∀ alloc off, fp.writesAt g1 alloc off →
      ¬ fp.readsAt g2 alloc off ∧ ¬ fp.writesAt g2 alloc off := by
  intro g1 g2 hg1 hg2 hne alloc off ⟨w, hwMem, hwAt⟩
  have hwAll := array_toList_all_mem h hwMem; simp only [Bool.and_eq_true] at hwAll; obtain ⟨⟨hWW, hWR⟩, hWS⟩ := hwAll
  refine ⟨?_, fun ⟨w', hw'Mem, hw'At⟩ => intervalsDisjointB_sound w w' N (array_toList_all_mem hWW hw'Mem) g1 g2 hg1 hg2 hne alloc off hwAt hw'At⟩
  rintro (⟨r, hrMem, hrAt⟩ | ⟨s, hsMem, hsAt⟩)
  · exact intervalsDisjointB_sound w r N (array_toList_all_mem hWR hrMem) g1 g2 hg1 hg2 hne alloc off hwAt hrAt
  · exact intervalSharedDisjointB_sound w s N (array_toList_all_mem hWS hsMem) g1 hg1 alloc off hwAt hsAt

theorem unitDisjoint_implies_gridIndep {L δ V : Type} [DecidableEq δ]
    (Gd : AIRLean.Grid.Grid Nat L δ V) (L0 : Nat → L) (D0 : δ → V) (allocOf offOf : δ → Nat)
    (fp : UnitFootprint) (N : Nat) (htgs : ∀ g ∈ Gd.tgs, g < N)
    (hR : ∀ g < N, ∀ a, AIRLean.Grid.Reads Gd L0 D0 g a → fp.readsAt g (allocOf a) (offOf a))
    (hW : ∀ g < N, ∀ a, AIRLean.Grid.Writes Gd L0 D0 g a → fp.writesAt g (allocOf a) (offOf a))
    (hdisj : unitDisjointB fp N = true) : AIRLean.Grid.Indep Gd L0 D0 := fun i hi j hj hij a hwi =>
  let ⟨hnR, hnW⟩ := unitDisjointB_sound fp N hdisj i j (htgs i hi) (htgs j hj) hij (allocOf a) (offOf a) (hW i (htgs i hi) a hwi)
  ⟨fun hrj => hnR (hR j (htgs j hj) a hrj), fun hwj => hnW (hW j (htgs j hj) a hwj)⟩

theorem unitDisjoint_implies_gridDet_of_runFp {c : Ctx} (M : Type) [Inhabited M]
    {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop} {fp : UnitFootprint}
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!) (hms0 : ms 0 = m0)
    (hR : ∀ g < c.groups.size, ∀ a, c.isTg a = false → Rg g a → fp.readsAt g a.alloc a.off)
    (hW : ∀ g < c.groups.size, ∀ a, c.isTg a = false → Wg g a → fp.writesAt g a.alloc a.off)
    (hdisj : unitDisjointB fp c.groups.size = true) (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgr : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms g a.1)) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {d : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)}
    (hd : Star (Grid.GStep (c.gridOf M)) (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d)
    (hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) :
    (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
    ∀ a : DevLoc c.isTg, d.2 a = ms c.groups.size a.1 :=
  grid_det_of_runFp M hpos hms0 (fun g h hg hh hne a hnt hwg =>
    let ⟨hnR, hnW⟩ := unitDisjointB_sound fp c.groups.size hdisj g h hg hh hne a.alloc a.off (hW g hg a hnt hwg)
    ⟨fun hrh => hnR (hR h hh a hnt hrh), fun hwh => hnW (hW h hh a hnt hwh)⟩) tm0 hgr hd hdd

end AIRLean.Prove.UnitLifting
