import AIRLean.Model.Phases

/-!
# Phased kernels with same-value writes (`LastSame`)

`Phases.lean` proves schedule independence under `RaceFree`: in every barrier interval, an
address written by one thread is touched by no other. The interpreter's race check
(`AccessSets.Safe`) also accepts an address that several threads write, if no thread reads it in
that interval and every writer's last written value is the same (`LastSame`, e.g. every thread
storing the same flag). This file proves the theorems of `Phases.lean` under that weaker check.

## The condition
`RaceFreeL K S0 m0 H`: every address `a` is
* `ExclAt a` (the `RaceFree` condition at `a`): a writer of `a` is the only thread touching it;
  or
* `SameAt a`: no thread reads `a`, and all writers of `a` end with the same value at `a` in their
  private view (the interval's start memory updated with the thread's own writes, i.e. the last
  value the thread wrote there).

## Theorems
* `epoch_detL` — `Phases.epoch_det` under `RaceFreeL`: one barrier interval.
* `phased_detL` — `Phases.phased_det` for `RunL`, the checked run with `RaceFreeL` per interval.

## Proof
No thread reads a `SameAt` address, so thread behaviour depends on `ExclAt` addresses only:
`Phases.track` goes through with the memory invariant restricted to them (`MemInvL`). The final
memory at a written `SameAt` address is the private view of some writer (`last_writer`, true of
every execution), and all writers' private views agree there.

Not covered: as in `Phases.lean` (deadlock freedom, infinite executions, atomics).
-/

namespace AIRLean.Phases
open AIRLean.Epoch

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

section Defs
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
  (S0 : ι → σ) (m0 : α → V)

/-- `RaceFree` at address `a`. -/
def ExclAt (H : ι → List (Ev V T C ι)) (a : α) : Prop :=
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j →
    HWrites K S0 m0 i (H i) a → ¬ HReads K S0 m0 j (H j) a ∧ ¬ HWrites K S0 m0 j (H j) a

/-- No thread reads `a`, and every writer of `a` ends with the same value there. -/
def SameAt (H : ι → List (Ev V T C ι)) (a : α) : Prop :=
  (∀ i ∈ K.ids, ¬ HReads K S0 m0 i (H i) a) ∧
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, HWrites K S0 m0 i (H i) a → HWrites K S0 m0 j (H j) a →
    ∀ si mi sj mj, replay K i (S0 i, m0) (H i) = some (si, mi) →
      replay K j (S0 j, m0) (H j) = some (sj, mj) → mi a = mj a

/-- The race check with same-value writes (`AccessSets.Safe` without atomics). -/
def RaceFreeL (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ a, ExclAt K S0 m0 H a ∨ SameAt K S0 m0 H a

/-- `Phases.MemInv` with the agreement of shared memory and private views kept on `ExclAt`
addresses only. -/
def MemInvL (Hc : ι → List (Ev V T C ι)) (x : XCfg σ α V T C ι) : Prop :=
  (∀ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      ∀ a, ExclAt K S0 m0 Hc a →
        (HReads K S0 m0 i (Hc i) a ∨ HWrites K S0 m0 i (Hc i) a) → x.m a = mi a) ∧
  (∀ a, (∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (Hc i) a) → x.m a = m0 a)

end Defs

/-! ## Histories -/

section Hist
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
  {S0 : ι → σ} {m0 : α → V}

theorem hwrites_cons {i : ι} {e : Ev V T C ι} {h : List (Ev V T C ι)} {a : α}
    (hw : HWrites K S0 m0 i (e :: h) a) :
    HWrites K S0 m0 i h a ∨
      ∃ s mi v n, replay K i (S0 i, m0) h = some (s, mi) ∧ K.step s = .wr a v n := by
  obtain ⟨q, e', p, s, mi, v, n, hq, hr, hs⟩ := hw
  rcases cons_eq_append_cons hq with ⟨_, _, hp⟩ | ⟨q', _, hq'⟩
  · subst hp; exact Or.inr ⟨s, mi, v, n, hr, hs⟩
  · exact Or.inl ⟨q', e', p, s, mi, v, n, hq', hr, hs⟩

theorem hwrites_mono {i : ι} (e : Ev V T C ι) {h : List (Ev V T C ι)} {a : α}
    (hw : HWrites K S0 m0 i h a) : HWrites K S0 m0 i (e :: h) a := by
  obtain ⟨q, e', p, s, mi, v, n, hq, hr, hs⟩ := hw
  exact ⟨e :: q, e', p, s, mi, v, n, by rw [hq]; rfl, hr, hs⟩

/-- A thread at a state that does not write `a` adds no write of `a` with its next event. -/
theorem hwrites_cons_iff {i : ι} {e : Ev V T C ι} {h : List (Ev V T C ι)} {a : α} {s : σ}
    {mi : α → V} (hr : replay K i (S0 i, m0) h = some (s, mi))
    (hs : ∀ v n, K.step s ≠ .wr a v n) :
    HWrites K S0 m0 i (e :: h) a ↔ HWrites K S0 m0 i h a := by
  refine ⟨fun hw => ?_, hwrites_mono K e⟩
  rcases hwrites_cons K hw with h1 | ⟨s', mi', v, n, hr', hs'⟩
  · exact h1
  · rw [hr] at hr'; cases hr'; exact absurd hs' (hs v n)

/-- **The last writer.** In every execution of an interval, an address some thread wrote holds
the private view of one of its writers. -/
theorem last_writer {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) (a : α) :
    (∃ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      HWrites K S0 m0 i (x.H i) a ∧ x.m a = mi a) ∨
    ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (x.H i) a := by
  have hkeep : ∀ {y z : XCfg σ α V T C ι}, Wf K S0 m0 y → z.m a = y.m a →
      (∀ j ∈ K.ids, ∀ mj, replay K j (S0 j, m0) (y.H j) = some (y.S j, mj) →
        ∃ mj', replay K j (S0 j, m0) (z.H j) = some (z.S j, mj') ∧ mj' a = mj a) →
      (∀ j ∈ K.ids, HWrites K S0 m0 j (z.H j) a ↔ HWrites K S0 m0 j (y.H j) a) →
      ((∃ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (y.H i) = some (y.S i, mi) ∧
        HWrites K S0 m0 i (y.H i) a ∧ y.m a = mi a) ∨ ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (y.H i) a) →
      ((∃ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (z.H i) = some (z.S i, mi) ∧
        HWrites K S0 m0 i (z.H i) a ∧ z.m a = mi a) ∨ ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (z.H i) a) := by
    intro y z _ hma hrep hiff ih
    rcases ih with ⟨w, hw, mw, hrw, hww, hmw⟩ | hn
    · obtain ⟨mw', hrw', heq⟩ := hrep w hw mw hrw
      exact .inl ⟨w, hw, mw', hrw', (hiff w hw).mpr hww, hma ▸ heq ▸ hmw⟩
    · exact .inr fun j hj hw => hn j hj ((hiff j hj).mp hw)
  induction hx with
  | refl => exact .inr fun _ _ ⟨_, _, _, _, _, _, _, hq, _⟩ => by simp [XCfg.start] at hq
  | @tail y z hy hs ih =>
    have hW := (xstar_inv K S0 m0 hy).1
    cases hs with
    | @rd S m H i b k hi hst =>
      obtain ⟨⟨mi, hrep⟩, _⟩ := hW i hi
      refine hkeep hW rfl (fun j _ mj hj => ?_) (fun j _ => ?_) ih
      · by_cases hji : j = i
        · subst hji; rw [hrep] at hj; cases hj; exact ⟨mi, by simp [upd, replay_cons, hrep, rstep, hst], rfl⟩
        · exact ⟨mj, by simpa [upd, hji] using hj, rfl⟩
      · by_cases hji : j = i
        · subst hji; simpa [upd] using hwrites_cons_iff K hrep (by simp [hst])
        · simp [upd, hji]
    | @wr S m H i b v n hi hst =>
      obtain ⟨⟨mi, hrep⟩, _⟩ := hW i hi
      have hrep' : replay K i (S0 i, m0) (.wr :: H i) = some (n, upd mi b v) := by simp [replay_cons, hrep, rstep, hst]
      by_cases hab : a = b
      · subst hab; exact .inl ⟨i, hi, upd mi a v, by simpa using hrep',
          by simp only [upd_same]; exact ⟨[], _, H i, S i, mi, v, n, rfl, hrep, hst⟩, by simp⟩
      · refine hkeep hW (upd_other _ _ hab) (fun j _ mj hj => ?_) (fun j _ => ?_) ih
        · by_cases hji : j = i
          · subst hji; rw [hrep] at hj; cases hj; exact ⟨upd mi b v, by simpa using hrep', upd_other _ _ hab⟩
          · exact ⟨mj, by simpa [upd, hji] using hj, rfl⟩
        · by_cases hji : j = i
          · subst hji; simpa [upd] using hwrites_cons_iff K hrep (fun _ _ h => by rw [hst] at h; cases h; exact hab rfl)
          · simp [upd, hji]
    | @coll S m H g t _ _ =>
      refine hkeep hW rfl (fun j hj mj hj' => ?_) (fun j hj => ?_) ih
      · cases hp : part K S g j with
        | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact ⟨mj, hj', rfl⟩
        | some _ =>
          obtain ⟨_, hg, _, _, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp]
          exact ⟨mj, by simp [replay_cons, hj', rstep, hst], rfl⟩
      · cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp]
        | some _ =>
          obtain ⟨_, _, _, _, hst⟩ := part_eq_some K hp
          obtain ⟨⟨_, hrep⟩, _⟩ := hW j hj
          simpa only [fireH_of_some K hp] using hwrites_cons_iff K hrep (by simp [hst])

end Hist

/-! ## Tracking under `RaceFreeL` -/

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

/-- An address a thread reads in `Hc` is `ExclAt`. -/
theorem exclAt_of_read {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc) {i : ι}
    (hi : i ∈ K.ids) {a : α} (hR : HReads K S0 m0 i (Hc i) a) : ExclAt K S0 m0 Hc a :=
  (hrf a).resolve_right fun h => h.1 i hi hR

/-- `Phases.self_track` under `RaceFreeL`. -/
theorem self_trackL {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc)
    {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) :
    (∀ i ∈ K.ids, x.H i <:+ Hc i) → MemInvL K S0 m0 Hc x ∧ ReadsOk K S0 m0 x.H :=
  self_trackAt K (fun _ hi _ hR => exclAt_of_read K hrf hi hR) (fun _ hx => hx) hx

/-- `Phases.track` under `RaceFreeL`. -/
theorem trackL {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S)
    (hrf : RaceFreeL K S0 m0 c.H) {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvL K S0 m0 c.H y :=
  trackAt K hc hcs (fun _ hi _ hR => exclAt_of_read K hrf hi hR) (fun _ hx => hx) hy

end Track

/-! ## Main theorems -/

section Main
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- **One barrier interval, with same-value writes.** `Phases.epoch_det` with the race check
`RaceFreeL`: if the recorded execution `c` of the interval ends stopped and passes `RaceFreeL`,
every execution of the interval that ends stopped ends in `c`'s thread states and memory. -/
theorem epoch_detL {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFreeL K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (c.S, c.m) := by
  obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, hmem⟩ := trackL K hc hcs hrf hy
  have hcmem := (self_trackL K hrf hc (fun _ _ => List.suffix_refl _)).1
  obtain ⟨hH, hS⟩ := epoch_det_SH K hc hy hsuf hds
  have hm : y.m = c.m := funext fun a => by
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m0 i (c.H i) a
    · obtain ⟨i, hi, hwa⟩ := hw
      rcases hrf a with hx | hsame
      · obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
        obtain ⟨mc, hrc, hagc⟩ := hcmem.1 i hi
        rw [hH i hi, hrep] at hrc
        rw [hag a hx (Or.inr hwa), hagc a hx (Or.inr hwa), (Prod.mk.inj (Option.some.inj hrc)).2]
      · obtain ⟨u, hu, mu, hru, hwu, hmu⟩ := (last_writer K hy a).resolve_right
          fun h => h i hi (hH i hi ▸ hwa)
        obtain ⟨w, hw', mw, hrw, hww, hmw⟩ := (last_writer K hc a).resolve_right
          fun h => h i hi hwa
        rw [← hH u hu] at hru hwu; rw [hmu, hmw]
        exact hsame.2 u hu w hw' hwu hww _ _ _ _ hru hrw
    · exact (hmem.2 a fun i hi h => hw ⟨i, hi, h⟩).trans (hcmem.2 a fun i hi h => hw ⟨i, hi, h⟩).symm
  rw [hS, hm]

/-- `Phases.Run` with the race check `RaceFreeL` in every barrier interval. -/
inductive RunL : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFreeL K S0 m0 c.H → RunL S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFreeL K S0 m0 c.H → RunL (barFire K c.S) c.m fin → RunL S0 m0 fin

/-- **Schedule independence with same-value writes.** `Phases.phased_det` for a run whose
barrier intervals pass `RaceFreeL`. -/
theorem phased_detL (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : RunL K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  induction hr with
  | last c hc hch hrf =>
    exact fun d hd hdh => phased_last_of K hne
      (fun d' hd' hds' => epoch_detL K hc (fun i hi => Or.inl (hch i hi)) hrf hd' hds') hch hd hdh
  | next c t hc hcb hrf _ ih =>
    exact fun d hd hdh => phased_next_of K hne
      (fun d' hd' hds' => epoch_detL K hc (fun i hi => Or.inr ⟨t, hcb i hi⟩) hrf hd' hds') hcb ih hd hdh

end Main

end AIRLean.Phases
