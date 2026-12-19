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

theorem raceFreeL_of {H : ι → List (Ev V T C ι)} (h : RaceFree K S0 m0 H) :
    RaceFreeL K S0 m0 H :=
  fun a => Or.inl fun i hi j hj hij hw => h i hi j hj hij a hw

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
  induction hx with
  | refl =>
    right; intro i _ hw
    obtain ⟨q, e, p, _, _, _, _, hq, _⟩ := hw
    simp [XCfg.start] at hq
  | @tail y z hy hs ih =>
    have hW := (xstar_inv K S0 m0 hy).1
    cases hs with
    | @rd S m H i b k hi hst =>
      obtain ⟨⟨mi, hrep⟩, _⟩ := hW i hi
      have hiff : ∀ c, HWrites K S0 m0 i (.rd (m b) :: H i) c ↔ HWrites K S0 m0 i (H i) c :=
        fun c => hwrites_cons_iff K hrep (by simp [hst])
      rcases ih with ⟨w, hw, mw, hrw, hww, hmw⟩ | hn
      · left
        refine ⟨w, hw, mw, ?_, ?_, hmw⟩
        · by_cases hwi : w = i
          · subst hwi; rw [hrep] at hrw; cases hrw
            simp [upd, replay_cons, hrep, rstep, hst]
          · simpa [upd, hwi] using hrw
        · by_cases hwi : w = i
          · subst hwi; simpa [upd, hiff] using hww
          · simpa [upd, hwi] using hww
      · right; intro j hj hw
        by_cases hji : j = i
        · subst hji; simp only [upd_same, hiff] at hw; exact hn j hj hw
        · simp only [upd, hji, ite_false] at hw; exact hn j hj hw
    | @wr S m H i b v n hi hst =>
      obtain ⟨⟨mi, hrep⟩, _⟩ := hW i hi
      have hrep' : replay K i (S0 i, m0) (.wr :: H i) = some (n, upd mi b v) := by
        simp [replay_cons, hrep, rstep, hst]
      by_cases hab : a = b
      · subst hab
        left
        refine ⟨i, hi, upd mi a v, by simpa using hrep', ?_, by simp⟩
        simp only [upd_same]
        exact ⟨[], _, H i, S i, mi, v, n, rfl, hrep, hst⟩
      · have hiff : HWrites K S0 m0 i (.wr :: H i) a ↔ HWrites K S0 m0 i (H i) a :=
          hwrites_cons_iff K hrep (by intro v' n' h; rw [hst] at h; cases h; exact hab rfl)
        rcases ih with ⟨w, hw, mw, hrw, hww, hmw⟩ | hn
        · left
          by_cases hwi : w = i
          · subst hwi; rw [hrep] at hrw; cases hrw
            refine ⟨w, hw, upd mi b v, by simpa using hrep', by simpa [hiff] using hww, ?_⟩
            simpa [upd_other _ _ hab] using hmw
          · refine ⟨w, hw, mw, by simpa [upd, hwi] using hrw, by simpa [upd, hwi] using hww, ?_⟩
            simpa [upd_other _ _ hab] using hmw
        · right; intro j hj hw
          by_cases hji : j = i
          · subst hji; simp only [upd_same, hiff] at hw; exact hn j hj hw
          · simp only [upd, hji, ite_false] at hw; exact hn j hj hw
    | @coll S m H g t hex hall =>
      have hcj : ∀ j ∈ K.ids, ∀ mj, replay K j (S0 j, m0) (H j) = some (S j, mj) →
          replay K j (S0 j, m0) (fireH K S H g t j) = some (fire K S g t j, mj) ∧
          ∀ c, HWrites K S0 m0 j (fireH K S H g t j) c ↔ HWrites K S0 m0 j (H j) c := by
        intro j hj mj hrep
        cases hp : part K S g j with
        | none => rw [fire_of_none K hp, fireH_of_none K hp]; exact ⟨hrep, fun _ => Iff.rfl⟩
        | some cj =>
          obtain ⟨_, hg, t', k, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp]
          exact ⟨by simp [replay_cons, hrep, rstep, hst],
            fun c => hwrites_cons_iff K hrep (by simp [hst])⟩
      rcases ih with ⟨w, hw, mw, hrw, hww, hmw⟩ | hn
      · obtain ⟨h1, h2⟩ := hcj w hw mw hrw
        exact Or.inl ⟨w, hw, mw, h1, (h2 a).2 hww, hmw⟩
      · right; intro j hj hwj
        obtain ⟨⟨mj, hrep⟩, _⟩ := hW j hj
        exact hn j hj (((hcj j hj mj hrep).2 a).1 hwj)

end Hist

/-! ## Tracking under `RaceFreeL` -/

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

theorem memInvL_start (Hc : ι → List (Ev V T C ι)) :
    MemInvL K S0 m0 Hc (XCfg.start S0 m0) :=
  ⟨fun _ _ => ⟨m0, rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

theorem memInvL_keep {Hc : ι → List (Ev V T C ι)} {x y : XCfg σ α V T C ι}
    (hx : MemInvL K S0 m0 Hc x) (hm : y.m = x.m)
    (hr : ∀ i ∈ K.ids, ∀ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) →
      replay K i (S0 i, m0) (y.H i) = some (y.S i, mi)) : MemInvL K S0 m0 Hc y := by
  obtain ⟨hloc, hfree⟩ := hx
  refine ⟨fun i hi => ?_, fun a ha => by rw [hm]; exact hfree a ha⟩
  obtain ⟨mi, hrep, hag⟩ := hloc i hi
  exact ⟨mi, hr i hi mi hrep, fun a hx ha => by rw [hm]; exact hag a hx ha⟩

theorem memInvL_write {Hc : ι → List (Ev V T C ι)}
    {x y : XCfg σ α V T C ι} (hx : MemInvL K S0 m0 Hc x) {i : ι} {a : α} {v : V} {mi : α → V}
    (hi : i ∈ K.ids) (hw : HWrites K S0 m0 i (Hc i) a)
    (hrep : replay K i (S0 i, m0) (x.H i) = some (x.S i, mi))
    (hyrep : replay K i (S0 i, m0) (y.H i) = some (y.S i, upd mi a v))
    (hyS : ∀ j, j ≠ i → y.S j = x.S j) (hyH : ∀ j, j ≠ i → y.H j = x.H j)
    (hym : y.m = upd x.m a v) : MemInvL K S0 m0 Hc y := by
  obtain ⟨hloc, hfree⟩ := hx
  refine ⟨fun j hj => ?_, fun b hb => ?_⟩
  · by_cases hji : j = i
    · subst hji
      obtain ⟨mi', hrep', hag⟩ := hloc j hj
      rw [hrep] at hrep'; cases hrep'
      refine ⟨upd mi a v, hyrep, fun b hx hb => ?_⟩
      rw [hym]
      by_cases hba : b = a
      · subst hba; simp
      · rw [upd_other _ _ hba, upd_other _ _ hba]; exact hag b hx hb
    · obtain ⟨mj, hrepj, hagj⟩ := hloc j hj
      refine ⟨mj, by rw [hyS j hji, hyH j hji]; exact hrepj, fun b hx hb => ?_⟩
      rw [hym]
      by_cases hba : b = a
      · subst hba
        obtain ⟨hnr, hnw⟩ := hx i hi j hj (Ne.symm hji) hw
        rcases hb with h | h
        · exact absurd h hnr
        · exact absurd h hnw
      · rw [upd_other _ _ hba]; exact hagj b hx hb
  · rw [hym]
    by_cases hba : b = a
    · subst hba; exact absurd hw (hb i hi)
    · rw [upd_other _ _ hba]; exact hfree b hb

/-- An address a thread reads in `Hc` is `ExclAt`. -/
theorem exclAt_of_read {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc) {i : ι}
    (hi : i ∈ K.ids) {a : α} (hR : HReads K S0 m0 i (Hc i) a) : ExclAt K S0 m0 Hc a :=
  (hrf a).resolve_right fun h => h.1 i hi hR

/-- `Phases.self_track` under `RaceFreeL`. -/
theorem self_trackL {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc)
    {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) :
    (∀ i ∈ K.ids, x.H i <:+ Hc i) → MemInvL K S0 m0 Hc x ∧ ReadsOk K S0 m0 x.H := by
  induction hx with
  | refl =>
    intro _
    refine ⟨memInvL_start K Hc, ?_⟩
    intro i _ q v p h
    simp [XCfg.start] at h
  | @tail y z _ hs ih =>
    intro hsuf
    obtain ⟨hmem, hrok⟩ := ih (fun i hi => (xstep_suffix K hs i).trans (hsuf i hi))
    cases hs with
    | @rd S m H i a k hi hst =>
      obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
      obtain ⟨q, hq⟩ := hsuf i hi
      simp only [upd_same] at hq
      have hR : HReads K S0 m0 i (Hc i) a := ⟨q, _, H i, S i, mi, k, hq.symm, hrep, hst⟩
      have hma : m a = mi a := hag a (exclAt_of_read K hrf hi hR) (Or.inl hR)
      refine ⟨memInvL_keep K hmem rfl ?_, ?_⟩
      · intro j hj mj hj'
        by_cases hji : j = i
        · subst hji
          rw [hrep] at hj'; cases hj'
          simp [upd, replay_cons, hrep, rstep, hst]
        · simpa [upd, hji] using hj'
      · intro j hj q' v p h
        by_cases hji : j = i
        · subst hji
          simp only [upd_same] at h
          rcases cons_eq_append_cons h with ⟨_, he, hp⟩ | ⟨q'', _, h'⟩
          · cases he; subst hp
            exact ⟨S j, mi, a, k, hrep, hst, hma⟩
          · exact hrok j hj q'' v p h'
        · simp only [upd, hji, ite_false] at h
          exact hrok j hj q' v p h
    | @wr S m H i a v n hi hst =>
      obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
      obtain ⟨q, hq⟩ := hsuf i hi
      simp only [upd_same] at hq
      have hW : HWrites K S0 m0 i (Hc i) a := ⟨q, _, H i, S i, mi, v, n, hq.symm, hrep, hst⟩
      refine ⟨memInvL_write K hmem hi hW hrep ?_ ?_ ?_ rfl, ?_⟩
      · simp [upd, replay_cons, hrep, rstep, hst]
      · intro j hj; simp [upd, hj]
      · intro j hj; simp [upd, hj]
      · intro j hj q' v' p h
        by_cases hji : j = i
        · subst hji
          simp only [upd_same] at h
          rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q'', _, h'⟩
          · cases he
          · exact hrok j hj q'' v' p h'
        · simp only [upd, hji, ite_false] at h
          exact hrok j hj q' v' p h
    | @coll S m H g t hex hall =>
      refine ⟨memInvL_keep K hmem rfl ?_, ?_⟩
      · intro j hj mj hrep
        cases hp : part K S g j with
        | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact hrep
        | some c =>
          obtain ⟨_, hg, t', k, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp]
          simp [replay_cons, hrep, rstep, hst]
      · intro j hj q' v p h
        cases hp : part K S g j with
        | none =>
          simp only [fireH_of_none K hp] at h
          exact hrok j hj q' v p h
        | some c =>
          simp only [fireH_of_some K hp] at h
          rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q'', _, h'⟩
          · cases he
          · exact hrok j hj q'' v p h'

/-- `Phases.track` under `RaceFreeL`. -/
theorem trackL {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S)
    (hrf : RaceFreeL K S0 m0 c.H) {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvL K S0 m0 c.H y := by
  obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc
  have hrok : ReadsOk K S0 m0 c.H :=
    (self_trackL K hrf hc (fun i _ => List.suffix_refl _)).2
  induction hy with
  | refl => exact ⟨fun i _ => by simp [XCfg.start], memInvL_start K c.H⟩
  | @tail y z hy hs ih =>
    obtain ⟨hsuf, hmem⟩ := ih
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    cases hs with
    | @rd S m H i a k hi hst =>
      obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
      obtain ⟨q, e, y', hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
      obtain ⟨v, rfl, _⟩ := rstep_rd K hst hr
      obtain ⟨s, mi', a', k', hrep', hst', hv⟩ := hrok i hi q v (H i) hce
      rw [hrep] at hrep'; cases hrep'
      rw [hst] at hst'; cases hst'
      have hR : HReads K S0 m0 i (c.H i) a := ⟨q, _, H i, S i, mi, k, hce, hrep, hst⟩
      have hma : m a = v := by rw [hv]; exact hag a (exclAt_of_read K hrf hi hR) (Or.inl hR)
      refine ⟨fun j hj => ?_, memInvL_keep K hmem rfl ?_⟩
      · by_cases hji : j = i
        · subst hji; simp only [upd_same, hma]; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      · intro j hj mj hj'
        by_cases hji : j = i
        · subst hji
          rw [hrep] at hj'; cases hj'
          simp [upd, replay_cons, hrep, rstep, hst]
        · simpa [upd, hji] using hj'
    | @wr S m H i a v n hi hst =>
      obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
      obtain ⟨q, e, y', hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
      obtain ⟨rfl, _⟩ := rstep_wr K hst hr
      have hW : HWrites K S0 m0 i (c.H i) a := ⟨q, _, H i, S i, mi, v, n, hce, hrep, hst⟩
      refine ⟨fun j hj => ?_, memInvL_write K hmem hi hW hrep ?_ ?_ ?_ rfl⟩
      · by_cases hji : j = i
        · subst hji; simp only [upd_same]; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      · simp [upd, replay_cons, hrep, rstep, hst]
      · intro j hj; simp [upd, hj]
      · intro j hj; simp [upd, hj]
    | @coll S m H g t hex hall =>
      have hnext := coll_next K hWc hGc hcs hWy hGy hsuf hex hall
      refine ⟨fun j hj => ?_, memInvL_keep K hmem rfl ?_⟩
      · cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp]; exact hsuf j hj
        | some cj =>
          simp only [fireH_of_some K hp]
          obtain ⟨q, hq⟩ := hnext j hj cj hp
          exact ⟨q, hq.symm⟩
      · intro j hj mj hrep
        cases hp : part K S g j with
        | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact hrep
        | some cj =>
          obtain ⟨_, hg, t', k, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp]
          simp [replay_cons, hrep, rstep, hst]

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
  have hcmem := (self_trackL K hrf hc (fun i _ => List.suffix_refl _)).1
  obtain ⟨hWc, _⟩ := xstar_inv K S0 m0 hc
  have hH : ∀ i ∈ K.ids, c.H i = y.H i := fun i hi => by
    obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
    exact stopped_eq K hWc hi (hsuf i hi) hrep (hds i hi)
  have hS : y.S = c.S := funext fun i => by
    by_cases hi : i ∈ K.ids
    · obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
      obtain ⟨mc, hrc, _⟩ := hcmem.1 i hi
      rw [hH i hi, hrep] at hrc
      simp only [Option.some.injEq, Prod.mk.injEq] at hrc
      exact hrc.1
    · rw [(xstar_frame K hy i hi).1, (xstar_frame K hc i hi).1]
  have hm : y.m = c.m := funext fun a => by
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m0 i (c.H i) a
    · obtain ⟨i, hi, hwa⟩ := hw
      rcases hrf a with hx | hsame
      · obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
        obtain ⟨mc, hrc, hagc⟩ := hcmem.1 i hi
        rw [hH i hi, hrep] at hrc
        simp only [Option.some.injEq, Prod.mk.injEq] at hrc
        rw [hag a hx (Or.inr hwa), hagc a hx (Or.inr hwa), hrc.2]
      · -- both memories hold the last value of some writer; all writers agree
        have hwy : ∃ i ∈ K.ids, HWrites K S0 m0 i (y.H i) a := ⟨i, hi, hH i hi ▸ hwa⟩
        obtain ⟨u, hu, mu, hru, hwu, hmu⟩ := (last_writer K hy a).resolve_right
          fun h => let ⟨j, hj, hw⟩ := hwy; h j hj hw
        obtain ⟨w, hw', mw, hrw, hww, hmw⟩ := (last_writer K hc a).resolve_right
          fun h => h i hi hwa
        rw [← hH u hu] at hru hwu
        rw [hmu, hmw]
        exact hsame.2 u hu w hw' hwu hww _ _ _ _ hru hrw
    · have hn : ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (c.H i) a := fun i hi h => hw ⟨i, hi, h⟩
      rw [hmem.2 a hn, hcmem.2 a hn]
  rw [hS, hm]

/-- `Phases.Run` with the race check `RaceFreeL` in every barrier interval. -/
inductive RunL : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFreeL K S0 m0 c.H → RunL S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFreeL K S0 m0 c.H → RunL (barFire K c.S) c.m fin → RunL S0 m0 fin

theorem runL_of_run {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (h : Run K S0 m0 fin) :
    RunL K S0 m0 fin := by
  induction h with
  | last c hc hh hrf => exact .last c hc hh (raceFreeL_of K _ _ hrf)
  | next c t hc hb hrf _ ih => exact .next c t hc hb (raceFreeL_of K _ _ hrf) ih

/-- **Schedule independence with same-value writes.** `Phases.phased_det` for a run whose
barrier intervals pass `RaceFreeL`. -/
theorem phased_detL (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : RunL K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    intro d hd hdh
    have hcs : Stopped K c.S := fun i hi => Or.inl (hch i hi)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · exact epoch_detL K hc hcs hrf h1 (fun i hi => Or.inl (hdh i hi))
    · have := epoch_detL K hc hcs hrf hy (fun i hi => Or.inr ⟨t, hbar i hi⟩)
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [this] at hn; rw [hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    intro d hd hdh
    have hcs : Stopped K c.S := fun i hi => Or.inr ⟨t, hcb i hi⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · have := epoch_detL K hc hcs hrf h1 (fun i hi => Or.inl (hdh i hi))
      obtain ⟨n, hn⟩ := hcb i0 hi0
      subst this
      have h0 := hdh i0 hi0
      simp only at h0
      rw [h0] at hn; cases hn
    · have := epoch_detL K hc hcs hrf hy (fun i hi => Or.inr ⟨t', hbar i hi⟩)
      rw [this] at hrest
      exact ih d hrest hdh

end Main

end AIRLean.Phases
