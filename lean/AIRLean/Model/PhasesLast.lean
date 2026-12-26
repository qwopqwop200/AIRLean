import AIRLean.Model.Phases

/-! # Phased kernels with same-value writes (`RaceFreeL`, `epoch_detL`, `phased_detL`) -/

namespace AIRLean.Phases
open AIRLean.Epoch

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

section Defs
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
  (S0 : ι → σ) (m0 : α → V)

def ExclAt (H : ι → List (Ev V T C ι)) (a : α) : Prop :=
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j →
    HWrites K S0 m0 i (H i) a → ¬ HReads K S0 m0 j (H j) a ∧ ¬ HWrites K S0 m0 j (H j) a

def SameAt (H : ι → List (Ev V T C ι)) (a : α) : Prop :=
  (∀ i ∈ K.ids, ¬ HReads K S0 m0 i (H i) a) ∧
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, HWrites K S0 m0 i (H i) a → HWrites K S0 m0 j (H j) a →
    ∀ si mi sj mj, replay K i (S0 i, m0) (H i) = some (si, mi) →
      replay K j (S0 j, m0) (H j) = some (sj, mj) → mi a = mj a

def RaceFreeL (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ a, ExclAt K S0 m0 H a ∨ SameAt K S0 m0 H a

def MemInvL (Hc : ι → List (Ev V T C ι)) (x : XCfg σ α V T C ι) : Prop :=
  (∀ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      ∀ a, ExclAt K S0 m0 Hc a →
        (HReads K S0 m0 i (Hc i) a ∨ HWrites K S0 m0 i (Hc i) a) → x.m a = mi a) ∧
  (∀ a, (∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (Hc i) a) → x.m a = m0 a)

end Defs

section Hist
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
  {S0 : ι → σ} {m0 : α → V}

theorem hwrites_cons {i : ι} {e : Ev V T C ι} {h : List (Ev V T C ι)} {a : α}
    (hw : HWrites K S0 m0 i (e :: h) a) :
    HWrites K S0 m0 i h a ∨
      ∃ s mi v n, replay K i (S0 i, m0) h = some (s, mi) ∧ K.step s = .wr a v n := by
  obtain ⟨q, e', p, s, mi, v, n, hq, hr, hs⟩ := hw
  rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
  · exact .inr ⟨s, mi, v, n, hr, hs⟩
  · exact .inl ⟨q', e', p, s, mi, v, n, hq', hr, hs⟩

theorem hwrites_mono {i : ι} (e : Ev V T C ι) {h : List (Ev V T C ι)} {a : α}
    (hw : HWrites K S0 m0 i h a) : HWrites K S0 m0 i (e :: h) a :=
  let ⟨q, e', p, s, mi, v, n, hq, hr, hs⟩ := hw
  ⟨e :: q, e', p, s, mi, v, n, by rw [hq]; rfl, hr, hs⟩

theorem hwrites_cons_iff {i : ι} {e : Ev V T C ι} {h : List (Ev V T C ι)} {a : α} {s : σ}
    {mi : α → V} (hr : replay K i (S0 i, m0) h = some (s, mi))
    (hs : ∀ v n, K.step s ≠ .wr a v n) :
    HWrites K S0 m0 i (e :: h) a ↔ HWrites K S0 m0 i h a :=
  ⟨fun hw => (hwrites_cons K hw).elim id fun ⟨_, _, v, n, hr', hs'⟩ => by rw [hr] at hr'; cases hr'; exact absurd hs' (hs v n),
   hwrites_mono K e⟩

theorem last_writer {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) (a : α) :
    (∃ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      HWrites K S0 m0 i (x.H i) a ∧ x.m a = mi a) ∨
    ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (x.H i) a := by
  let P (z : XCfg σ α V T C ι) :=
    (∃ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (z.H i) = some (z.S i, mi) ∧ HWrites K S0 m0 i (z.H i) a ∧ z.m a = mi a) ∨
    ∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (z.H i) a
  have hkeep : ∀ {y z : XCfg σ α V T C ι}, Wf K S0 m0 y → z.m a = y.m a →
      (∀ j ∈ K.ids, ∀ mj, replay K j (S0 j, m0) (y.H j) = some (y.S j, mj) →
        ∃ mj', replay K j (S0 j, m0) (z.H j) = some (z.S j, mj') ∧ mj' a = mj a) →
      (∀ j ∈ K.ids, HWrites K S0 m0 j (z.H j) a ↔ HWrites K S0 m0 j (y.H j) a) → P y → P z :=
    fun _ hma hrep hiff ih => ih.elim
      (fun ⟨w, hw, mw, hrw, hww, hmw⟩ => let ⟨mw', hrw', heq⟩ := hrep w hw mw hrw; .inl ⟨w, hw, mw', hrw', (hiff w hw).mpr hww, hma ▸ heq ▸ hmw⟩)
      (fun hn => .inr fun j hj hw => hn j hj ((hiff j hj).mp hw))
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
          · subst hji; simpa [upd] using hwrites_cons_iff K hrep fun _ _ h => by rw [hst] at h; cases h; exact hab rfl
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
          obtain ⟨_, _, _, _, hst⟩ := part_eq_some K hp; obtain ⟨⟨_, hrep⟩, _⟩ := hW j hj
          simpa only [fireH_of_some K hp] using hwrites_cons_iff K hrep (by simp [hst])

end Hist

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable {S0 : ι → σ} {m0 : α → V}

theorem exclAt_of_read {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc) {i : ι}
    (hi : i ∈ K.ids) {a : α} (hR : HReads K S0 m0 i (Hc i) a) : ExclAt K S0 m0 Hc a :=
  (hrf a).resolve_right fun h => h.1 i hi hR

theorem self_trackL {Hc : ι → List (Ev V T C ι)} (hrf : RaceFreeL K S0 m0 Hc)
    {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) :
    (∀ i ∈ K.ids, x.H i <:+ Hc i) → MemInvL K S0 m0 Hc x ∧ ReadsOk K S0 m0 x.H :=
  self_trackAt K (fun _ hi _ hR => exclAt_of_read K hrf hi hR) (fun _ hx => hx) hx

theorem trackL {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S)
    (hrf : RaceFreeL K S0 m0 c.H) {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvL K S0 m0 c.H y :=
  trackAt K hc hcs (fun _ hi _ hR => exclAt_of_read K hrf hi hR) (fun _ hx => hx) hy

end Track

section Main
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

theorem epoch_detL {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFreeL K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (c.S, c.m) := by
  obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, hmem⟩ := trackL K hc hcs hrf hy
  have hcmem := (self_trackL K hrf hc fun _ _ => List.suffix_refl _).1
  obtain ⟨hH, hS⟩ := epoch_det_SH K hc hy hsuf hds
  have hm : y.m = c.m := funext fun a => by
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m0 i (c.H i) a
    · obtain ⟨i, hi, hwa⟩ := hw
      rcases hrf a with hx | hsame
      · obtain ⟨_, hrep, hag⟩ := hmem.1 i hi; obtain ⟨_, hrc, hagc⟩ := hcmem.1 i hi
        rw [hH i hi, hrep] at hrc; rw [hag a hx (.inr hwa), hagc a hx (.inr hwa), (Prod.mk.inj (Option.some.inj hrc)).2]
      · obtain ⟨u, hu, _, hru, hwu, hmu⟩ := (last_writer K hy a).resolve_right fun h => h i hi (hH i hi ▸ hwa)
        obtain ⟨w, hw', _, hrw, hww, hmw⟩ := (last_writer K hc a).resolve_right fun h => h i hi hwa
        rw [← hH u hu] at hru hwu; rw [hmu, hmw]; exact hsame.2 u hu w hw' hwu hww _ _ _ _ hru hrw
    · exact (hmem.2 a fun i hi h => hw ⟨i, hi, h⟩).trans (hcmem.2 a fun i hi h => hw ⟨i, hi, h⟩).symm
  rw [hS, hm]

inductive RunL : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFreeL K S0 m0 c.H → RunL S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFreeL K S0 m0 c.H → RunL (barFire K c.S) c.m fin → RunL S0 m0 fin

theorem phased_detL (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : RunL K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  induction hr with
  | last c hc hch hrf =>
    exact fun d hd hdh => phased_last_of K hne
      (fun _ hd' hds' => epoch_detL K hc (fun i hi => .inl (hch i hi)) hrf hd' hds') hch hd hdh
  | next c t hc hcb hrf _ ih =>
    exact fun d hd hdh => phased_next_of K hne
      (fun _ hd' hds' => epoch_detL K hc (fun i hi => .inr ⟨t, hcb i hi⟩) hrf hd' hds') hcb ih hd hdh

end Main

end AIRLean.Phases
