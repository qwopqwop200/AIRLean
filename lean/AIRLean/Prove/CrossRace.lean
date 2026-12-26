import AIRLean.Prove.Groups
import AIRLean.Model.Grid
import AIRLean.Sem.GroupModelBridge

/-! # Inter-threadgroup race freedom and schedule / order independence -/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch AIRLean.Grid
open AIRLean.Sem.Group (Loc MTh CA Out kstep kernel)

theorem crossRaceCheck_disjoint {m0 : Loc → UInt8} {c : Ctx} {fps : Array Fp} {d d' : Dag}
    {robs : Array (Arg × String)} (h : (c.crossRaceCheck fps).run d = .ok (robs, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ robs, holds V o.1) →
      ∀ g h', g < fps.size → h' < fps.size → g ≠ h' → ∀ l, c.isTg l = false →
        FpW V fps[g]! l → ¬ FpR V fps[h']! l ∧ ¬ FpW V fps[h']! l := by
  unfold Ctx.crossRaceCheck at h; dsimp only [StateT.run] at h; split at h
  · rename_i hr; cases h; obtain ⟨hsub, hrc⟩ := raceCheck_ok (m0 := m0) hr
    refine ⟨hsub, fun V mf hc hob g h' hg hh hne l hntg ⟨hw_g, hwc_g⟩ => ?_⟩
    rw [getElem!_pos fps g hg] at hw_g hwc_g
    have hdev := hrc V mf hc hob (i := g) (j := h') (by simpa using hg) (by simpa using hh) hne l
    simp only [Array.getElem_map, Fp.toDevTSum] at hdev
    obtain ⟨hnw, hnr, hnreg⟩ := hdev (Std.HashSet.mem_filter.mpr ⟨hw_g, by simp [hntg]⟩) hwc_g
    rw [getElem!_pos fps h' hh]
    refine ⟨fun hr_h => ?_, fun ⟨hw_h, hwc_h⟩ => hnw ⟨Std.HashSet.mem_filter.mpr ⟨hw_h, by simp [hntg]⟩, hwc_h⟩⟩
    rcases hr_h with ⟨hrd, hrc_h⟩ | hreg
    · exact hnr ⟨Std.HashSet.mem_filter.mpr ⟨hrd, by simp [hntg]⟩, hrc_h⟩
    · apply hnreg; rw [Array.mem_def, Array.toList_filter, List.mem_filter]
      exact ⟨Array.mem_def.mp hreg, by simpa [Ctx.isTg] using hntg⟩
  · cases h

/-! ## Frame and access-bound lemmas for `RunFp` -/

section Frame
variable {σ α V ι T C R : Type} [DecidableEq α] [DecidableEq ι] (K : Kernel σ α V ι T C R Nat)

theorem replay_fst_indep (i : ι) (s0 : σ) (m1 m2 : α → V) :
    ∀ h : List (Ev V T C ι), ∀ {s : σ}, (∃ mi1, replay K i (s0, m1) h = some (s, mi1)) → ∃ mi2, replay K i (s0, m2) h = some (s, mi2)
  | [], _, ⟨_, h1⟩ => by simp only [replay, Option.some.injEq, Prod.mk.injEq] at h1; exact ⟨m2, by rw [h1.1]; rfl⟩
  | e :: h, _, ⟨mi1, h1⟩ => by
    rw [replay_cons] at h1 ⊢
    cases hr : replay K i (s0, m1) h with
    | none => rw [hr] at h1; cases h1
    | some p =>
      rw [hr] at h1; obtain ⟨m2', h2⟩ := replay_fst_indep i s0 m1 m2 h ⟨p.2, hr⟩
      rw [h2]; dsimp only [Option.bind] at h1 ⊢; unfold rstep at h1 ⊢
      cases hs : K.step p.1 <;> cases e <;> simp [hs] at h1 ⊢
      all_goals exact h1.1

private theorem hreads_mem_indep_mp (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HReads K S0 m1 i h a → HReads K S0 m2 i h a := fun ⟨q, e, p, s, mi, k, hq, hrp, hst⟩ =>
  let ⟨mi2, hrp2⟩ := replay_fst_indep K i (S0 i) m1 m2 p ⟨mi, hrp⟩; ⟨q, e, p, s, mi2, k, hq, hrp2, hst⟩

theorem hreads_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HReads K S0 m1 i h a ↔ HReads K S0 m2 i h a := ⟨hreads_mem_indep_mp K S0 m1 m2 i h a, hreads_mem_indep_mp K S0 m2 m1 i h a⟩

private theorem hwrites_mem_indep_mp (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HWrites K S0 m1 i h a → HWrites K S0 m2 i h a := fun ⟨q, e, p, s, mi, v, n, hq, hrp, hst⟩ =>
  let ⟨mi2, hrp2⟩ := replay_fst_indep K i (S0 i) m1 m2 p ⟨mi, hrp⟩; ⟨q, e, p, s, mi2, v, n, hq, hrp2, hst⟩

theorem hwrites_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (i : ι) (h : List (Ev V T C ι)) (a : α) :
    HWrites K S0 m1 i h a ↔ HWrites K S0 m2 i h a := ⟨hwrites_mem_indep_mp K S0 m1 m2 i h a, hwrites_mem_indep_mp K S0 m2 m1 i h a⟩

private theorem raceFree_mem_indep_mp (S0 : ι → σ) (m1 m2 : α → V) (H : ι → List (Ev V T C ι)) (hrf : RaceFree K S0 m1 H) :
    RaceFree K S0 m2 H := fun i hi j hj hij a hw =>
  let ⟨h1, h2⟩ := hrf i hi j hj hij a ((hwrites_mem_indep K S0 m1 m2 i (H i) a).mpr hw)
  ⟨fun hr => h1 ((hreads_mem_indep K S0 m1 m2 j (H j) a).mpr hr), fun hw' => h2 ((hwrites_mem_indep K S0 m1 m2 j (H j) a).mpr hw')⟩

theorem raceFree_mem_indep (S0 : ι → σ) (m1 m2 : α → V) (H : ι → List (Ev V T C ι)) :
    RaceFree K S0 m1 H ↔ RaceFree K S0 m2 H := ⟨raceFree_mem_indep_mp K S0 m1 m2 H, raceFree_mem_indep_mp K S0 m2 m1 H⟩

theorem xstar_frame {S0 : ι → σ} {m1 m2 : α → V} {c : XCfg σ α V T C ι} (h : XStar K (XCfg.start S0 m1) c)
    (hag : ∀ i ∈ K.ids, ∀ a, HReads K S0 m1 i (c.H i) a → m2 a = m1 a) :
    ∃ m2', XStar K (XCfg.start S0 m2) ⟨c.S, m2', c.H⟩ ∧
      ∀ a, ((∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a) → m2' a = c.m a) ∧
           ((∀ i ∈ K.ids, ¬ HWrites K S0 m1 i (c.H i) a) → m2' a = m2 a ∧ c.m a = m1 a) := by
  have hreads_ext : ∀ {H H' : ι → List (Ev V T C ι)}, (∀ j, H' j = H j ∨ ∃ e, H' j = e :: H j) →
      (∀ j ∈ K.ids, ∀ a', HReads K S0 m1 j (H' j) a' → m2 a' = m1 a') →
      ∀ j ∈ K.ids, ∀ a', HReads K S0 m1 j (H j) a' → m2 a' = m1 a' := fun hext hag' j hj a' ⟨q, e, p, s, mj, kk, hq, hrp, hst'⟩ =>
    (hext j).elim (fun heq => hag' j hj a' ⟨q, e, p, s, mj, kk, heq ▸ hq, hrp, hst'⟩)
      (fun ⟨e0, heq⟩ => hag' j hj a' ⟨e0 :: q, e, p, s, mj, kk, by rw [heq, hq]; rfl, hrp, hst'⟩)
  have hwrites_ext : ∀ {H H' : ι → List (Ev V T C ι)} {a' : α}, (∀ j, H' j = H j ∨ ∃ e, H' j = e :: H j) →
      (∀ j ∈ K.ids, ∀ e, H' j = e :: H j → ∀ s mj v n, replay K j (S0 j, m1) (H j) = some (s, mj) → K.step s = .wr a' v n → False) →
      ((∃ j ∈ K.ids, HWrites K S0 m1 j (H' j) a') ↔ (∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a')) := by
    intro H H' a' hext hno; constructor
    · rintro ⟨j, hj, q, e, p, s, mj, v, n, hq, hrp, hwr⟩
      rcases hext j with heq | ⟨e0, heq⟩
      · exact ⟨j, hj, q, e, p, s, mj, v, n, heq ▸ hq, hrp, hwr⟩
      · rw [heq] at hq
        rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
        · exact (hno j hj e0 heq s mj v n hrp hwr).elim
        · exact ⟨j, hj, q', e, p, s, mj, v, n, hq', hrp, hwr⟩
    · rintro ⟨j, hj, q, e, p, s, mj, v, n, hq, hrp, hwr⟩
      exact (hext j).elim (fun heq => ⟨j, hj, q, e, p, s, mj, v, n, heq ▸ hq, hrp, hwr⟩)
        (fun ⟨e0, heq⟩ => ⟨j, hj, e0 :: q, e, p, s, mj, v, n, by rw [heq, hq]; rfl, hrp, hwr⟩)
  have hupd_ext : ∀ (H : ι → List (Ev V T C ι)) i e j, upd H i (e :: H i) j = H j ∨ ∃ e', upd H i (e :: H i) j = e' :: H j :=
    fun H i e j => if hji : j = i then .inr ⟨e, by subst hji; simp [upd_same]⟩ else .inl (upd_other _ _ hji)
  induction h with
  | refl =>
    exact ⟨m2, Star.refl _, fun _ => ⟨fun ⟨_, _, q, _, _, _, _, _, _, hq, _, _⟩ => by cases q <;> simp [XCfg.start] at hq, fun _ => ⟨rfl, rfl⟩⟩⟩
  | @tail b c hxb hs ih =>
    have hwf := xstar_inv K S0 m1 hxb
    cases hs with
    | @rd S m H i a k hi hst =>
      obtain ⟨mi, hrep⟩ := (hwf.1 i hi).1; have hext := hupd_ext H i (.rd (m a))
      obtain ⟨m2', hx2, hm2⟩ := ih (hreads_ext hext hag)
      have hma : m2' a = m a := by
        by_cases hw : ∃ j ∈ K.ids, HWrites K S0 m1 j (H j) a
        · exact (hm2 a).1 hw
        · obtain ⟨h1, h2⟩ := (hm2 a).2 (fun j hj h => hw ⟨j, hj, h⟩); dsimp only at h2; rw [h1, h2]
          exact hag i hi a ⟨[], .rd (m a), H i, S i, mi, k, by simp [upd_same], hrep, hst⟩
      refine ⟨m2', Star.tail hx2 (hma ▸ XStep.rd hi hst), fun a' => ?_⟩
      have hw_iff := hwrites_ext (a' := a') hext fun j hj e0 heq s mj v n hrp hwr => by
        have hji : j = i := Classical.byContradiction fun hne => by rw [upd_other _ _ hne] at heq; exact absurd (congrArg List.length heq) (by simp)
        subst hji; rw [hrep] at hrp; cases hrp; rw [hst] at hwr; cases hwr
      exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw), fun hnw => (hm2 a').2 fun j hj hw => let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩; hnw j' hj' hw'⟩
    | @wr S m H i a v n hi hst =>
      obtain ⟨mi, hrep⟩ := (hwf.1 i hi).1; have hext := hupd_ext H i .wr
      obtain ⟨m2', hx2, hm2⟩ := ih (hreads_ext hext hag)
      refine ⟨upd m2' a v, Star.tail hx2 (XStep.wr hi hst), fun a' => ?_⟩
      by_cases haa : a' = a
      · subst haa; exact ⟨fun _ => by simp [upd_same], fun hnw => absurd ⟨[], .wr, H i, S i, mi, v, n, by simp [upd_same], hrep, hst⟩ (hnw i hi)⟩
      · dsimp only; rw [upd_other _ _ haa, upd_other _ _ haa]
        have hw_iff := hwrites_ext (a' := a') hext fun j hj e0 heq s mj v' n' hrp hwr => by
          have hji : j = i := Classical.byContradiction fun hne => by rw [upd_other _ _ hne] at heq; exact absurd (congrArg List.length heq) (by simp)
          subst hji; rw [hrep] at hrp; cases hrp; rw [hst] at hwr; cases hwr; exact haa rfl
        exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw), fun hnw => (hm2 a').2 fun j hj hw => let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩; hnw j' hj' hw'⟩
    | @coll S m H g t hex hall =>
      have hext : ∀ j, fireH K S H g t j = H j ∨ ∃ e, fireH K S H g t j = e :: H j := fun j => by
        unfold fireH; cases part K S g j
        · exact .inl rfl
        · exact .inr ⟨_, rfl⟩
      obtain ⟨m2', hx2, hm2⟩ := ih (hreads_ext hext hag)
      refine ⟨m2', Star.tail hx2 (XStep.coll hex hall), fun a' => ?_⟩
      have hw_iff := hwrites_ext (a' := a') hext fun j hj e0 heq s mj v' n' hrp hwr => by
        unfold fireH at heq; cases hp : part K S g j with
        | none => rw [hp] at heq; exact absurd (congrArg List.length heq) (by simp)
        | some _ =>
          obtain ⟨_, hrep0⟩ := (hwf.1 j hj).1; rw [hrep0] at hrp; cases hrp
          obtain ⟨_, _, _, _, hst0⟩ := part_eq_some K hp; rw [hst0] at hwr; cases hwr
      exact ⟨fun hw => (hm2 a').1 (hw_iff.mp hw), fun hnw => (hm2 a').2 fun j hj hw => let ⟨j', hj', hw'⟩ := hw_iff.mpr ⟨j, hj, hw⟩; hnw j' hj' hw'⟩

end Frame

theorem runFp_frame_gen {σ T C R' : Type} {B R W P Q : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    {S0 : Nat → σ} {m1 m2 : Loc → UInt8} {fin1 : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hRP : ∀ a, B a → R a → P a) (hWQ : ∀ a, B a → W a → Q a) (hag : ∀ a, P a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧ (∀ a, P a → m2' a = fin1.2 a) ∧ (∀ a, ¬ Q a → m2' a = m2 a ∧ fin1.2 a = m1 a) := by
  induction h generalizing m2 with
  | @last S0 m1 c hx hh hrf hin hR hW =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx fun i hi a hr => hag a (hRP a (hin i hi a (.inr hr)) (hR i hi a hr))
    refine ⟨m2', .last ⟨c.S, m2', c.H⟩ hx2 hh ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw)),
      fun a hpa => ?_, fun a hnq => (hm2 a).2 fun i hi hw => hnq (hWQ a (hin i hi a (.inl hw)) (hW i hi a hw))⟩
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
    · exact (hm2 a).1 hw
    · obtain ⟨h1, h2⟩ := (hm2 a).2 fun i hi h => hw ⟨i, hi, h⟩; dsimp only; rw [h1, h2]; exact hag a hpa
  | @next S0 m1 fin1 c t hx hb hrf hin hR hW _ ih =>
    obtain ⟨m2', hx2, hm2⟩ := xstar_frame K hx fun i hi a hr => hag a (hRP a (hin i hi a (.inr hr)) (hR i hi a hr))
    obtain ⟨m2f, hrest2, hmfP, hmfNQ⟩ := ih fun a hpa => by
      by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m1 i (c.H i) a
      · exact (hm2 a).1 hw
      · obtain ⟨h1, h2⟩ := (hm2 a).2 fun i hi h => hw ⟨i, hi, h⟩; rw [h1, h2]; exact hag a hpa
    refine ⟨m2f, .next ⟨c.S, m2', c.H⟩ t hx2 hb ((raceFree_mem_indep K S0 m1 m2 c.H).mp hrf)
      (fun i hi a ha => hin i hi a (ha.imp (hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr (hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr))
      (fun i hi a hr => hR i hi a ((hreads_mem_indep K S0 m1 m2 i (c.H i) a).mpr hr))
      (fun i hi a hw => hW i hi a ((hwrites_mem_indep K S0 m1 m2 i (c.H i) a).mpr hw)) hrest2, hmfP, fun a hnq => ?_⟩
    obtain ⟨hf1, hf2⟩ := hmfNQ a hnq
    obtain ⟨hm1, hm2c⟩ := (hm2 a).2 fun i hi hw => hnq (hWQ a (hin i hi a (.inl hw)) (hW i hi a hw))
    exact ⟨hf1.trans hm1, hf2.trans hm2c⟩

theorem runFp_frame {σ T C R' : Type} {B R W : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    {S0 : Nat → σ} {m1 m2 : Loc → UInt8} {fin1 : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hag : ∀ a, R a ∨ W a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧ ∀ a, (W a → m2' a = fin1.2 a) ∧ (¬ W a → m2' a = m2 a ∧ fin1.2 a = m1 a) :=
  let ⟨m2', hr', hp, hnq⟩ := runFp_frame_gen (P := fun a => R a ∨ W a) (Q := W) h (fun _ _ hr => .inl hr) (fun _ _ hw => hw) hag
  ⟨m2', hr', fun a => ⟨fun hwa => hp a (.inr hwa), hnq a⟩⟩

theorem runFp_unchanged {σ T C R' : Type} {B R W : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m0 fin) {a : Loc} (hnw : ¬ W a) :
    fin.2 a = m0 a := ((runFp_frame h (m2 := m0) (fun _ _ => rfl)).choose_spec.2 a).2 hnw |>.2

theorem runFp_access_bound {σ T C R' : Type} {B R W : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    (hne : K.ids ≠ []) {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat} (hr : RunFp B R W K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → ∀ i ∈ K.ids,
      (∀ a k, K.step (d.1 i) = .rd a k → R a) ∧ (∀ a v n, K.step (d.1 i) = .wr a v n → W a) := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  have epoch_bound : ∀ {S0 : Nat → σ} {m0 : Loc → UInt8} {c : XCfg σ Loc UInt8 T C Nat}
      (hx : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
      (hR : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (c.H i) a → R a) (hW : ∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (c.H i) a → W a)
      {d : Config σ Loc UInt8 Nat} (hd : Star (WStep K) (S0, m0) d),
      ∀ i ∈ K.ids, (∀ a k, K.step (d.1 i) = .rd a k → R a) ∧ (∀ a v n, K.step (d.1 i) = .wr a v n → W a) := by
    intro S0 m0 c hx hcs hrf hR hW d hd i hi
    obtain ⟨y, hy, rfl⟩ := Phases.lift K (XCfg.start S0 m0) hd; obtain ⟨hsuf, hmem⟩ := Phases.track K hx hcs hrf hy
    have hcmem := (Phases.self_track K hrf hx (fun _ _ => List.suffix_refl _)).1
    obtain ⟨mi, hrep, _⟩ := hmem.1 i hi; obtain ⟨mc, hrc, _⟩ := hcmem.1 i hi
    have hne_stop : (K.step (y.S i) ≠ .halt ∧ ∀ t n, K.step (y.S i) ≠ .bar t n) → ∃ q e, c.H i = q ++ e :: y.H i := fun hns => by
      rcases suffix_cases (hsuf i hi) with heq | ⟨q, e, hce⟩
      · rw [← heq, hrep] at hrc; simp only [Option.some.injEq, Prod.mk.injEq] at hrc
        rcases hcs i hi with h1 | ⟨t, n, h1⟩
        · exact absurd (hrc.1.symm ▸ h1) hns.1
        · exact absurd (hrc.1.symm ▸ h1) (hns.2 t n)
      · exact ⟨q, e, hce⟩
    exact ⟨fun a k hst => let ⟨q, e, hce⟩ := hne_stop ⟨by simp [hst], fun _ _ => by simp [hst]⟩; hR i hi a ⟨q, e, y.H i, y.S i, mi, k, hce, hrep, hst⟩,
      fun a v n hst => let ⟨q, e, hce⟩ := hne_stop ⟨by simp [hst], fun _ _ => by simp [hst]⟩; hW i hi a ⟨q, e, y.H i, y.S i, mi, v, n, hce, hrep, hst⟩⟩
  induction hr with
  | @last S0 m0 c hx hh hrf _ hR hW =>
    intro d hd i hi; have hcs : Stopped K c.S := fun j hj => Or.inl (hh j hj)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · exact epoch_bound hx hcs hrf hR hW h1 i hi
    · have heq := epoch_det K hx hcs hrf hy (fun j hj => Or.inr ⟨t, hbar j hj⟩)
      obtain ⟨_, hn⟩ := hbar i0 hi0; rw [heq, hh i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hx hb hrf _ hR hW _ ih =>
    intro d hd i hi; have hcs : Stopped K c.S := fun j hj => Or.inr ⟨t, hb j hj⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · exact epoch_bound hx hcs hrf hR hW h1 i hi
    · rw [epoch_det K hx hcs hrf hy (fun j hj => Or.inr ⟨t', hbar j hj⟩)] at hrest; exact ih d hrest i hi

/-! ## Arbitrary threadgroup permutation order-independence -/

inductive OrderExec (c : Ctx) (M : Type) [Inhabited M] : List Nat → (Loc → UInt8) → (Loc → UInt8) → Prop
  | nil (m : Loc → UInt8) : OrderExec c M [] m m
  | cons {g : Nat} {gs : List Nat} {m mStart mf : Loc → UInt8} {d : Config (MTh CTh M) Loc UInt8 Nat} :
      (∀ l, c.isTg l = false → mStart l = m l) →
      Star (PStep (c.kernelOf M g)) (c.start M g, mStart) d →
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
      OrderExec c M gs d.2 mf → OrderExec c M (g :: gs) m mf

theorem xstar_to_pstep {σ T C R : Type} {K : Kernel σ Loc UInt8 Nat T C R Nat} {c d : XCfg σ Loc UInt8 T C Nat} (h : XStar K c d) :
    Star (PStep K) (c.S, c.m) (d.S, d.m) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => exact Star.tail ih (PStep.within (match hs with | .rd hi hst => .rd hi hst | .wr hi hst => .wr hi hst | .coll hx ha => .coll hx ha))

theorem run_to_pstep {σ T C R : Type} {K : Kernel σ Loc UInt8 Nat T C R Nat} {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (hr : Run K S0 m0 fin) : Star (PStep K) (S0, m0) fin := by
  induction hr with
  | last _ hx _ _ => exact xstar_to_pstep hx
  | next _ _ hx hb _ _ ih => exact Star.trans (Star.tail (xstar_to_pstep hx) (PStep.bar hb)) ih

theorem ms_prefix_eq_m0 {c : Ctx} {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Wg : Nat → Loc → Prop} (hms0 : ms 0 = m0)
    (hstep : ∀ g < c.groups.size, ∀ a, c.isTg a = false → ¬ Wg g a → ms (g + 1) a = ms g a) :
    ∀ k ≤ c.groups.size, ∀ a, c.isTg a = false → (∀ h < k, ¬ Wg h a) → ms k a = m0 a
  | 0, _, _, _, _ => congrFun hms0 _
  | k + 1, _, a, hnt, hnw => by
    rw [hstep k (by omega) a hnt (hnw k (by omega))]
    exact ms_prefix_eq_m0 hms0 hstep k (by omega) a hnt (fun h hh => hnw h (by omega))

theorem order_step_frame {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hms0 : ms 0 = m0)
    (hdisj : ∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a, c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a)
    (hgr : ∀ g < c.groups.size, ∀ tm : Loc → UInt8,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (fun l => if c.isTg l then tm l else ms g l) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {g : Nat} (hg : g < c.groups.size) {done : List Nat} (hdlt : ∀ h ∈ done, h < c.groups.size) (hgnd : g ∉ done)
    {mCur mStart : Loc → UInt8} (hdev : ∀ l, c.isTg l = false → mStart l = mCur l)
    (hinv : ∀ a, c.isTg a = false → (∀ h ∈ done, Wg h a → mCur a = ms (h + 1) a) ∧ ((∀ h ∈ done, ¬ Wg h a) → mCur a = m0 a)) :
    ∃ (fin : Config (MTh CTh M) Loc UInt8 Nat) (m2' : Loc → UInt8),
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g) mStart (fin.1, m2') ∧
      (∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
      ∀ a, c.isTg a = false →
        (∀ h ∈ g :: done, Wg h a → m2' a = ms (h + 1) a) ∧ ((∀ h ∈ g :: done, ¬ Wg h a) → m2' a = m0 a) := by
  have hprefix := ms_prefix_eq_m0 hms0 fun k hk a hnt hnw => by
    obtain ⟨fin, hf2, hrf, -⟩ := hgr k hk (ms k)
    rw [show (fun l => if c.isTg l then ms k l else ms k l) = ms k from funext fun _ => by simp] at hrf
    rw [← hf2 a hnt]; exact runFp_unchanged hrf hnw
  obtain ⟨fin, hf2, hrf, hdn⟩ := hgr g hg mStart
  have hag : ∀ a, Rg g a ∨ Wg g a → mStart a = (if c.isTg a then mStart a else ms g a) := fun a ha => by
    cases ht : c.isTg a with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdev a ht]
      have hnw_done : ∀ h ∈ done, ¬ Wg h a := fun h hh hwh =>
        ha.elim (hdisj h g (hdlt h hh) hg (fun he => hgnd (he ▸ hh)) a ht hwh).1
          (hdisj h g (hdlt h hh) hg (fun he => hgnd (he ▸ hh)) a ht hwh).2
      have hnw_pre : ∀ h < g, ¬ Wg h a := fun h hh hwh =>
        ha.elim (hdisj h g (by omega) hg (by omega) a ht hwh).1 (hdisj h g (by omega) hg (by omega) a ht hwh).2
      rw [(hinv a ht).2 hnw_done, hprefix g (by omega) a ht hnw_pre]
  obtain ⟨m2', hrf', hm2'⟩ := runFp_frame hrf hag
  refine ⟨fin, m2', hrf', hdn, fun a ht => ⟨fun h hh hwh => ?_, fun hnw => ?_⟩⟩
  · rcases List.mem_cons.mp hh with rfl | hh'
    · rw [(hm2' a).1 hwh, hf2 a ht]
    · rw [((hm2' a).2 (hdisj h g (hdlt h hh') hg (fun he => hgnd (he ▸ hh')) a ht hwh).2).1, hdev a ht]
      exact (hinv a ht).1 h hh' hwh
  · rw [((hm2' a).2 (hnw g List.mem_cons_self)).1, hdev a ht]
    exact (hinv a ht).2 fun h hh => hnw h (List.mem_cons_of_mem _ hh)

theorem order_exec_det {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hms0 : ms 0 = m0)
    (hdisj : ∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a, c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a)
    (hgr : ∀ g < c.groups.size, ∀ tm : Loc → UInt8,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (fun l => if c.isTg l then tm l else ms g l) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {order : List Nat} (hnd : order.Nodup) (hmem : ∀ g, g ∈ order ↔ g < c.groups.size) {mf : Loc → UInt8} (hex : OrderExec c M order m0 mf) :
    ∀ a, c.isTg a = false → mf a = ms c.groups.size a := by
  have hstep_unch : ∀ g < c.groups.size, ∀ a, c.isTg a = false → ¬ Wg g a → ms (g + 1) a = ms g a := fun g hg a hnt hnw => by
    obtain ⟨fin, hf2, hrf, -⟩ := hgr g hg (ms g)
    rw [show (fun l => if c.isTg l then ms g l else ms g l) = ms g from funext fun _ => by simp] at hrf
    rw [← hf2 a hnt]; exact runFp_unchanged hrf hnw
  have hprefix := ms_prefix_eq_m0 hms0 hstep_unch
  have hkeep : ∀ g (hg : g < c.groups.size) a, c.isTg a = false → Wg g a → ∀ k, g < k → k ≤ c.groups.size → ms k a = ms (g + 1) a := by
    intro g hg a hnt hwg k; induction k with
    | zero => intro; omega
    | succ k ih =>
      intro hlt hle; by_cases hkg : k = g
      · subst hkg; rfl
      · rw [hstep_unch k (by omega) a hnt (hdisj g k hg (by omega) (by omega) a hnt hwg).2]; exact ih (by omega) (by omega)
  have hwalk : ∀ (rest done : List Nat) (mCur mf : Loc → UInt8), OrderExec c M rest mCur mf →
      rest.Nodup → (∀ g ∈ rest, g < c.groups.size) → (∀ g ∈ done, g < c.groups.size) → (∀ g ∈ rest, g ∉ done) →
      (∀ a, c.isTg a = false → (∀ g ∈ done, Wg g a → mCur a = ms (g + 1) a) ∧ ((∀ g ∈ done, ¬ Wg g a) → mCur a = m0 a)) →
      ∀ a, c.isTg a = false → (∀ g ∈ rest ++ done, Wg g a → mf a = ms (g + 1) a) ∧ ((∀ g ∈ rest ++ done, ¬ Wg g a) → mf a = m0 a) := by
    intro rest; induction rest with
    | nil => intro _ _ _ hex' _ _ _ _ hinv; cases hex'; exact hinv
    | cons g gs ih =>
      intro done mCur mf hex' hnd' hlt' hdlt hdisj_done hinv
      cases hex' with
      | @cons _ _ _ mStart _ d hdev hst hhalt hrest =>
        have hg := hlt' g List.mem_cons_self; have hnd_cons := List.nodup_cons.mp hnd'
        obtain ⟨fin, m2', hrf', hdn, hinv'⟩ := order_step_frame M hms0 hdisj hgr hg hdlt (hdisj_done g List.mem_cons_self) hdev hinv
        have hres := ih (g :: done) d.2 mf hrest hnd_cons.2 (fun h hh => hlt' h (List.mem_cons_of_mem _ hh))
          (fun h hh => (List.mem_cons.mp hh).elim (· ▸ hg) (hdlt h))
          (fun h hh hm => (List.mem_cons.mp hm).elim (fun e => hnd_cons.1 (e ▸ hh)) (hdisj_done h (List.mem_cons_of_mem _ hh)))
          ((group_end hrf'.toRunIn hdn hst hhalt).2 ▸ hinv')
        intro a ht; obtain ⟨h1, h2⟩ := hres a ht
        have hmem_iff : ∀ x, x ∈ (g :: gs) ++ done ↔ x ∈ gs ++ g :: done := fun _ => by simp [List.mem_append, List.mem_cons, or_left_comm]
        exact ⟨fun h hh => h1 h ((hmem_iff h).mp hh), fun hnw => h2 fun h hh => hnw h ((hmem_iff h).mpr hh)⟩
  have hfin := hwalk order [] m0 mf hex hnd (fun g hg => (hmem g).mp hg) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ _ => ⟨fun _ h => (nomatch h), fun _ => rfl⟩)
  intro a ht; obtain ⟨h1, h2⟩ := hfin a ht
  by_cases hexW : ∃ g < c.groups.size, Wg g a
  · obtain ⟨g, hg, hwg⟩ := hexW; rw [h1 g (by simp [(hmem g).mpr hg]) hwg]
    exact (hkeep g hg a ht hwg c.groups.size (by omega) (Nat.le_refl _)).symm
  · rw [h2 fun g hg h => hexW ⟨g, (hmem g).mp (by simpa using hg), h⟩]
    exact (hprefix c.groups.size (Nat.le_refl _) a ht fun g hg h => hexW ⟨g, hg, h⟩).symm

/-! ## Lifting into `Grid.dispatch` for concurrent interleaving determinism -/

abbrev TgLoc := Sem.GroupModelBridge.TgLoc
abbrev DevLoc := Sem.GroupModelBridge.DevLoc
def splitLoc (isTg : Loc → Bool) (l : Loc) : TgLoc isTg ⊕ DevLoc isTg := Sem.GroupModelBridge.splitLoc isTg l
def unsplitLoc (isTg : Loc → Bool) : TgLoc isTg ⊕ DevLoc isTg → Loc := Sem.GroupModelBridge.unsplitLoc isTg
theorem unsplit_split (isTg : Loc → Bool) (l : Loc) : unsplitLoc isTg (splitLoc isTg l) = l := Sem.GroupModelBridge.unsplitLoc_splitLoc isTg l
theorem split_unsplit (isTg : Loc → Bool) (x : TgLoc isTg ⊕ DevLoc isTg) : splitLoc isTg (unsplitLoc isTg x) = x := Sem.GroupModelBridge.splitLoc_unsplitLoc isTg x
def remerge (isTg : Loc → Bool) (tm : TgLoc isTg → UInt8) (D : DevLoc isTg → UInt8) (l : Loc) : UInt8 := Grid.merge tm D (splitLoc isTg l)
theorem remerge_eq_merge_comp (isTg : Loc → Bool) (tm : TgLoc isTg → UInt8) (D : DevLoc isTg → UInt8) (x : TgLoc isTg ⊕ DevLoc isTg) :
    remerge isTg tm D (unsplitLoc isTg x) = Grid.merge tm D x := by rw [remerge, split_unsplit]
def liftKernel {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat) :
    Kernel σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat T C R Nat := Sem.GroupModelBridge.liftKernel isTg K
def Ctx.gridOf (c : Ctx) (M : Type) [Inhabited M] := Grid.dispatch (fun g => liftKernel c.isTg (c.kernelOf M g)) (List.range c.groups.size)

section LiftLemmas
variable {σ T C R : Type} (isTg : Loc → Bool) (K : Kernel σ Loc UInt8 Nat T C R Nat)

private theorem liftKernel_step_rd_inv {s : σ} {x : TgLoc isTg ⊕ DevLoc isTg} {k : UInt8 → σ} (h : (liftKernel isTg K).step s = .rd x k) :
    K.step s = .rd (unsplitLoc isTg x) k ∧ splitLoc isTg (unsplitLoc isTg x) = x := by
  simp only [liftKernel, Sem.GroupModelBridge.liftKernel] at h
  cases h0 : K.step s with
  | rd _ _ => rw [h0] at h; simp only [Sem.GroupModelBridge.liftAct, PAct.rd.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨by rw [unsplitLoc, Sem.GroupModelBridge.unsplitLoc_splitLoc], split_unsplit isTg _⟩
  | _ => rw [h0] at h; cases h

private theorem liftKernel_step_wr_inv {s : σ} {x : TgLoc isTg ⊕ DevLoc isTg} {v : UInt8} {n : σ} (h : (liftKernel isTg K).step s = .wr x v n) :
    K.step s = .wr (unsplitLoc isTg x) v n ∧ splitLoc isTg (unsplitLoc isTg x) = x := by
  simp only [liftKernel, Sem.GroupModelBridge.liftKernel] at h
  cases h0 : K.step s with
  | wr _ _ _ => rw [h0] at h; simp only [Sem.GroupModelBridge.liftAct, PAct.wr.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨by rw [unsplitLoc, Sem.GroupModelBridge.unsplitLoc_splitLoc], split_unsplit isTg _⟩
  | _ => rw [h0] at h; cases h

private theorem liftKernel_step_coll_inv {s : σ} {t : T} {c0 : C} {k : R → σ} (h : (liftKernel isTg K).step s = .coll t c0 k) :
    K.step s = .coll t c0 k := by simp only [liftKernel, Sem.GroupModelBridge.liftKernel] at h; cases h0 : K.step s <;> rw [h0] at h <;> simp_all [Sem.GroupModelBridge.liftAct]

private theorem liftKernel_step_bar_inv {s : σ} {t : T} {n : σ} (h : (liftKernel isTg K).step s = .bar t n) :
    K.step s = .bar t n := by simp only [liftKernel, Sem.GroupModelBridge.liftKernel] at h; cases h0 : K.step s <;> rw [h0] at h <;> simp_all [Sem.GroupModelBridge.liftAct]

private theorem liftKernel_step_halt_inv {s : σ} (h : (liftKernel isTg K).step s = .halt) :
    K.step s = .halt := by simp only [liftKernel, Sem.GroupModelBridge.liftKernel] at h; cases h0 : K.step s <;> rw [h0] at h <;> simp_all [Sem.GroupModelBridge.liftAct]

theorem liftAct_part (S : Nat → σ) (g : Nat) : part (liftKernel isTg K) S g = part K S g := funext fun j => by
  unfold part liftKernel Sem.GroupModelBridge.liftKernel; cases h : K.step (S j) <;> simp [h, Sem.GroupModelBridge.liftAct, PAct.collC]

theorem liftAct_fire (S : Nat → σ) (g : Nat) (t : T) : fire (liftKernel isTg K) S g t = fire K S g t := funext fun j => by
  unfold fire; rw [liftAct_part]; cases part K S g j with
  | none => rfl
  | some _ =>
    have hcb : contribs (liftKernel isTg K) (part K S g) = contribs K (part K S g) := rfl
    rw [hcb]; simp only [liftKernel, Sem.GroupModelBridge.liftKernel]; cases K.step (S j) <;> simp [Sem.GroupModelBridge.liftAct, PAct.collK]

theorem liftAct_barFire (S : Nat → σ) : barFire (liftKernel isTg K) S = barFire K S := funext fun j => by
  unfold barFire; by_cases hj : j ∈ K.ids
  · simp only [liftKernel, Sem.GroupModelBridge.liftKernel, hj, ↓reduceIte]; cases K.step (S j) <;> simp [Sem.GroupModelBridge.liftAct, PAct.barN]
  · simp [liftKernel, Sem.GroupModelBridge.liftKernel, hj]

theorem liftKernel_run {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat} (h : Run K S0 m0 fin) :
    Run (liftKernel isTg K) S0 (fun x => m0 (unsplitLoc isTg x)) (fin.1, fun x => fin.2 (unsplitLoc isTg x)) := by
  rcases fin with ⟨_, _⟩; exact Sem.GroupModelBridge.liftKernel_run isTg K h

theorem unlift_pstep {c d : Config σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat} (h : Star (PStep (liftKernel isTg K)) c d) :
    Star (PStep K) (c.1, fun l => c.2 (splitLoc isTg l)) (d.1, fun l => d.2 (splitLoc isTg l)) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih ?_
    cases hs with
    | within hw =>
      apply PStep.within; cases hw with
      | @rd S m i x k hi hst =>
        obtain ⟨h0, hx⟩ := liftKernel_step_rd_inv isTg K hst
        simpa [hx] using WStep.rd (K := K) (S := S) (m := fun l => m (splitLoc isTg l)) hi h0
      | @wr S m i x v n hi hst =>
        obtain ⟨h0, hx⟩ := liftKernel_step_wr_inv isTg K hst
        rw [show (fun l => upd m x v (splitLoc isTg l)) = upd (fun l => m (splitLoc isTg l)) (unsplitLoc isTg x) v from funext fun l => by
          unfold upd; by_cases hl : l = unsplitLoc isTg x
          · subst hl; simp [hx]
          · simp [hl, show splitLoc isTg l ≠ x from fun he => hl (by rw [← he, unsplit_split])]]
        exact WStep.wr (K := K) hi h0
      | @coll S m g t hex hall =>
        rw [liftAct_fire]; obtain ⟨j, hj, hg, c0, k, hst⟩ := hex
        exact WStep.coll ⟨j, hj, hg, c0, k, liftKernel_step_coll_inv isTg K hst⟩
          fun j hj hg => (hall j hj hg).elim (fun h1 => .inl (liftKernel_step_halt_inv isTg K h1))
            (fun ⟨c0, k, h1⟩ => .inr ⟨c0, k, liftKernel_step_coll_inv isTg K h1⟩)
    | @bar S m t hb =>
      rw [liftAct_barFire]; exact PStep.bar fun j hj => let ⟨n, hn⟩ := hb j hj; ⟨n, liftKernel_step_bar_inv isTg K hn⟩

theorem pstep_to_solo {tm0 : TgLoc isTg → UInt8} {D0 : DevLoc isTg → UInt8} {S0 : Nat → σ} {d : Config σ Loc UInt8 Nat}
    (h : Star (PStep K) (S0, remerge isTg tm0 D0) d) :
    Star (Solo (Grid.single (liftKernel isTg K)) PUnit.unit) ((S0, tm0), D0) ((d.1, fun b => d.2 b.1), fun a => d.2 a.1) := by
  have h1 := Sem.GroupModelBridge.pstep_to_solo_dispatch isTg K (fun _ : PUnit => liftKernel isTg K) [PUnit.unit] PUnit.unit rfl h
  rw [show Sem.GroupModelBridge.tgView isTg (remerge isTg tm0 D0) = tm0 from funext fun b => by simp [Sem.GroupModelBridge.tgView, remerge, splitLoc, Sem.GroupModelBridge.splitLoc, b.2, Grid.merge],
      show Sem.GroupModelBridge.devView isTg (remerge isTg tm0 D0) = D0 from funext fun a => by simp [Sem.GroupModelBridge.devView, remerge, splitLoc, Sem.GroupModelBridge.splitLoc, a.2, Grid.merge]] at h1
  exact h1

end LiftLemmas

theorem solo_single_to_dispatch {σ T C R : Type} {isTg : Loc → Bool}
    (K : Nat → Kernel σ (TgLoc isTg ⊕ DevLoc isTg) UInt8 Nat T C R Nat) (tgs : List Nat) (k : Nat)
    {x y : ((Nat → σ) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)} (h : Star (Solo (Grid.single (K k)) PUnit.unit) x y) :
    Star (Solo (Grid.dispatch K tgs) k) x y := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => cases hs with | mk hmv => exact Star.tail ih (Solo.mk hmv)

theorem remerge_runFp {c : Ctx} (M : Type) [Inhabited M] {ms' : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgrTm : ∀ g < c.groups.size, ∀ tm : Loc → UInt8,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (fun l => if c.isTg l then tm l else ms' g l) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) :
    ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms' g a.1)) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  intro g hg
  obtain ⟨fin, hf2, hrf, hdn⟩ := hgrTm g hg (fun l => if h : c.isTg l = true then tm0 g ⟨l, h⟩ else 0)
  have hmeq : (fun l => if c.isTg l then (if h : c.isTg l = true then tm0 g ⟨l, h⟩ else 0) else ms' g l) =
      remerge c.isTg (tm0 g) (fun a => ms' g a.1) := funext fun l => by
    unfold remerge splitLoc Sem.GroupModelBridge.splitLoc; by_cases ht : c.isTg l = true <;> simp [ht, Grid.merge]
  exact ⟨fin, hf2, hmeq ▸ hrf, hdn⟩

theorem ctx_range_seqRun {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hms0 : ms 0 = m0) (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgr : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms g a.1)) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) :
    ∃ fin, SeqRun (c.gridOf M) (List.range c.groups.size) (fun g => (c.start M g, tm0 g), fun a => m0 a.1) fin ∧
      fin.2 = (fun a => ms c.groups.size a.1) ∧ ∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (fin.1 g).1 j = ⟨.done th', 0, #[]⟩ := by
  have hkeepS : ∀ {g : Nat} {ks : List Nat} {x y : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)},
      SeqRun (c.gridOf M) ks x y → g ∉ ks → y.1 g = x.1 g := by
    intro g ks x y hq hnk; induction hq with
    | nil => rfl
    | @cons _ _ S0 _ s0 _ _ _ _ _ ih0 => rw [ih0 (fun h => hnk (List.mem_cons_of_mem _ h))]; exact upd_other S0 s0 (fun he => hnk (he ▸ List.mem_cons_self))
  have hrem : ∀ n k, k + n = c.groups.size → ∀ (S : Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)),
      (∀ g, k ≤ g → g < c.groups.size → S g = (c.start M g, tm0 g)) →
      ∃ fin, SeqRun (c.gridOf M) ((List.range c.groups.size).drop k) (S, fun a => ms k a.1) fin ∧
        fin.2 = (fun a => ms c.groups.size a.1) ∧ ∀ g, k ≤ g → g < c.groups.size → ∀ j < groupSize c.groups[g]!, ∃ th', (fin.1 g).1 j = ⟨.done th', 0, #[]⟩ := by
    intro n; induction n with
    | zero =>
      intro k hk S _; have hke : k = c.groups.size := (by omega); subst hke; rw [List.drop_eq_nil_of_le (by simp)]
      exact ⟨(S, fun a => ms c.groups.size a.1), .nil _, rfl, fun _ h1 h2 => by omega⟩
    | succ n ih =>
      intro k hk S hS; rw [List.drop_eq_getElem_cons (by simp; omega)]; simp only [List.getElem_range]
      obtain ⟨fink, hf2k, hrfk, hdnk⟩ := hgr k (by omega)
      have hsolo_k : Star (Solo (c.gridOf M) k) (S k, fun a => ms k a.1) ((fink.1, fun b => fink.2 b.1), fun a => ms (k + 1) a.1) := by
        rw [hS k (Nat.le_refl _) (by omega)]
        have h1 := solo_single_to_dispatch (fun g => liftKernel c.isTg (c.kernelOf M g)) (List.range c.groups.size) k
          (pstep_to_solo c.isTg (c.kernelOf M k) (run_to_pstep hrfk.run))
        rwa [show (fun a : DevLoc c.isTg => fink.2 a.1) = fun a => ms (k + 1) a.1 from funext fun a => hf2k a.1 a.2] at h1
      have hdone_k : TGDone (liftKernel c.isTg (c.kernelOf M k)) (fink.1, fun b => fink.2 b.1) := fun j hj => by
        obtain ⟨_, hth'⟩ := hdnk j (List.mem_range.mp hj)
        have hst : (c.kernelOf M k).step (fink.1 j) = .halt := by rw [hth']; rfl
        simp [liftKernel, Sem.GroupModelBridge.liftKernel, hst, Sem.GroupModelBridge.liftAct]
      obtain ⟨fin, hsr, hf2, hdn⟩ := ih (k + 1) (by omega) (upd S k (fink.1, fun b => fink.2 b.1))
        fun g h1 h2 => by simp only [upd, show g ≠ k by omega, ↓reduceIte]; exact hS g (by omega) h2
      refine ⟨fin, SeqRun.cons hsolo_k hdone_k hsr, hf2, fun g h1 h2 => ?_⟩
      by_cases hgk : g = k
      · subst hgk
        rw [hkeepS hsr (fun hm => by obtain ⟨_, _, he⟩ := List.mem_drop_iff_getElem.mp hm; simp at he; omega)]; simp only [upd_same]; exact hdnk
      · exact hdn g (by omega) h2
  obtain ⟨fin, hseq, hf2, hdn⟩ := hrem c.groups.size 0 (by omega) (fun g => (c.start M g, tm0 g)) (fun _ _ _ => rfl)
  simp only [List.drop_zero, hms0] at hseq; exact ⟨fin, hseq, hf2, fun g hg => hdn g (Nat.zero_le _) hg⟩

theorem grid_det_of_runFp {c : Ctx} (M : Type) [Inhabited M] {m0 : Loc → UInt8} {ms : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!) (hms0 : ms 0 = m0)
    (hdisj : ∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a, c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a)
    (tm0 : Nat → TgLoc c.isTg → UInt8)
    (hgr : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g) (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms g a.1)) fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    {d : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)}
    (hd : Star (Grid.GStep (c.gridOf M)) (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d)
    (hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) :
    (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
    ∀ a : DevLoc c.isTg, d.2 a = ms c.groups.size a.1 := by
  let D0 : DevLoc c.isTg → UInt8 := fun a => m0 a.1
  let K : Nat → Kernel (MTh CTh M) (TgLoc c.isTg ⊕ DevLoc c.isTg) UInt8 Nat Nat CA Out Nat := fun g => liftKernel c.isTg (c.kernelOf M g)
  let tgs := List.range c.groups.size
  have hprefix := ms_prefix_eq_m0 hms0 fun g hg a hnt hnw => by
    obtain ⟨fin, hf2, hrf, -⟩ := hgr g hg; rw [← hf2 a hnt, runFp_unchanged hrf hnw]
    simp [remerge, splitLoc, Sem.GroupModelBridge.splitLoc, hnt, Grid.merge]
  have hsolo : ∀ g < c.groups.size, ∃ fin, RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
      (c.kernelOf M g) (c.start M g) (remerge c.isTg (tm0 g) D0) fin ∧ (∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
    intro g hg; obtain ⟨fin, _, hrf, hdn⟩ := hgr g hg
    obtain ⟨m2', hrf', _⟩ := runFp_frame (m2 := remerge c.isTg (tm0 g) D0) hrf fun a ha => by
      unfold remerge splitLoc Sem.GroupModelBridge.splitLoc; split
      · rfl
      · rename_i hnt; have hnt' := Bool.eq_false_iff.mpr hnt; simp only [Grid.merge]
        exact (hprefix g (by omega) a hnt' fun h hh hwh =>
          ha.elim (hdisj h g (by omega) hg (by omega) a hnt' hwh).1 (hdisj h g (by omega) hg (by omega) a hnt' hwh).2).symm
    exact ⟨(fin.1, m2'), hrf', hdn⟩
  have hne : ∀ k ∈ tgs, (K k).ids ≠ [] := fun k hk he => by
    have hlen : (K k).ids.length = 0 := by rw [he]; rfl
    rw [show (K k).ids = List.range (groupSize c.groups[k]!) from rfl, List.length_range] at hlen; have := hpos k (List.mem_range.mp hk); omega
  have hdev_acc : ∀ k (hk : k ∈ tgs) {Sk tmk Dk}, Star (Solo (c.gridOf M) k) ((c.start M k, tm0 k), D0) ((Sk, tmk), Dk) →
      ∀ tid ∈ (K k).ids, (∀ a kk, (K k).step (Sk tid) = .rd (.inr a) kk → Rg k a.1) ∧ (∀ a v n, (K k).step (Sk tid) = .wr (.inr a) v n → Wg k a.1) := by
    intro k hk Sk tmk Dk hst tid htid; obtain ⟨fink, hrfk, _⟩ := hsolo k (List.mem_range.mp hk)
    have hacc := runFp_access_bound (hne k hk) hrfk _ (unlift_pstep c.isTg (c.kernelOf M k) (solo_pstep (K k) (solo_dispatch K tgs k hst))) tid htid
    exact ⟨fun a kk hstep => hacc.1 a.1 kk (liftKernel_step_rd_inv c.isTg (c.kernelOf M k) hstep).1,
      fun a v n hstep => hacc.2 a.1 v n (liftKernel_step_wr_inv c.isTg (c.kernelOf M k) hstep).1⟩
  have hind : Grid.Indep (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0 := by
    intro i hi j hj hij a ⟨⟨Si, tmi⟩, Di, v, n, hst, hmv⟩
    cases hmv with | @wrDev _ _ tid _ _ n1 htid hstep =>
      obtain ⟨hnr, hnw⟩ := hdisj i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij a.1 a.2 ((hdev_acc i hi hst tid htid).2 a v n1 hstep)
      exact ⟨fun ⟨_, _, _, hstj, hmvj⟩ => match hmvj with | .rdDev htidj hstepj => hnr ((hdev_acc j hj hstj _ htidj).1 a _ hstepj),
        fun ⟨_, _, _, _, hstj, hmvj⟩ => match hmvj with | .wrDev htidj hstepj => hnw ((hdev_acc j hj hstj _ htidj).2 a _ _ hstepj)⟩
  obtain ⟨finSeq, hseq, hf2Seq, hdnSeq⟩ := ctx_range_seqRun M hms0 tm0 hgr
  have hdet : Grid.Det (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0 := fun g hg c1 c2 h1 hd1 h2 hd2 => by
    obtain ⟨_, hrfg, _⟩ := hsolo g (List.mem_range.mp hg)
    have hr := liftKernel_run c.isTg (c.kernelOf M g) hrfg.run
    rw [show (fun x => remerge c.isTg (tm0 g) D0 (unsplitLoc c.isTg x)) = Grid.merge (tm0 g) D0 from funext (remerge_eq_merge_comp c.isTg (tm0 g) D0)] at hr
    exact tg_det (K g) (hne g hg) hr (solo_dispatch K tgs g h1) hd1 (solo_dispatch K tgs g h2) hd2
  have hgrid_eq := Grid.grid_seq_det (c.gridOf M) (fun g => (c.start M g, tm0 g)) D0 hind hdet (order := tgs)
    (fun _ h => h) (fun _ h => h) List.nodup_range hseq hd (fun g hg => hdd g (List.mem_range.mp hg))
  exact ⟨fun g hg => by rw [hgrid_eq.1 g (List.mem_range.mpr hg)]; exact hdnSeq g hg, fun a => by rw [hgrid_eq.2, hf2Seq]⟩

end AIRLean.Prove
