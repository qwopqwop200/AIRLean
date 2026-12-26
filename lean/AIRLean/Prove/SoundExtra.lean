import AIRLean.Prove.Sound

/-! # Termination, deadlock-freedom, and total correctness for `Prove` -/

namespace AIRLean.Prove
open AIRLean.Epoch (Config upd upd_same upd_other)
open AIRLean.Phases
open AIRLean.Grid
open AIRLean.Sem.Group (Loc MTh kstep kernel)

inductive StarN {β : Type} (r : β → β → Prop) : Nat → β → β → Prop
  | zero (a : β) : StarN r 0 a a
  | tail {k : Nat} {a b c : β} : StarN r k a b → r b c → StarN r (k + 1) a c

theorem starN_to_star {β : Type} {r : β → β → Prop} {k : Nat} {a b : β} (h : StarN r k a b) : Star r a b := by
  induction h with | zero => exact Star.refl _ | tail _ hs ih => exact Star.tail ih hs

theorem star_to_starN {β : Type} {r : β → β → Prop} {a b : β} (h : Star r a b) : ∃ k, StarN r k a b := by
  induction h with | refl => exact ⟨0, StarN.zero _⟩ | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, StarN.tail hk hs⟩

theorem starN_trans {β : Type} {r : β → β → Prop} {k1 k2 : Nat} {a b c : β} (h1 : StarN r k1 a b) (h2 : StarN r k2 b c) :
    StarN r (k1 + k2) a c := by
  induction h2 with | zero => simpa using h1 | tail _ hs ih => rw [← Nat.add_assoc]; exact StarN.tail (ih h1) hs

theorem starN_head {β : Type} {r : β → β → Prop} {k : Nat} {a b c : β} (h1 : r a b) (h2 : StarN r k b c) :
    StarN r (k + 1) a c := by have := starN_trans (StarN.tail (StarN.zero a) h1) h2; rwa [Nat.add_comm] at this

section PhasesTerm
variable {σ α V ι T C R G : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

omit [DecidableEq ι] in
private theorem sum_map_le {f g : ι → Nat} : ∀ (l : List ι), (∀ j ∈ l, f j ≤ g j) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: tl, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self; have := sum_map_le tl fun j hj => h j (List.mem_cons_of_mem _ hj); omega

omit [DecidableEq ι] in
private theorem sum_map_lt {f g : ι → Nat} : ∀ (l : List ι), (∀ j ∈ l, f j ≤ g j) → (∃ i ∈ l, f i < g i) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hi, _⟩ => nomatch hi
  | x :: tl, hle, ⟨i, hi, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]; have htl := fun j hj => hle j (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.mp hi with rfl | hmem
    · have := sum_map_le tl htl; omega
    · have := hle x List.mem_cons_self; have := sum_map_lt tl htl ⟨i, hmem, hlt⟩; omega

private theorem liftN (x0 : XCfg σ α V T C ι) {k : Nat} {d : Config σ α V ι} (h : StarN (WStep K) k (x0.S, x0.m) d) :
    ∃ x, StarN (XStep K) k x0 x ∧ (x.S, x.m) = d := by
  generalize hc0 : (x0.S, x0.m) = c0 at h
  induction h with
  | zero => exact ⟨x0, StarN.zero _, hc0⟩
  | tail _ hs ih =>
    obtain ⟨⟨_, _, _⟩, hx, he⟩ := ih hc0; simp only at he; subst he
    cases hs with
    | rd hi hst => exact ⟨_, StarN.tail hx (XStep.rd hi hst), rfl⟩
    | wr hi hst => exact ⟨_, StarN.tail hx (XStep.wr hi hst), rfl⟩
    | coll hex hall => exact ⟨_, StarN.tail hx (XStep.coll hex hall), rfl⟩

private theorem xstep_hist_sum_lt {x y : XCfg σ α V T C ι} (hs : XStep K x y) :
    (K.ids.map (fun i => (x.H i).length)).sum < (K.ids.map (fun i => (y.H i).length)).sum := by
  cases hs with
  | @rd _ _ _ i _ _ hi _ | @wr _ _ _ i _ _ _ hi _ =>
    exact sum_map_lt K.ids (fun j _ => by by_cases hji : j = i <;> simp [upd, hji]) ⟨i, hi, by simp [upd_same]⟩
  | @coll S _ _ g _ hex _ =>
    obtain ⟨j0, hj0, hg0, _, _, hst0⟩ := hex
    refine sum_map_lt K.ids (fun j _ => ?_) ⟨j0, hj0, by simp [fireH_of_some K (part_of_coll K hj0 hg0 hst0)]⟩
    cases hp : part K S g j
    · simp [fireH_of_none K hp]
    · simp [fireH_of_some K hp]

private theorem xstarN_hist_sum {S0 : ι → σ} {m0 : α → V} {k : Nat} {y : XCfg σ α V T C ι}
    (h : StarN (XStep K) k (XCfg.start S0 m0) y) : k ≤ (K.ids.map (fun i => (y.H i).length)).sum := by
  generalize XCfg.start S0 m0 = x0 at h
  induction h with | zero => exact Nat.zero_le _ | tail _ hs ih => have := xstep_hist_sum_lt K hs; omega

theorem starN_split {k : Nat} {x d : Config σ α V ι} (h : StarN (PStep K) k x d) :
    StarN (WStep K) k x d ∨
    ∃ k1 k2 y t, k = k1 + 1 + k2 ∧ StarN (WStep K) k1 x y ∧
      (∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n) ∧ StarN (PStep K) k2 (barFire K y.1, y.2) d := by
  induction h with
  | zero => exact .inl (StarN.zero _)
  | tail _ hs ih =>
    rcases ih with h1 | ⟨k1, k2, y, t, hk, hy, hbar, hrest⟩
    · cases hs with
      | within hw => exact .inl (StarN.tail h1 hw)
      | @bar S m t hbar => exact .inr ⟨_, 0, (S, m), t, rfl, h1, hbar, StarN.zero _⟩
    · exact .inr ⟨k1, k2 + 1, y, t, by omega, hy, hbar, StarN.tail hrest hs⟩

theorem epoch_step_bound {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
    {k : Nat} {d : Config σ α V ι} (hd : StarN (WStep K) k (S0, m0) d) : k ≤ (K.ids.map (fun i => (c.H i).length)).sum := by
  obtain ⟨y, hyN, _⟩ := liftN K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, _⟩ := track K hc hcs hrf (starN_to_star hyN)
  have := xstarN_hist_sum K hyN
  have := sum_map_le K.ids (f := fun i => (y.H i).length) (g := fun i => (c.H i).length) (fun i hi => (hsuf i hi).length_le); omega

theorem run_step_bound (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (hr : Run K S0 m0 fin) :
    ∃ B : Nat, ∀ k d, StarN (PStep K) k (S0, m0) d → k ≤ B := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    refine ⟨(K.ids.map (fun i => (c.H i).length)).sum, fun k d hd => ?_⟩
    have hcs : Stopped K c.S := fun i hi => .inl (hch i hi)
    rcases starN_split K hd with h1 | ⟨_, _, y, t, _, hy, hbar, _⟩
    · exact epoch_step_bound K hc hcs hrf h1
    · have heq := epoch_det K hc hcs hrf (starN_to_star hy) (fun i hi => .inr ⟨t, hbar i hi⟩)
      obtain ⟨_, hn⟩ := hbar i0 hi0; rw [heq, hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    obtain ⟨B2, hB2⟩ := ih
    refine ⟨(K.ids.map (fun i => (c.H i).length)).sum + 1 + B2, fun k d hd => ?_⟩
    have hcs : Stopped K c.S := fun i hi => .inr ⟨t, hcb i hi⟩
    rcases starN_split K hd with h1 | ⟨k1, k2, y, t', hk, hy, hbar, hrest⟩
    · have := epoch_step_bound K hc hcs hrf h1; omega
    · have := epoch_step_bound K hc hcs hrf hy
      rw [epoch_det K hc hcs hrf (starN_to_star hy) (fun i hi => .inr ⟨t', hbar i hi⟩)] at hrest
      have := hB2 k2 d hrest; omega

theorem epoch_progress {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) : (Stopped K d.1 ∧ d = (c.S, c.m)) ∨ ∃ d', WStep K d d' := by
  by_cases hst : Stopped K d.1
  · exact .inl ⟨hst, epoch_det K hc hcs hrf hd hst⟩
  · right
    obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd; obtain ⟨hsuf, _⟩ := track K hc hcs hrf hy
    obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc; obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    by_cases hmem_op : ∃ i ∈ K.ids, (∃ a k, K.step (y.S i) = .rd a k) ∨ (∃ a v n, K.step (y.S i) = .wr a v n)
    · obtain ⟨i, hi, ⟨a, k, hstep⟩ | ⟨a, v, n, hstep⟩⟩ := hmem_op
      · exact ⟨_, WStep.rd hi hstep⟩
      · exact ⟨_, WStep.wr hi hstep⟩
    · obtain ⟨i, hi, hni⟩ : ∃ i, ∃ (_ : i ∈ K.ids), ¬ (K.step (y.S i) = .halt ∨ ∃ t n, K.step (y.S i) = .bar t n) := by
        simpa only [Stopped, Classical.not_forall] using hst
      obtain ⟨t, ci, ki, hsti⟩ : ∃ t ci ki, K.step (y.S i) = .coll t ci ki := by
        cases hsi : K.step (y.S i) with
        | rd a k => exact absurd ⟨i, hi, .inl ⟨a, k, hsi⟩⟩ hmem_op
        | wr a v n => exact absurd ⟨i, hi, .inr ⟨a, v, n, hsi⟩⟩ hmem_op
        | coll t ci ki => exact ⟨t, ci, ki, rfl⟩
        | bar t n => exact absurd (.inr ⟨t, n, hsi⟩) hni
        | halt => exact absurd (.inl hsi) hni
      let g := K.gid i; obtain ⟨Ly, hLy, _⟩ := hGy g; obtain ⟨Lc, hLc, _⟩ := hGc g
      have hL_eq : ∀ {L : List (T × (ι → Option C))} {S : ι → σ} {H : ι → List (Ev V T C ι)},
          (∀ j ∈ K.ids, K.gid j = g → ∃ pre, L = pre ++ colls (H j) ∧ (pre = [] ∨ K.step (S j) = .halt) ∧ ∀ fr ∈ pre, fr.2 j = none) →
          ∀ j ∈ K.ids, K.gid j = g → K.step (S j) ≠ .halt → L = colls (H j) := fun hL j hj hg hnh => by
        obtain ⟨pre, hpre, hor, _⟩ := hL j hj hg; rcases hor with rfl | h
        · simpa using hpre
        · exact absurd h hnh
      have hnext_coll : ∀ j ∈ K.ids, K.gid j = g → ∀ tj cj kj, K.step (y.S j) = .coll tj cj kj → ∃ fr A, fr.1 = tj ∧ Lc = A ++ fr :: Ly := by
        intro j hj hg tj cj kj hstj; obtain ⟨⟨mj, hrep⟩, _⟩ := hWy j hj
        obtain ⟨q, e, z, hce, hr⟩ := next_ev K hWc hcs hj (hsuf j hj) hrep (by simp [hstj])
        obtain ⟨fr, rfl, _⟩ := rstep_coll K hstj hr; obtain ⟨_, _, _, _, hrep', hst', _⟩ := (hWc j hj).2 q fr (y.H j) hce
        rw [hrep] at hrep'; cases hrep'; rw [hstj] at hst'; cases hst'
        obtain ⟨prc, hprc, _, _⟩ := hLc j hj hg
        exact ⟨fr, prc ++ colls q, rfl, by rw [hprc, hce]; simp [hL_eq hLy j hj hg (by simp [hstj])]⟩
      obtain ⟨fri, Ai, hfri_t, hAi⟩ := hnext_coll i hi rfl t ci ki hsti
      refine ⟨_, WStep.coll (g := g) (t := t) ⟨i, hi, rfl, ci, ki, hsti⟩ (fun j hj hg => ?_)⟩
      cases hstj : K.step (y.S j) with
      | rd a k => exact absurd ⟨j, hj, .inl ⟨a, k, hstj⟩⟩ hmem_op
      | wr a v n => exact absurd ⟨j, hj, .inr ⟨a, v, n, hstj⟩⟩ hmem_op
      | halt => exact .inl rfl
      | bar tb nb =>
        exfalso; obtain ⟨⟨_, hrep⟩, _⟩ := hWy j hj; obtain ⟨⟨_, hrc⟩, _⟩ := hWc j hj
        have hcj := stopped_eq K hWc hj (hsuf j hj) hrep (.inr ⟨tb, nb, hstj⟩)
        have hSj : c.S j = y.S j := by rw [hcj, hrep] at hrc; exact (Prod.mk.inj (Option.some.inj hrc)).1.symm
        have hlen := congrArg List.length hAi
        rw [hL_eq hLc j hj hg (by simp [hSj, hstj]), hcj, ← hL_eq hLy j hj hg (by simp [hstj])] at hlen; simp at hlen; omega
      | coll tj cj kj =>
        obtain ⟨frj, Aj, hfrj_t, hAj⟩ := hnext_coll j hj hg tj cj kj hstj; rw [hAi] at hAj
        have hte : tj = t := by rw [← hfrj_t, ← append_cons_cancel hAj, hfri_t]
        subst hte; exact .inr ⟨cj, kj, rfl⟩

theorem run_progress (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (hr : Run K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → ((∀ i ∈ K.ids, K.step (d.1 i) = .halt) ∧ d = fin) ∨ ∃ d', PStep K d d' := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    intro d hd; have hcs : Stopped K c.S := fun i hi => .inl (hch i hi)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · exact (epoch_progress K hc hcs hrf h1).elim (fun ⟨_, he⟩ => .inl ⟨by rw [he]; exact hch, he⟩) (fun ⟨d', hw⟩ => .inr ⟨d', PStep.within hw⟩)
    · have heq := epoch_det K hc hcs hrf hy (fun i hi => .inr ⟨t, hbar i hi⟩)
      obtain ⟨_, hn⟩ := hbar i0 hi0; rw [heq, hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    intro d hd; have hcs : Stopped K c.S := fun i hi => .inr ⟨t, hcb i hi⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · exact (epoch_progress K hc hcs hrf h1).elim (fun ⟨_, he⟩ => .inr ⟨_, he ▸ PStep.bar hcb⟩) (fun ⟨d', hw⟩ => .inr ⟨d', PStep.within hw⟩)
    · rw [epoch_det K hc hcs hrf hy (fun i hi => .inr ⟨t', hbar i hi⟩)] at hrest; exact ih d hrest

theorem run_terminates_all (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (hr : Run K S0 m0 fin) :
    ∃ B : Nat, (∀ k d, StarN (PStep K) k (S0, m0) d → k ≤ B) ∧
      (∀ d, Star (PStep K) (S0, m0) d → ∃ m ≤ B, StarN (PStep K) m d fin) ∧ (∀ i ∈ K.ids, K.step (fin.1 i) = .halt) := by
  have hfin_halt : ∀ i ∈ K.ids, K.step (fin.1 i) = .halt := by induction hr with | last _ _ hch _ => exact hch | next _ _ _ _ _ _ ih => exact ih
  obtain ⟨B, hB⟩ := run_step_bound K hne hr
  have hreach : ∀ rem k d, StarN (PStep K) k (S0, m0) d → B - k ≤ rem → ∃ m ≤ rem, StarN (PStep K) m d fin := by
    intro rem; induction rem with
    | zero =>
      intro k d hd hrem; have hkB := hB k d hd
      rcases run_progress K hne hr d (starN_to_star hd) with ⟨_, rfl⟩ | ⟨d', hs⟩
      · exact ⟨0, Nat.le_refl _, StarN.zero _⟩
      · have := hB (k + 1) d' (StarN.tail hd hs); omega
    | succ rem ih =>
      intro k d hd hrem
      rcases run_progress K hne hr d (starN_to_star hd) with ⟨_, rfl⟩ | ⟨d', hs⟩
      · exact ⟨0, Nat.zero_le _, StarN.zero _⟩
      · obtain ⟨m, hm, hstep⟩ := ih (k + 1) d' (StarN.tail hd hs) (by omega); exact ⟨m + 1, by omega, starN_head hs hstep⟩
  exact ⟨B, hB, fun d hd => let ⟨k, hk⟩ := star_to_starN hd; hreach B k d hk (by omega), hfin_halt⟩

end PhasesTerm

/-! ## Total correctness of `airlean prove` -/

theorem prove_sound_terminates_seq {c : Ctx} {s : Sym} (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0) :
    ∃ ms : Nat → Loc → UInt8, ms 0 = m0 ∧ Ensures s m0 (ms c.groups.size) ∧
      ∀ g < c.groups.size, ∃ fin, fin.2 = ms (g + 1) ∧
        RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g) (ms g) fin ∧
        Star (PStep (c.kernelOf M g)) (c.start M g, ms g) fin ∧
        (∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        (0 < groupSize c.groups[g]! → ∃ B : Nat,
          (∀ k d, StarN (PStep (c.kernelOf M g)) k (c.start M g, ms g) d → k ≤ B) ∧
          (∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d → ∃ m ≤ B, StarN (PStep (c.kernelOf M g)) m d fin)) := by
  obtain ⟨ms', _, _, h0', hens', -, -, hgr, -⟩ := prove_sound_core_any hs hok M m0 hfix hreq
  refine ⟨ms', h0', hens', fun g hg => ?_⟩
  obtain ⟨fin, hf2, hrf, hdn⟩ := hgr g hg
  refine ⟨fin, hf2, hrf.toRunIn, run_to_pstep hrf.run, hdn, fun hpos => ?_⟩
  have hne : (c.kernelOf M g).ids ≠ [] := fun he => by
    have hlen : (c.kernelOf M g).ids.length = 0 := by rw [he]; rfl
    rw [show (c.kernelOf M g).ids = List.range (groupSize c.groups[g]!) from rfl, List.length_range] at hlen; omega
  obtain ⟨B, hB, hreach, _⟩ := run_terminates_all (c.kernelOf M g) hne hrf.run; exact ⟨B, hB, hreach⟩

theorem prove_sound_terminates_order {c : Ctx} {s : Sym} (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (order : List Nat) (hnd : order.Nodup) (hmem : ∀ g, g ∈ order ↔ g < c.groups.size) :
    ∃ mf, OrderExec c M order m0 mf ∧ Ensures s m0 mf := by
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ := prove_sound_core_any hs hok M m0 hfix hreq
  have hbuild : ∀ (rest done : List Nat) (mCur : Loc → UInt8),
      rest.Nodup → (∀ g ∈ rest, g < c.groups.size) → (∀ g ∈ done, g < c.groups.size) → (∀ g ∈ rest, g ∉ done) →
      (∀ a, c.isTg a = false → (∀ g ∈ done, Wg g a → mCur a = ms' (g + 1) a) ∧ ((∀ g ∈ done, ¬ Wg g a) → mCur a = m0 a)) →
      ∃ mf, OrderExec c M rest mCur mf := by
    intro rest; induction rest with
    | nil => intro _ mCur _ _ _ _ _; exact ⟨mCur, OrderExec.nil mCur⟩
    | cons g gs ih =>
      intro done mCur hnd' hlt' hdlt hdisj_done hinv
      have hg := hlt' g List.mem_cons_self; obtain ⟨hg_not_gs, hnd_gs⟩ := List.nodup_cons.mp hnd'
      obtain ⟨fin, m2', hrf', hdn, hinv'⟩ := order_step_frame M h0' hdisj hgrTm hg hdlt (hdisj_done g List.mem_cons_self) (fun _ _ => rfl) hinv
      have hhalt : ∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (fin.1 j) = .halt := fun j hj => by
        obtain ⟨_, hth'⟩ := hdn j (List.mem_range.mp hj); rw [hth']; rfl
      obtain ⟨mf, hrest⟩ := ih (g :: done) m2' hnd_gs (fun h hh => hlt' h (List.mem_cons_of_mem _ hh))
        (fun h hh => (List.mem_cons.mp hh).elim (· ▸ hg) (hdlt h))
        (fun h hh hm => (List.mem_cons.mp hm).elim (fun e => hg_not_gs (e ▸ hh)) (hdisj_done h (List.mem_cons_of_mem _ hh))) hinv'
      exact ⟨mf, OrderExec.cons (fun _ _ => rfl) (run_to_pstep hrf'.run) hhalt hrest⟩
  obtain ⟨mf, hex⟩ := hbuild order [] m0 hnd (fun g hg => (hmem g).1 hg) (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm)
    (fun _ _ => ⟨fun _ hm => (nomatch hm), fun _ => rfl⟩)
  exact ⟨mf, hex, ensures_of_dev_eq hout (order_exec_det M h0' hdisj hgrTm hnd hmem hex) hens'⟩

theorem prove_sound_terminates_grid {c : Ctx} {s : Sym} (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!) (tm0 : Nat → TgLoc c.isTg → UInt8) :
    ∃ d, Star (Grid.GStep (c.gridOf M)) (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d ∧
      (∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) ∧
      (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
      ∀ tmF : TgLoc c.isTg → UInt8, Ensures s m0 (remerge c.isTg tmF d.2) := by
  obtain ⟨ms', Rg, Wg, h0', -, -, -, -, hgrTm⟩ := prove_sound_core_any hs hok M m0 hfix hreq
  obtain ⟨fin, hseq, -, -⟩ := ctx_range_seqRun M h0' tm0 (remerge_runFp M tm0 hgrTm)
  have hd := Grid.seq_reach (c.gridOf M) (fun _ h => h) hseq
  have hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (fin.1 g) :=
    fun g hg => Grid.seq_done (c.gridOf M) List.nodup_range hseq g (List.mem_range.mpr hg)
  obtain ⟨hdn, hens⟩ := prove_sound_grid hs hok M m0 hfix hreq hpos tm0 hd hdd
  exact ⟨fin, hd, hdd, hdn, hens⟩

end AIRLean.Prove
