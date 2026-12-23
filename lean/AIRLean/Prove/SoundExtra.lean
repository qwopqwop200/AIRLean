import AIRLean.Prove.Sound

/-!
# Termination, deadlock-freedom, and total correctness for `Prove`

Closes the partial-correctness gap of `Prove/Sound.lean` (and the termination/deadlock-freedom
gap of `Model/Phases.lean` for checked runs):

1. **General step-boundedness and deadlock-freedom for `Phases.Run`**:
   - `epoch_step_bound`, `run_step_bound`: for any checked run `Phases.Run K S0 m0 fin`
     (`K.ids ≠ []`), there is an explicit finite step bound `B : Nat` such that EVERY
     `StarN (PStep K) k (S0, m0) d` satisfies `k ≤ B` (no infinite execution under any schedule).
   - `epoch_progress`, `run_progress`: every reachable state `d` either has all threads halted
     (and equals `fin`) or has an enabled `PStep K d d'` (deadlock-freedom under every schedule).
   - `run_terminates_all`: combining step-boundedness and deadlock-freedom, every reachable state
     `d` reaches `fin` in `≤ B` steps under `PStep K` (total termination of every schedule).
2. **Eliminating the `hrun` / `OrderExec` / `Grid.GStep` existence hypotheses of `Prove/Sound.lean`**:
   - `prove_sound_terminates_seq`: removes the `hrun` hypothesis of `prove_sound` /
     `prove_sound_sliced`, proving unconditionally that a terminating sequential memory trajectory
     `ms` exists, every threadgroup has a complete halting execution (and for `0 < groupSize`,
     every schedule is step-bounded and deadlock-free), every thread returns `.done`, and
     `Ensures s m0 (ms c.groups.size)` holds.
   - `prove_sound_terminates_order`: removes the `OrderExec` existence hypothesis of
     `prove_sound_order_indep`, proving unconditionally that for ANY permutation `order` of
     `0 ..< c.groups.size`, a terminating `OrderExec c M order m0 mf` exists and satisfies
     `Ensures s m0 mf`.
   - `prove_sound_terminates_grid`: removes the `Grid.GStep` existence hypothesis of
     `prove_sound_grid`, proving unconditionally that a complete concurrent `Grid.GStep` execution
     exists, every thread returns `.done`, and `Ensures s m0` holds on the final device memory.
-/

namespace AIRLean.Prove
open AIRLean.Epoch (Config upd upd_same upd_other)
open AIRLean.Phases
open AIRLean.Grid
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-! ## Section 1: Exact-length executions (`StarN`) -/

/-- Exact `k`-step reflexive-transitive closure (tail form). -/
inductive StarN {β : Type} (r : β → β → Prop) : Nat → β → β → Prop
  | zero (a : β) : StarN r 0 a a
  | tail {k : Nat} {a b c : β} : StarN r k a b → r b c → StarN r (k + 1) a c

theorem starN_to_star {β : Type} {r : β → β → Prop} {k : Nat} {a b : β}
    (h : StarN r k a b) : Star r a b := by
  induction h with
  | zero => exact Star.refl _
  | tail _ hs ih => exact Star.tail ih hs

theorem star_to_starN {β : Type} {r : β → β → Prop} {a b : β}
    (h : Star r a b) : ∃ k, StarN r k a b := by
  induction h with
  | refl => exact ⟨0, StarN.zero _⟩
  | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, StarN.tail hk hs⟩

theorem starN_trans {β : Type} {r : β → β → Prop} {k1 k2 : Nat} {a b c : β}
    (h1 : StarN r k1 a b) (h2 : StarN r k2 b c) : StarN r (k1 + k2) a c := by
  induction h2 with
  | zero => simpa using h1
  | tail _ hs ih =>
    rw [← Nat.add_assoc]
    exact StarN.tail (ih h1) hs

theorem starN_head {β : Type} {r : β → β → Prop} {k : Nat} {a b c : β}
    (h1 : r a b) (h2 : StarN r k b c) : StarN r (k + 1) a c := by
  have h0 : StarN r 1 a b := StarN.tail (StarN.zero a) h1
  have := starN_trans h0 h2
  rwa [Nat.add_comm] at this

/-! ## Section 2: Step-boundedness and deadlock-freedom for `Phases.Run` -/

section PhasesTerm
variable {σ α V ι T C R G : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq G]
  (K : Kernel σ α V ι T C R G)

omit [DecidableEq ι] in
private theorem sum_map_le {f g : ι → Nat} : ∀ (l : List ι),
    (∀ j ∈ l, f j ≤ g j) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: tl, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le tl (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

omit [DecidableEq ι] in
private theorem sum_map_lt {f g : ι → Nat} : ∀ (l : List ι),
    (∀ j ∈ l, f j ≤ g j) → (∃ i ∈ l, f i < g i) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hi, _⟩ => nomatch hi
  | x :: tl, hle, ⟨i, hi, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | htl
    · have h2 := sum_map_le tl (fun j hj => hle j (List.mem_cons_of_mem _ hj))
      omega
    · have h1 := hle x List.mem_cons_self
      have h2 := sum_map_lt tl (fun j hj => hle j (List.mem_cons_of_mem _ hj)) ⟨i, htl, hlt⟩
      omega

private theorem liftN (x0 : XCfg σ α V T C ι) {k : Nat} {d : Config σ α V ι}
    (h : StarN (WStep K) k (x0.S, x0.m) d) :
    ∃ x, StarN (XStep K) k x0 x ∧ (x.S, x.m) = d := by
  generalize hc0 : (x0.S, x0.m) = c0 at h
  induction h with
  | zero => exact ⟨x0, StarN.zero _, hc0⟩
  | tail _ hs ih =>
    obtain ⟨⟨S, m, H⟩, hx, he⟩ := ih hc0
    simp only at he; subst he
    cases hs with
    | rd hi hst => exact ⟨_, StarN.tail hx (XStep.rd hi hst), rfl⟩
    | wr hi hst => exact ⟨_, StarN.tail hx (XStep.wr hi hst), rfl⟩
    | coll hex hall => exact ⟨_, StarN.tail hx (XStep.coll hex hall), rfl⟩

private theorem xstep_hist_sum_lt {x y : XCfg σ α V T C ι} (hs : XStep K x y) :
    (K.ids.map (fun i => (x.H i).length)).sum < (K.ids.map (fun i => (y.H i).length)).sum := by
  cases hs with
  | @rd S m H i a k hi _ =>
    refine sum_map_lt K.ids (fun j _ => ?_) ⟨i, hi, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [upd_same]
      · simp [upd, hji]
    · simp [upd_same]
  | @wr S m H i a v nx hi _ =>
    refine sum_map_lt K.ids (fun j _ => ?_) ⟨i, hi, ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [upd_same]
      · simp [upd, hji]
    · simp [upd_same]
  | @coll S m H g t hex _ =>
    obtain ⟨j0, hj0, hg0, c0, k0, hst0⟩ := hex
    refine sum_map_lt K.ids (fun j _ => ?_) ⟨j0, hj0, ?_⟩
    · cases hp : part K S g j with
      | none => simp [fireH_of_none K hp]
      | some _ => simp [fireH_of_some K hp]
    · have hp0 : part K S g j0 = some c0 := part_of_coll K hj0 hg0 hst0
      simp [fireH_of_some K hp0]

private theorem xstarN_hist_sum {S0 : ι → σ} {m0 : α → V} {k : Nat} {y : XCfg σ α V T C ι}
    (h : StarN (XStep K) k (XCfg.start S0 m0) y) :
    k ≤ (K.ids.map (fun i => (y.H i).length)).sum := by
  generalize XCfg.start S0 m0 = x0 at h
  induction h with
  | zero => exact Nat.zero_le _
  | tail _ hs ih =>
    have hlt := xstep_hist_sum_lt K hs
    omega

/-- Splitting a step-counted `PStep` execution at the first barrier. -/
theorem starN_split {k : Nat} {x d : Config σ α V ι} (h : StarN (PStep K) k x d) :
    StarN (WStep K) k x d ∨
    ∃ k1 k2 y t, k = k1 + 1 + k2 ∧ StarN (WStep K) k1 x y ∧
      (∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n) ∧
      StarN (PStep K) k2 (barFire K y.1, y.2) d := by
  induction h with
  | zero => exact .inl (StarN.zero _)
  | tail _ hs ih =>
    rcases ih with h1 | ⟨k1, k2, y, t, hk, hy, hbar, hrest⟩
    · cases hs with
      | within hw => exact .inl (StarN.tail h1 hw)
      | @bar S m t hbar =>
        exact .inr ⟨_, 0, (S, m), t, rfl, h1, hbar, StarN.zero _⟩
    · exact .inr ⟨k1, k2 + 1, y, t, by omega, hy, hbar, StarN.tail hrest hs⟩

/-- **Interval step bound.** Every execution of a checked race-free barrier interval takes at most
`∑_{i ∈ K.ids} (c.H i).length` steps. -/
theorem epoch_step_bound {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
    {k : Nat} {d : Config σ α V ι} (hd : StarN (WStep K) k (S0, m0) d) :
    k ≤ (K.ids.map (fun i => (c.H i).length)).sum := by
  obtain ⟨y, hyN, _⟩ := liftN K (XCfg.start S0 m0) hd
  have hy : XStar K (XCfg.start S0 m0) y := starN_to_star hyN
  obtain ⟨hsuf, _⟩ := track K hc hcs hrf hy
  have h1 := xstarN_hist_sum K hyN
  have h2 := sum_map_le K.ids (f := fun i => (y.H i).length) (g := fun i => (c.H i).length)
    (fun i hi => (hsuf i hi).length_le)
  omega

/-- **Whole-kernel step bound (no infinite executions under any schedule).** For any checked
`Phases.Run K S0 m0 fin` (`K.ids ≠ []`), there is an explicit finite bound `B` such that every
`PStep K` execution from `(S0, m0)` has length `≤ B`. -/
theorem run_step_bound (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : Run K S0 m0 fin) :
    ∃ B : Nat, ∀ k d, StarN (PStep K) k (S0, m0) d → k ≤ B := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    refine ⟨(K.ids.map (fun i => (c.H i).length)).sum, fun k d hd => ?_⟩
    have hcs : Stopped K c.S := fun i hi => .inl (hch i hi)
    rcases starN_split K hd with h1 | ⟨k1, _, y, t, _, hy, hbar, _⟩
    · exact epoch_step_bound K hc hcs hrf h1
    · have heq := epoch_det K hc hcs hrf (starN_to_star hy) (fun i hi => .inr ⟨t, hbar i hi⟩)
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [heq] at hn; rw [hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    obtain ⟨B2, hB2⟩ := ih
    refine ⟨(K.ids.map (fun i => (c.H i).length)).sum + 1 + B2, fun k d hd => ?_⟩
    have hcs : Stopped K c.S := fun i hi => .inr ⟨t, hcb i hi⟩
    rcases starN_split K hd with h1 | ⟨k1, k2, y, t', hk, hy, hbar, hrest⟩
    · have := epoch_step_bound K hc hcs hrf h1; omega
    · have h1 := epoch_step_bound K hc hcs hrf hy
      have heq := epoch_det K hc hcs hrf (starN_to_star hy) (fun i hi => .inr ⟨t', hbar i hi⟩)
      rw [heq] at hrest
      have h2 := hB2 k2 d hrest
      omega

/-- **Interval progress (deadlock-freedom inside a barrier interval).** Any reachable state `d`
of a checked race-free barrier interval is either `Stopped` (hence equals `(c.S, c.m)`) or has an
enabled `WStep K d d'`. -/
theorem epoch_progress {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) :
    (Stopped K d.1 ∧ d = (c.S, c.m)) ∨ ∃ d', WStep K d d' := by
  by_cases hst : Stopped K d.1
  · exact .inl ⟨hst, epoch_det K hc hcs hrf hd hst⟩
  · right
    obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
    obtain ⟨hsuf, _⟩ := track K hc hcs hrf hy
    obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    by_cases hmem_op : ∃ i ∈ K.ids,
        (∃ a k, K.step (y.S i) = .rd a k) ∨ (∃ a v n, K.step (y.S i) = .wr a v n)
    · obtain ⟨i, hi, ⟨a, k, hstep⟩ | ⟨a, v, n, hstep⟩⟩ := hmem_op
      · exact ⟨_, WStep.rd hi hstep⟩
      · exact ⟨_, WStep.wr hi hstep⟩
    · -- No thread is at `.rd` or `.wr`; pick a non-stopped thread `i` (must be at `.coll`)
      have hnot_all : ∃ i ∈ K.ids, ¬ (K.step (y.S i) = .halt ∨ ∃ t n, K.step (y.S i) = .bar t n) := by
        apply Classical.byContradiction
        intro hno
        apply hst
        intro i hi
        apply Classical.byContradiction
        intro hni
        exact hno ⟨i, hi, hni⟩
      obtain ⟨i, hi, hni⟩ := hnot_all
      have hcoll_i : ∃ t ci ki, K.step (y.S i) = .coll t ci ki := by
        cases hsi : K.step (y.S i) with
        | rd a k => exact absurd ⟨i, hi, .inl ⟨a, k, hsi⟩⟩ hmem_op
        | wr a v n => exact absurd ⟨i, hi, .inr ⟨a, v, n, hsi⟩⟩ hmem_op
        | coll t ci ki => exact ⟨t, ci, ki, rfl⟩
        | bar t n => exact absurd (.inr ⟨t, n, hsi⟩) hni
        | halt => exact absurd (.inl hsi) hni
      obtain ⟨t, ci, ki, hsti⟩ := hcoll_i
      let g := K.gid i
      obtain ⟨Ly, hLy, _⟩ := hGy g
      obtain ⟨Lc, hLc, _⟩ := hGc g
      have hnext_coll : ∀ j ∈ K.ids, K.gid j = g → ∀ tj cj kj, K.step (y.S j) = .coll tj cj kj →
          ∃ fr A, fr.1 = tj ∧ Lc = A ++ fr :: Ly := by
        intro j hj hg tj cj kj hstj
        obtain ⟨⟨mj, hrep⟩, _⟩ := hWy j hj
        obtain ⟨q, e, z, hce, hr⟩ := next_ev K hWc hcs hj (hsuf j hj) hrep (by simp [hstj])
        obtain ⟨fr, rfl, _⟩ := rstep_coll K hstj hr
        obtain ⟨s, mj', c'', k'', hrep', hst', _⟩ := (hWc j hj).2 q fr (y.H j) hce
        rw [hrep] at hrep'; cases hrep'
        rw [hstj] at hst'; cases hst'
        obtain ⟨pre, hpre, hor, _⟩ := hLy j hj hg
        have hpre_nil : pre = [] := by
          rcases hor with h | h
          · exact h
          · rw [hstj] at h; cases h
        subst hpre_nil
        obtain ⟨prc, hprc, _, _⟩ := hLc j hj hg
        refine ⟨fr, prc ++ colls q, rfl, ?_⟩
        rw [hprc, hce]; simp [hpre]
      obtain ⟨fri, Ai, hfri_t, hAi⟩ := hnext_coll i hi rfl t ci ki hsti
      refine ⟨_, WStep.coll (g := g) (t := t) ⟨i, hi, rfl, ci, ki, hsti⟩ (fun j hj hg => ?_)⟩
      cases hstj : K.step (y.S j) with
      | rd a k => exact absurd ⟨j, hj, .inl ⟨a, k, hstj⟩⟩ hmem_op
      | wr a v n => exact absurd ⟨j, hj, .inr ⟨a, v, n, hstj⟩⟩ hmem_op
      | halt => exact .inl rfl
      | bar tb nb =>
        exfalso
        obtain ⟨⟨mj, hrep⟩, _⟩ := hWy j hj
        obtain ⟨⟨mc, hrc⟩, _⟩ := hWc j hj
        have hcj : c.H j = y.H j := stopped_eq K hWc hj (hsuf j hj) hrep (.inr ⟨tb, nb, hstj⟩)
        have hSj : c.S j = y.S j := by
          rw [hcj, hrep] at hrc
          exact (Prod.mk.inj (Option.some.inj hrc)).1.symm
        obtain ⟨pre, hpre, hor, _⟩ := hLy j hj hg
        have hpre_nil : pre = [] := by
          rcases hor with h | h
          · exact h
          · rw [hstj] at h; cases h
        subst hpre_nil
        obtain ⟨prc, hprc, horc, _⟩ := hLc j hj hg
        have hprc_nil : prc = [] := by
          rcases horc with h | h
          · exact h
          · rw [hSj, hstj] at h; cases h
        subst hprc_nil
        have hlen := congrArg List.length hAi
        simp only [List.length_append, List.length_cons] at hlen
        have heq_L : Lc = Ly := by
          simp only [List.nil_append] at hpre hprc
          rw [hprc, hcj, ← hpre]
        rw [heq_L] at hlen
        omega
      | coll tj cj kj =>
        obtain ⟨frj, Aj, hfrj_t, hAj⟩ := hnext_coll j hj hg tj cj kj hstj
        rw [hAi] at hAj
        have hfr_eq : fri = frj := append_cons_cancel hAj
        have ht_eq : tj = t := by rw [← hfrj_t, ← hfr_eq, hfri_t]
        subst ht_eq
        exact .inr ⟨cj, kj, rfl⟩

/-- **Whole-kernel progress (deadlock-freedom under every schedule).** For any checked
`Phases.Run K S0 m0 fin` (`K.ids ≠ []`), every reachable state `d` either has all threads halted
(and `d = fin`) or has an enabled `PStep K d d'`. -/
theorem run_progress (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : Run K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d →
      ((∀ i ∈ K.ids, K.step (d.1 i) = .halt) ∧ d = fin) ∨ ∃ d', PStep K d d' := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hr with
  | @last S0 m0 c hc hch hrf =>
    intro d hd
    have hcs : Stopped K c.S := fun i hi => .inl (hch i hi)
    rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
    · rcases epoch_progress K hc hcs hrf h1 with ⟨_, rfl⟩ | ⟨d', hw⟩
      · exact .inl ⟨hch, rfl⟩
      · exact .inr ⟨d', PStep.within hw⟩
    · have heq := epoch_det K hc hcs hrf hy (fun i hi => .inr ⟨t, hbar i hi⟩)
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [heq] at hn; rw [hch i0 hi0] at hn; cases hn
  | @next S0 m0 fin c t hc hcb hrf _ ih =>
    intro d hd
    have hcs : Stopped K c.S := fun i hi => .inr ⟨t, hcb i hi⟩
    rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
    · rcases epoch_progress K hc hcs hrf h1 with ⟨_, rfl⟩ | ⟨d', hw⟩
      · exact .inr ⟨_, PStep.bar hcb⟩
      · exact .inr ⟨d', PStep.within hw⟩
    · have heq := epoch_det K hc hcs hrf hy (fun i hi => .inr ⟨t', hbar i hi⟩)
      rw [heq] at hrest
      exact ih d hrest

/-- **Total termination of every schedule for a checked `Phases.Run`.** There is a finite step
bound `B` such that:
1. every execution from `(S0, m0)` has length `≤ B` (no infinite execution);
2. every reachable state `d` reaches `fin` in `≤ B` further steps (no deadlock);
3. every thread is halted in `fin`. -/
theorem run_terminates_all (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : Run K S0 m0 fin) :
    ∃ B : Nat,
      (∀ k d, StarN (PStep K) k (S0, m0) d → k ≤ B) ∧
      (∀ d, Star (PStep K) (S0, m0) d → ∃ m ≤ B, StarN (PStep K) m d fin) ∧
      (∀ i ∈ K.ids, K.step (fin.1 i) = .halt) := by
  have hfin_halt : ∀ i ∈ K.ids, K.step (fin.1 i) = .halt := by
    induction hr with
    | last _ _ hch _ => exact hch
    | next _ _ _ _ _ _ ih => exact ih
  obtain ⟨B, hB⟩ := run_step_bound K hne hr
  have hreach : ∀ rem k d, StarN (PStep K) k (S0, m0) d → B - k ≤ rem →
      ∃ m ≤ rem, StarN (PStep K) m d fin := by
    intro rem
    induction rem with
    | zero =>
      intro k d hd hrem
      have hkB := hB k d hd
      rcases run_progress K hne hr d (starN_to_star hd) with ⟨_, rfl⟩ | ⟨d', hs⟩
      · exact ⟨0, Nat.le_refl _, StarN.zero _⟩
      · have := hB (k + 1) d' (StarN.tail hd hs); omega
    | succ rem ih =>
      intro k d hd hrem
      rcases run_progress K hne hr d (starN_to_star hd) with ⟨_, rfl⟩ | ⟨d', hs⟩
      · exact ⟨0, Nat.zero_le _, StarN.zero _⟩
      · obtain ⟨m, hm, hstep⟩ := ih (k + 1) d' (StarN.tail hd hs) (by omega)
        exact ⟨m + 1, by omega, starN_head hs hstep⟩
  refine ⟨B, hB, fun d hd => ?_, hfin_halt⟩
  obtain ⟨k, hk⟩ := star_to_starN hd
  exact hreach B k d hk (by omega)

end PhasesTerm

/-! ## Section 3: Total correctness of `airlean prove` (eliminating `hrun` / `OrderExec` / `GStep`) -/

private theorem prove_sound_core_of_ok {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0) :
    ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
      ms' 0 = m0 ∧ Ensures s m0 (ms' c.groups.size) ∧
      (∀ k l, s.specDag.outputs.get? k = some l → c.isTg l = false) ∧
      (∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a,
        c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
      (∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
          (c.kernelOf M g) (c.start M g) (ms' g) fin ∧
        ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
      (∀ g < c.groups.size, ∀ tm : Loc → UInt8,
        ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
          (c.kernelOf M g) (c.start M g)
          (fun l => if c.isTg l then tm l else ms' g l) fin ∧
        ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
  rcases hok with ⟨proof, hp⟩ | ⟨proofs, hp⟩
  · obtain ⟨hwf, hty, hv⟩ := proveOKSym_valid hs hp
    exact prove_sound_core hs hwf hty hv M m0 hfix hreq
  · obtain ⟨hwf, hty, hv⟩ := proveOKSliced_valid hs hp
    exact prove_sound_core hs hwf hty hv M m0 hfix hreq

/-- **Total sequential soundness of `airlean prove` (no `hrun` assumption).** For every valid
initial memory `m0` (`c.Fixed m0` and `Requires s m0`), there EXISTS a terminating sequential
execution `ms` (`ms 0 = m0`) across all threadgroups where:
- each threadgroup terminates with every thread at `.done` and `d.2 = ms (g + 1)`;
- whenever `0 < groupSize c.groups[g]!`, EVERY schedule of threadgroup `g` is step-bounded and
  deadlock-free (`run_terminates_all`), ending in that unique final state;
- `Ensures s m0 (ms c.groups.size)` holds. -/
theorem prove_sound_terminates_seq {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0) :
    ∃ ms : Nat → Loc → UInt8, ms 0 = m0 ∧ Ensures s m0 (ms c.groups.size) ∧
      ∀ g < c.groups.size,
        ∃ fin, fin.2 = ms (g + 1) ∧
          RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g) (ms g) fin ∧
          Star (PStep (c.kernelOf M g)) (c.start M g, ms g) fin ∧
          (∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
          (0 < groupSize c.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c.kernelOf M g)) k (c.start M g, ms g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
                ∃ m ≤ B, StarN (PStep (c.kernelOf M g)) m d fin)) := by
  obtain ⟨ms', _, _, h0', hens', -, -, hgr, -⟩ :=
    prove_sound_core_of_ok hs hok M m0 hfix hreq
  refine ⟨ms', h0', hens', fun g hg => ?_⟩
  obtain ⟨fin, hf2, hrf, hdn⟩ := hgr g hg
  refine ⟨fin, hf2, hrf.toRunIn, run_to_pstep hrf.run, hdn, fun hpos => ?_⟩
  have hne : (c.kernelOf M g).ids ≠ [] := by
    intro he
    have hlen : (c.kernelOf M g).ids.length = 0 := by rw [he]; rfl
    have hids : (c.kernelOf M g).ids = List.range (groupSize c.groups[g]!) := rfl
    rw [hids, List.length_range] at hlen
    omega
  obtain ⟨B, hB, hreach, _⟩ := run_terminates_all (c.kernelOf M g) hne hrf.run
  exact ⟨B, hB, hreach⟩

/-- **Total order-independent soundness of `airlean prove` (no `OrderExec` assumption).** For ANY
permutation `order` of `0 ..< c.groups.size`, a terminating sequential execution
`OrderExec c M order m0 mf` EXISTS and satisfies `Ensures s m0 mf`. -/
theorem prove_sound_terminates_order {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (order : List Nat) (hnd : order.Nodup)
    (hmem : ∀ g, g ∈ order ↔ g < c.groups.size) :
    ∃ mf, OrderExec c M order m0 mf ∧ Ensures s m0 mf := by
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
    prove_sound_core_of_ok hs hok M m0 hfix hreq
  have hgr0 : ∀ g < c.groups.size, ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g) (ms' g) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
    intro g hg
    obtain ⟨fin, hf2, hrf, hdn⟩ := hgrTm g hg (ms' g)
    have hmeq : (fun l => if c.isTg l then ms' g l else ms' g l) = ms' g := funext fun l => by simp
    rw [hmeq] at hrf
    exact ⟨fin, hf2, hrf, hdn⟩
  have hstep_unchanged : ∀ g (hg : g < c.groups.size) a, c.isTg a = false → ¬ Wg g a →
      ms' (g + 1) a = ms' g a := by
    intro g hg a hnt hnw
    obtain ⟨fin, hf2, hrf, -⟩ := hgr0 g hg
    rw [← hf2 a hnt]; exact runFp_unchanged hrf hnw
  have hprefix : ∀ k ≤ c.groups.size, ∀ a, c.isTg a = false → (∀ h < k, ¬ Wg h a) →
      ms' k a = m0 a := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact congrFun h0' _
    | succ k ih =>
      intro hk a hnt hnw
      rw [hstep_unchanged k (by omega) a hnt (hnw k (by omega))]
      exact ih (by omega) a hnt (fun h hh => hnw h (by omega))
  have hbuild : ∀ (rest done : List Nat) (mCur : Loc → UInt8),
      rest.Nodup → (∀ g ∈ rest, g < c.groups.size) → (∀ g ∈ done, g < c.groups.size) →
      (∀ g ∈ rest, g ∉ done) →
      (∀ a, c.isTg a = false →
        (∀ g ∈ done, Wg g a → mCur a = ms' (g + 1) a) ∧
        ((∀ g ∈ done, ¬ Wg g a) → mCur a = m0 a)) →
      ∃ mf, OrderExec c M rest mCur mf := by
    intro rest
    induction rest with
    | nil => intro _ mCur _ _ _ _ _; exact ⟨mCur, OrderExec.nil mCur⟩
    | cons g gs ih =>
      intro done mCur hnd' hlt' hdlt hdisj_done hinv
      have hg : g < c.groups.size := hlt' g List.mem_cons_self
      obtain ⟨hg_not_gs, hnd_gs⟩ := List.nodup_cons.mp hnd'
      obtain ⟨fin, hf2, hrf, hdn⟩ := hgrTm g hg mCur
      have hag : ∀ a, Rg g a ∨ Wg g a → mCur a = (if c.isTg a then mCur a else ms' g a) := by
        intro a ha
        cases ht : c.isTg a with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnw_done : ∀ h ∈ done, ¬ Wg h a := by
            intro h hh hwh
            have hhg : h ≠ g := fun he => hdisj_done g List.mem_cons_self (he ▸ hh)
            rcases ha with hr | hw
            · exact (hdisj h g (hdlt h hh) hg hhg a ht hwh).1 hr
            · exact (hdisj h g (hdlt h hh) hg hhg a ht hwh).2 hw
          have hnw_pre : ∀ h < g, ¬ Wg h a := by
            intro h hh hwh
            rcases ha with hr | hw
            · exact (hdisj h g (by omega) hg (by omega) a ht hwh).1 hr
            · exact (hdisj h g (by omega) hg (by omega) a ht hwh).2 hw
          rw [(hinv a ht).2 hnw_done, hprefix g (by omega) a ht hnw_pre]
      obtain ⟨m2', hrf', hm2'⟩ := runFp_frame hrf hag
      have hhalt : ∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (fin.1 j) = .halt := by
        intro j hj
        obtain ⟨th', hth'⟩ := hdn j (List.mem_range.mp hj)
        rw [hth']; rfl
      have hinv' : ∀ a, c.isTg a = false →
          (∀ h ∈ g :: done, Wg h a → m2' a = ms' (h + 1) a) ∧
          ((∀ h ∈ g :: done, ¬ Wg h a) → m2' a = m0 a) := by
        intro a ht
        refine ⟨fun h hh hwh => ?_, fun hnw => ?_⟩
        · rcases List.mem_cons.mp hh with rfl | hh'
          · rw [(hm2' a).1 hwh, hf2 a ht]
          · have hhg : h ≠ g := fun he => hdisj_done g List.mem_cons_self (he ▸ hh')
            have hnwg : ¬ Wg g a := (hdisj h g (hdlt h hh') hg hhg a ht hwh).2
            rw [((hm2' a).2 hnwg).1]
            exact (hinv a ht).1 h hh' hwh
        · have hnwg : ¬ Wg g a := hnw g List.mem_cons_self
          rw [((hm2' a).2 hnwg).1]
          exact (hinv a ht).2 (fun h hh => hnw h (List.mem_cons_of_mem _ hh))
      obtain ⟨mf, hrest⟩ := ih (g :: done) m2' hnd_gs
        (fun h hh => hlt' h (List.mem_cons_of_mem _ hh))
        (fun h hh => by
          rcases List.mem_cons.mp hh with rfl | hh'
          · exact hg
          · exact hdlt h hh')
        (fun h hh hm => by
          rcases List.mem_cons.mp hm with rfl | hh'
          · exact hg_not_gs hh
          · exact hdisj_done h (List.mem_cons_of_mem _ hh) hh')
        hinv'
      exact ⟨mf, OrderExec.cons (fun _ _ => rfl) (run_to_pstep hrf'.run) hhalt hrest⟩
  obtain ⟨mf, hex⟩ := hbuild order [] m0 hnd (fun g hg => (hmem g).1 hg)
    (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm)
    (fun _ _ => ⟨(fun _ hm => nomatch hm), fun _ => rfl⟩)
  have hdev := order_exec_det M h0' hdisj hgrTm hnd hmem hex
  exact ⟨mf, hex, ensures_of_dev_eq hout hdev hens'⟩

/-- **Total grid-level soundness of `airlean prove` (no `Grid.GStep` existence assumption).**
For every valid initial memory `m0`, non-empty threadgroups `hpos`, and arbitrary per-threadgroup
initial threadgroup memories `tm0`, a complete concurrent `Grid.GStep (c.gridOf M)` execution `d`
EXISTS (with `TGDone`, all threads returned `.done`, and `Ensures s m0 (remerge c.isTg tmF d.2)`),
and every complete concurrent `Grid.GStep` execution satisfies those same guarantees. -/
theorem prove_sound_terminates_grid {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!)
    (tm0 : Nat → TgLoc c.isTg → UInt8) :
    ∃ d, Star (Grid.GStep (c.gridOf M))
        (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d ∧
      (∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) ∧
      (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!,
        ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
      ∀ tmF : TgLoc c.isTg → UInt8, Ensures s m0 (remerge c.isTg tmF d.2) := by
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
    prove_sound_core_of_ok hs hok M m0 hfix hreq
  let K := fun g => liftKernel c.isTg (c.kernelOf M g)
  let tgs := List.range c.groups.size
  have hgr_remerge : ∀ g < c.groups.size,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms' g a.1)) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
    intro g hg
    let tmExt : Loc → UInt8 := fun l => if h : c.isTg l = true then tm0 g ⟨l, h⟩ else 0
    obtain ⟨fin, hf2, hrf, hdn⟩ := hgrTm g hg tmExt
    have hmeq : (fun l => if c.isTg l then tmExt l else ms' g l) =
        remerge c.isTg (tm0 g) (fun a => ms' g a.1) := by
      funext l; unfold remerge splitLoc tmExt
      by_cases ht : c.isTg l = true <;> simp [ht, Grid.merge]
    rw [hmeq] at hrf
    exact ⟨fin, hf2, hrf, hdn⟩
  have hrem : ∀ n k, k + n = c.groups.size →
      ∀ (S : Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)),
      (∀ g, k ≤ g → g < c.groups.size → S g = (c.start M g, tm0 g)) →
      ∃ fin, SeqRun (c.gridOf M) ((List.range c.groups.size).drop k) (S, fun a => ms' k a.1) fin := by
    intro n
    induction n with
    | zero =>
      intro k hk S _
      have hke : k = c.groups.size := by omega
      subst hke
      rw [List.drop_eq_nil_of_le (by simp)]
      exact ⟨(S, fun a => ms' c.groups.size a.1), .nil _⟩
    | succ n ih =>
      intro k hk S hS
      have hdrop : (List.range c.groups.size).drop k = k :: (List.range c.groups.size).drop (k + 1) := by
        have hklt : k < (List.range c.groups.size).length := by simp; omega
        rw [List.drop_eq_getElem_cons hklt]; simp
      rw [hdrop]
      obtain ⟨fink, hf2k, hrfk, hdnk⟩ := hgr_remerge k (by omega)
      have hpstep : Star (PStep (c.kernelOf M k))
          (c.start M k, remerge c.isTg (tm0 k) (fun a => ms' k a.1)) fink :=
        run_to_pstep hrfk.run
      have hsolo_k : Star (Solo (c.gridOf M) k) (S k, fun a => ms' k a.1)
          ((fink.1, fun b => fink.2 b.1), fun a => ms' (k + 1) a.1) := by
        rw [hS k (Nat.le_refl _) (by omega)]
        have h1 := solo_single_to_dispatch K tgs k (pstep_to_solo c.isTg (c.kernelOf M k) hpstep)
        have hdv : (fun a : DevLoc c.isTg => fink.2 a.1) = fun a => ms' (k + 1) a.1 :=
          funext fun a => hf2k a.1 a.2
        rwa [hdv] at h1
      have hdone_k : TGDone (K k) (fink.1, fun b => fink.2 b.1) := by
        intro j hj
        obtain ⟨th', hth'⟩ := hdnk j (List.mem_range.mp hj)
        have hst : (c.kernelOf M k).step (fink.1 j) = .halt := by rw [hth']; rfl
        simp [K, liftKernel, hst, liftAct]
      let S' := upd S k (fink.1, fun b => fink.2 b.1)
      obtain ⟨fin, hsr⟩ := ih (k + 1) (by omega) S' (fun g h1 h2 => by
        simp only [S', upd, show g ≠ k by omega, ↓reduceIte]
        exact hS g (by omega) h2)
      exact ⟨fin, SeqRun.cons hsolo_k hdone_k hsr⟩
  obtain ⟨fin, hseq⟩ := hrem c.groups.size 0 (by omega) (fun g => (c.start M g, tm0 g))
    (fun _ _ _ => rfl)
  simp only [List.drop_zero, h0'] at hseq
  have hd : Star (Grid.GStep (c.gridOf M))
      (fun g => (c.start M g, tm0 g), fun a => m0 a.1) fin :=
    Grid.seq_reach (c.gridOf M) (fun _ h => h) hseq
  have hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (fin.1 g) :=
    fun g hg => Grid.seq_done (c.gridOf M) List.nodup_range hseq g (List.mem_range.mpr hg)
  obtain ⟨hdn, hens⟩ := prove_sound_grid hs hok M m0 hfix hreq hpos tm0 hd hdd
  exact ⟨fin, hd, hdd, hdn, hens⟩

end AIRLean.Prove
