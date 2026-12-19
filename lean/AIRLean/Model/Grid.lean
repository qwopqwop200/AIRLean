import AIRLean.Model.Phases

/-!
# Grid level: threadgroups sharing device memory

`Phases.lean` covers one threadgroup. On the GPU all threadgroups of a dispatch run at once
and share device memory; the interpreter runs them one after another (stage B, and
`hazard.access_sets` for the hazard checker's access sets). This file proves when that is the
hardware's result.

## Model
A threadgroup `k` is a nondeterministic machine: from its local state (thread states and
threadgroup memory) it can make any move `Gd.move k s e` — read a device address (continuing
with the value read), write one, or a local step (threadgroup memory, collectives, barriers,
another thread's register work). The grid interleaves the moves of all threadgroups on one
device memory (`GStep`). Footprints (`Reads`, `Writes`) are taken over *every* execution of the
threadgroup running alone from the dispatch's start memory (`Solo`).

## Theorems
* `grid_final_unique` — if every threadgroup alone is deterministic (`Det`: all its complete
  executions end in one state) and the device footprints of different threadgroups do not
  conflict (`Indep`: an address written by one is not read or written by another), every
  complete execution of the grid ends in the same threadgroup states and device memory.
* `grid_seq_det` — the interpreter's schedule (`SeqRun`: threadgroups one after another, each to
  completion, in any order) is such an execution, so its result is every execution's result.
* `tg_det`, `grid_phased_det` — a threadgroup that is a `Phases` kernel over threadgroup memory
  `β` and device memory `δ` (`TGMove`) is deterministic as soon as the interpreter's run of it
  passes the race check in every barrier interval (`Phases.Run`, by `phased_det`). So a dispatch
  whose threadgroups pass the per-threadgroup race check and whose device footprints are
  pairwise independent is schedule independent at the grid level.

## Gap
`Indep` is on footprints over all executions from the dispatch's start memory. The interpreter
measures each threadgroup's footprint on one run, from the memory the earlier threadgroups left.
That the measured sets cover these footprints (the `seq_sound` argument one level up) is not
mechanised: inside one threadgroup `Phases.track` shows that every execution follows the
recorded one, but the frame argument across start memories is missing.
-/

namespace AIRLean.Grid
open AIRLean.Epoch AIRLean.Phases

set_option linter.unusedSectionVars false

universe u
variable {κ L δ V : Type u}

/-- One move of a threadgroup. -/
inductive GAct (L δ V : Type u) where
  | rd (a : δ) (k : V → L)
  | wr (a : δ) (v : V) (n : L)
  | loc (n : L)

/-- The local state and device memory after a move. -/
def GAct.apply [DecidableEq δ] (m : δ → V) : GAct L δ V → L × (δ → V)
  | .rd a k => (k (m a), m)
  | .wr a v n => (n, upd m a v)
  | .loc n => (n, m)

/-- A grid: the moves and the finished states of each threadgroup, and the threadgroups. -/
structure Grid (κ L δ V : Type u) where
  move : κ → L → GAct L δ V → Prop
  done : κ → L → Prop
  tgs : List κ

section Generic
variable [DecidableEq κ] [DecidableEq δ] (Gd : Grid κ L δ V)

/-- Threadgroup `k` running alone on device memory. -/
inductive Solo (k : κ) : L × (δ → V) → L × (δ → V) → Prop
  | mk {s : L} {m : δ → V} {e : GAct L δ V} : Gd.move k s e → Solo k (s, m) (e.apply m)

/-- One step of the grid: some threadgroup makes a move on the shared device memory. -/
inductive GStep : (κ → L) × (δ → V) → (κ → L) × (δ → V) → Prop
  | mk {S : κ → L} {m : δ → V} {k : κ} {e : GAct L δ V} : k ∈ Gd.tgs → Gd.move k (S k) e →
      GStep (S, m) (upd S k (e.apply m).1, (e.apply m).2)

variable (L0 : κ → L) (D0 : δ → V)

/-- Threadgroup `k` reads device address `a` in some execution alone from the start. -/
def Reads (k : κ) (a : δ) : Prop :=
  ∃ s m kk, Star (Solo Gd k) (L0 k, D0) (s, m) ∧ Gd.move k s (.rd a kk)

/-- Threadgroup `k` writes device address `a` in some execution alone from the start. -/
def Writes (k : κ) (a : δ) : Prop :=
  ∃ s m v n, Star (Solo Gd k) (L0 k, D0) (s, m) ∧ Gd.move k s (.wr a v n)

/-- Device footprints of different threadgroups do not conflict. -/
def Indep : Prop :=
  ∀ i ∈ Gd.tgs, ∀ j ∈ Gd.tgs, i ≠ j → ∀ a,
    Writes Gd L0 D0 i a → ¬ Reads Gd L0 D0 j a ∧ ¬ Writes Gd L0 D0 j a

/-- Each threadgroup alone ends every complete execution in the same state. -/
def Det : Prop :=
  ∀ k ∈ Gd.tgs, ∀ c c', Star (Solo Gd k) (L0 k, D0) c → Gd.done k c.1 →
    Star (Solo Gd k) (L0 k, D0) c' → Gd.done k c'.1 → c = c'

/-- Simulation invariant: each threadgroup is somewhere along an execution alone, whose memory
agrees with device memory on the threadgroup's footprint; unwritten addresses keep their start
value. -/
def Inv (c : (κ → L) × (δ → V)) : Prop :=
  (∀ k ∈ Gd.tgs, ∃ mq, Star (Solo Gd k) (L0 k, D0) (c.1 k, mq) ∧
      ∀ a, (Reads Gd L0 D0 k a ∨ Writes Gd L0 D0 k a) → c.2 a = mq a) ∧
  (∀ a, (∀ k ∈ Gd.tgs, ¬ Writes Gd L0 D0 k a) → c.2 a = D0 a)

theorem inv_step (hind : Indep Gd L0 D0) {c d : (κ → L) × (δ → V)} (hc : Inv Gd L0 D0 c)
    (hs : GStep Gd c d) : Inv Gd L0 D0 d := by
  obtain ⟨hloc, hfree⟩ := hc
  cases hs with
  | @mk S m k e hk hmv =>
    obtain ⟨mq, hrk, hag⟩ := hloc k hk
    have other : ∀ j, j ≠ k → upd S k (e.apply m).1 j = S j := fun j hj => upd_other _ _ hj
    cases e with
    | rd a kk =>
      have hval : m a = mq a := hag a (Or.inl ⟨S k, mq, kk, hrk, hmv⟩)
      refine ⟨fun j hj => ?_, hfree⟩
      by_cases hjk : j = k
      · subst hjk
        refine ⟨mq, ?_, hag⟩
        simp only [GAct.apply, upd_same]
        rw [hval]; exact Star.tail hrk (Solo.mk (m := mq) hmv)
      · simp only [GAct.apply] at other ⊢
        rw [other j hjk]; exact hloc j hj
    | wr a v n =>
      have hwa : Writes Gd L0 D0 k a := ⟨S k, mq, v, n, hrk, hmv⟩
      refine ⟨fun j hj => ?_, fun b hb => ?_⟩
      · by_cases hjk : j = k
        · subst hjk
          refine ⟨upd mq a v, ?_, fun b hb => ?_⟩
          · simp only [GAct.apply, upd_same]; exact Star.tail hrk (Solo.mk (m := mq) hmv)
          · simp only [GAct.apply]
            by_cases hba : b = a
            · subst hba; simp
            · rw [upd_other _ _ hba, upd_other _ _ hba]; exact hag b hb
        · obtain ⟨mj, hrj, hagj⟩ := hloc j hj
          refine ⟨mj, ?_, fun b hb => ?_⟩
          · simp only [GAct.apply] at other ⊢; rw [other j hjk]; exact hrj
          · simp only [GAct.apply]
            by_cases hba : b = a
            · subst hba
              obtain ⟨hnr, hnw⟩ := hind k hk j hj (Ne.symm hjk) b hwa
              rcases hb with h | h
              · exact absurd h hnr
              · exact absurd h hnw
            · rw [upd_other _ _ hba]; exact hagj b hb
      · simp only [GAct.apply]
        by_cases hba : b = a
        · subst hba; exact absurd hwa (hb k hk)
        · rw [upd_other _ _ hba]; exact hfree b hb
    | loc n =>
      refine ⟨fun j hj => ?_, hfree⟩
      by_cases hjk : j = k
      · subst hjk
        refine ⟨mq, ?_, hag⟩
        simp only [GAct.apply, upd_same]; exact Star.tail hrk (Solo.mk (m := mq) hmv)
      · simp only [GAct.apply] at other ⊢; rw [other j hjk]; exact hloc j hj

theorem inv_reach (hind : Indep Gd L0 D0) {c : (κ → L) × (δ → V)}
    (h : Star (GStep Gd) (L0, D0) c) : Inv Gd L0 D0 c := by
  induction h with
  | refl => exact ⟨fun k _ => ⟨D0, Star.refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | tail _ hs ih => exact inv_step Gd L0 D0 hind ih hs

/-- **Grid-level schedule independence.** -/
theorem grid_final_unique (hind : Indep Gd L0 D0) (hdet : Det Gd L0 D0)
    {c d : (κ → L) × (δ → V)}
    (hc : Star (GStep Gd) (L0, D0) c) (hcd : ∀ k ∈ Gd.tgs, Gd.done k (c.1 k))
    (hd : Star (GStep Gd) (L0, D0) d) (hdd : ∀ k ∈ Gd.tgs, Gd.done k (d.1 k)) :
    (∀ k ∈ Gd.tgs, c.1 k = d.1 k) ∧ c.2 = d.2 := by
  obtain ⟨hc1, hc2⟩ := inv_reach Gd L0 D0 hind hc
  obtain ⟨hd1, hd2⟩ := inv_reach Gd L0 D0 hind hd
  have same : ∀ k ∈ Gd.tgs, c.1 k = d.1 k ∧ ∃ mq : δ → V,
      ∀ a, Writes Gd L0 D0 k a → c.2 a = mq a ∧ d.2 a = mq a := by
    intro k hk
    obtain ⟨mc, hrc, hagc⟩ := hc1 k hk
    obtain ⟨md, hrd, hagd⟩ := hd1 k hk
    have h := hdet k hk _ _ hrc (hcd k hk) hrd (hdd k hk)
    have e2 : mc = md := congrArg Prod.snd h
    subst e2
    exact ⟨congrArg Prod.fst h, mc, fun a ha => ⟨hagc a (Or.inr ha), hagd a (Or.inr ha)⟩⟩
  refine ⟨fun k hk => (same k hk).1, ?_⟩
  · funext a
    by_cases hw : ∃ k ∈ Gd.tgs, Writes Gd L0 D0 k a
    · obtain ⟨k, hk, hwa⟩ := hw
      obtain ⟨_, mq, hag⟩ := same k hk
      rw [(hag a hwa).1, (hag a hwa).2]
    · have hn : ∀ k ∈ Gd.tgs, ¬ Writes Gd L0 D0 k a := fun k hk h => hw ⟨k, hk, h⟩
      rw [hc2 a hn, hd2 a hn]

/-! ### The interpreter's schedule: threadgroups one after another -/

/-- Threadgroups of the list run one after another, each alone to a finished state. -/
inductive SeqRun : List κ → (κ → L) × (δ → V) → (κ → L) × (δ → V) → Prop
  | nil (c : (κ → L) × (δ → V)) : SeqRun [] c c
  | cons {k : κ} {ks : List κ} {S : κ → L} {m : δ → V} {s' : L} {m' : δ → V}
      {c : (κ → L) × (δ → V)} :
      Star (Solo Gd k) (S k, m) (s', m') → Gd.done k s' → SeqRun ks (upd S k s', m') c →
      SeqRun (k :: ks) (S, m) c

/-- A threadgroup running alone is a grid execution. -/
theorem lift {k : κ} (hk : k ∈ Gd.tgs) {S : κ → L} {m : δ → V} {c : L × (δ → V)}
    (h : Star (Solo Gd k) (S k, m) c) : Star (GStep Gd) (S, m) (upd S k c.1, c.2) := by
  generalize hx : (S k, m) = x at h
  induction h with
  | refl =>
    subst hx
    simp only [upd_eq_self]; exact Star.refl _
  | tail _ hs ih =>
    cases hs with
    | @mk s m1 e hmv =>
      have hstep : GStep Gd (upd S k s, m1) (upd (upd S k s) k (e.apply m1).1, (e.apply m1).2) :=
        GStep.mk hk (by simpa using hmv)
      rw [upd_upd] at hstep
      exact Star.tail ih hstep

theorem seq_reach {ks : List κ} (hks : ∀ k ∈ ks, k ∈ Gd.tgs) {c d : (κ → L) × (δ → V)}
    (h : SeqRun Gd ks c d) : Star (GStep Gd) c d := by
  induction h with
  | nil => exact Star.refl _
  | @cons k ks S m s' m' c hsolo _ _ ih =>
    exact Star.trans (lift Gd (hks k (List.mem_cons_self)) hsolo)
      (ih (fun j hj => hks j (List.mem_cons_of_mem _ hj)))

theorem seq_done {ks : List κ} (hnd : ks.Nodup) {c d : (κ → L) × (δ → V)}
    (h : SeqRun Gd ks c d) : ∀ k ∈ ks, Gd.done k (d.1 k) := by
  induction h with
  | nil => intro k hk; exact absurd hk List.not_mem_nil
  | @cons k ks S m s' m' c hsolo hdone hrest ih =>
    have hnd' := List.nodup_cons.mp hnd
    -- a threadgroup is untouched by the runs of the others
    have keep : ∀ {ks : List κ} {x y : (κ → L) × (δ → V)}, SeqRun Gd ks x y → k ∉ ks →
        y.1 k = x.1 k := by
      intro ks x y h hk
      induction h with
      | nil => rfl
      | @cons j js S1 m1 s1 m1' c1 _ _ _ ih1 =>
        have hjk : k ≠ j := fun e => hk (e ▸ List.mem_cons_self)
        rw [ih1 (fun h => hk (List.mem_cons_of_mem _ h))]
        exact upd_other _ _ hjk
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [keep hrest hnd'.1]; simpa using hdone
    · exact ih hnd'.2 j hj

/-- **Sequential threadgroups give the hardware's result.** If the threadgroups, run one after
another in any order that lists each once, reach `fin`, every complete grid execution ends with
`fin`'s threadgroup states and device memory. -/
theorem grid_seq_det (hind : Indep Gd L0 D0) (hdet : Det Gd L0 D0) {order : List κ}
    (hsub : ∀ k ∈ order, k ∈ Gd.tgs) (hall : ∀ k ∈ Gd.tgs, k ∈ order) (hnd : order.Nodup)
    {fin : (κ → L) × (δ → V)} (hseq : SeqRun Gd order (L0, D0) fin)
    {d : (κ → L) × (δ → V)} (hd : Star (GStep Gd) (L0, D0) d)
    (hdd : ∀ k ∈ Gd.tgs, Gd.done k (d.1 k)) :
    (∀ k ∈ Gd.tgs, d.1 k = fin.1 k) ∧ d.2 = fin.2 :=
  grid_final_unique Gd L0 D0 hind hdet hd hdd (seq_reach Gd hsub hseq)
    (fun k hk => seq_done Gd hnd hseq k (hall k hk))

end Generic

/-! ## Threadgroups that are `Phases` kernels -/

section Phased
variable {σ β ι T C R G : Type u}
variable [DecidableEq β] [DecidableEq δ] [DecidableEq ι] [DecidableEq G]

/-- Threadgroup memory and device memory as the one memory of a `Phases` kernel. -/
def merge (tm : β → V) (D : δ → V) : β ⊕ δ → V
  | .inl b => tm b
  | .inr a => D a

theorem merge_upd_dev (tm : β → V) (D : δ → V) (a : δ) (v : V) :
    merge tm (upd D a v) = upd (merge tm D) (.inr a) v := by
  funext x; cases x <;> simp [merge, upd]

theorem merge_upd_tg (tm : β → V) (D : δ → V) (b : β) (v : V) :
    merge (upd tm b v) D = upd (merge tm D) (.inl b) v := by
  funext x; cases x <;> simp [merge, upd]

theorem merge_inj {tm tm' : β → V} {D D' : δ → V} (h : merge tm D = merge tm' D') :
    tm = tm' ∧ D = D' :=
  ⟨funext fun b => congrFun h (.inl b), funext fun a => congrFun h (.inr a)⟩

variable (K : Kernel σ (β ⊕ δ) V ι T C R G)

/-- The moves of a threadgroup running kernel `K`: device reads and writes, and local steps
(threadgroup memory accesses, collectives, barriers) as in `Phases.PStep`. -/
inductive TGMove : (ι → σ) × (β → V) → GAct ((ι → σ) × (β → V)) δ V → Prop
  | rdDev {S : ι → σ} {tm : β → V} {i : ι} {a : δ} {k : V → σ} :
      i ∈ K.ids → K.step (S i) = .rd (.inr a) k →
      TGMove (S, tm) (.rd a (fun v => (upd S i (k v), tm)))
  | wrDev {S : ι → σ} {tm : β → V} {i : ι} {a : δ} {v : V} {n : σ} :
      i ∈ K.ids → K.step (S i) = .wr (.inr a) v n → TGMove (S, tm) (.wr a v (upd S i n, tm))
  | rdTg {S : ι → σ} {tm : β → V} {i : ι} {b : β} {k : V → σ} :
      i ∈ K.ids → K.step (S i) = .rd (.inl b) k → TGMove (S, tm) (.loc (upd S i (k (tm b)), tm))
  | wrTg {S : ι → σ} {tm : β → V} {i : ι} {b : β} {v : V} {n : σ} :
      i ∈ K.ids → K.step (S i) = .wr (.inl b) v n → TGMove (S, tm) (.loc (upd S i n, upd tm b v))
  | coll {S : ι → σ} {tm : β → V} {g : G} {t : T} :
      (∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (S j) = .coll t c k) →
      (∀ j ∈ K.ids, K.gid j = g → K.step (S j) = .halt ∨ ∃ c k, K.step (S j) = .coll t c k) →
      TGMove (S, tm) (.loc (fire K S g t, tm))
  | bar {S : ι → σ} {tm : β → V} {t : T} :
      (∀ j ∈ K.ids, ∃ n, K.step (S j) = .bar t n) → TGMove (S, tm) (.loc (barFire K S, tm))

/-- All threads of the threadgroup have returned. -/
def TGDone (s : (ι → σ) × (β → V)) : Prop := ∀ i ∈ K.ids, K.step (s.1 i) = .halt

/-- The grid with the one threadgroup running `K`. -/
def single : Grid PUnit.{u+1} ((ι → σ) × (β → V)) δ V :=
  ⟨fun _ => TGMove K, fun _ => TGDone K, [PUnit.unit]⟩

/-- A threadgroup's execution alone is an execution of the `Phases` kernel. -/
theorem solo_pstep {x y : ((ι → σ) × (β → V)) × (δ → V)}
    (h : Star (Solo (single K) PUnit.unit) x y) :
    Star (PStep K) (x.1.1, merge x.1.2 x.2) (y.1.1, merge y.1.2 y.2) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih =>
    refine Star.tail ih ?_
    cases hs with
    | @mk s m e hmv =>
      cases hmv with
      | rdDev hi hst =>
        exact PStep.within (by
          simpa [GAct.apply, merge] using (WStep.rd (K := K) (m := merge _ m) hi hst))
      | wrDev hi hst =>
        exact PStep.within (by
          simpa [GAct.apply, merge_upd_dev] using (WStep.wr (K := K) (m := merge _ m) hi hst))
      | rdTg hi hst =>
        exact PStep.within (by
          simpa [GAct.apply, merge] using (WStep.rd (K := K) (m := merge _ m) hi hst))
      | wrTg hi hst =>
        exact PStep.within (by
          simpa [GAct.apply, merge_upd_tg] using (WStep.wr (K := K) (m := merge _ m) hi hst))
      | coll hex hall =>
        exact PStep.within (by simpa [GAct.apply] using (WStep.coll (K := K) (m := merge _ m) hex hall))
      | bar hb => exact (by simpa [GAct.apply] using (PStep.bar (K := K) (m := merge _ m) hb))

/-- **A race-free threadgroup is deterministic.** If the interpreter's run of the threadgroup
(`Phases.Run`) passes the race check in every barrier interval, all its complete executions
end in one state. -/
theorem tg_det (hne : K.ids ≠ []) {S0 : ι → σ} {tm0 : β → V} {D0 : δ → V}
    {fin : Config σ (β ⊕ δ) V ι} (hr : Run K S0 (merge tm0 D0) fin)
    {c c' : ((ι → σ) × (β → V)) × (δ → V)}
    (hc : Star (Solo (single K) PUnit.unit) ((S0, tm0), D0) c)
    (hcd : TGDone K c.1)
    (hc' : Star (Solo (single K) PUnit.unit) ((S0, tm0), D0) c')
    (hcd' : TGDone K c'.1) : c = c' := by
  have e1 := phased_det K hne hr _ (solo_pstep K hc) hcd
  have e2 := phased_det K hne hr _ (solo_pstep K hc') hcd'
  rw [← e2] at e1
  obtain ⟨⟨S, tm⟩, D⟩ := c
  obtain ⟨⟨S', tm'⟩, D'⟩ := c'
  have h1 : S = S' := congrArg Prod.fst e1
  obtain ⟨rfl, rfl⟩ := merge_inj (congrArg Prod.snd e1)
  subst h1; rfl

end Phased

/-! ## A dispatch of `Phases` kernels -/

section Dispatch
variable {σ β ι T C R G : Type u}
variable [DecidableEq κ] [DecidableEq β] [DecidableEq δ] [DecidableEq ι] [DecidableEq G]

/-- The grid of a dispatch: threadgroup `k` runs kernel `K k` (the same code; the thread and
threadgroup positions are part of the initial thread states). -/
def dispatch (K : κ → Kernel σ (β ⊕ δ) V ι T C R G) (tgs : List κ) :
    Grid κ ((ι → σ) × (β → V)) δ V :=
  ⟨fun k => TGMove (K k), fun k => TGDone (K k), tgs⟩

theorem solo_dispatch (K : κ → Kernel σ (β ⊕ δ) V ι T C R G) (tgs : List κ) (k : κ)
    {x y : ((ι → σ) × (β → V)) × (δ → V)} (h : Star (Solo (dispatch K tgs) k) x y) :
    Star (Solo (single (K k)) PUnit.unit) x y := by
  induction h with
  | refl => exact Star.refl _
  | tail _ hs ih => cases hs with | mk hmv => exact Star.tail ih (Solo.mk hmv)

/-- **Race-free dispatches are schedule independent.** If the interpreter's run of every
threadgroup passes the race check in every barrier interval and the threadgroups' device
footprints are independent, every complete execution of the grid ends in the same state, and
so does the interpreter's schedule of running the threadgroups one after another. -/
theorem grid_phased_det (K : κ → Kernel σ (β ⊕ δ) V ι T C R G) (tgs : List κ)
    (S0 : κ → ι → σ) (tm0 : κ → β → V) (D0 : δ → V) (fin : κ → Config σ (β ⊕ δ) V ι)
    (hne : ∀ k ∈ tgs, (K k).ids ≠ [])
    (hrun : ∀ k ∈ tgs, Run (K k) (S0 k) (merge (tm0 k) D0) (fin k))
    (hind : Indep (dispatch K tgs) (fun k => (S0 k, tm0 k)) D0)
    {c d : (κ → (ι → σ) × (β → V)) × (δ → V)}
    (hc : Star (GStep (dispatch K tgs)) (fun k => (S0 k, tm0 k), D0) c)
    (hcd : ∀ k ∈ tgs, TGDone (K k) (c.1 k))
    (hd : Star (GStep (dispatch K tgs)) (fun k => (S0 k, tm0 k), D0) d)
    (hdd : ∀ k ∈ tgs, TGDone (K k) (d.1 k)) :
    (∀ k ∈ tgs, c.1 k = d.1 k) ∧ c.2 = d.2 :=
  grid_final_unique (dispatch K tgs) _ D0 hind
    (fun k hk _ _ h1 hd1 h2 hd2 =>
      tg_det (K k) (hne k hk) (hrun k hk) (solo_dispatch K tgs k h1) hd1
        (solo_dispatch K tgs k h2) hd2)
    hc hcd hd hdd

end Dispatch

end AIRLean.Grid
