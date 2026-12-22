import AIRLean.Sem.GroupSpec
import AIRLean.Model.PhasesLast

/-!
# Schedule independence under the check `accesscheck` makes

`GroupSpec.lean` proves the scheduler's schedule-independence theorems under `TableExcl`: every
byte of every barrier interval passes `AccessSets.Excl`. The check `accesscheck` runs on the
tables is `AccessSets.safeB` = `Safe`: `Excl`, or `AtomicOK` (only atomics), or `LastSame` (only
plain writes, and every writer's last value is the same). This file proves the same theorems
under `TableSafe` (`Safe` at every byte of every interval, `tableSafe_iff`: the `safeB` check):
* `loop_runL` — a clean run whose table passes `TableSafe` is `PhasesLast.RunL`, the checked run
  with `RaceFreeL` (`Excl` or same-value writes) in every interval;
* `run_uniqueL` — then every complete execution of the model ends in that run's state
  (`PhasesLast.phased_detL`);
* `sched_indepL` — every other clean run, under any schedule, ends there too.

`TableExcl` implies `TableSafe` (`tableSafe_of_excl`), so these generalise `loop_run`,
`run_unique` and `sched_indep`.

## Why each class is sound here
* `AtomicOK`: a byte some thread reads or writes in a clean run has a `r` or `w` row in that
  interval (`FootInv`), so its list is not all atomic. `AtomicOK` holds only at bytes nobody
  touched, where the race condition is void (`raceFreeL_of_table`).
* `LastSame`: no `r` row, so no thread reads the byte; every writer's last row holds the value
  its private view has there (`VInv`, carried through the simulation as `Rel` carries `FootInv`).
  So the writers' private views agree: `PhasesLast.SameAt`.

## The value invariant
`VInv`: for every thread and every byte it wrote in the current interval, its last `w` row on
that byte (in table order) holds the byte of its private view (the interval's start memory with
its own writes applied). A store pushes its row before the model makes its byte writes, so
during a store the bytes still to be written are exceptions (`P`). `act_simV`, `fireSg_simV` and
`loop_specV` are `GroupSpec`'s `act_sim`, `fireSg_sim` and `loop_spec` with `VInv` added (the
model configuration they produce is existential there, so the proofs are repeated).

Not covered (as in `GroupSpec`): runs with atomics, fences or `exec` moves, and runs with notes.
-/

namespace AIRLean.Sem.Group
open AIRLean.Epoch (upd upd_same upd_other)
open AIRLean.Phases
open AIRLean.AccessSets (Acc Kind Excl Safe safeB safeB_iff lastVal)

set_option linter.unusedSectionVars false

/-! ## The table check -/

/-- Every byte of every barrier interval passes `AccessSets.Safe`. -/
def TableSafe (log : List Row) : Prop := ∀ tg e a, Safe (accsAt log tg e a)

/-- `TableSafe` is the check `accesscheck` makes. -/
theorem tableSafe_iff (log : List Row) :
    TableSafe log ↔ ∀ tg e a, safeB (accsAt log tg e a) = true := by
  simp only [TableSafe, safeB_iff]

theorem tableSafe_of_excl {log : List Row} (h : TableExcl log) : TableSafe log :=
  fun tg e a => Or.inl (h tg e a)

/-! ## Last writes in a table -/

/-- The value of thread `i`'s last plain write in a per-byte list. -/
def lastW (l : List Acc) (i : Nat) : Option Nat :=
  ((l.filter fun x => x.th == i && x.kind == .w).getLast?).map (·.val)

theorem lastW_append_other {l : List Acc} {x : Acc} {i : Nat} (h : ¬ (x.th = i ∧ x.kind = .w)) :
    lastW (l ++ [x]) i = lastW l i := by
  have : (x.th == i && x.kind == .w) = false := by
    cases h1 : (x.th == i) <;> cases h2 : (x.kind == .w) <;> simp_all
  simp [lastW, List.filter_append, this]

/-- With only plain writes, `lastW` is `AccessSets.lastVal`. -/
theorem lastW_eq_lastVal {l : List Acc} (hw : ∀ x ∈ l, x.kind = .w) (i : Nat) :
    lastW l i = lastVal l i := by
  unfold lastW lastVal
  congr 2
  exact List.filter_congr fun x hx => by simp [hw x hx]

theorem accsAt_append (L L' : List Row) (tg e : Nat) (a : Loc) :
    accsAt (L ++ L') tg e a = accsAt L tg e a ++ accsAt L' tg e a := by
  simp [accsAt, List.filterMap_append]

/-- Rows of other intervals do not change a per-byte list. -/
theorem accsAt_other {R : List Row} {tg e : Nat} (h : ∀ r ∈ R, r.epoch ≠ e) (a : Loc) :
    accsAt R tg e a = [] := by
  simp only [accsAt, List.filterMap_eq_nil_iff]
  intro r hr
  simp [h r hr]

/-- A row that is not a `w` row of thread `i` on byte `a` keeps `i`'s last write there. -/
theorem lastW_row {L : List Row} {r : Row} {tg e : Nat} {a : Loc} {i : Nat}
    (h : r.tg = tg ∧ r.epoch = e ∧ covers r a → r.thread = i → r.kind ≠ .w) :
    lastW (accsAt (L ++ [r]) tg e a) i = lastW (accsAt L tg e a) i := by
  rw [accsAt_append]
  by_cases hc : r.tg = tg ∧ r.epoch = e ∧ covers r a
  · have : accsAt [r] tg e a = [⟨r.thread, r.kind, (r.val.data[a.off - r.loc.off]?.getD 0).toNat⟩] := by
      simp [accsAt, hc]
    rw [this]
    exact lastW_append_other fun ⟨h1, h2⟩ => h hc h1 h2
  · have : accsAt [r] tg e a = [] := by simp [accsAt, hc]
    rw [this, List.append_nil]

/-- A byte covered by a row is one of the row's bytes. -/
theorem covers_add {r : Row} {a : Loc} (h : covers r a) :
    ∃ t < r.size, a = r.loc.add t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨a.off - r.loc.off, by omega, ?_⟩
  cases a; simp only [Loc.add] at *; subst h1 h2; congr 1; omega

/-- Byte `t` of a store row: the thread's last write there is the stored byte. -/
theorem lastW_new {L : List Row} {tg e : Nat} {l : Loc} {bs : ByteArray} {j t : Nat}
    (ht : t < bs.size) :
    lastW (accsAt (L ++ [⟨tg, e, l, bs.size, .w, bs, j⟩]) tg e (l.add t)) j =
      some (bs.data[t]!).toNat := by
  have hc : covers ⟨tg, e, l, bs.size, .w, bs, j⟩ (l.add t) :=
    ⟨rfl, rfl, by simp [Loc.add], by simp [Loc.add]; omega⟩
  have hd : t < bs.data.size := ht
  have hv : (bs.data[(l.add t).off - l.off]?.getD 0) = bs.data[t]! := by
    rw [show (l.add t).off - l.off = t by simp [Loc.add], getElem!_def,
      Array.getElem?_eq_getElem hd]
    rfl
  rw [accsAt_append]
  have : accsAt [⟨tg, e, l, bs.size, .w, bs, j⟩] tg e (l.add t) =
      [⟨j, .w, (bs.data[t]!).toNat⟩] := by
    simp [accsAt, hc, hv]
  rw [this]
  simp [lastW, List.filter_append]

/-! ## The value invariant -/

section VInv
variable {T : Type} (K : Kernel (T) Loc UInt8 Nat Nat CA Out Nat) {S0 : Nat → T}
  {m0 : Loc → UInt8}

/-- For every thread `i` and byte `a` it wrote in its history (outside the exceptions `P`), its
last `w` row on `a` in interval `e` of threadgroup `tg` holds its private view at `a`. -/
def VInv (S0 : Nat → T) (m0 : Loc → UInt8) (L : List Row) (tg e : Nat)
    (P : Nat → Loc → Prop) (H : Nat → List (Ev UInt8 Nat CA Nat)) : Prop :=
  ∀ i a, ¬ P i a → HWrites K S0 m0 i (H i) a → ∀ s mi,
    replay K i (S0 i, m0) (H i) = some (s, mi) → lastW (accsAt L tg e a) i = some (mi a).toNat

variable {K}

theorem VInv.mono {L : List Row} {tg e : Nat} {P P' : Nat → Loc → Prop}
    {H : Nat → List (Ev UInt8 Nat CA Nat)} (h : VInv K S0 m0 L tg e P H)
    (hp : ∀ i a, P i a → P' i a) : VInv K S0 m0 L tg e P' H :=
  fun i a hn => h i a fun h' => hn (hp i a h')

theorem vinv_start (L : List Row) (tg e : Nat) (P : Nat → Loc → Prop) :
    VInv K S0 m0 L tg e P (XCfg.start S0 m0 : XCfg T Loc UInt8 Nat CA Nat).H := by
  intro i a _ hw
  obtain ⟨q, _, _, _, _, _, _, hq, _⟩ := hw
  simp [XCfg.start] at hq

theorem vinv_rd {L : List Row} {tg e : Nat} {P : Nat → Loc → Prop} {S : Nat → T}
    {m : Loc → UInt8} {H : Nat → List (Ev UInt8 Nat CA Nat)} {i : Nat} {a : Loc}
    {k : UInt8 → T} (hW : Wf K S0 m0 (⟨S, m, H⟩ : XCfg T Loc UInt8 Nat CA Nat)) (hi : i ∈ K.ids)
    (hst : K.step (S i) = .rd a k) (hV : VInv K S0 m0 L tg e P H) :
    VInv K S0 m0 L tg e P (upd H i (.rd (m a) :: H i)) := by
  obtain ⟨⟨mi0, hrep⟩, _⟩ := hW i hi
  dsimp only at hrep
  intro i' b hP hw s mi hr
  by_cases h : i' = i
  · subst h
    simp only [upd_same] at hw hr
    rw [hwrites_cons_iff K hrep (by simp [hst])] at hw
    simp only [replay_cons, hrep, Option.bind_some, rstep, hst, Option.some.injEq,
      Prod.mk.injEq] at hr
    rw [← hr.2]
    exact hV i' b hP hw _ _ hrep
  · simp only [upd, h, ite_false] at hw hr
    exact hV i' b hP hw s mi hr

theorem vinv_wr {L : List Row} {tg e : Nat} {P : Nat → Loc → Prop} {S : Nat → T}
    {m : Loc → UInt8} {H : Nat → List (Ev UInt8 Nat CA Nat)} {i : Nat} {a : Loc} {v : UInt8}
    {n : T} (hW : Wf K S0 m0 (⟨S, m, H⟩ : XCfg T Loc UInt8 Nat CA Nat)) (hi : i ∈ K.ids)
    (hst : K.step (S i) = .wr a v n) (hV : VInv K S0 m0 L tg e P H)
    (hlast : lastW (accsAt L tg e a) i = some v.toNat) :
    VInv K S0 m0 L tg e (fun i' b => P i' b ∧ ¬ (i' = i ∧ b = a)) (upd H i (.wr :: H i)) := by
  obtain ⟨⟨mi0, hrep⟩, _⟩ := hW i hi
  dsimp only at hrep
  intro i' b hP hw s mi hr
  by_cases h : i' = i
  · subst h
    simp only [upd_same] at hw hr
    simp only [replay_cons, hrep, Option.bind_some, rstep, hst, Option.some.injEq,
      Prod.mk.injEq] at hr
    rw [← hr.2]
    by_cases hb : b = a
    · subst hb; simpa using hlast
    · rw [hwrites_cons_iff K hrep (by intro v' n' h'; rw [hst] at h'; cases h'; exact hb rfl)] at hw
      rw [upd_other _ _ hb]
      exact hV i' b (fun h' => hP ⟨h', fun h'' => hb h''.2⟩) hw _ _ hrep
  · simp only [upd, h, ite_false] at hw hr
    exact hV i' b (fun h' => hP ⟨h', fun h'' => h h''.1⟩) hw s mi hr

theorem vinv_coll {L : List Row} {tg e : Nat} {P : Nat → Loc → Prop} {S : Nat → T}
    {m : Loc → UInt8} {H : Nat → List (Ev UInt8 Nat CA Nat)} {g t : Nat}
    (hW : Wf K S0 m0 (⟨S, m, H⟩ : XCfg T Loc UInt8 Nat CA Nat)) (hV : VInv K S0 m0 L tg e P H) :
    VInv K S0 m0 L tg e P (fireH K S H g t) := by
  intro j b hP hw s mi hr
  cases hp : part K S g j with
  | none => rw [fireH_of_none K hp] at hw hr; exact hV j b hP hw s mi hr
  | some c =>
    obtain ⟨hj, _, t', k, hst⟩ := part_eq_some K hp
    obtain ⟨⟨mi0, hrep⟩, _⟩ := hW j hj
    dsimp only at hrep
    rw [fireH_of_some K hp] at hw hr
    rw [hwrites_cons_iff K hrep (by simp [hst])] at hw
    simp only [replay_cons, hrep, Option.bind_some, rstep, hst, Option.some.injEq,
      Prod.mk.injEq] at hr
    rw [← hr.2]
    exact hV j b hP hw _ _ hrep

/-- A load row keeps the invariant. -/
theorem vinv_row_r {L : List Row} {r : Row} {tg e : Nat} {P : Nat → Loc → Prop}
    {H : Nat → List (Ev UInt8 Nat CA Nat)} (hk : r.kind = .r) (hV : VInv K S0 m0 L tg e P H) :
    VInv K S0 m0 (L ++ [r]) tg e P H := by
  intro i a hP hw s mi hr
  rw [lastW_row (fun _ _ => by rw [hk]; decide)]
  exact hV i a hP hw s mi hr

/-- A store row of thread `j`: its bytes become exceptions until the model writes them. -/
theorem vinv_row_w {L : List Row} {tg e : Nat} {l : Loc} {cnt : Nat} {bs : ByteArray} {j : Nat}
    {H : Nat → List (Ev UInt8 Nat CA Nat)} (hV : VInv K S0 m0 L tg e (fun _ _ => False) H) :
    VInv K S0 m0 (L ++ [⟨tg, e, l, cnt, .w, bs, j⟩]) tg e
      (fun i a => i = j ∧ ∃ t < cnt, a = l.add t) H := by
  intro i a hP hw s mi hr
  rw [lastW_row (fun ⟨_, _, hc⟩ hth _ => hP ⟨hth.symm, covers_add hc⟩)]
  exact hV i a id hw s mi hr

end VInv

/-- **Race freedom from a `Safe` table.** If the footprints and last written values of the
recorded histories are in a table passing `Safe` at every byte of interval `e`, the histories
pass `PhasesLast.RaceFreeL`. -/
theorem raceFreeL_of_table {T : Type} {K : Kernel (T) Loc UInt8 Nat Nat CA Out Nat}
    {S0 : Nat → T} {m0 : Loc → UInt8} {L : List Row} {tg e : Nat}
    {H : Nat → List (Ev UInt8 Nat CA Nat)} (hF : FootInv K S0 m0 L tg e H)
    (hV : VInv K S0 m0 L tg e (fun _ _ => False) H) (hT : ∀ a, Safe (accsAt L tg e a)) :
    RaceFreeL K S0 m0 H := by
  intro a
  have mem_of : ∀ {t k}, Covered L tg e t k a → ∃ v, (⟨t, k, v⟩ : Acc) ∈ accsAt L tg e a := by
    intro t k ⟨r, hr, htg, he, hth, hk, hc⟩
    refine ⟨(r.val.data[a.off - r.loc.off]?.getD 0).toNat, List.mem_filterMap.mpr ⟨r, hr, ?_⟩⟩
    simp [htg, he, hc, hth, hk]
  have wr_of : ∀ {i}, HWrites K S0 m0 i (H i) a → ∃ v, (⟨i, .w, v⟩ : Acc) ∈ accsAt L tg e a := by
    intro i ⟨q, ev, p, s, mi, v, nx, h1, h2, h3⟩
    exact mem_of ((hF i q ev p s mi h1 h2).2 a v nx h3)
  rcases hT a with hx | hat | ⟨hw, hls⟩
  · left
    intro i _ j _ hij hwi
    obtain ⟨vw, hmw⟩ := wr_of hwi
    have hne : ∀ k, (∃ vv, (⟨j, k, vv⟩ : Acc) ∈ accsAt L tg e a) → False := by
      intro k ⟨vv, hm⟩
      exact hij (hx _ hmw rfl _ hm).symm
    constructor
    · intro ⟨q', ev', p', s', mi', k', h1', h2', h3'⟩
      exact hne _ (mem_of ((hF j q' ev' p' s' mi' h1' h2').1 a k' h3'))
    · intro hwj
      exact hne _ (wr_of hwj)
  · -- only atomics: nobody wrote the byte
    left
    intro i _ j _ _ hwi
    obtain ⟨vw, hmw⟩ := wr_of hwi
    have := hat _ hmw
    simp [AccessSets.Kind.atomic] at this
  · -- only plain writes: nobody read it, and the writers' last values agree
    right
    refine ⟨fun i _ hr => ?_, fun i _ j _ hwi hwj si mi sj mj hri hrj => ?_⟩
    · obtain ⟨q, ev, p, s, mi, k, h1, h2, h3⟩ := hr
      obtain ⟨v, hm⟩ := mem_of ((hF i q ev p s mi h1 h2).1 a k h3)
      cases hw _ hm
    · have hvi := hV i a id hwi si mi hri
      have hvj := hV j a id hwj sj mj hrj
      obtain ⟨vi, hmi⟩ := wr_of hwi
      obtain ⟨vj, hmj⟩ := wr_of hwj
      rw [lastW_eq_lastVal hw] at hvi hvj
      have := hls _ hmi _ hmj
      simp only at this
      rw [hvi, hvj] at this
      exact UInt8.toNat_inj.mp (Option.some.inj this)

/-! ## Byte steps keep the value invariant -/

section Bytes
variable {σ M : Type} [Inhabited σ] (next : σ → Yield σ M) (n : Nat) {S0 : Nat → MTh σ M}
  {m0 : Loc → UInt8}

/-- `GroupSpec.load_steps` with `VInv`. -/
theorem load_stepsV {L : List Row} {tg e : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {cnt line : Nat} {s : σ} {k : σ → ByteArray → σ}
    (hx : x.S j = ⟨.load l cnt line s k, 0, #[]⟩) (hpos : 0 < cnt)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < cnt, Covered L tg e j .r (l.add i))
    (hV : VInv (kernel next n) S0 m0 L tg e (fun _ _ => False) x.H) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩ ∧
      y.m = x.m ∧ FootInv (kernel next n) S0 m0 L tg e y.H ∧
      VInv (kernel next n) S0 m0 L tg e (fun _ _ => False) y.H := by
  let ld (i : Nat) : MTh σ M := if i < cnt then ⟨.load l cnt line s k, i, readN x.m l i⟩
    else ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩
  have hj' : j ∈ (kernel next n).ids := List.mem_range.mpr hj
  suffices h : ∀ i ≤ cnt, ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (ld i) ∧
      y.m = x.m ∧ FootInv (kernel next n) S0 m0 L tg e y.H ∧
      VInv (kernel next n) S0 m0 L tg e (fun _ _ => False) y.H by
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := h cnt (Nat.le_refl _)
    exact ⟨y, h1, by simpa [ld] using h2, h3, h4, h5⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨x, Star.refl _, ?_, rfl, hF, hV⟩
    rw [upd_eq_self]; simp [ld, hpos, hx, readN]
  | succ i ih =>
    intro hi
    obtain ⟨⟨S, m, H⟩, hxy, hS, hm, hFy, hVy⟩ := ih (Nat.le_of_succ_le hi)
    simp only at hS hm hFy hVy
    have hlt : i < cnt := hi
    have hstep : (kernel next n).step (S j) = .rd (l.add i) fun v =>
        if i + 1 < cnt then ⟨.load l cnt line s k, i + 1, (readN x.m l i).push v⟩
        else ⟨next (k s ⟨(readN x.m l i).push v⟩), 0, #[]⟩ := by
      simp [hS, ld, hlt, kernel, kstep]
    have hW := (xstar_inv _ S0 m0 (hstar.trans hxy)).1
    refine ⟨_, Star.tail hxy (XStep.rd hj' hstep), ?_, hm, ?_, vinv_rd hW hj' hstep hVy⟩
    · simp only [hS, hm, upd_upd]
      congr 1
      by_cases h2 : i + 1 < cnt
      · simp [ld, h2, readN_succ]
      · have hc : cnt = i + 1 := by omega
        simp [ld, hc, readN_succ]
    · refine foot_cons _ hW hFy hj' _ _ (hist_upd H j _) ⟨?_, ?_⟩
      · intro a k' h; rw [hstep] at h; cases h; exact hcov i hlt
      · intro a v nx h; rw [hstep] at h; cases h

/-- `GroupSpec.store_steps` with `VInv`: the store's row is already in `L`, its bytes are the
exceptions until written. -/
theorem store_stepsV {L : List Row} {tg e : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {bs : ByteArray} {line : Nat} {nx : σ}
    (hx : x.S j = ⟨.store l bs line nx, 0, #[]⟩) (hpos : 0 < bs.size)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : FootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < bs.size, Covered L tg e j .w (l.add i))
    (hV : VInv (kernel next n) S0 m0 L tg e (fun i a => i = j ∧ ∃ t < bs.size, a = l.add t) x.H)
    (hlast : ∀ t < bs.size, lastW (accsAt L tg e (l.add t)) j = some (bs.data[t]!).toNat) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next nx, 0, #[]⟩ ∧
      y.m = writeN x.m l bs bs.size ∧ FootInv (kernel next n) S0 m0 L tg e y.H ∧
      VInv (kernel next n) S0 m0 L tg e (fun _ _ => False) y.H := by
  let wt (i : Nat) : MTh σ M := if i < bs.size then ⟨.store l bs line nx, i, #[]⟩
    else ⟨next nx, 0, #[]⟩
  have hj' : j ∈ (kernel next n).ids := List.mem_range.mpr hj
  suffices h : ∀ i ≤ bs.size, ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (wt i) ∧
      y.m = writeN x.m l bs i ∧ FootInv (kernel next n) S0 m0 L tg e y.H ∧
      VInv (kernel next n) S0 m0 L tg e
        (fun i' a => i' = j ∧ ∃ t, i ≤ t ∧ t < bs.size ∧ a = l.add t) y.H by
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := h bs.size (Nat.le_refl _)
    exact ⟨y, h1, by simpa [wt] using h2, h3, h4,
      h5.mono fun _ _ ⟨_, t, h1, h2, _⟩ => absurd h2 (Nat.not_lt.mpr h1)⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨x, Star.refl _, ?_, rfl, hF, hV.mono fun _ _ ⟨h1, t, ht, ha⟩ =>
      ⟨h1, t, Nat.zero_le _, ht, ha⟩⟩
    rw [upd_eq_self]; simp [wt, hpos, hx]
  | succ i ih =>
    intro hi
    obtain ⟨⟨S, m, H⟩, hxy, hS, hm, hFy, hVy⟩ := ih (Nat.le_of_succ_le hi)
    simp only at hS hm hFy hVy
    have hlt : i < bs.size := hi
    have hstep : (kernel next n).step (S j) = .wr (l.add i) bs.data[i]!
        (if i + 1 < bs.size then ⟨.store l bs line nx, i + 1, #[]⟩ else ⟨next nx, 0, #[]⟩) := by
      simp [hS, wt, hlt, kernel, kstep]
    have hW := (xstar_inv _ S0 m0 (hstar.trans hxy)).1
    refine ⟨_, Star.tail hxy (XStep.wr hj' hstep), ?_, by rw [hm, writeN_succ], ?_, ?_⟩
    · simp only [hS, upd_upd]
      congr 1
    · refine foot_cons _ hW hFy hj' _ _ (hist_upd H j _) ⟨?_, ?_⟩
      · intro a k' h; rw [hstep] at h; cases h
      · intro a v nx' h; rw [hstep] at h; cases h; exact hcov i hlt
    · refine (vinv_wr hW hj' hstep hVy (hlast i hlt)).mono ?_
      intro i' b ⟨⟨h1, t, hit, hts, hb⟩, hn⟩
      refine ⟨h1, t, ?_, hts, hb⟩
      rcases Nat.lt_or_eq_of_le hit with h | h
      · exact h
      · subst h; exact absurd ⟨h1, hb⟩ hn

end Bytes

/-! ## Simulation with the value invariant -/

section Sim
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Mem M) (get : M → Loc → UInt8)

/-- `GroupSpec.act_sim` with `VInv`, and the rows the move adds (of the current interval). -/
theorem act_simV {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {st st' : St σ M} {x : Cfg σ M}
    {j : Nat} (hL : Lawful mem get) (hR : Rel next get n S0 m0 st x)
    (hV : VInv (kernel next n) S0 m0 st.log.toList st.tg st.epoch (fun _ _ => False) x.H)
    (h : act next mem st j = .ok st') (hsy : st'.syncs = st.syncs) :
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧
      VInv (kernel next n) S0 m0 st'.log.toList st'.tg st'.epoch (fun _ _ => False) y.H ∧
      st'.tg = st.tg ∧ st'.epoch = st.epoch ∧
      ∃ R, st'.log.toList = st.log.toList ++ R ∧ ∀ r ∈ R, r.epoch = st.epoch := by
  have hj : j < n := by
    apply Classical.byContradiction; intro hj
    have := not_lt_done (hR.size ▸ hj : ¬ j < st.ths.size)
    simp [act, this] at h
  have hjs : j < st.ths.size := hR.size ▸ hj
  have hx : x.S j = ⟨st.ths[j]!, 0, #[]⟩ := by rw [hR.hS]; rfl
  unfold act at h
  dsimp only at h
  split at h
  · -- load
    rename_i l cnt line s0 k hy
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i hpos bs hld
    simp only [Except.ok.injEq] at h
    subst h
    have hcov := covered_row st.log.toList st.tg st.epoch j l cnt .r .empty
    obtain ⟨y, hxy, hyS, hym, hyF, hyV⟩ := load_stepsV next n hj (hy ▸ hx) (by omega) hR.star
      (FootInv.mono _ hR.foot fun r hr => List.mem_append_left _ hr) hcov (vinv_row_r rfl hV)
    refine ⟨y, hxy, ⟨?_, ?_, ?_, hR.star.trans hxy, ?_⟩, ?_, rfl, rfl,
      [⟨st.tg, st.epoch, l, cnt, .r, .empty, j⟩], ?_, by simp⟩
    · simp [St.answer_eq, St.ev, St.row, hR.size]
    · rw [hyS, hR.hS]
      simp only [St.answer_eq, St.ev, St.sev, St.row]
      rw [toS_set _ (by simpa using hjs), hy]
      simp [Yield.answer, hR.hm, readN, ← hL.load _ _ _ _ hld]
    · simpa [St.answer_eq, St.ev, St.row, hR.hm] using hym
    · simpa [St.answer_eq, St.ev, St.row] using hyF
    · simpa [St.answer_eq, St.ev, St.row] using hyV
    · simp [St.answer_eq, St.ev, St.row]
  · -- store
    rename_i l bs line nx hy
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i hpos st1 hst
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨m', hst', rfl⟩ := St.store_ok mem hst
    have hcov := covered_row st.log.toList st.tg st.epoch j l bs.size .w bs
    obtain ⟨y, hxy, hyS, hym, hyF, hyV⟩ := store_stepsV next n hj (hy ▸ hx) (by omega) hR.star
      (FootInv.mono _ hR.foot fun r hr => List.mem_append_left _ hr) hcov (vinv_row_w hV)
      (fun t ht => lastW_new ht)
    refine ⟨y, hxy, ⟨?_, ?_, ?_, hR.star.trans hxy, ?_⟩, ?_, rfl, rfl,
      [⟨st.tg, st.epoch, l, bs.size, .w, bs, j⟩], ?_, by simp⟩
    · simp [St.answer_eq, St.ev, St.row, hR.size]
    · rw [hyS, hR.hS]
      simp only [St.answer_eq, St.ev, St.sev, St.row]
      rw [toS_set _ (by simpa using hjs), hy]
      rfl
    · rw [hym, hR.hm]; simp [St.answer_eq, St.ev, St.row, writeN, hL.store _ _ _ _ hst']
    · simpa [St.answer_eq, St.ev, St.row] using hyF
    · simpa [St.answer_eq, St.ev, St.row] using hyV
    · simp [St.answer_eq, St.ev, St.row]
  · -- atomic
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp [St.answer_eq, St.ev, St.rowA] at hsy
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i st1 hst
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨m', -, rfl⟩ := St.store_ok mem hst
    simp [St.answer_eq, St.ev, St.rowA] at hsy
  · simp only [Except.ok.injEq] at h; subst h; simp [St.answer_eq] at hsy
  · simp at h
  · simp at h

/-- `GroupSpec.fireSg_sim` with `VInv`. -/
theorem fireSg_simV {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {st st' : St σ M}
    {x : Cfg σ M} {g : Nat} (hR : Rel next get n S0 m0 st x) (h : fireSg next st g = .ok st')
    (hno : st'.notes.size ≤ st.notes.size)
    (hV : VInv (kernel next n) S0 m0 st.log.toList st.tg st.epoch (fun _ _ => False) x.H) :
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧
      VInv (kernel next n) S0 m0 st'.log.toList st'.tg st'.epoch (fun _ _ => False) y.H ∧
      st'.tg = st.tg ∧
      st'.epoch = st.epoch ∧ st'.notes = st.notes ∧ st'.log = st.log ∧ st'.syncs = st.syncs := by
  let K := kernel next n
  dsimp only [fireSg] at h
  split at h
  · cases h; exact ⟨x, Star.refl _, hR, hV, rfl, rfl, rfl, rfl, rfl⟩
  rename_i site hbest
  split at h
  · cases h
  rename_i outs hcomb
  simp only [Except.ok.injEq] at h
  subst h
  -- no lane of the group is live elsewhere
  dsimp only [St.sev] at hno
  split at hno
  · simp only [Array.size_push] at hno; omega
  rename_i hpart
  have hlane : ∀ j, j < n → j / SIMD = g → (∃ s, st.ths[j]! = .done s) ∨
      ∃ prio c a s k, st.ths[j]! = .coll site prio c a s k := by
    intro j hj hg
    have hm : j ∈ sgLanes st.ths.size g := by
      rw [sgLanes_eq]; simp [hR.size, hj, hg]
    have := fun h' => hpart (List.any_eq_true.mpr ⟨j, hm, h'⟩)
    revert this
    cases st.ths[j]! <;> simp
  have hS : ∀ j, x.S j = ⟨st.ths[j]!, 0, #[]⟩ := fun j => by rw [hR.hS]; rfl
  -- the model's collective
  obtain ⟨j0, hj0, prio0, c0, a0, s0, k0, hy0⟩ := bestSite_mem hbest
  have hj0' : j0 < n ∧ j0 / SIMD = g := by
    rw [sgLanes_eq] at hj0; simpa [hR.size] using hj0
  have hex : ∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (x.S j) = .coll site c k :=
    ⟨j0, List.mem_range.mpr hj0'.1, hj0'.2, _, _, by rw [hS j0, hy0]; rfl⟩
  have hall : ∀ j ∈ K.ids, K.gid j = g → K.step (x.S j) = .halt ∨
      ∃ c k, K.step (x.S j) = .coll site c k := by
    intro j hj hg
    have hj := List.mem_range.mp hj
    rw [hS j]
    rcases hlane j hj hg with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  obtain ⟨S, m, H⟩ := x
  dsimp only at hS
  have hxs := XStep.coll (K := K) (H := H) (m := m) hex hall
  have hfold := foldl_modify (fireSlot next site outs) _ st.ths (sgLanes_nodup st.ths.size g)
  refine ⟨_, Star.tail (Star.refl _) hxs, ⟨?_, ?_, hR.hm, hR.star.tail hxs, ?_⟩, ?_,
    rfl, rfl, by simp only [St.sev_notes]; split <;> first | contradiction | rfl, rfl, rfl⟩
  · simpa [hR.size] using hfold.1
  · -- the thread states
    funext j
    simp only [toS, St.sev_ths]
    rw [hfold.2 j]
    have hcontribs : contribs K (part K S g) = collLanes st.ths (sgLanes st.ths.size g) site := by
      simp only [contribs, collLanes, sgLanes_eq, List.filterMap_filter, hR.size]
      refine filterMap_congr' (l := List.range n) fun j hj => ?_
      have hj := List.mem_range.mp hj
      by_cases hg : j / SIMD = g
      · simp only [part, K, kernel, List.mem_range, hj, hg, true_and, decide_true, ↓reduceIte]
        rw [hS j]
        rcases hlane j hj hg with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> simp [kstep, PAct.collC]
      · simp [part, K, kernel, hg]
    split
    · rename_i hjl
      have hjn : j < n := hR.size ▸ hjl.2
      have hg : j / SIMD = g := by
        have := hjl.1; rw [sgLanes_eq] at this; exact (List.mem_filter.mp this).2 |> of_decide_eq_true
      rcases hlane j hjn hg with ⟨s', h⟩ | ⟨p', c', a', s', k', h⟩
      · have hp : part K S g j = none := part_none_of_halt K (by rw [hS j, h]; rfl)
        rw [fire_of_none K hp, hS j, h]
        rfl
      · have hk : K.step (S j) = .coll site (c', a') fun o => ⟨next (k' s' o), 0, #[]⟩ := by
          rw [hS j, h]; rfl
        rw [fire_of_coll K (List.mem_range.mpr hjn) hg hk]
        have hc : K.comb site (contribs K (part K S g)) j = outs[j % SIMD]! := by
          show (match combine (contribs K (part K S g)) with
            | .ok o => o[j % SIMD]! | .error _ => default) = _
          rw [hcontribs, hcomb]
        simp only [h, fireSlot, ↓reduceIte, hc]
    · rename_i hjl
      have hp : part K S g j = none := by
        apply part_none_of_not
        intro ⟨hj, hg⟩
        apply hjl
        refine ⟨?_, hR.size ▸ List.mem_range.mp hj⟩
        rw [sgLanes_eq]; simp [hR.size, List.mem_range.mp hj, show j / SIMD = g from hg]
      rw [fire_of_none K hp, hS j]
  · exact foot_coll K (xstar_inv K S0 m0 hR.star).1 hR.foot g site
  · exact vinv_coll (xstar_inv K S0 m0 hR.star).1 hV

theorem fireSgs_simV {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} :
    ∀ {gs : List Nat} {st st' : St σ M} {x : Cfg σ M}, Rel next get n S0 m0 st x →
    VInv (kernel next n) S0 m0 st.log.toList st.tg st.epoch (fun _ _ => False) x.H →
    gs.foldlM (fireSg next) st = .ok st' → st'.notes.size ≤ st.notes.size →
    ∃ y, XStar (kernel next n) x y ∧ Rel next get n S0 m0 st' y ∧
      VInv (kernel next n) S0 m0 st'.log.toList st'.tg st'.epoch (fun _ _ => False) y.H ∧
      st'.tg = st.tg ∧ st'.epoch = st.epoch ∧ st'.log = st.log
  | [], st, st', x, hR, hV, h, _ => by cases h; exact ⟨x, Star.refl _, hR, hV, rfl, rfl, rfl⟩
  | g :: gs, st, st', x, hR, hV, h, hno => by
    rw [List.foldlM_cons] at h
    cases h1 : fireSg next st g with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      have he := fireSgs_ext next h
      obtain ⟨y, hxy, hR1, hV1, htg, hep, hnt, hlg, -⟩ :=
        fireSg_simV next get hR h1 (Nat.le_trans he.2.2.1 hno) hV
      obtain ⟨z, hyz, hR2, hV2, htg2, hep2, hlg2⟩ := fireSgs_simV hR1 hV1 h (hnt ▸ hno)
      exact ⟨z, hxy.trans hyz, hR2, hV2, htg2.trans htg, hep2.trans hep, hlg2.trans hlg⟩

/-- **A clean run with a `Safe` table is the checked run `RunL`.** `GroupSpec.loop_spec` with
`VInv`: from a state related to the model, a clean run of `loop` extends the log by rows of the
current and later intervals, and if the final table passes `TableSafe`, it is `RunL`. -/
theorem loop_specV {n : Nat} (hL : Lawful mem get) : ∀ (fuel : Nat) {st st_f : St σ M}
    {sch : List Choice} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {x : Cfg σ M},
    loop next mem fuel st sch = .ok (st_f, true) → st_f.syncs = st.syncs →
    st_f.notes.size ≤ st.notes.size → Rel next get n S0 m0 st x →
    VInv (kernel next n) S0 m0 st.log.toList st.tg st.epoch (fun _ _ => False) x.H →
    (∃ R, st_f.log.toList = st.log.toList ++ R ∧ ∀ r ∈ R, st.epoch ≤ r.epoch) ∧
    (TableSafe st_f.log.toList → RunL (kernel next n) S0 m0 (toS st_f.ths, get st_f.mem))
  | 0, _, _, _, _, _, _, h, _, _, _, _ => by simp [loop] at h
  | fuel + 1, st, st_f, sch, S0, m0, x, h, hsy, hno, hR, hV => by
    simp only [loop] at h
    split at h
    · simp at h
    · rename_i st1 b1 hm
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hst, hd⟩ := move_done next mem hm
      subst hst
      have hd := hd rfl
      have hall : ∀ j ∈ (kernel next n).ids, (kernel next n).step (x.S j) = .halt := by
        intro j hj
        have hj := List.mem_range.mp hj
        rw [hR.hS]
        exact halt_of_done next (hd j (hR.size ▸ hj)) _ _
      refine ⟨⟨[], by simp, by simp⟩, fun hT => ?_⟩
      have := RunL.last x hR.star hall (raceFreeL_of_table hR.foot hV (hT st1.tg st1.epoch))
      rwa [hR.hS, hR.hm] at this
    · rename_i st' sch' hm
      have e1 := move_ext next mem hm
      have e2 := loop_ext next mem h
      have hsy1 : st'.syncs = st.syncs := by have := e1.2.1; have := e2.2.1; omega
      have hno1 : st'.notes.size ≤ st.notes.size := by have := e2.2.2.1; omega
      have hsy' : st_f.syncs = st'.syncs := hsy.trans hsy1.symm
      have hno' : st_f.notes.size ≤ st'.notes.size := Nat.le_trans hno e1.2.2.1
      -- a move inside the interval: rows of this interval, then the rest of the run
      have inner : ∀ {y : Cfg σ M}, XStar (kernel next n) x y → Rel next get n S0 m0 st' y →
          VInv (kernel next n) S0 m0 st'.log.toList st'.tg st'.epoch (fun _ _ => False) y.H →
          st'.epoch = st.epoch →
          (∃ R, st'.log.toList = st.log.toList ++ R ∧ ∀ r ∈ R, st.epoch ≤ r.epoch) →
          (∃ R, st_f.log.toList = st.log.toList ++ R ∧ ∀ r ∈ R, st.epoch ≤ r.epoch) ∧
          (TableSafe st_f.log.toList → RunL (kernel next n) S0 m0 (toS st_f.ths, get st_f.mem)) := by
        intro y _ hR' hV' hep ⟨R1, hl1, hr1⟩
        obtain ⟨⟨R2, hl2, hr2⟩, hrun⟩ := loop_specV hL fuel h hsy' hno' hR' hV'
        refine ⟨⟨R1 ++ R2, by rw [hl2, hl1, List.append_assoc], fun r hr => ?_⟩, hrun⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact hr1 r hr
        · exact hep ▸ hr2 r hr
      rcases move_cases next mem hm with ⟨c, j, ha⟩ | ⟨g, hg⟩ | hr | hb | hw
      rotate_left 4
      · have := e2.2.1; omega
      · obtain ⟨y, hxy, hR', hV', -, hep, R, hl, hrr⟩ := act_simV next mem get hL
          (⟨hR.size, hR.hS, hR.hm, hR.star, hR.foot⟩ :
            Rel next get n S0 m0 { st with cur := c } x) hV ha hsy1
        exact inner hxy hR' hV' hep ⟨R, hl, fun r h => Nat.le_of_eq (hrr r h).symm⟩
      · obtain ⟨y, hxy, hR', hV', -, hep, -, hlg, -⟩ := fireSg_simV next get hR hg hno1 hV
        exact inner hxy hR' hV' hep ⟨[], by rw [hlg, List.append_nil], by simp⟩
      · obtain ⟨y, hxy, hR', hV', -, hep, hlg⟩ := fireSgs_simV next get hR hV hr hno1
        exact inner hxy hR' hV' hep ⟨[], by rw [hlg, List.append_nil], by simp⟩
      · obtain ⟨t, hbar, hR', htg, hep, hlg, -⟩ := fireBarrier_sim next get hR hb hno1
        obtain ⟨⟨R, hl, hr⟩, hrun⟩ := loop_specV hL fuel h hsy' hno' hR' (vinv_start _ _ _ _)
        rw [hlg] at hl
        rw [hep] at hr
        refine ⟨⟨R, hl, fun r h => Nat.le_of_succ_le (hr r h)⟩, fun hT => ?_⟩
        -- the rows after the barrier belong to later intervals
        have hT' : ∀ a, Safe (accsAt st.log.toList st.tg st.epoch a) := by
          intro a
          have := hT st.tg st.epoch a
          rwa [hl, accsAt_append, accsAt_other (fun r h => Nat.ne_of_gt (hr r h)),
            List.append_nil] at this
        exact RunL.next x t hR.star hbar (raceFreeL_of_table hR.foot hV hT') (hrun hT)

/-! ## The scheduler and the proved theorems -/

/-- **Clean runs with a `Safe` table are the checked run.** `GroupSpec.loop_run` under
`TableSafe`, the check `accesscheck` makes: the run is `PhasesLast.RunL`. -/
theorem loop_runL {n : Nat} (hL : Lawful mem get) {init : Nat → σ} {tg : Nat} {m : M}
    {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableSafe st.log.toList) :
    RunL (kernel next n) (toS (start next init n tg m log notes syncs).ths) (get m)
      (toS st.ths, get st.mem) :=
  (loop_specV next mem get hL fuel h hsy (Nat.le_of_eq hno) (rel_start next get _ _ _ _ _ _ _)
    (vinv_start _ _ _ _)).2 hT

/-- **Schedule independence under `Safe`.** `GroupSpec.run_unique` with `TableSafe` for
`TableExcl`: after one clean run whose table passes `safeB` at every byte of every interval,
every complete execution of the threadgroup ends in the same thread states and memory. -/
theorem run_uniqueL {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice}
    {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableSafe st.log.toList) :
    ∀ d, Star (PStep (kernel next n)) (toS (start next init n tg m log notes syncs).ths, get m) d →
      (∀ j ∈ (kernel next n).ids, (kernel next n).step (d.1 j) = .halt) →
      d = (toS st.ths, get st.mem) :=
  phased_detL (kernel next n) (by simp [kernel]; omega) (loop_runL next mem get hL h hsy hno hT)

/-- **The schedule does not matter** under `Safe`: two clean runs of the same threadgroup under
any two schedules, one of them with a table passing `TableSafe`, end in the same thread states
and memory. -/
theorem sched_indepL {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Row} {notes : Array Note} {syncs fuel fuel' : Nat}
    {sch sch' : List Choice} {st st' : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableSafe st.log.toList)
    (h' : loop next mem fuel' (start next init n tg m log notes syncs) sch' = .ok (st', true))
    (hsy' : st'.syncs = syncs) (hno' : st'.notes.size = notes.size) :
    toS st'.ths = toS st.ths ∧ get st'.mem = get st.mem := by
  obtain ⟨hs, hh⟩ := loop_star next mem get hL h' hsy' hno'
  have := run_uniqueL next mem get hn hL h hsy hno hT _ hs hh
  simp only [Prod.mk.injEq] at this
  exact this

end Sim

end AIRLean.Sem.Group
