import AIRLean.Sem.GroupSpec
import AIRLean.Model.SimdPhases
import AIRLean.Model.Grid

/-!
# Scheduler bridges to `Model/SimdPhases` and `Model/Grid`

Connects the executable threadgroup/grid scheduler (`Sem/Group.lean`, `Sem/GroupSpec.lean`)
directly to the two higher-level concurrency models:

1. **Scheduler ↔ `Model/SimdPhases.lean`** (intra-SIMD-group phase ordering across collectives):
   - `runP_of_run`: every `Phases.Run` is a `SimdPhases.RunP`.
   - `PhaseRow`, `TablePhaseExcl`: phase-tagged access rows permitting conflicting accesses between
     distinct lanes of the same SIMD group at different collective phases (`TablePhaseExcl` is
     strictly weaker than `TableExcl`, `tablePhaseExcl_of_tableExcl`).
   - `loopP`: total phase-tracking mirror of `Group.loop` (`loopP_eq_loop`), proving that a clean
     run whose phase-tagged access log passes `TablePhaseExcl` yields `SimdPhases.RunP`
     (`loopP_runP`), uniqueness of every complete `PStep` execution (`loopP_unique_sg`), and
     schedule independence across all clean `Group.loop` runs (`loopP_sched_indep_sg`).
2. **Scheduler ↔ `Model/Grid.lean`** (multi-threadgroup grid independence):
   - `TgLoc`, `DevLoc`, `splitLoc`, `unsplitLoc`, `liftKernel`: lossless split of flat `Loc`
     addresses into threadgroup-local and device-shared spaces (`isTgSpace l := l.space == 3`).
   - `tg_det_sg`, `grid_phased_det_sg`: `Grid.tg_det` and `Grid.grid_phased_det` strengthened from
     `Phases.Run` to `SimdPhases.RunP`.
   - `liftKernel_run`, `liftKernel_runP`, `pstep_to_solo`, `sched_tg_det`, `sched_tg_det_sg`,
     `sched_grid_det`, `sched_grid_det_sg`: clean scheduler runs with `TableExcl` (or `loopP` with
     `TablePhaseExcl`) yield single-threadgroup `Grid.Det` and grid-level determinism under
     `Grid.Indep`.
   - `sched_runGrid_seqRun`, `sched_runGrid_det`: a clean sequential `Group.runGrid` execution
     induces a `Grid.SeqRun` on `Grid.dispatch`, so under `Grid.Indep` and per-threadgroup
     determinism every concurrent `Grid.GStep` execution ends with the exact same final device
     memory and per-threadgroup states.
-/

namespace AIRLean.Sem.GroupModelBridge
open AIRLean.Epoch (Config upd upd_same upd_other)
open AIRLean.Phases
open AIRLean.SimdPhases
open AIRLean.Grid
open AIRLean.Sem.Group
open AIRLean.AccessSets (Acc Excl)

set_option linter.unusedSectionVars false

/-! ## Section 1: Scheduler ↔ `Model/SimdPhases.lean` -/

/-- Every `Phases.Run` is a `SimdPhases.RunP` (`RaceFree` implies `PhaseRaceFree`). -/
theorem runP_of_run {σ α V ι T C R G : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq G]
    (K : Kernel σ α V ι T C R G) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : Run K S0 m0 fin) : RunP K S0 m0 fin := by
  induction hr with
  | last c hc hch hrf =>
    exact RunP.last c hc hch (phaseRaceFree_of_raceFree K hrf)
  | next c t hc hcb hrf _ ih =>
    exact RunP.next c t hc hcb (phaseRaceFree_of_raceFree K hrf) ih

/-- An access-table row tagged with the accessing thread's SIMD-group collective phase. -/
structure PhaseRow where
  row : Row
  sgPhase : Nat

/-- Phase-aware exclusivity on a phase-tagged access log: conflicting accesses in the same
threadgroup and barrier interval are allowed only between distinct lanes of the same SIMD group
at different collective phases. -/
def TablePhaseExcl (plog : List PhaseRow) : Prop :=
  ∀ r1 ∈ plog, ∀ r2 ∈ plog,
    r1.row.tg = r2.row.tg → r1.row.epoch = r2.row.epoch →
    r1.row.thread ≠ r2.row.thread → r1.row.kind = .w →
    (∃ a, covers r1.row a ∧ covers r2.row a) →
    r1.row.thread / SIMD = r2.row.thread / SIMD ∧ r1.sgPhase ≠ r2.sgPhase

/-- `TableExcl` on the underlying rows implies `TablePhaseExcl`. -/
theorem tablePhaseExcl_of_tableExcl {plog : List PhaseRow}
    (hx : TableExcl (plog.map (·.row))) : TablePhaseExcl plog := by
  intro r1 hr1 r2 hr2 htg hep hne hkw ⟨a, hc1, hc2⟩
  exfalso
  have hm1 : (⟨r1.row.thread, r1.row.kind, (r1.row.val.data[a.off - r1.row.loc.off]?.getD 0).toNat⟩ : Acc) ∈
      accsAt (plog.map (·.row)) r1.row.tg r1.row.epoch a := by
    refine List.mem_filterMap.mpr ⟨r1.row, List.mem_map.mpr ⟨r1, hr1, rfl⟩, ?_⟩
    simp [hc1]
  have hm2 : (⟨r2.row.thread, r2.row.kind, (r2.row.val.data[a.off - r2.row.loc.off]?.getD 0).toNat⟩ : Acc) ∈
      accsAt (plog.map (·.row)) r1.row.tg r1.row.epoch a := by
    refine List.mem_filterMap.mpr ⟨r2.row, List.mem_map.mpr ⟨r2, hr2, rfl⟩, ?_⟩
    simp [htg, hep, hc2]
  exact hne (hx r1.row.tg r1.row.epoch a _ hm1 (by simp [hkw, AccessSets.Kind.mods]) _ hm2).symm

/-- Thread `j` at SIMD-group phase `p` has a phase-tagged row of kind `k` covering `a`. -/
def PhaseCovered (plog : List PhaseRow) (tg e j p : Nat) (k : AccessSets.Kind) (a : Loc) : Prop :=
  ∃ pr ∈ plog, pr.row.tg = tg ∧ pr.row.epoch = e ∧ pr.row.thread = j ∧
    pr.sgPhase = p ∧ pr.row.kind = k ∧ covers pr.row a

theorem PhaseCovered.mono {L L' : List PhaseRow} {tg e j p k a}
    (h : PhaseCovered L tg e j p k a) (hs : ∀ r ∈ L, r ∈ L') : PhaseCovered L' tg e j p k a := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hs r hr, h⟩

/-- Phase-tagged footprint invariant: every read/write event in every thread's history is covered
at its exact collective phase `SimdPhases.ph p`. -/
def PhaseFootInv {T : Type} (K : Kernel T Loc UInt8 Nat Nat CA Out Nat) (S0 : Nat → T)
    (m0 : Loc → UInt8) (plog : List PhaseRow) (tg e : Nat)
    (H : Nat → List (Ev UInt8 Nat CA Nat)) : Prop :=
  ∀ i q ev p s mi, H i = q ++ ev :: p → replay K i (S0 i, m0) p = some (s, mi) →
    (∀ a k, K.step s = .rd a k → PhaseCovered plog tg e i (ph p) .r a) ∧
    (∀ a v nx, K.step s = .wr a v nx → PhaseCovered plog tg e i (ph p) .w a)

section PhaseFoot
variable {T : Type} (K : Kernel T Loc UInt8 Nat Nat CA Out Nat) {S0 : Nat → T} {m0 : Loc → UInt8}

theorem PhaseFootInv.mono {L L' : List PhaseRow} {tg e H} (h : PhaseFootInv K S0 m0 L tg e H)
    (hs : ∀ r ∈ L, r ∈ L') : PhaseFootInv K S0 m0 L' tg e H :=
  fun i q ev p s mi h1 h2 =>
    let ⟨a, b⟩ := h i q ev p s mi h1 h2
    ⟨fun x k hk => (a x k hk).mono hs, fun x v n hk => (b x v n hk).mono hs⟩

theorem phaseFootInv_start (L : List PhaseRow) (tg e : Nat) :
    PhaseFootInv K S0 m0 L tg e (XCfg.start S0 m0 : XCfg T Loc UInt8 Nat CA Nat).H := by
  intro i q ev p s mi h; simp [XCfg.start] at h

theorem phaseFoot_cons {L : List PhaseRow} {tg e : Nat} {x : XCfg T Loc UInt8 Nat CA Nat}
    (hW : Wf K S0 m0 x) (hF : PhaseFootInv K S0 m0 L tg e x.H) {i : Nat} (hi : i ∈ K.ids)
    (ev : Ev UInt8 Nat CA Nat) (H' : Nat → List (Ev UInt8 Nat CA Nat))
    (hH : ∀ j, H' j = x.H j ∨ (j = i ∧ H' j = ev :: x.H j))
    (hc : (∀ a k, K.step (x.S i) = .rd a k → PhaseCovered L tg e i (ph (x.H i)) .r a) ∧
      (∀ a v nx, K.step (x.S i) = .wr a v nx → PhaseCovered L tg e i (ph (x.H i)) .w a)) :
    PhaseFootInv K S0 m0 L tg e H' := by
  intro j q e' p s mi hq hr
  rcases hH j with h | ⟨rfl, h⟩
  · exact hF j q e' p s mi (h ▸ hq) hr
  · rw [h] at hq
    rcases cons_eq_append_cons hq with ⟨_, _, hp⟩ | ⟨q', _, hq'⟩
    · subst hp
      obtain ⟨⟨mi', hrep⟩, _⟩ := hW j hi
      rw [hrep] at hr
      cases hr
      exact hc
    · exact hF j q' e' p s mi hq' hr

theorem phaseFoot_coll {L : List PhaseRow} {tg e : Nat} {x : XCfg T Loc UInt8 Nat CA Nat}
    (hW : Wf K S0 m0 x) (hF : PhaseFootInv K S0 m0 L tg e x.H) (g t : Nat) :
    PhaseFootInv K S0 m0 L tg e (fireH K x.S x.H g t) := by
  intro j q e' p s mi hq hr
  cases hp : part K x.S g j with
  | none => rw [fireH_of_none K hp] at hq; exact hF j q e' p s mi hq hr
  | some c =>
    rw [fireH_of_some K hp] at hq
    obtain ⟨hj, _, t', k, hst⟩ := part_eq_some K hp
    rcases cons_eq_append_cons hq with ⟨_, _, hp'⟩ | ⟨q', _, hq'⟩
    · subst hp'
      obtain ⟨⟨mi', hrep⟩, _⟩ := hW j hj
      rw [hrep] at hr
      cases hr
      exact ⟨fun a k' h => (by rw [hst] at h; cases h), fun a v nx h => (by rw [hst] at h; cases h)⟩
    · exact hF j q' e' p s mi hq' hr

end PhaseFoot

/-- **Phase-aware race freedom from a phase-tagged access table.** If the footprints of the
recorded histories are covered by a phase-tagged table `L` whose rows appear in `Lf` passing
`TablePhaseExcl`, the histories satisfy `SimdPhases.PhaseRaceFree`. -/
theorem phaseRaceFree_of_phaseTable {σ M : Type} [Inhabited σ] {next : σ → Yield σ M} {n : Nat}
    {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {L Lf : List PhaseRow} {tg e : Nat}
    {H : Nat → List (Ev UInt8 Nat CA Nat)}
    (hF : PhaseFootInv (kernel next n) S0 m0 L tg e H)
    (hs : ∀ r ∈ L, r ∈ Lf) (hx : TablePhaseExcl Lf) :
    PhaseRaceFree (kernel next n) S0 m0 H := by
  intro i _ j _ hij a p1 p2 hw hj'
  obtain ⟨q1, e1, h1, s1, mi1, v1, nx1, hh1, hr1, hst1, hp1⟩ := hw
  obtain ⟨pr1, hpr1, htg1, hep1, hth1, hph1, hkw1, hcov1⟩ := (hF i q1 e1 h1 s1 mi1 hh1 hr1).2 a v1 nx1 hst1
  have hcov2 : ∃ pr2 ∈ Lf, pr2.row.tg = tg ∧ pr2.row.epoch = e ∧ pr2.row.thread = j ∧
      pr2.sgPhase = p2 ∧ covers pr2.row a := by
    rcases hj' with ⟨q2, e2, h2, s2, mi2, k2, hh2, hr2, hst2, hp2⟩ |
                    ⟨q2, e2, h2, s2, mi2, v2, nx2, hh2, hr2, hst2, hp2⟩
    · obtain ⟨pr2, hpr2, htg2, hep2, hth2, hph2, _, hcov2⟩ := (hF j q2 e2 h2 s2 mi2 hh2 hr2).1 a k2 hst2
      exact ⟨pr2, hs pr2 hpr2, htg2, hep2, hth2, by omega, hcov2⟩
    · obtain ⟨pr2, hpr2, htg2, hep2, hth2, hph2, _, hcov2⟩ := (hF j q2 e2 h2 s2 mi2 hh2 hr2).2 a v2 nx2 hst2
      exact ⟨pr2, hs pr2 hpr2, htg2, hep2, hth2, by omega, hcov2⟩
  obtain ⟨pr2, hpr2, htg2, hep2, hth2, hph2, hc2⟩ := hcov2
  have hres := hx pr1 (hs pr1 hpr1) pr2 hpr2 (htg1.trans htg2.symm) (hep1.trans hep2.symm)
    (by rw [hth1, hth2]; exact hij) hkw1 ⟨a, hcov1, hc2⟩
  rw [hth1, hth2, hph1, hp1, hph2] at hres
  exact hres

/-! ### Phase-tracking mirror of `Group.loop` -/

section PhaseLoop
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Group.Mem M)
  (get : M → Loc → UInt8)

/-- Phase-tagged result of one scheduler move. -/
inductive MoveP (σ M : Type) where
  | step (st : St σ M) (sch : List Choice) (sgPhase : Nat → Nat) (plog : Array PhaseRow)
  | stop (st : St σ M) (done : Bool) (plog : Array PhaseRow)

def actP (st : St σ M) (j : Nat) (sgPhase : Nat → Nat) (plog : Array PhaseRow) :
    Except (Stopped σ M) (St σ M × (Nat → Nat) × Array PhaseRow) :=
  match act next mem st j with
  | .error e => .error e
  | .ok st' =>
    let plog' := match st.ths[j]! with
      | .load l cnt _ _ _ => plog.push ⟨⟨st.tg, st.epoch, l, cnt, .r, .empty, j⟩, sgPhase (j / SIMD)⟩
      | .store l bs _ _ => plog.push ⟨⟨st.tg, st.epoch, l, bs.size, .w, bs, j⟩, sgPhase (j / SIMD)⟩
      | _ => plog
    .ok (st', sgPhase, plog')

def fireSgP (st : St σ M) (g : Nat) (sgPhase : Nat → Nat) (plog : Array PhaseRow) :
    Except (Stopped σ M) (St σ M × (Nat → Nat) × Array PhaseRow) :=
  match fireSg next st g with
  | .error e => .error e
  | .ok st' =>
    let sgPhase' := match bestSite st.ths (sgLanes st.ths.size g) with
      | some _ => upd sgPhase g (sgPhase g + 1)
      | none => sgPhase
    .ok (st', sgPhase', plog)

def fireSgsP : List Nat → St σ M → (Nat → Nat) → Array PhaseRow →
    Except (Stopped σ M) (St σ M × (Nat → Nat) × Array PhaseRow)
  | [], st, sgPhase, plog => .ok (st, sgPhase, plog)
  | g :: gs, st, sgPhase, plog =>
    match fireSgP next st g sgPhase plog with
    | .error e => .error e
    | .ok (st1, sgPhase1, plog1) => fireSgsP gs st1 sgPhase1 plog1

def fireRoundP (st : St σ M) (sgPhase : Nat → Nat) (plog : Array PhaseRow) :
    Except (Stopped σ M) (St σ M × (Nat → Nat) × Array PhaseRow) :=
  fireSgsP next (List.range ((st.ths.size + SIMD - 1) / SIMD)) st sgPhase plog

def fireBarrierP (st : St σ M) (plog : Array PhaseRow) :
    Except (Stopped σ M) (St σ M × (Nat → Nat) × Array PhaseRow) :=
  (fireBarrier next st).map fun st' => (st', fun _ => 0, plog)

def pickP (st : St σ M) (c : Choice) (rest : List Choice) (sgPhase : Nat → Nat)
    (plog : Array PhaseRow) : Except (Stopped σ M) (MoveP σ M) :=
  match c with
  | .run t =>
    if t < st.ths.size ∧ st.ths[t]!.runnable then
      (actP next mem st t sgPhase plog).map fun (st', ph', pl') => .step st' rest ph' pl'
    else .error (.badChoice st.tg c, st)
  | .fire g =>
    if canFire st g then
      (fireSgP next st g sgPhase plog).map fun (st', ph', pl') => .step st' rest ph' pl'
    else .error (.badChoice st.tg c, st)

def moveP (st : St σ M) (sch : List Choice) (sgPhase : Nat → Nat) (plog : Array PhaseRow) :
    Except (Stopped σ M) (MoveP σ M) :=
  match firstFrom st.ths st.cur with
  | some t =>
    match sch with
    | c :: rest => pickP next mem st c rest sgPhase plog
    | [] => (actP next mem { st with cur := t } t sgPhase plog).map fun (st', ph', pl') =>
        .step st' [] ph' pl'
  | none =>
    match wake next mem st with
    | some st' => .ok (.step st' sch sgPhase plog)
    | none =>
      if st.ths.any (·.isColl) then
        match sch with
        | c :: rest => pickP next mem st c rest sgPhase plog
        | [] => (fireRoundP next st sgPhase plog).map fun (st', ph', pl') => .step st' [] ph' pl'
      else if st.ths.any (·.isSpin) then .ok (.stop st false plog)
      else if st.ths.all (·.isDone) then .ok (.stop st true plog)
      else (fireBarrierP next st plog).map fun (st', ph', pl') => .step st' sch ph' pl'

/-- Total phase-tracking mirror of `Group.loop`: performs the exact same moves and produces the
exact same `(St, Bool)` while recording each SIMD group's collective phase on every access row. -/
def loopP : Nat → St σ M → List Choice → (Nat → Nat) → Array PhaseRow →
    Except (Stopped σ M) (St σ M × Bool × Array PhaseRow)
  | 0, st, _, _, _ => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1, st, sch, sgPhase, plog =>
    match moveP next mem st sch sgPhase plog with
    | .error e => .error e
    | .ok (.stop st' b pl') => .ok (st', b, pl')
    | .ok (.step st' sch' ph' pl') => loopP fuel st' sch' ph' pl'

private def MoveP.forget : MoveP σ M → Move σ M
  | .step st sch _ _ => .step st sch
  | .stop st b _ => .stop st b

private theorem actP_fst (st : St σ M) (j : Nat) (ph : Nat → Nat) (plog : Array PhaseRow) :
    (actP next mem st j ph plog).map Prod.fst = act next mem st j := by
  unfold actP; cases act next mem st j <;> rfl

private theorem fireSgP_fst (st : St σ M) (g : Nat) (ph : Nat → Nat) (plog : Array PhaseRow) :
    (fireSgP next st g ph plog).map Prod.fst = fireSg next st g := by
  unfold fireSgP; cases fireSg next st g <;> rfl

private theorem fireSgsP_fst : ∀ (gs : List Nat) (st : St σ M) (ph : Nat → Nat) (plog : Array PhaseRow),
    (fireSgsP next gs st ph plog).map Prod.fst = gs.foldlM (fireSg next) st
  | [], _, _, _ => rfl
  | g :: gs, st, ph, plog => by
    simp only [fireSgsP, List.foldlM_cons]
    have h1 := fireSgP_fst next st g ph plog
    cases hf : fireSgP next st g ph plog with
    | error e =>
      rw [hf] at h1
      have : fireSg next st g = .error e := h1.symm
      simp [this, Except.map, Bind.bind, Except.bind]
    | ok r =>
      obtain ⟨st1, ph1, pl1⟩ := r
      rw [hf] at h1
      have : fireSg next st g = .ok st1 := h1.symm
      simp only [this, Bind.bind, Except.bind]
      exact fireSgsP_fst gs st1 ph1 pl1

private theorem fireBarrierP_fst (st : St σ M) (plog : Array PhaseRow) :
    (fireBarrierP next st plog).map Prod.fst = fireBarrier next st := by
  unfold fireBarrierP; cases fireBarrier next st <;> rfl

private theorem pickP_forget (st : St σ M) (c : Choice) (rest : List Choice)
    (ph : Nat → Nat) (plog : Array PhaseRow) :
    (pickP next mem st c rest ph plog).map MoveP.forget = pick next mem st c rest := by
  unfold pickP pick
  cases c with
  | run t =>
    by_cases h : t < st.ths.size ∧ st.ths[t]!.runnable
    · simp only [h, and_self, ↓reduceIte]
      rw [← actP_fst next mem st t ph plog]
      cases actP next mem st t ph plog <;> rfl
    · simp [h, Except.map]
  | fire g =>
    by_cases h : canFire st g
    · simp only [h, ↓reduceIte]
      rw [← fireSgP_fst next st g ph plog]
      cases fireSgP next st g ph plog <;> rfl
    · simp [h, Except.map]

private theorem moveP_forget (st : St σ M) (sch : List Choice) (ph : Nat → Nat)
    (plog : Array PhaseRow) :
    (moveP next mem st sch ph plog).map MoveP.forget = move next mem st sch := by
  unfold moveP move
  cases firstFrom st.ths st.cur with
  | some t =>
    cases sch with
    | cons c rest => exact pickP_forget next mem st c rest ph plog
    | nil =>
      dsimp only
      rw [← actP_fst next mem { st with cur := t } t ph plog]
      cases actP next mem { st with cur := t } t ph plog <;> rfl
  | none =>
    cases wake next mem st with
    | some st' => rfl
    | none =>
      by_cases hc : st.ths.any (·.isColl)
      · simp only [hc, ↓reduceIte]
        cases sch with
        | cons c rest => exact pickP_forget next mem st c rest ph plog
        | nil =>
          unfold fireRoundP fireRound
          rw [← fireSgsP_fst next (List.range ((st.ths.size + SIMD - 1) / SIMD)) st ph plog]
          cases fireSgsP next (List.range ((st.ths.size + SIMD - 1) / SIMD)) st ph plog <;> rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : st.ths.any (·.isSpin)
        · simp [hs, Except.map, MoveP.forget]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          by_cases hd : st.ths.all (·.isDone)
          · simp [hd, Except.map, MoveP.forget]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            rw [← fireBarrierP_fst next st plog]
            cases fireBarrierP next st plog <;> rfl

/-- **`loopP` is observationally identical to `Group.loop`** on `(St, Bool)`. -/
theorem loopP_eq_loop : ∀ (fuel : Nat) (st : St σ M) (sch : List Choice) (ph : Nat → Nat)
    (plog : Array PhaseRow),
    (loopP next mem fuel st sch ph plog).map (fun r => (r.1, r.2.1)) = loop next mem fuel st sch
  | 0, _, _, _, _ => rfl
  | fuel + 1, st, sch, ph, plog => by
    simp only [loopP, loop]
    have hm := moveP_forget next mem st sch ph plog
    cases hmp : moveP next mem st sch ph plog with
    | error e =>
      rw [hmp] at hm
      have : move next mem st sch = .error e := hm.symm
      simp [this, Except.map]
    | ok mp =>
      rw [hmp] at hm
      cases mp with
      | stop st' b pl' =>
        have : move next mem st sch = .ok (.stop st' b) := hm.symm
        simp [this, Except.map]
      | step st' sch' ph' pl' =>
        have : move next mem st sch = .ok (.step st' sch') := hm.symm
        simp only [this]
        exact loopP_eq_loop fuel st' sch' ph' pl'

private theorem phaseCovered_row (L : List PhaseRow) (tg e j sgPh : Nat) (l : Loc) (cnt : Nat)
    (k : AccessSets.Kind) (v : ByteArray) :
    ∀ i < cnt, PhaseCovered (L ++ [⟨⟨tg, e, l, cnt, k, v, j⟩, sgPh⟩]) tg e j sgPh k (l.add i) :=
  fun i hi => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, by simp [Loc.add], by simp [Loc.add]; omega⟩

private theorem load_steps_phase {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}
    {L : List PhaseRow} {tg e sgPh : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {cnt line : Nat} {s : σ} {k : σ → ByteArray → σ}
    (hx : x.S j = ⟨.load l cnt line s k, 0, #[]⟩)
    (hpos : 0 < cnt)
    (hph0 : ph (x.H j) = sgPh)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : PhaseFootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < cnt, PhaseCovered L tg e j sgPh .r (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩ ∧
      y.m = x.m ∧ PhaseFootInv (kernel next n) S0 m0 L tg e y.H ∧
      (∀ t, ph (y.H t) = ph (x.H t)) := by
  let ld (i : Nat) : MTh σ M := if i < cnt then ⟨.load l cnt line s k, i, readN x.m l i⟩
    else ⟨next (k s ⟨readN x.m l cnt⟩), 0, #[]⟩
  have hj' : j ∈ (kernel next n).ids := List.mem_range.mpr hj
  suffices h : ∀ i ≤ cnt, ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (ld i) ∧
      y.m = x.m ∧ PhaseFootInv (kernel next n) S0 m0 L tg e y.H ∧
      (∀ t, ph (y.H t) = ph (x.H t)) by
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := h cnt (Nat.le_refl _)
    exact ⟨y, h1, by simpa [ld] using h2, h3, h4, h5⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨x, Star.refl _, ?_, rfl, hF, fun _ => rfl⟩
    rw [upd_eq_self]; simp [ld, hpos, hx, readN]
  | succ i ih =>
    intro hi
    obtain ⟨⟨S, m, H⟩, hxy, hS, hm, hFy, hph⟩ := ih (Nat.le_of_succ_le hi)
    simp only at hS hm hFy hph
    have hlt : i < cnt := hi
    have hstep : (kernel next n).step (S j) = .rd (l.add i) fun v =>
        if i + 1 < cnt then ⟨.load l cnt line s k, i + 1, (readN x.m l i).push v⟩
        else ⟨next (k s ⟨(readN x.m l i).push v⟩), 0, #[]⟩ := by
      simp [hS, ld, hlt, kernel, kstep]
    refine ⟨_, Star.tail hxy (XStep.rd hj' hstep), ?_, hm, ?_, ?_⟩
    · simp only [hS, hm, upd_upd]
      congr 1
      by_cases h2 : i + 1 < cnt
      · simp [ld, h2, readN_succ]
      · have hc : cnt = i + 1 := by omega
        simp [ld, hc, readN_succ]
    · have hW := (xstar_inv _ S0 m0 (hstar.trans hxy)).1
      refine phaseFoot_cons _ hW hFy hj' _ _ (hist_upd H j _) ⟨?_, ?_⟩
      · intro a k' h; rw [hstep] at h; cases h
        rw [hph j, hph0]; exact hcov i hlt
      · intro a v nx h; rw [hstep] at h; cases h
    · intro t
      by_cases htj : t = j
      · subst htj; simp only [upd_same]; exact hph t
      · simp only [upd, htj, ↓reduceIte]; exact hph t

private theorem store_steps_phase {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}
    {L : List PhaseRow} {tg e sgPh : Nat} {x : Cfg σ M} {j : Nat} (hj : j < n)
    {l : Loc} {bs : ByteArray} {line : Nat} {nx : σ}
    (hx : x.S j = ⟨.store l bs line nx, 0, #[]⟩)
    (hpos : 0 < bs.size)
    (hph0 : ph (x.H j) = sgPh)
    (hstar : XStar (kernel next n) (XCfg.start S0 m0) x)
    (hF : PhaseFootInv (kernel next n) S0 m0 L tg e x.H)
    (hcov : ∀ i < bs.size, PhaseCovered L tg e j sgPh .w (l.add i)) :
    ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j ⟨next nx, 0, #[]⟩ ∧
      y.m = writeN x.m l bs bs.size ∧ PhaseFootInv (kernel next n) S0 m0 L tg e y.H ∧
      (∀ t, ph (y.H t) = ph (x.H t)) := by
  let wt (i : Nat) : MTh σ M := if i < bs.size then ⟨.store l bs line nx, i, #[]⟩
    else ⟨next nx, 0, #[]⟩
  have hj' : j ∈ (kernel next n).ids := List.mem_range.mpr hj
  suffices h : ∀ i ≤ bs.size, ∃ y, XStar (kernel next n) x y ∧ y.S = upd x.S j (wt i) ∧
      y.m = writeN x.m l bs i ∧ PhaseFootInv (kernel next n) S0 m0 L tg e y.H ∧
      (∀ t, ph (y.H t) = ph (x.H t)) by
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := h bs.size (Nat.le_refl _)
    exact ⟨y, h1, by simpa [wt] using h2, h3, h4, h5⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨x, Star.refl _, ?_, rfl, hF, fun _ => rfl⟩
    rw [upd_eq_self]; simp [wt, hpos, hx]
  | succ i ih =>
    intro hi
    obtain ⟨⟨S, m, H⟩, hxy, hS, hm, hFy, hph⟩ := ih (Nat.le_of_succ_le hi)
    simp only at hS hm hFy hph
    have hlt : i < bs.size := hi
    have hstep : (kernel next n).step (S j) = .wr (l.add i) bs.data[i]!
        (if i + 1 < bs.size then ⟨.store l bs line nx, i + 1, #[]⟩ else ⟨next nx, 0, #[]⟩) := by
      simp [hS, wt, hlt, kernel, kstep]
    refine ⟨_, Star.tail hxy (XStep.wr hj' hstep), ?_, by rw [hm, writeN_succ], ?_, ?_⟩
    · simp only [hS, upd_upd]; congr 1
    · have hW := (xstar_inv _ S0 m0 (hstar.trans hxy)).1
      refine phaseFoot_cons _ hW hFy hj' _ _ (hist_upd H j _) ⟨?_, ?_⟩
      · intro a k' h; rw [hstep] at h; cases h
      · intro a v nx' h; rw [hstep] at h; cases h
        rw [hph j, hph0]; exact hcov i hlt
    · intro t
      by_cases htj : t = j
      · subst htj; simp only [upd_same]; exact hph t
      · simp only [upd, htj, ↓reduceIte]; exact hph t

/-- Simulation invariant for `loopP`: executable state, model configuration, phase-tagged
footprints, and exact SIMD-group phase tracking for every live lane. -/
structure PhaseRel (n : Nat) (S0 : Nat → MTh σ M) (m0 : Loc → UInt8)
    (st : St σ M) (sgPhase : Nat → Nat) (plog : Array PhaseRow) (x : Cfg σ M) : Prop where
  size : st.ths.size = n
  hS : x.S = toS st.ths
  hm : x.m = get st.mem
  star : XStar (kernel next n) (XCfg.start S0 m0) x
  pfoot : PhaseFootInv (kernel next n) S0 m0 plog.toList st.tg st.epoch x.H
  gph : ∀ j < n, (kernel next n).step (x.S j) ≠ .halt → ph (x.H j) = sgPhase (j / SIMD)

private theorem actP_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}
    {st st' : St σ M} {sgPhase sgPhase' : Nat → Nat} {plog plog' : Array PhaseRow}
    {x : Cfg σ M} {j : Nat} (hL : Lawful mem get)
    (hR : PhaseRel next get n S0 m0 st sgPhase plog x)
    (h : actP next mem st j sgPhase plog = .ok (st', sgPhase', plog'))
    (hsy : st'.syncs = st.syncs) :
    ∃ y, XStar (kernel next n) x y ∧ PhaseRel next get n S0 m0 st' sgPhase' plog' y ∧
      plog.toList <+: plog'.toList := by
  unfold actP at h
  cases ha : act next mem st j with
  | error e => rw [ha] at h; cases h
  | ok s1 =>
    rw [ha] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hj : j < n := by
      apply Classical.byContradiction; intro hj
      have := not_lt_done (hR.size ▸ hj : ¬ j < st.ths.size)
      simp [act, this] at ha
    have hjs : j < st.ths.size := hR.size ▸ hj
    have hx : x.S j = ⟨st.ths[j]!, 0, #[]⟩ := by rw [hR.hS]; rfl
    unfold act at ha; dsimp only at ha
    split at ha
    · -- load
      rename_i l cnt line s0 k hy
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      rename_i hpos bs hld
      simp only [Except.ok.injEq] at ha; subst ha
      have hlive : (kernel next n).step (x.S j) ≠ .halt := by
        rw [hx, hy]; simp [kernel, kstep, show 0 < cnt by omega]
      have hphj : ph (x.H j) = sgPhase (j / SIMD) := hR.gph j hj hlive
      have hpl : (plog.push ⟨⟨st.tg, st.epoch, l, cnt, .r, .empty, j⟩, sgPhase (j / SIMD)⟩).toList =
          plog.toList ++ [⟨⟨st.tg, st.epoch, l, cnt, .r, .empty, j⟩, sgPhase (j / SIMD)⟩] := by
        simp [Array.toList_push]
      have hcov := phaseCovered_row plog.toList st.tg st.epoch j (sgPhase (j / SIMD)) l cnt .r .empty
      obtain ⟨y, hxy, hyS, hym, hyF, hyph⟩ := load_steps_phase next hj (hy ▸ hx) (by omega) hphj
        hR.star (PhaseFootInv.mono _ hR.pfoot fun r hr => List.mem_append_left _ hr) hcov
      refine ⟨y, hxy, ⟨?_, ?_, ?_, hR.star.trans hxy, ?_, ?_⟩, ?_⟩
      · simp [St.answer_eq, St.ev, St.row, hR.size]
      · rw [hyS, hR.hS]; simp only [St.answer_eq, St.ev, St.sev, St.row]
        rw [toS_set _ (by simpa using hjs), hy]
        simp [Yield.answer, hR.hm, readN, ← hL.load _ _ _ _ hld]
      · simpa [St.answer_eq, St.ev, St.row, hR.hm] using hym
      · simpa [hy, hpl, St.answer_eq, St.ev, St.row] using hyF
      · intro t ht htl
        rw [hyph t]
        by_cases htj : t = j
        · subst htj; exact hphj
        · apply hR.gph t ht
          rw [hyS, upd_other _ _ htj] at htl; exact htl
      · simp [hy, Array.toList_push, List.prefix_append]
    · -- store
      rename_i l bs line nx hy
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      rename_i hpos st1 hst
      simp only [Except.ok.injEq] at ha; subst ha
      obtain ⟨m', hst', rfl⟩ := St.store_ok mem hst
      have hlive : (kernel next n).step (x.S j) ≠ .halt := by
        rw [hx, hy]; simp [kernel, kstep, show 0 < bs.size by omega]
      have hphj : ph (x.H j) = sgPhase (j / SIMD) := hR.gph j hj hlive
      have hpl : (plog.push ⟨⟨st.tg, st.epoch, l, bs.size, .w, bs, j⟩, sgPhase (j / SIMD)⟩).toList =
          plog.toList ++ [⟨⟨st.tg, st.epoch, l, bs.size, .w, bs, j⟩, sgPhase (j / SIMD)⟩] := by
        simp [Array.toList_push]
      have hcov := phaseCovered_row plog.toList st.tg st.epoch j (sgPhase (j / SIMD)) l bs.size .w bs
      obtain ⟨y, hxy, hyS, hym, hyF, hyph⟩ := store_steps_phase next hj (hy ▸ hx) (by omega) hphj
        hR.star (PhaseFootInv.mono _ hR.pfoot fun r hr => List.mem_append_left _ hr) hcov
      refine ⟨y, hxy, ⟨?_, ?_, ?_, hR.star.trans hxy, ?_, ?_⟩, ?_⟩
      · simp [St.answer_eq, St.ev, St.row, hR.size]
      · rw [hyS, hR.hS]; simp only [St.answer_eq, St.ev, St.sev, St.row]
        rw [toS_set _ (by simpa using hjs), hy]; rfl
      · rw [hym, hR.hm]; simp [St.answer_eq, St.ev, St.row, writeN, hL.store _ _ _ _ hst']
      · simpa [hy, hpl, St.answer_eq, St.ev, St.row] using hyF
      · intro t ht htl
        rw [hyph t]
        by_cases htj : t = j
        · subst htj; exact hphj
        · apply hR.gph t ht
          rw [hyS, upd_other _ _ htj] at htl; exact htl
      · simp [hy, Array.toList_push, List.prefix_append]
    · -- atomic (contradicts hsy)
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      split at ha
      · simp only [Except.ok.injEq] at ha; subst ha; simp [St.answer_eq, St.ev, St.rowA] at hsy
      split at ha
      · simp at ha
      split at ha
      · simp at ha
      rename_i st1 hst
      simp only [Except.ok.injEq] at ha; subst ha
      obtain ⟨m', -, rfl⟩ := St.store_ok mem hst
      simp [St.answer_eq, St.ev, St.rowA] at hsy
    · simp only [Except.ok.injEq] at ha; subst ha; simp [St.answer_eq] at hsy
    · simp at ha
    · simp at ha

private theorem fireSgP_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}
    {st st' : St σ M} {sgPhase sgPhase' : Nat → Nat} {plog plog' : Array PhaseRow}
    {x : Cfg σ M} {g : Nat} (hR : PhaseRel next get n S0 m0 st sgPhase plog x)
    (h : fireSgP next st g sgPhase plog = .ok (st', sgPhase', plog'))
    (hno : st'.notes.size ≤ st.notes.size) :
    ∃ y, XStar (kernel next n) x y ∧ PhaseRel next get n S0 m0 st' sgPhase' plog' y ∧
      plog' = plog ∧ st'.notes = st.notes ∧ st'.syncs = st.syncs := by
  let K := kernel next n
  unfold fireSgP at h
  cases hf : fireSg next st g with
  | error e => rw [hf] at h; cases h
  | ok s1 =>
    rw [hf] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only [fireSg] at hf
    split at hf
    · rename_i hnone
      cases hf
      rw [hnone]; dsimp only
      exact ⟨x, Star.refl _, hR, rfl, rfl, rfl⟩
    rename_i site hbest
    split at hf
    · cases hf
    rename_i outs hcomb
    simp only [Except.ok.injEq] at hf; subst hf
    rw [hbest]; dsimp only
    dsimp only [St.sev] at hno
    split at hno
    · simp only [Array.size_push] at hno; omega
    rename_i hpart
    have hlane : ∀ j, j < n → j / SIMD = g → (∃ s, st.ths[j]! = .done s) ∨
        ∃ prio c a s k, st.ths[j]! = .coll site prio c a s k := by
      intro j hj hg
      have hm : j ∈ sgLanes st.ths.size g := by rw [sgLanes_eq]; simp [hR.size, hj, hg]
      have := fun h' => hpart (List.any_eq_true.mpr ⟨j, hm, h'⟩)
      revert this; cases st.ths[j]! <;> simp
    have hS : ∀ j, x.S j = ⟨st.ths[j]!, 0, #[]⟩ := fun j => by rw [hR.hS]; rfl
    obtain ⟨j0, hj0, prio0, c0, a0, s0, k0, hy0⟩ := bestSite_mem hbest
    have hj0' : j0 < n ∧ j0 / SIMD = g := by rw [sgLanes_eq] at hj0; simpa [hR.size] using hj0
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
    refine ⟨_, Star.tail (Star.refl _) hxs, ⟨?_, ?_, hR.hm, hR.star.tail hxs, ?_, ?_⟩,
      rfl, by simp only [St.sev_notes]; split <;> first | contradiction | rfl, rfl⟩
    · simpa [hR.size] using hfold.1
    · funext j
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
          rw [fire_of_none K hp, hS j, h]; rfl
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
    · exact phaseFoot_coll K (xstar_inv K S0 m0 hR.star).1 hR.pfoot g site
    · intro j hj hlive
      dsimp only at hlive ⊢
      by_cases hg : j / SIMD = g
      · rcases hlane j hj hg with ⟨s', hy⟩ | ⟨p', c', a', s', k', hy⟩
        · have hhalt : K.step (S j) = .halt := by rw [hS j, hy]; rfl
          have hp : part K S g j = none := part_none_of_halt K hhalt
          rw [fire_of_none K hp] at hlive
          exact absurd hhalt hlive
        · have hk : K.step (S j) = .coll site (c', a') fun o => ⟨next (k' s' o), 0, #[]⟩ := by
            rw [hS j, hy]; rfl
          have hp : part K S g j = some (c', a') :=
            part_of_coll K (List.mem_range.mpr hj) hg hk
          rw [fireH_of_some K hp, hg, upd_same]
          have hlive0 : K.step (S j) ≠ .halt := by rw [hk]; exact fun h => by cases h
          have hph0 := hR.gph j hj hlive0
          dsimp only at hph0
          rw [hg] at hph0
          change ph (H j) + 1 = sgPhase g + 1
          omega
      · have hp : part K S g j = none := part_none_of_not K fun ⟨_, h⟩ => hg h
        rw [fireH_of_none K hp, upd_other _ _ hg]
        rw [fire_of_none K hp] at hlive
        exact hR.gph j hj hlive

private theorem fireSgsP_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} :
    ∀ {gs : List Nat} {st st' : St σ M} {sgPhase sgPhase' : Nat → Nat}
      {plog plog' : Array PhaseRow} {x : Cfg σ M},
      PhaseRel next get n S0 m0 st sgPhase plog x →
      fireSgsP next gs st sgPhase plog = .ok (st', sgPhase', plog') →
      st'.notes.size ≤ st.notes.size →
      ∃ y, XStar (kernel next n) x y ∧ PhaseRel next get n S0 m0 st' sgPhase' plog' y ∧
        plog' = plog
  | [], _, _, _, _, _, _, _, hR, h, _ => by
    cases h; exact ⟨_, Star.refl _, hR, rfl⟩
  | g :: gs, st, st', ph0, ph', pl0, pl', x, hR, h, hno => by
    simp only [fireSgsP] at h
    cases h1 : fireSgP next st g ph0 pl0 with
    | error e => rw [h1] at h; cases h
    | ok r =>
      obtain ⟨s1, ph1, pl1⟩ := r
      rw [h1] at h
      dsimp only at h
      have hf2 := fireSgsP_fst next gs s1 ph1 pl1
      rw [h] at hf2
      have he := fireSgs_ext next hf2.symm
      obtain ⟨y, hxy, hR1, rfl, hnt, _⟩ := fireSgP_sim next get hR h1 (Nat.le_trans he.2.2.1 hno)
      obtain ⟨z, hyz, hR2, rfl⟩ := fireSgsP_sim hR1 h (hnt ▸ hno)
      exact ⟨z, hxy.trans hyz, hR2, rfl⟩

private theorem fireBarrierP_sim {n : Nat} {S0 : Nat → MTh σ M} {m0 : Loc → UInt8}
    {st st' : St σ M} {sgPhase sgPhase' : Nat → Nat} {plog plog' : Array PhaseRow}
    {x : Cfg σ M} (hR : PhaseRel next get n S0 m0 st sgPhase plog x)
    (h : fireBarrierP next st plog = .ok (st', sgPhase', plog'))
    (hno : st'.notes.size ≤ st.notes.size) :
    ∃ t, (∀ j ∈ (kernel next n).ids, ∃ nx, (kernel next n).step (x.S j) = .bar t nx) ∧
      PhaseRel next get n (barFire (kernel next n) x.S) x.m st' sgPhase' plog'
        (XCfg.start (barFire (kernel next n) x.S) x.m) ∧
      plog' = plog := by
  unfold fireBarrierP at h
  cases hb : fireBarrier next st with
  | error e => rw [hb] at h; cases h
  | ok s1 =>
    rw [hb] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hRel0 : Rel next get n x.S x.m st (XCfg.start x.S x.m) :=
      ⟨hR.size, hR.hS, hR.hm, Star.refl _, footInv_start _ _ _ _⟩
    obtain ⟨t, hbar, hRel1, -, -, -, -⟩ := fireBarrier_sim next get hRel0 hb hno
    exact ⟨t, hbar, ⟨hRel1.size, hRel1.hS, hRel1.hm, hRel1.star,
      phaseFootInv_start _ _ _ _, fun _ _ _ => rfl⟩, rfl⟩

private theorem moveP_cases {st st' : St σ M} {sch sch' : List Choice}
    {ph0 ph' : Nat → Nat} {pl0 pl' : Array PhaseRow}
    (h : moveP next mem st sch ph0 pl0 = .ok (.step st' sch' ph' pl')) :
    (∃ c j, actP next mem { st with cur := c } j ph0 pl0 = .ok (st', ph', pl')) ∨
    (∃ g, fireSgP next st g ph0 pl0 = .ok (st', ph', pl')) ∨
    fireRoundP next st ph0 pl0 = .ok (st', ph', pl') ∨
    fireBarrierP next st pl0 = .ok (st', ph', pl') ∨
    st.syncs < st'.syncs := by
  unfold moveP at h; simp only [pickP] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, MoveP.step.injEq] at h
       obtain ⟨rfl, -, -, -⟩ := h
       rename_i hw
       exact Or.inr (Or.inr (Or.inr (Or.inr (wake_syncs next mem hw).2))))
    | (obtain ⟨⟨a, b, c⟩, ha, he⟩ := map_ok h
       simp only [MoveP.step.injEq] at he
       obtain ⟨rfl, -, rfl, rfl⟩ := he
       first
         | exact Or.inl ⟨_, _, ha⟩
         | exact Or.inl ⟨st.cur, _, ha⟩
         | exact Or.inr (Or.inl ⟨_, ha⟩)
         | exact Or.inr (Or.inr (Or.inl ha))
         | exact Or.inr (Or.inr (Or.inr (Or.inl ha))))

private theorem map_ne_stopP {ε α : Type} {x : Except ε α} {f : α → MoveP σ M}
    (hf : ∀ a, ∃ st sch ph pl, f a = .step st sch ph pl) {s : St σ M} {b : Bool}
    {pl : Array PhaseRow} :
    x.map f ≠ .ok (.stop s b pl) := by
  cases x with
  | error _ => simp [Except.map]
  | ok a => obtain ⟨_, _, _, _, h⟩ := hf a; simp [Except.map, h]

private theorem moveP_stop_plog {st st1 : St σ M} {sch : List Choice} {ph0 : Nat → Nat}
    {pl0 pl1 : Array PhaseRow} {b : Bool}
    (h : moveP next mem st sch ph0 pl0 = .ok (.stop st1 b pl1)) : pl1 = pl0 := by
  unfold moveP at h
  simp only [pickP] at h
  repeat' split at h
  all_goals first
    | exact absurd h (map_ne_stopP fun _ => ⟨_, _, _, _, rfl⟩)
    | (simp at h; done)
    | (simp only [Except.ok.injEq, MoveP.stop.injEq] at h; exact h.2.2.symm)

private theorem loopP_spec {n : Nat} (hL : Lawful mem get) :
    ∀ (fuel : Nat) {st st_f : St σ M} {sch : List Choice}
      {ph0 : Nat → Nat} {pl0 pl_f : Array PhaseRow}
      {S0 : Nat → MTh σ M} {m0 : Loc → UInt8} {x : Cfg σ M},
      loopP next mem fuel st sch ph0 pl0 = .ok (st_f, true, pl_f) →
      st_f.syncs = st.syncs → st_f.notes.size ≤ st.notes.size →
      PhaseRel next get n S0 m0 st ph0 pl0 x →
      pl0.toList <+: pl_f.toList ∧
      (TablePhaseExcl pl_f.toList →
        RunP (kernel next n) S0 m0 (toS st_f.ths, get st_f.mem))
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [loopP] at h
  | fuel + 1, st, st_f, sch, ph0, pl0, pl_f, S0, m0, x, h, hsy, hno, hR => by
    simp only [loopP] at h
    have hmf := moveP_forget next mem st sch ph0 pl0
    cases hmp : moveP next mem st sch ph0 pl0 with
    | error e => rw [hmp] at h; cases h
    | ok mp =>
      rw [hmp] at h hmf
      cases mp with
      | stop st1 b1 pl1 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hm : move next mem st sch = .ok (.stop st1 true) := hmf.symm
        obtain ⟨hst, hd⟩ := move_done next mem hm
        subst hst
        have hd := hd rfl
        have hfin : (x.S, x.m) = (toS st1.ths, get st1.mem) := by rw [hR.hS, hR.hm]
        have hall : ∀ j ∈ (kernel next n).ids, (kernel next n).step (toS st1.ths j) = .halt :=
          fun j hj => halt_of_done next (hd j (hR.size ▸ List.mem_range.mp hj)) _ _
        have hpl_eq : pl1 = pl0 := moveP_stop_plog next mem hmp
        subst hpl_eq
        refine ⟨List.prefix_refl _, fun hT => ?_⟩
        rw [← hfin]
        exact RunP.last x hR.star (hR.hS ▸ hall)
          (phaseRaceFree_of_phaseTable hR.pfoot (fun _ hr => hr) hT)
      | step st' sch' ph' pl' =>
        dsimp only at h
        have hm : move next mem st sch = .ok (.step st' sch') := hmf.symm
        have hlp := loopP_eq_loop next mem fuel st' sch' ph' pl'
        rw [h] at hlp
        dsimp only [Except.map] at hlp
        have e1 := move_ext next mem hm
        have e2 := loop_ext next mem hlp.symm
        have hsy1 : st'.syncs = st.syncs := by have := e1.2.1; have := e2.2.1; omega
        have hno1 : st'.notes.size ≤ st.notes.size := by have := e2.2.2.1; omega
        rcases moveP_cases next mem hmp with ⟨c, j, ha⟩ | ⟨g, hg⟩ | hr | hb | hw
        · obtain ⟨y, _, hR', hpre⟩ := actP_sim next mem get hL
            (⟨hR.size, hR.hS, hR.hm, hR.star, hR.pfoot, hR.gph⟩ :
              PhaseRel next get n S0 m0 { st with cur := c } ph0 pl0 x) ha hsy1
          obtain ⟨hpre2, hrun⟩ := loopP_spec hL fuel h (hsy.trans hsy1.symm)
            (Nat.le_trans hno e1.2.2.1) hR'
          exact ⟨hpre.trans hpre2, hrun⟩
        · obtain ⟨y, _, hR', rfl, -, -⟩ := fireSgP_sim next get hR hg hno1
          exact loopP_spec hL fuel h (hsy.trans hsy1.symm) (Nat.le_trans hno e1.2.2.1) hR'
        · obtain ⟨y, _, hR', rfl⟩ := fireSgsP_sim next get hR hr hno1
          exact loopP_spec hL fuel h (hsy.trans hsy1.symm) (Nat.le_trans hno e1.2.2.1) hR'
        · obtain ⟨t, hbar, hR', rfl⟩ := fireBarrierP_sim next get hR hb hno1
          obtain ⟨hpre2, hrun⟩ := loopP_spec hL fuel h (hsy.trans hsy1.symm)
            (Nat.le_trans hno e1.2.2.1) hR'
          refine ⟨hpre2, fun hT => ?_⟩
          exact RunP.next x t hR.star hbar
            (phaseRaceFree_of_phaseTable hR.pfoot (fun _ hr => hpre2.subset hr) hT) (hrun hT)
        · have := e2.2.1; omega

/-- **Scheduler → `Model/SimdPhases.RunP`.** A clean phase-tracked run whose phase-tagged access
table passes `TablePhaseExcl` (allowing intra-SIMD-group communication across collectives) is a
checked `SimdPhases.RunP` of `kernel next n`. -/
theorem loopP_runP {n : Nat} (hL : Lawful mem get) {init : Nat → σ} {tg : Nat} {m : M}
    {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice}
    {st : St σ M} {plog : Array PhaseRow}
    (h : loopP next mem fuel (start next init n tg m log notes syncs) sch (fun _ => 0) #[] =
      .ok (st, true, plog))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size)
    (hT : TablePhaseExcl plog.toList) :
    RunP (kernel next n) (toS (start next init n tg m log notes syncs).ths) (get m)
      (toS st.ths, get st.mem) :=
  (loopP_spec next mem get hL fuel h hsy (Nat.le_of_eq hno)
    ⟨by simp [start], rfl, rfl, Star.refl _, phaseFootInv_start _ _ _ _, fun _ _ _ => rfl⟩).2 hT

/-- **Uniqueness under intra-SIMD-group phase ordering.** After one clean `loopP` run passing
`TablePhaseExcl`, every complete `PStep` execution of `kernel next n` ends in the same thread
states and memory (`SimdPhases.phased_det_sg`). -/
theorem loopP_unique_sg {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ} {tg : Nat}
    {m : M} {log : Array Row} {notes : Array Note} {syncs fuel : Nat} {sch : List Choice}
    {st : St σ M} {plog : Array PhaseRow}
    (h : loopP next mem fuel (start next init n tg m log notes syncs) sch (fun _ => 0) #[] =
      .ok (st, true, plog))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size)
    (hT : TablePhaseExcl plog.toList) :
    ∀ d, Star (PStep (kernel next n))
        (toS (start next init n tg m log notes syncs).ths, get m) d →
      (∀ j ∈ (kernel next n).ids, (kernel next n).step (d.1 j) = .halt) →
      d = (toS st.ths, get st.mem) :=
  phased_det_sg (kernel next n) (by simp [kernel]; omega)
    (loopP_runP next mem get hL h hsy hno hT)

/-- **Schedule independence across `Group.loop` under intra-SIMD-group phase ordering.** If one
clean phase-tracked run passes `TablePhaseExcl`, then any clean `Group.loop` run under ANY
schedule `sch'` ends in the exact same thread states and memory. -/
theorem loopP_sched_indep_sg {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ}
    {tg : Nat} {m : M} {log : Array Row} {notes : Array Note} {syncs fuel fuel' : Nat}
    {sch sch' : List Choice} {st st' : St σ M} {plog : Array PhaseRow}
    (h : loopP next mem fuel (start next init n tg m log notes syncs) sch (fun _ => 0) #[] =
      .ok (st, true, plog))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size)
    (hT : TablePhaseExcl plog.toList)
    (h' : loop next mem fuel' (start next init n tg m log notes syncs) sch' = .ok (st', true))
    (hsy' : st'.syncs = syncs) (hno' : st'.notes.size = notes.size) :
    toS st'.ths = toS st.ths ∧ get st'.mem = get st.mem := by
  obtain ⟨hs, hh⟩ := loop_star next mem get hL h' hsy' hno'
  have heq := loopP_unique_sg next mem get hn hL h hsy hno hT _ hs hh
  exact Prod.mk.inj heq

end PhaseLoop

/-! ## Section 2: Scheduler ↔ `Model/Grid.lean` -/

/-- Default Metal threadgroup-memory address predicate (`space = 3`). -/
def isTgSpace (l : Loc) : Bool := l.space == 3

/-- Locations in threadgroup memory (`isTg l = true`). -/
abbrev TgLoc (isTg : Loc → Bool) := { l : Loc // isTg l = true }

/-- Locations in shared device/constant memory (`isTg l = false`). -/
abbrev DevLoc (isTg : Loc → Bool) := { l : Loc // isTg l = false }

/-- Split a flat `Loc` into threadgroup (`inl`) or device (`inr`) address. -/
def splitLoc (isTg : Loc → Bool) (l : Loc) : TgLoc isTg ⊕ DevLoc isTg :=
  if h : isTg l = true then .inl ⟨l, h⟩ else .inr ⟨l, Bool.eq_false_iff.2 h⟩

/-- Recombine a split address back to `Loc`. -/
def unsplitLoc (isTg : Loc → Bool) : TgLoc isTg ⊕ DevLoc isTg → Loc
  | .inl x => x.1
  | .inr x => x.1

theorem unsplitLoc_splitLoc (isTg : Loc → Bool) (l : Loc) :
    unsplitLoc isTg (splitLoc isTg l) = l := by
  unfold splitLoc; split <;> rfl

theorem splitLoc_unsplitLoc (isTg : Loc → Bool) (x : TgLoc isTg ⊕ DevLoc isTg) :
    splitLoc isTg (unsplitLoc isTg x) = x := by
  cases x with
  | inl a => simp [unsplitLoc, splitLoc, a.2]
  | inr a => simp [unsplitLoc, splitLoc, a.2]

theorem splitLoc_inj {isTg : Loc → Bool} {a b : Loc}
    (h : splitLoc isTg a = splitLoc isTg b) : a = b := by
  have := congrArg (unsplitLoc isTg) h
  simpa [unsplitLoc_splitLoc] using this

/-- Threadgroup-local view of flat byte memory. -/
def tgView (isTg : Loc → Bool) (m : Loc → UInt8) : TgLoc isTg → UInt8 := fun x => m x.1

/-- Shared device-memory view of flat byte memory. -/
def devView (isTg : Loc → Bool) (m : Loc → UInt8) : DevLoc isTg → UInt8 := fun x => m x.1

/-- Flat memory viewed on split `TgLoc ⊕ DevLoc` addresses. -/
def liftMem {V : Type} (isTg : Loc → Bool) (m : Loc → V) : TgLoc isTg ⊕ DevLoc isTg → V :=
  fun x => m (unsplitLoc isTg x)

theorem merge_views (isTg : Loc → Bool) (m : Loc → UInt8) :
    merge (tgView isTg m) (devView isTg m) = liftMem isTg m := by
  funext x; cases x <;> rfl

theorem liftMem_upd {V : Type} (isTg : Loc → Bool) (m : Loc → V) (a : Loc) (v : V) :
    liftMem isTg (upd m a v) = upd (liftMem isTg m) (splitLoc isTg a) v := by
  funext x
  simp only [liftMem, upd]
  by_cases h : x = splitLoc isTg a
  · subst h; simp [unsplitLoc_splitLoc]
  · have hne : unsplitLoc isTg x ≠ a := fun e => h (by rw [← e, splitLoc_unsplitLoc])
    simp [h, hne]

/-- Lift one `PAct` from flat `Loc` to split `TgLoc isTg ⊕ DevLoc isTg`. -/
def liftAct {T V T' C R : Type} (isTg : Loc → Bool) :
    PAct T Loc V T' C R → PAct T (TgLoc isTg ⊕ DevLoc isTg) V T' C R
  | .rd a k => .rd (splitLoc isTg a) k
  | .wr a v nx => .wr (splitLoc isTg a) v nx
  | .coll t c k => .coll t c k
  | .bar t nx => .bar t nx
  | .halt => .halt

/-- Lift a `Phases.Kernel` from flat `Loc` to split `TgLoc isTg ⊕ DevLoc isTg`. -/
def liftKernel {T V ι T' C R G : Type} (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) :
    Kernel T (TgLoc isTg ⊕ DevLoc isTg) V ι T' C R G :=
  { K with step := fun s => liftAct isTg (K.step s) }

private theorem liftKernel_rstep {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (i : ι) (s : T) (m : Loc → V)
    (ev : Ev V T' C ι) :
    rstep (liftKernel isTg K) i (s, liftMem isTg m) ev =
      (rstep K i (s, m) ev).map fun p => (p.1, liftMem isTg p.2) := by
  simp only [rstep, liftKernel]
  cases hst : K.step s with
  | rd a k =>
    cases ev <;> rfl
  | wr a v nx =>
    cases ev with
    | wr => simp [liftAct, liftMem_upd]
    | _ => rfl
  | coll t c k =>
    cases ev with
    | coll x => simp [liftAct, contribs]
    | _ => rfl
  | bar _ _ => rfl
  | halt => rfl

private theorem liftKernel_replay {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (i : ι) (s : T) (m : Loc → V) :
    ∀ h : List (Ev V T' C ι),
      replay (liftKernel isTg K) i (s, liftMem isTg m) h =
        (replay K i (s, m) h).map fun p => (p.1, liftMem isTg p.2)
  | [] => rfl
  | ev :: h => by
    simp only [replay_cons, liftKernel_replay isTg K i s m h]
    cases replay K i (s, m) h with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_some]
      exact liftKernel_rstep isTg K i p.1 p.2 ev

private theorem liftKernel_part {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (S : ι → T) (g : G) :
    part (liftKernel isTg K) S g = part K S g := by
  funext j
  simp only [part, liftKernel]
  by_cases h : j ∈ K.ids ∧ K.gid j = g
  · simp only [h, and_self, ↓reduceIte]
    cases K.step (S j) <;> rfl
  · simp [h]

private theorem liftKernel_fire {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (S : ι → T) (g : G) (t : T') :
    fire (liftKernel isTg K) S g t = fire K S g t := by
  funext j
  simp only [fire, liftKernel_part]
  have hcont : contribs (liftKernel isTg K) (part K S g) = contribs K (part K S g) := rfl
  rw [hcont]
  simp only [liftKernel]
  cases K.step (S j) <;> simp [liftAct, PAct.collK]

private theorem liftKernel_fireH {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (S : ι → T) (H : ι → List (Ev V T' C ι))
    (g : G) (t : T') :
    fireH (liftKernel isTg K) S H g t = fireH K S H g t := by
  funext j
  simp only [fireH, liftKernel_part]

private theorem liftKernel_barFire {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) (S : ι → T) :
    barFire (liftKernel isTg K) S = barFire K S := by
  funext j
  simp only [barFire, liftKernel]
  by_cases h : j ∈ K.ids
  · simp only [h, ↓reduceIte]
    cases K.step (S j) <;> rfl
  · simp [h]

private theorem liftKernel_xstar {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) {S0 : ι → T} {m0 : Loc → V}
    {c : XCfg T Loc V T' C ι} (hc : XStar K (XCfg.start S0 m0) c) :
    XStar (liftKernel isTg K) (XCfg.start S0 (liftMem isTg m0)) ⟨c.S, liftMem isTg c.m, c.H⟩ := by
  induction hc with
  | refl => exact Star.refl _
  | @tail y z _ hs ih =>
    refine Star.tail ih ?_
    cases hs with
    | @rd S m H i a k hi hst =>
      have hst' : (liftKernel isTg K).step (S i) = .rd (splitLoc isTg a) k := by
        simp [liftKernel, hst, liftAct]
      have hval : liftMem isTg m (splitLoc isTg a) = m a := by
        simp [liftMem, unsplitLoc_splitLoc]
      simpa [hval] using (XStep.rd (K := liftKernel isTg K) (H := H) (m := liftMem isTg m) hi hst')
    | @wr S m H i a v nx hi hst =>
      have hst' : (liftKernel isTg K).step (S i) = .wr (splitLoc isTg a) v nx := by
        simp [liftKernel, hst, liftAct]
      simpa [liftMem_upd] using
        (XStep.wr (K := liftKernel isTg K) (H := H) (m := liftMem isTg m) hi hst')
    | @coll S m H g t hex hall =>
      have hex' : ∃ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g ∧
          ∃ c k, (liftKernel isTg K).step (S j) = .coll t c k := by
        obtain ⟨j, hj, hg, c, k, hst⟩ := hex
        exact ⟨j, hj, hg, c, k, by simp [liftKernel, hst, liftAct]⟩
      have hall' : ∀ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g →
          (liftKernel isTg K).step (S j) = .halt ∨
          ∃ c k, (liftKernel isTg K).step (S j) = .coll t c k := by
        intro j hj hg
        rcases hall j hj hg with h | ⟨c, k, h⟩
        · exact .inl (by simp [liftKernel, h, liftAct])
        · exact .inr ⟨c, k, by simp [liftKernel, h, liftAct]⟩
      have hs' := XStep.coll (K := liftKernel isTg K) (H := H) (m := liftMem isTg m) hex' hall'
      simpa [liftKernel_fire, liftKernel_fireH] using hs'

private theorem liftKernel_step_wr_inv {T V ι T' C R G : Type} (isTg : Loc → Bool)
    (K : Kernel T Loc V ι T' C R G) {s : T} {a : TgLoc isTg ⊕ DevLoc isTg} {v : V} {nx : T}
    (h : (liftKernel isTg K).step s = .wr a v nx) :
    K.step s = .wr (unsplitLoc isTg a) v nx := by
  simp only [liftKernel] at h
  cases hst : K.step s with
  | wr b v' nx' =>
    rw [hst] at h; simp only [liftAct, PAct.wr.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [unsplitLoc_splitLoc]
  | _ => rw [hst] at h; cases h

private theorem liftKernel_step_rd_inv {T V ι T' C R G : Type} (isTg : Loc → Bool)
    (K : Kernel T Loc V ι T' C R G) {s : T} {a : TgLoc isTg ⊕ DevLoc isTg} {k : V → T}
    (h : (liftKernel isTg K).step s = .rd a k) :
    K.step s = .rd (unsplitLoc isTg a) k := by
  simp only [liftKernel] at h
  cases hst : K.step s with
  | rd b k' =>
    rw [hst] at h; simp only [liftAct, PAct.rd.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [unsplitLoc_splitLoc]
  | _ => rw [hst] at h; cases h

private theorem liftKernel_raceFree {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) {S0 : ι → T} {m0 : Loc → V}
    {H : ι → List (Ev V T' C ι)} (hrf : RaceFree K S0 m0 H) :
    RaceFree (liftKernel isTg K) S0 (liftMem isTg m0) H := by
  intro i hi j hj hij a ⟨q, ev, p, s, mi, v, nx, hh, hrep, hst⟩
  rw [liftKernel_replay] at hrep
  obtain ⟨⟨s0, m0'⟩, hrep0, heq⟩ := Option.map_eq_some_iff.1 hrep
  cases heq
  have hwr : HWrites K S0 m0 i (H i) (unsplitLoc isTg a) :=
    ⟨q, ev, p, s0, m0', v, nx, hh, hrep0, liftKernel_step_wr_inv isTg K hst⟩
  obtain ⟨hnr, hnw⟩ := hrf i hi j hj hij (unsplitLoc isTg a) hwr
  constructor
  · rintro ⟨q', ev', p', s', mi', k', hh', hrep', hst'⟩
    rw [liftKernel_replay] at hrep'
    obtain ⟨⟨s1, m1'⟩, hrep1, heq1⟩ := Option.map_eq_some_iff.1 hrep'
    cases heq1
    exact hnr ⟨q', ev', p', s1, m1', k', hh', hrep1, liftKernel_step_rd_inv isTg K hst'⟩
  · rintro ⟨q', ev', p', s', mi', v', nx', hh', hrep', hst'⟩
    rw [liftKernel_replay] at hrep'
    obtain ⟨⟨s1, m1'⟩, hrep1, heq1⟩ := Option.map_eq_some_iff.1 hrep'
    cases heq1
    exact hnw ⟨q', ev', p', s1, m1', v', nx', hh', hrep1, liftKernel_step_wr_inv isTg K hst'⟩

private theorem liftKernel_phaseRaceFree {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G) {S0 : ι → T} {m0 : Loc → V}
    {H : ι → List (Ev V T' C ι)} (hrf : PhaseRaceFree K S0 m0 H) :
    PhaseRaceFree (liftKernel isTg K) S0 (liftMem isTg m0) H := by
  intro i hi j hj hij a n1 n2 ⟨q, ev, p, s, mi, v, nx, hh, hrep, hst, hph⟩ hj'
  rw [liftKernel_replay] at hrep
  obtain ⟨⟨s0, m0'⟩, hrep0, heq⟩ := Option.map_eq_some_iff.1 hrep
  cases heq
  have hwr : WrAt K S0 m0 i (H i) (unsplitLoc isTg a) n1 :=
    ⟨q, ev, p, s0, m0', v, nx, hh, hrep0, liftKernel_step_wr_inv isTg K hst, hph⟩
  refine hrf i hi j hj hij (unsplitLoc isTg a) n1 n2 hwr ?_
  rcases hj' with ⟨q', ev', p', s', mi', k', hh', hrep', hst', hph'⟩ |
                  ⟨q', ev', p', s', mi', v', nx', hh', hrep', hst', hph'⟩
  · rw [liftKernel_replay] at hrep'
    obtain ⟨⟨s1, m1'⟩, hrep1, heq1⟩ := Option.map_eq_some_iff.1 hrep'
    cases heq1
    exact .inl ⟨q', ev', p', s1, m1', k', hh', hrep1, liftKernel_step_rd_inv isTg K hst', hph'⟩
  · rw [liftKernel_replay] at hrep'
    obtain ⟨⟨s1, m1'⟩, hrep1, heq1⟩ := Option.map_eq_some_iff.1 hrep'
    cases heq1
    exact .inr ⟨q', ev', p', s1, m1', v', nx', hh', hrep1, liftKernel_step_wr_inv isTg K hst', hph'⟩

/-- Lifting `Phases.Run` from flat `Loc` to split `TgLoc isTg ⊕ DevLoc isTg`. -/
theorem liftKernel_run {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G)
    {S0 Sf : ι → T} {m0 mf : Loc → V} (hr : Run K S0 m0 (Sf, mf)) :
    Run (liftKernel isTg K) S0 (liftMem isTg m0) (Sf, liftMem isTg mf) := by
  generalize hfin : (Sf, mf) = fin at hr
  induction hr generalizing Sf mf with
  | last c hc hch hrf =>
    cases hfin
    exact Run.last ⟨c.S, liftMem isTg c.m, c.H⟩ (liftKernel_xstar isTg K hc)
      (fun i hi => by simp [liftKernel, hch i hi, liftAct])
      (liftKernel_raceFree isTg K hrf)
  | next c t hc hcb hrf _ ih =>
    have hcb' : ∀ i ∈ (liftKernel isTg K).ids, ∃ n, (liftKernel isTg K).step (c.S i) = .bar t n := by
      intro i hi; obtain ⟨nx, hnx⟩ := hcb i hi
      exact ⟨nx, by simp [liftKernel, hnx, liftAct]⟩
    have hih := ih hfin
    rw [← liftKernel_barFire isTg K c.S] at hih
    exact Run.next ⟨c.S, liftMem isTg c.m, c.H⟩ t (liftKernel_xstar isTg K hc) hcb'
      (liftKernel_raceFree isTg K hrf) hih

/-- Lifting `SimdPhases.RunP` from flat `Loc` to split `TgLoc isTg ⊕ DevLoc isTg`. -/
theorem liftKernel_runP {T V ι T' C R G : Type} [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc V ι T' C R G)
    {S0 Sf : ι → T} {m0 mf : Loc → V} (hr : RunP K S0 m0 (Sf, mf)) :
    RunP (liftKernel isTg K) S0 (liftMem isTg m0) (Sf, liftMem isTg mf) := by
  generalize hfin : (Sf, mf) = fin at hr
  induction hr generalizing Sf mf with
  | last c hc hch hrf =>
    cases hfin
    exact RunP.last ⟨c.S, liftMem isTg c.m, c.H⟩ (liftKernel_xstar isTg K hc)
      (fun i hi => by simp [liftKernel, hch i hi, liftAct])
      (liftKernel_phaseRaceFree isTg K hrf)
  | next c t hc hcb hrf _ ih =>
    have hcb' : ∀ i ∈ (liftKernel isTg K).ids, ∃ n, (liftKernel isTg K).step (c.S i) = .bar t n := by
      intro i hi; obtain ⟨nx, hnx⟩ := hcb i hi
      exact ⟨nx, by simp [liftKernel, hnx, liftAct]⟩
    have hih := ih hfin
    rw [← liftKernel_barFire isTg K c.S] at hih
    exact RunP.next ⟨c.S, liftMem isTg c.m, c.H⟩ t (liftKernel_xstar isTg K hc) hcb'
      (liftKernel_phaseRaceFree isTg K hrf) hih

/-- **`Grid.tg_det` with `SimdPhases.RunP`.** A threadgroup passing the weaker intra-SIMD-group
phase race check (`SimdPhases.RunP`) is deterministic as a `Grid.single` machine. -/
theorem tg_det_sg {σ β δ V ι T C R G : Type}
    [DecidableEq β] [DecidableEq δ] [DecidableEq ι] [DecidableEq G]
    (K : Kernel σ (β ⊕ δ) V ι T C R G) (hne : K.ids ≠ [])
    {S0 : ι → σ} {tm0 : β → V} {D0 : δ → V} {fin : Config σ (β ⊕ δ) V ι}
    (hr : RunP K S0 (merge tm0 D0) fin)
    {c c' : ((ι → σ) × (β → V)) × (δ → V)}
    (hc : Star (Solo (single K) PUnit.unit) ((S0, tm0), D0) c) (hcd : TGDone K c.1)
    (hc' : Star (Solo (single K) PUnit.unit) ((S0, tm0), D0) c') (hcd' : TGDone K c'.1) :
    c = c' := by
  have e1 := phased_det_sg K hne hr _ (solo_pstep K hc) hcd
  have e2 := phased_det_sg K hne hr _ (solo_pstep K hc') hcd'
  rw [← e2] at e1
  obtain ⟨⟨S, tm⟩, D⟩ := c
  obtain ⟨⟨S', tm'⟩, D'⟩ := c'
  have h1 : S = S' := congrArg Prod.fst e1
  obtain ⟨rfl, rfl⟩ := merge_inj (congrArg Prod.snd e1)
  subst h1; rfl

/-- **`Grid.grid_phased_det` with `SimdPhases.RunP`.** If every threadgroup passes
`SimdPhases.RunP` and threadgroups' device footprints are independent (`Grid.Indep`), every
complete concurrent grid execution ends in the same threadgroup states and device memory. -/
theorem grid_phased_det_sg {κ σ β δ V ι T C R G : Type}
    [DecidableEq κ] [DecidableEq β] [DecidableEq δ] [DecidableEq ι] [DecidableEq G]
    (K : κ → Kernel σ (β ⊕ δ) V ι T C R G) (tgs : List κ)
    (S0 : κ → ι → σ) (tm0 : κ → β → V) (D0 : δ → V) (fin : κ → Config σ (β ⊕ δ) V ι)
    (hne : ∀ k ∈ tgs, (K k).ids ≠ [])
    (hrun : ∀ k ∈ tgs, RunP (K k) (S0 k) (merge (tm0 k) D0) (fin k))
    (hind : Indep (dispatch K tgs) (fun k => (S0 k, tm0 k)) D0)
    {c d : (κ → (ι → σ) × (β → V)) × (δ → V)}
    (hc : Star (GStep (dispatch K tgs)) (fun k => (S0 k, tm0 k), D0) c)
    (hcd : ∀ k ∈ tgs, TGDone (K k) (c.1 k))
    (hd : Star (GStep (dispatch K tgs)) (fun k => (S0 k, tm0 k), D0) d)
    (hdd : ∀ k ∈ tgs, TGDone (K k) (d.1 k)) :
    (∀ k ∈ tgs, c.1 k = d.1 k) ∧ c.2 = d.2 :=
  grid_final_unique (dispatch K tgs) _ D0 hind
    (fun k hk _ _ h1 hd1 h2 hd2 =>
      tg_det_sg (K k) (hne k hk) (hrun k hk) (solo_dispatch K tgs k h1) hd1
        (solo_dispatch K tgs k h2) hd2)
    hc hcd hd hdd

private theorem tgView_upd_tg (isTg : Loc → Bool) (m : Loc → UInt8) {a : Loc} (ha : isTg a = true)
    (v : UInt8) : tgView isTg (upd m a v) = upd (tgView isTg m) ⟨a, ha⟩ v := by
  funext x
  simp only [tgView, upd]
  by_cases h : x.1 = a
  · have hx : x = ⟨a, ha⟩ := Subtype.ext h
    simp [hx]
  · have hx : x ≠ ⟨a, ha⟩ := fun e => h (congrArg Subtype.val e)
    simp [h, hx]

private theorem devView_upd_tg (isTg : Loc → Bool) (m : Loc → UInt8) {a : Loc} (ha : isTg a = true)
    (v : UInt8) : devView isTg (upd m a v) = devView isTg m := by
  funext x
  simp only [devView, upd]
  have hne : x.1 ≠ a := fun e => by have := x.2; rw [e, ha] at this; cases this
  simp [hne]

private theorem tgView_upd_dev (isTg : Loc → Bool) (m : Loc → UInt8) {a : Loc} (ha : isTg a = false)
    (v : UInt8) : tgView isTg (upd m a v) = tgView isTg m := by
  funext x
  simp only [tgView, upd]
  have hne : x.1 ≠ a := fun e => by have := x.2; rw [e, ha] at this; cases this
  simp [hne]

private theorem devView_upd_dev (isTg : Loc → Bool) (m : Loc → UInt8) {a : Loc} (ha : isTg a = false)
    (v : UInt8) : devView isTg (upd m a v) = upd (devView isTg m) ⟨a, ha⟩ v := by
  funext x
  simp only [devView, upd]
  by_cases h : x.1 = a
  · have hx : x = ⟨a, ha⟩ := Subtype.ext h
    simp [hx]
  · have hx : x ≠ ⟨a, ha⟩ := fun e => h (congrArg Subtype.val e)
    simp [h, hx]

/-- Every flat `PStep K` execution lifts directly to a `Grid.Solo` execution on the split
threadgroup/device grid `Grid.dispatch`. -/
theorem pstep_to_solo_dispatch {κ T ι T' C R G : Type} [DecidableEq κ] [DecidableEq ι] [DecidableEq G]
    (isTg : Loc → Bool) (K : Kernel T Loc UInt8 ι T' C R G)
    (Ks : κ → Kernel T (TgLoc isTg ⊕ DevLoc isTg) UInt8 ι T' C R G)
    (tgs : List κ) (k : κ) (hk : Ks k = liftKernel isTg K)
    {x y : Config T Loc UInt8 ι} (h : Star (PStep K) x y) :
    Star (Solo (dispatch Ks tgs) k)
      ((x.1, tgView isTg x.2), devView isTg x.2)
      ((y.1, tgView isTg y.2), devView isTg y.2) := by
  induction h with
  | refl => exact Star.refl _
  | @tail u v _ hs ih =>
    refine Star.tail ih ?_
    have hmk : ∀ e, TGMove (liftKernel isTg K) (u.1, tgView isTg u.2) e →
        e.apply (devView isTg u.2) = ((v.1, tgView isTg v.2), devView isTg v.2) →
        Solo (dispatch Ks tgs) k ((u.1, tgView isTg u.2), devView isTg u.2)
          ((v.1, tgView isTg v.2), devView isTg v.2) := fun e hm he => by
      rw [← he]
      exact Solo.mk (show TGMove (Ks k) (u.1, tgView isTg u.2) e from hk ▸ hm)
    cases hs with
    | within hw =>
      cases hw with
      | @rd S m i a cont hi hst =>
        by_cases ha : isTg a = true
        · have hst' : (liftKernel isTg K).step (S i) = .rd (.inl ⟨a, ha⟩) cont := by
            simp [liftKernel, hst, liftAct, splitLoc, ha]
          exact hmk _ (TGMove.rdTg (K := liftKernel isTg K) hi hst') (by simp [GAct.apply, tgView])
        · have haf : isTg a = false := Bool.eq_false_iff.2 ha
          have hst' : (liftKernel isTg K).step (S i) = .rd (.inr ⟨a, haf⟩) cont := by
            simp [liftKernel, hst, liftAct, splitLoc, ha]
          exact hmk _ (TGMove.rdDev (K := liftKernel isTg K) hi hst') (by simp [GAct.apply, devView])
      | @wr S m i a val nx hi hst =>
        by_cases ha : isTg a = true
        · have hst' : (liftKernel isTg K).step (S i) = .wr (.inl ⟨a, ha⟩) val nx := by
            simp [liftKernel, hst, liftAct, splitLoc, ha]
          exact hmk _ (TGMove.wrTg (K := liftKernel isTg K) hi hst')
            (by simp [GAct.apply, tgView_upd_tg, devView_upd_tg, ha])
        · have haf : isTg a = false := Bool.eq_false_iff.2 ha
          have hst' : (liftKernel isTg K).step (S i) = .wr (.inr ⟨a, haf⟩) val nx := by
            simp [liftKernel, hst, liftAct, splitLoc, ha]
          exact hmk _ (TGMove.wrDev (K := liftKernel isTg K) hi hst')
            (by simp [GAct.apply, tgView_upd_dev, devView_upd_dev, haf])
      | @coll S m g t hex hall =>
        have hex' : ∃ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g ∧
            ∃ c cont, (liftKernel isTg K).step (S j) = .coll t c cont := by
          obtain ⟨j, hj, hg, c, cont, hst⟩ := hex
          exact ⟨j, hj, hg, c, cont, by simp [liftKernel, hst, liftAct]⟩
        have hall' : ∀ j ∈ (liftKernel isTg K).ids, (liftKernel isTg K).gid j = g →
            (liftKernel isTg K).step (S j) = .halt ∨
            ∃ c cont, (liftKernel isTg K).step (S j) = .coll t c cont := by
          intro j hj hg
          rcases hall j hj hg with h | ⟨c, cont, h⟩
          · exact .inl (by simp [liftKernel, h, liftAct])
          · exact .inr ⟨c, cont, by simp [liftKernel, h, liftAct]⟩
        exact hmk _ (TGMove.coll (K := liftKernel isTg K) hex' hall')
          (by simp [GAct.apply, liftKernel_fire])
    | @bar S m t hbar =>
      have hbar' : ∀ j ∈ (liftKernel isTg K).ids, ∃ nx, (liftKernel isTg K).step (S j) = .bar t nx := by
        intro j hj; obtain ⟨nx, hnx⟩ := hbar j hj
        exact ⟨nx, by simp [liftKernel, hnx, liftAct]⟩
      exact hmk _ (TGMove.bar (K := liftKernel isTg K) hbar')
        (by simp [GAct.apply, liftKernel_barFire])

/-- Initial model thread states for a threadgroup of `n` threads starting in `init`. -/
def initS {σ M : Type} [Inhabited σ] (next : σ → Yield σ M) (init : Nat → σ) (n : Nat) :
    Nat → MTh σ M :=
  toS ((Array.range n).map (fun j => next (init j)))

/-- **Scheduler → `Grid.single` determinism (`TableExcl`).** A clean `Group.loop` run passing
`TableExcl` makes the lifted threadgroup deterministic in `Grid.single`. -/
theorem sched_tg_det {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8)
    (isTg : Loc → Bool) {n : Nat} (hn : 0 < n) (hL : Lawful mem get)
    {init : Nat → σ} {tg : Nat} {m : M} {log : Array Row} {notes : Array Note}
    {syncs fuel : Nat} {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList)
    {c c' : ((Nat → MTh σ M) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (hc : Star (Solo (single (liftKernel isTg (kernel next n))) PUnit.unit)
      ((initS next init n, tgView isTg (get m)), devView isTg (get m)) c)
    (hcd : TGDone (liftKernel isTg (kernel next n)) c.1)
    (hc' : Star (Solo (single (liftKernel isTg (kernel next n))) PUnit.unit)
      ((initS next init n, tgView isTg (get m)), devView isTg (get m)) c')
    (hcd' : TGDone (liftKernel isTg (kernel next n)) c'.1) :
    c = c' := by
  have hrun := liftKernel_run isTg (kernel next n) (loop_run next mem get hL h hsy hno hT)
  rw [← merge_views isTg (get m)] at hrun
  exact tg_det (liftKernel isTg (kernel next n)) (by simp [liftKernel, kernel]; omega) hrun hc hcd hc' hcd'

/-- **Scheduler → `Grid.single` determinism (`TablePhaseExcl` / `Model/SimdPhases`).** A clean
phase-tracked `loopP` run passing `TablePhaseExcl` makes the lifted threadgroup deterministic in
`Grid.single`. -/
theorem sched_tg_det_sg {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8)
    (isTg : Loc → Bool) {n : Nat} (hn : 0 < n) (hL : Lawful mem get)
    {init : Nat → σ} {tg : Nat} {m : M} {log : Array Row} {notes : Array Note}
    {syncs fuel : Nat} {sch : List Choice} {st : St σ M} {plog : Array PhaseRow}
    (h : loopP next mem fuel (start next init n tg m log notes syncs) sch (fun _ => 0) #[] =
      .ok (st, true, plog))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size)
    (hT : TablePhaseExcl plog.toList)
    {c c' : ((Nat → MTh σ M) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (hc : Star (Solo (single (liftKernel isTg (kernel next n))) PUnit.unit)
      ((initS next init n, tgView isTg (get m)), devView isTg (get m)) c)
    (hcd : TGDone (liftKernel isTg (kernel next n)) c.1)
    (hc' : Star (Solo (single (liftKernel isTg (kernel next n))) PUnit.unit)
      ((initS next init n, tgView isTg (get m)), devView isTg (get m)) c')
    (hcd' : TGDone (liftKernel isTg (kernel next n)) c'.1) :
    c = c' := by
  have hrun := liftKernel_runP isTg (kernel next n) (loopP_runP next mem get hL h hsy hno hT)
  rw [← merge_views isTg (get m)] at hrun
  exact tg_det_sg (liftKernel isTg (kernel next n)) (by simp [liftKernel, kernel]; omega) hrun hc hcd hc' hcd'

/-- **Scheduler → `Grid.dispatch` determinism (`TableExcl`).** If every threadgroup in `tgs` has
a clean `Group.loop` run from `(tm0 k, D0)` passing `TableExcl` and the lifted `Grid.dispatch`
passes `Grid.Indep`, every complete concurrent `Grid.GStep` execution ends in the same
per-threadgroup states and device memory. -/
theorem sched_grid_det {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8) (isTg : Loc → Bool)
    (hL : Lawful mem get) (init : Nat → Nat → σ) (tgSize : Nat → Nat)
    (tm0 : Nat → TgLoc isTg → UInt8) (D0 : DevLoc isTg → UInt8) (tgs : List Nat)
    (hne : ∀ k ∈ tgs, 0 < tgSize k)
    (hclean : ∀ k ∈ tgs, ∃ m log notes syncs fuel sch st,
      tgView isTg (get m) = tm0 k ∧ devView isTg (get m) = D0 ∧
      loop next mem fuel (start next (init k) (tgSize k) k m log notes syncs) sch = .ok (st, true) ∧
      st.syncs = syncs ∧ st.notes.size = notes.size ∧ TableExcl st.log.toList)
    (hind : Indep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs)
      (fun k => (initS next (init k) (tgSize k), tm0 k)) D0)
    {c d : (Nat → (Nat → MTh σ M) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (hc : Star (GStep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs))
      (fun k => (initS next (init k) (tgSize k), tm0 k), D0) c)
    (hcd : ∀ k ∈ tgs, TGDone (liftKernel isTg (kernel next (tgSize k))) (c.1 k))
    (hd : Star (GStep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs))
      (fun k => (initS next (init k) (tgSize k), tm0 k), D0) d)
    (hdd : ∀ k ∈ tgs, TGDone (liftKernel isTg (kernel next (tgSize k))) (d.1 k)) :
    (∀ k ∈ tgs, c.1 k = d.1 k) ∧ c.2 = d.2 := by
  refine grid_final_unique (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs)
    (fun k => (initS next (init k) (tgSize k), tm0 k)) D0 hind ?_ hc hcd hd hdd
  intro k hk a b ha had hb hbd
  obtain ⟨m, log, notes, syncs, fuel, sch, st, htm, hdev, hlp, hsy, hno, hT⟩ := hclean k hk
  dsimp only at ha hb
  rw [← htm, ← hdev] at ha hb
  exact sched_tg_det next mem get isTg (hne k hk) hL hlp hsy hno hT
    (solo_dispatch _ _ k ha) had (solo_dispatch _ _ k hb) hbd

/-- **Scheduler → `Grid.dispatch` determinism (`TablePhaseExcl` / `Model/SimdPhases`).** Same as
`sched_grid_det`, using the weaker intra-SIMD-group phase race check `TablePhaseExcl`. -/
theorem sched_grid_det_sg {σ M : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8) (isTg : Loc → Bool)
    (hL : Lawful mem get) (init : Nat → Nat → σ) (tgSize : Nat → Nat)
    (tm0 : Nat → TgLoc isTg → UInt8) (D0 : DevLoc isTg → UInt8) (tgs : List Nat)
    (hne : ∀ k ∈ tgs, 0 < tgSize k)
    (hclean : ∀ k ∈ tgs, ∃ m log notes syncs fuel sch st plog,
      tgView isTg (get m) = tm0 k ∧ devView isTg (get m) = D0 ∧
      loopP next mem fuel (start next (init k) (tgSize k) k m log notes syncs) sch (fun _ => 0) #[] =
        .ok (st, true, plog) ∧
      st.syncs = syncs ∧ st.notes.size = notes.size ∧ TablePhaseExcl plog.toList)
    (hind : Indep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs)
      (fun k => (initS next (init k) (tgSize k), tm0 k)) D0)
    {c d : (Nat → (Nat → MTh σ M) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (hc : Star (GStep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs))
      (fun k => (initS next (init k) (tgSize k), tm0 k), D0) c)
    (hcd : ∀ k ∈ tgs, TGDone (liftKernel isTg (kernel next (tgSize k))) (c.1 k))
    (hd : Star (GStep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs))
      (fun k => (initS next (init k) (tgSize k), tm0 k), D0) d)
    (hdd : ∀ k ∈ tgs, TGDone (liftKernel isTg (kernel next (tgSize k))) (d.1 k)) :
    (∀ k ∈ tgs, c.1 k = d.1 k) ∧ c.2 = d.2 := by
  refine grid_final_unique (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) tgs)
    (fun k => (initS next (init k) (tgSize k), tm0 k)) D0 hind ?_ hc hcd hd hdd
  intro k hk a b ha had hb hbd
  obtain ⟨m, log, notes, syncs, fuel, sch, st, plog, htm, hdev, hlp, hsy, hno, hT⟩ := hclean k hk
  dsimp only at ha hb
  rw [← htm, ← hdev] at ha hb
  exact sched_tg_det_sg next mem get isTg (hne k hk) hL hlp hsy hno hT
    (solo_dispatch _ _ k ha) had (solo_dispatch _ _ k hb) hbd

/-! ### Sequential `Group.runGrid` ↔ `Grid.SeqRun` and `Grid.grid_seq_det` -/

private theorem runGrid_go_mono {σ M α : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (init : Nat → Nat → σ) (fresh : Nat → M → M)
    (sched : Nat → List Choice) (fuel : Nat) (keep : α → Nat → Array (Yield σ M) → α) :
    ∀ (tgs : List (Nat × Nat)) (r : GridRes M α),
      (runGrid.go next mem init fresh sched fuel keep tgs r).stop = none →
      r.syncs ≤ (runGrid.go next mem init fresh sched fuel keep tgs r).syncs ∧
      r.notes.size ≤ (runGrid.go next mem init fresh sched fuel keep tgs r).notes.size
  | [], r, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | (tg, n) :: rest, r, hstop => by
    simp only [runGrid.go] at hstop ⊢
    cases hlp : loop next mem fuel
        (start next (init tg) n tg (fresh tg r.mem) r.log r.notes r.syncs) (sched tg) with
    | error e => rw [hlp] at hstop; cases hstop
    | ok res =>
      obtain ⟨st, b⟩ := res
      cases b with
      | false => rw [hlp] at hstop; cases hstop
      | true =>
        rw [hlp] at hstop
        dsimp only at hstop ⊢
        have he := loop_ext next mem hlp
        have hr := runGrid_go_mono next mem init fresh sched fuel keep rest
          { mem := st.mem, log := st.log, notes := st.notes, syncs := st.syncs,
            done := r.done.push tg, stop := none, out := keep r.out tg st.ths } hstop
        exact ⟨Nat.le_trans he.2.1 hr.1, Nat.le_trans he.2.2.1 hr.2⟩

private theorem runGrid_go_seqRun {σ M α : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8) (isTg : Loc → Bool)
    (hL : Lawful mem get) (init : Nat → Nat → σ) (fresh : Nat → M → M)
    (sched : Nat → List Choice) (fuel : Nat) (keep : α → Nat → Array (Yield σ M) → α)
    (tgSize : Nat → Nat) (tm0 : Nat → TgLoc isTg → UInt8) (allTgs : List Nat)
    (hfresh_dev : ∀ tg m, devView isTg (get (fresh tg m)) = devView isTg (get m))
    (hfresh_tg : ∀ tg m, tgView isTg (get (fresh tg m)) = tm0 tg) :
    ∀ (tgs : List (Nat × Nat)) (r : GridRes M α)
      (S : Nat → (Nat → MTh σ M) × (TgLoc isTg → UInt8)),
      (∀ tg n, (tg, n) ∈ tgs → tgSize tg = n) →
      (∀ tg n, (tg, n) ∈ tgs → S tg = (initS next (init tg) (tgSize tg), tm0 tg)) →
      (tgs.map Prod.fst).Nodup →
      (runGrid.go next mem init fresh sched fuel keep tgs r).stop = none →
      (runGrid.go next mem init fresh sched fuel keep tgs r).syncs = r.syncs →
      (runGrid.go next mem init fresh sched fuel keep tgs r).notes.size = r.notes.size →
      ∃ Sf, SeqRun (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) allTgs)
        (tgs.map Prod.fst) (S, devView isTg (get r.mem))
        (Sf, devView isTg (get (runGrid.go next mem init fresh sched fuel keep tgs r).mem))
  | [], r, S, _, _, _, _, _, _ => ⟨S, SeqRun.nil _⟩
  | (tg, n) :: rest, r, S, hsz, hS, hnd, hstop, hsy, hno => by
    simp only [runGrid.go] at hstop hsy hno ⊢
    cases hlp : loop next mem fuel
        (start next (init tg) n tg (fresh tg r.mem) r.log r.notes r.syncs) (sched tg) with
    | error e => rw [hlp] at hstop; cases hstop
    | ok res =>
      obtain ⟨st, b⟩ := res
      cases b with
      | false => rw [hlp] at hstop; cases hstop
      | true =>
        rw [hlp] at hstop hsy hno
        dsimp only at hstop hsy hno ⊢
        have he := loop_ext next mem hlp
        let r1 : GridRes M α :=
          { mem := st.mem, log := st.log, notes := st.notes, syncs := st.syncs,
            done := r.done.push tg, stop := none, out := keep r.out tg st.ths }
        have hmo := runGrid_go_mono next mem init fresh sched fuel keep rest r1 hstop
        have hsy_st : st.syncs = r.syncs := by
          have h1 : r.syncs ≤ st.syncs := he.2.1
          have h2 : st.syncs ≤ (runGrid.go next mem init fresh sched fuel keep rest r1).syncs := hmo.1
          have h3 : (runGrid.go next mem init fresh sched fuel keep rest r1).syncs = r.syncs := hsy
          omega
        have hno_st : st.notes.size = r.notes.size := by
          have h1 : r.notes.size ≤ st.notes.size := he.2.2.1
          have h2 : st.notes.size ≤ (runGrid.go next mem init fresh sched fuel keep rest r1).notes.size := hmo.2
          have h3 : (runGrid.go next mem init fresh sched fuel keep rest r1).notes.size = r.notes.size := hno
          omega
        have hsz_tg : tgSize tg = n := hsz tg n List.mem_cons_self
        obtain ⟨hstar, hhalt⟩ := loop_star next mem get hL hlp hsy_st hno_st
        have hsolo : Solo (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) allTgs) tg
            = Solo (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) allTgs) tg := rfl
        have hst_solo := pstep_to_solo_dispatch isTg (kernel next n)
          (fun k => liftKernel isTg (kernel next (tgSize k))) allTgs tg (by rw [hsz_tg]) hstar
        have hS_tg : S tg = (initS next (init tg) n, tm0 tg) := by
          rw [← hsz_tg]; exact hS tg n List.mem_cons_self
        have hstart_eq :
            ((toS (start next (init tg) n tg (fresh tg r.mem) r.log r.notes r.syncs).ths,
              tgView isTg (get (fresh tg r.mem))), devView isTg (get (fresh tg r.mem))) =
            (S tg, devView isTg (get r.mem)) := by
          rw [hS_tg, hfresh_tg, hfresh_dev]; rfl
        rw [hstart_eq] at hst_solo
        have hdone : TGDone (liftKernel isTg (kernel next (tgSize tg)))
            (toS st.ths, tgView isTg (get st.mem)) := by
          intro j hj
          rw [hsz_tg] at hj ⊢
          simp [liftKernel, hhalt j hj, liftAct]
        obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
        obtain ⟨Sf, hseq_rest⟩ := runGrid_go_seqRun next mem get isTg hL init fresh sched fuel keep
          tgSize tm0 allTgs hfresh_dev hfresh_tg rest r1
          (upd S tg (toS st.ths, tgView isTg (get st.mem)))
          (fun k m hm => hsz k m (List.mem_cons_of_mem _ hm))
          (fun k m hm => by
            have hne : k ≠ tg := fun e => hnotmem (e ▸ List.mem_map.mpr ⟨(k, m), hm, rfl⟩)
            rw [upd_other _ _ hne]
            exact hS k m (List.mem_cons_of_mem _ hm))
          hnd_rest hstop (hsy.trans hsy_st.symm) (hno.trans hno_st.symm)
        exact ⟨Sf, SeqRun.cons hst_solo hdone hseq_rest⟩

/-- **Sequential `Group.runGrid` induces a `Grid.SeqRun`.** When `Group.runGrid` completes
cleanly (`stop = none`, `syncs = 0`, `notes.size = 0`) over distinct threadgroups with a `fresh`
that resets threadgroup memory to `tm0` while preserving device memory, it is a valid
`Grid.SeqRun` of `Grid.dispatch` ending in device memory `devView isTg (get res.mem)`. -/
theorem sched_runGrid_seqRun {σ M α : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8) (isTg : Loc → Bool)
    (hL : Lawful mem get) (init : Nat → Nat → σ) (fresh : Nat → M → M)
    (sched : Nat → List Choice) (fuel : Nat) (keep : α → Nat → Array (Yield σ M) → α)
    (out0 : α) (tgs : List (Nat × Nat)) (m0 : M)
    (tgSize : Nat → Nat) (tm0 : Nat → TgLoc isTg → UInt8)
    (hsz : ∀ tg n, (tg, n) ∈ tgs → tgSize tg = n)
    (hnd : (tgs.map Prod.fst).Nodup)
    (hfresh_dev : ∀ tg m, devView isTg (get (fresh tg m)) = devView isTg (get m))
    (hfresh_tg : ∀ tg m, tgView isTg (get (fresh tg m)) = tm0 tg)
    (hstop : (runGrid next mem init fresh sched fuel keep out0 tgs m0).stop = none)
    (hsy : (runGrid next mem init fresh sched fuel keep out0 tgs m0).syncs = 0)
    (hno : (runGrid next mem init fresh sched fuel keep out0 tgs m0).notes.size = 0) :
    ∃ Sf, SeqRun (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) (tgs.map Prod.fst))
      (tgs.map Prod.fst)
      (fun k => (initS next (init k) (tgSize k), tm0 k), devView isTg (get m0))
      (Sf, devView isTg (get (runGrid next mem init fresh sched fuel keep out0 tgs m0).mem)) :=
  runGrid_go_seqRun next mem get isTg hL init fresh sched fuel keep tgSize tm0 (tgs.map Prod.fst)
    hfresh_dev hfresh_tg tgs
    { mem := m0, log := #[], notes := #[], syncs := 0, done := #[], stop := none, out := out0 }
    (fun k => (initS next (init k) (tgSize k), tm0 k)) hsz (fun _ _ _ => rfl) hnd hstop hsy hno

/-- **`Group.runGrid` matches every concurrent `Grid.GStep` execution.** Under `Grid.Indep` and
per-threadgroup `Det` (established by `sched_tg_det` or `sched_tg_det_sg`), a clean sequential
`Group.runGrid` run produces the exact final device memory of every complete concurrent
`Grid.GStep` execution of the dispatch (`Grid.grid_seq_det`). -/
theorem sched_runGrid_det {σ M α : Type} [Inhabited σ] [Inhabited M]
    (next : σ → Yield σ M) (mem : Group.Mem M) (get : M → Loc → UInt8) (isTg : Loc → Bool)
    (hL : Lawful mem get) (init : Nat → Nat → σ) (fresh : Nat → M → M)
    (sched : Nat → List Choice) (fuel : Nat) (keep : α → Nat → Array (Yield σ M) → α)
    (out0 : α) (tgs : List (Nat × Nat)) (m0 : M)
    (tgSize : Nat → Nat) (tm0 : Nat → TgLoc isTg → UInt8)
    (hsz : ∀ tg n, (tg, n) ∈ tgs → tgSize tg = n)
    (hnd : (tgs.map Prod.fst).Nodup)
    (hfresh_dev : ∀ tg m, devView isTg (get (fresh tg m)) = devView isTg (get m))
    (hfresh_tg : ∀ tg m, tgView isTg (get (fresh tg m)) = tm0 tg)
    (hstop : (runGrid next mem init fresh sched fuel keep out0 tgs m0).stop = none)
    (hsy : (runGrid next mem init fresh sched fuel keep out0 tgs m0).syncs = 0)
    (hno : (runGrid next mem init fresh sched fuel keep out0 tgs m0).notes.size = 0)
    (hind : Indep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) (tgs.map Prod.fst))
      (fun k => (initS next (init k) (tgSize k), tm0 k)) (devView isTg (get m0)))
    (hdet : Det (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) (tgs.map Prod.fst))
      (fun k => (initS next (init k) (tgSize k), tm0 k)) (devView isTg (get m0)))
    {d : (Nat → (Nat → MTh σ M) × (TgLoc isTg → UInt8)) × (DevLoc isTg → UInt8)}
    (hd : Star (GStep (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) (tgs.map Prod.fst)))
      (fun k => (initS next (init k) (tgSize k), tm0 k), devView isTg (get m0)) d)
    (hdd : ∀ k ∈ tgs.map Prod.fst, TGDone (liftKernel isTg (kernel next (tgSize k))) (d.1 k)) :
    d.2 = devView isTg (get (runGrid next mem init fresh sched fuel keep out0 tgs m0).mem) := by
  obtain ⟨Sf, hseq⟩ := sched_runGrid_seqRun next mem get isTg hL init fresh sched fuel keep out0
    tgs m0 tgSize tm0 hsz hnd hfresh_dev hfresh_tg hstop hsy hno
  exact (grid_seq_det
    (dispatch (fun k => liftKernel isTg (kernel next (tgSize k))) (tgs.map Prod.fst))
    (fun k => (initS next (init k) (tgSize k), tm0 k)) (devView isTg (get m0))
    hind hdet (fun _ h => h) (fun _ h => h) hnd hseq hd hdd).2

end AIRLean.Sem.GroupModelBridge
