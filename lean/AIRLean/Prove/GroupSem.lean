import AIRLean.Prove.RunSem
import AIRLean.Prove.SimdSem
import AIRLean.Prove.Launch
import AIRLean.Model.Phases

/-!
# A threadgroup in prove mode: the interpreter's phased run

`runGroup_sim`: when the symbolic run of a threadgroup (`runGroup`) succeeds and its obligations
hold under consistent node values, the threads it stands for have a phased run in the sense of
`Phases.Run` (barrier interval by barrier interval, with SIMD-group collective rounds resolved
inside each interval and `RaceFree` passing over each interval's accumulated footprints), every
byte it reads or writes in bounds (`RunIn`), ending with every thread returned and the memory the
symbolic final bytes describe. `Phases.phased_det` then makes it the end of every complete
execution.
`runGroup_blocks`: a run of one barrier interval without collectives splits into consecutive
blocks of threads, each a `RunIn` of its own on the memory the earlier blocks left: the
threadgroups of a launch without barriers or collectives.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch
open AIRLean.Sem.Group (Loc MTh CA SIMD kstep kernel)

/-- Every byte read or written in the recorded histories of an interval is in `B`. -/
def HistIn {σ T C R : Type} (B : Loc → Prop) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m0 : Loc → UInt8) (H : Nat → List (Ev UInt8 T C Nat)) : Prop :=
  ∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (H i) a ∨ HReads K S0 m0 i (H i) a → B a

/-- `Phases.Run` whose recorded histories access only bytes of `B`. -/
inductive RunIn {σ T C R : Type} (B : Loc → Prop) (K : Kernel σ Loc UInt8 Nat T C R Nat) :
    (Nat → σ) → (Loc → UInt8) → Config σ Loc UInt8 Nat → Prop
  | last {S0 : Nat → σ} {m0 : Loc → UInt8} (c : XCfg σ Loc UInt8 T C Nat) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFree K S0 m0 c.H → HistIn B K S0 m0 c.H → RunIn B K S0 m0 (c.S, c.m)
  | next {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
      (c : XCfg σ Loc UInt8 T C Nat) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFree K S0 m0 c.H → HistIn B K S0 m0 c.H →
      RunIn B K (barFire K c.S) c.m fin → RunIn B K S0 m0 fin

theorem RunIn.run {σ T C R : Type} {B : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : RunIn B K S0 m0 fin) : Run K S0 m0 fin := by
  induction h with
  | last c hx hh hrf _ => exact .last c hx hh hrf
  | next c t hx hb hrf _ _ ih => exact .next c t hx hb hrf ih

/-- Locations covered by the read footprint `fp` under valuation `V` (guarded reads or dynamic-read regions). -/
def FpR (V : Nat → PBV) (fp : Fp) (a : Loc) : Prop :=
  (a ∈ fp.reads ∧ holds V (fp.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ fp.regions

/-- Locations covered by the write footprint `fp` under valuation `V` (guarded writes). -/
def FpW (V : Nat → PBV) (fp : Fp) (a : Loc) : Prop :=
  a ∈ fp.writes ∧ holds V (fp.wcond.getD a (.imm 0))

/-- Footprint inclusion under valuation `V`: `fp1 ⊆ fp2`. -/
def FpSub (V : Nat → PBV) (fp1 fp2 : Fp) : Prop :=
  (∀ a, FpR V fp1 a → FpR V fp2 a) ∧ (∀ a, FpW V fp1 a → FpW V fp2 a)

theorem FpSub.refl (V : Nat → PBV) (fp : Fp) : FpSub V fp fp := ⟨fun _ h => h, fun _ h => h⟩

theorem FpSub.trans {V : Nat → PBV} {fp1 fp2 fp3 : Fp} (h12 : FpSub V fp1 fp2) (h23 : FpSub V fp2 fp3) :
    FpSub V fp1 fp3 :=
  ⟨fun a h => h23.1 a (h12.1 a h), fun a h => h23.2 a (h12.2 a h)⟩

/-- `Phases.Run` whose recorded histories stay in `B`, read only bytes in `R`, and write only
bytes in `W`. -/
inductive RunFp {σ T C R' : Type} (B R W : Loc → Prop) (K : Kernel σ Loc UInt8 Nat T C R' Nat) :
    (Nat → σ) → (Loc → UInt8) → Config σ Loc UInt8 Nat → Prop
  | last {S0 : Nat → σ} {m0 : Loc → UInt8} (c : XCfg σ Loc UInt8 T C Nat) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFree K S0 m0 c.H → HistIn B K S0 m0 c.H →
      (∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (c.H i) a → R a) →
      (∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (c.H i) a → W a) →
      RunFp B R W K S0 m0 (c.S, c.m)
  | next {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
      (c : XCfg σ Loc UInt8 T C Nat) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFree K S0 m0 c.H → HistIn B K S0 m0 c.H →
      (∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (c.H i) a → R a) →
      (∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (c.H i) a → W a) →
      RunFp B R W K (barFire K c.S) c.m fin → RunFp B R W K S0 m0 fin

theorem RunFp.toRunIn {σ T C R' : Type} {B R W : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : RunFp B R W K S0 m0 fin) : RunIn B K S0 m0 fin := by
  induction h with
  | last c hx hh hrf hin _ _ => exact .last c hx hh hrf hin
  | next c t hx hb hrf hin _ _ _ ih => exact .next c t hx hb hrf hin ih

theorem RunFp.run {σ T C R' : Type} {B R W : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R' Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : RunFp B R W K S0 m0 fin) : Run K S0 m0 fin :=
  h.toRunIn.run

theorem RunFp.mono {σ T C R' : Type} {B R1 W1 R2 W2 : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m0 : Loc → UInt8}
    {fin : Config σ Loc UInt8 Nat} (hR : ∀ a, R1 a → R2 a) (hW : ∀ a, W1 a → W2 a)
    (h : RunFp B R1 W1 K S0 m0 fin) : RunFp B R2 W2 K S0 m0 fin := by
  induction h with
  | last c hx hh hrf hin hr hw =>
    exact .last c hx hh hrf hin (fun i hi a ha => hR a (hr i hi a ha))
      (fun i hi a ha => hW a (hw i hi a ha))
  | next c t hx hb hrf hin hr hw _ ih =>
    exact .next c t hx hb hrf hin (fun i hi a ha => hR a (hr i hi a ha))
      (fun i hi a ha => hW a (hw i hi a ha)) ih

/-! ## Thread starts -/

mutual
/-- A constant operand stands for its value. -/
theorem gofVal_ok {v : Val} {sv : SV} (h : SV.ofVal v = some sv) (V : Nat → PBV) :
    SVOK V sv v := by
  cases v with
  | int w b =>
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hc
      simp only [SVOK, Arg.val, Sem.Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.2.2,
        UInt64.ofNat_toNat]
    · cases h
  | wide _ _ _ => simp only [SV.ofVal] at h; cases h
  | flt k b =>
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hb
      simp only [SVOK, Arg.val, Sem.Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        UInt64.ofNat_toNat]
    · cases h
  | ptr as p =>
    obtain ⟨al, o⟩ := p
    simp only [SV.ofVal, offImm] at h
    split at h
    · rename_i hc
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [SVOK, Arg.val, Val.ptr.injEq, Ptr.mk.injEq, true_and]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have h1 : 0 ≤ o % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
      have h2 : o % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
      have h3 : ((o % (2 ^ 64 : Int)).toNat : Int) = o % 2 ^ 64 := Int.toNat_of_nonneg h1
      have h4 : (o % (2 ^ 64 : Int)).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h4]
      split <;> omega
    · cases h
  | poison ty => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial
  | undef ty => simp [SV.ofVal] at h; subst h; trivial
  | vec es =>
    simp only [SV.ofVal, Option.map_eq_some_iff] at h
    obtain ⟨svs, hl, rfl⟩ := h
    exact gofValList_ok hl V
  | agg es =>
    simp only [SV.ofVal, Option.map_eq_some_iff] at h
    obtain ⟨svs, hl, rfl⟩ := h
    exact gofValList_ok hl V

theorem gofValList_ok : ∀ {vs : List Val} {svs : List SV},
    SV.ofVal.ofValList vs = some svs → ∀ (V : Nat → PBV), SVsOK V svs vs
  | [], svs, h, _ => by simp only [SV.ofVal.ofValList] at h; cases h; trivial
  | v :: vs, svs, h, V => by
    simp only [SV.ofVal.ofValList] at h
    cases hv : SV.ofVal v with
    | none => rw [hv] at h; cases h
    | some sv =>
      rw [hv] at h
      cases htl : SV.ofVal.ofValList vs with
      | none => rw [htl] at h; cases h
      | some rest =>
        rw [htl] at h; cases h
        exact ⟨gofVal_ok hv V, gofValList_ok htl V⟩
end

theorem mapM_ofVal {f : Val → Except String SV}
    (hf : ∀ v sv, f v = .ok sv → SV.ofVal v = some sv) :
    ∀ (l : List Val) (rs : List SV), l.mapM f = .ok rs →
      rs.length = l.length ∧ ∀ i (h1 : i < rs.length) (h2 : i < l.length), SV.ofVal l[i] = some rs[i]
  | [], rs, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | v :: l, rs, h => by
    simp only [List.mapM_cons] at h
    cases hv : f v with
    | error e => rw [hv] at h; cases h
    | ok sv =>
      rw [hv] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok rs' =>
        rw [hl] at h
        cases h
        obtain ⟨hlen, hall⟩ := mapM_ofVal hf l rs' hl
        refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hf v sv hv
        | succ i => exact hall i (by simpa using h1) (by simpa using h2)

/-- A thread's start (`symStart`) stands for it. -/
theorem symStart_ok {t : Eval.Thread} {privBase : Nat} {s : STh}
    (h : symStart t privBase = .ok s) (V : Nat → PBV)
    (hst : t.stack = []) (hpc : t.pc = 0) (hsteps : t.steps = 0)
    (hallocs : t.allocs = []) (hdst : t.dst = 0) (hdepth : t.depth = 0)
    (hb : firstId ≤ privBase) :
    ThOK V s t { base := privBase } := by
  simp only [symStart, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i rs hm
    cases h
    obtain ⟨hlen, hall⟩ := mapM_ofVal (fun v sv hv => by
      split at hv
      · cases hv; assumption
      · cases hv) _ rs hm
    refine ⟨rfl, hpc, ⟨by simp [hlen], fun i h1 h2 => ?_⟩,
      by simp [hallocs, AllocsOK], by simp [hdst], by simp [hst, StackOK],
      by simp [hdepth], by simp [hsteps], privOK_empty V hb⟩
    have := hall i (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_toArray, Array.getElem_toList] at this ⊢
    exact gofVal_ok this V

theorem symStart_lane {t : Eval.Thread} {privBase : Nat} {s : STh}
    (h : symStart t privBase = .ok s) :
    s.lane = t.ctx.tidx % Group.SIMD := by
  simp only [symStart, bind, Except.bind] at h
  split at h
  · cases h
  · cases h; rfl

/-! ## The race check -/

/-- `raceWRCheck` keeps earlier obligations and ensures `i ≠ j → ¬ (holds V gi ∧ holds V rj)`. -/
theorem raceWRCheck_ok {m0 : Loc → UInt8} {l : Loc} {j : Nat} {rj : Arg}
    {obls obls' : Array (Arg × String)} {w : Nat × Arg} {d d' : Dag}
    (h : (raceWRCheck l j rj obls w).run d = .ok (obls', d')) :
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) → w.1 ≠ j →
      ¬ (holds V w.2 ∧ holds V rj) := by
  obtain ⟨i, gi⟩ := w
  unfold raceWRCheck at h
  dsimp only at h
  split at h
  · rename_i hskip
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ ho => ho, fun V _ _ _ hne ⟨hgi, hrj⟩ => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hskip
    rcases hskip with (rfl | rfl) | rfl
    · exact hne rfl
    · exact not_holds_imm0 V hgi
    · exact not_holds_imm0 V hrj
  · split at h
    · exact (DM.throw_ok h).elim
    · split at h
      · obtain ⟨ok, d1, h1, h2⟩ := DM.bind_ok h
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
        obtain ⟨s1, v1⟩ := not1_val (DM.dm_ok h1)
        refine ⟨s1, fun o ho => Array.mem_push.mpr (.inl ho), fun V mf hc hob _ ⟨hgi, _⟩ => ?_⟩
        exact (v1 V m0 mf hc).mp (hob _ Array.mem_push_self) hgi
      · split at h
        · obtain ⟨ok, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
          obtain ⟨s1, v1⟩ := not1_val (DM.dm_ok h1)
          refine ⟨s1, fun o ho => Array.mem_push.mpr (.inl ho), fun V mf hc hob _ ⟨_, hrj⟩ => ?_⟩
          exact (v1 V m0 mf hc).mp (hob _ Array.mem_push_self) hrj
        · obtain ⟨both, d1, h1, h2⟩ := DM.bind_ok h
          obtain ⟨ok, d2, h3, h4⟩ := DM.bind_ok h2
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
          obtain ⟨s1, v1⟩ := and1_val (DM.dm_ok h1)
          obtain ⟨s2, v2⟩ := not1_val (DM.dm_ok h3)
          refine ⟨s1.trans s2, fun o ho => Array.mem_push.mpr (.inl ho), fun V mf hc hob _ ⟨hgi, hrj⟩ => ?_⟩
          exact (v2 V m0 mf hc).mp (hob _ Array.mem_push_self) ((v1 V m0 mf (hc.mono s2)).mpr ⟨hgi, hrj⟩)

theorem fold_raceWR {m0 : Loc → UInt8} {α : Type} (lOf : α → Loc) (wOf : α → Nat × Arg) (j : Nat)
    (rj : Arg) :
    ∀ (xs : List α) (obls obls' : Array (Arg × String)) (d d' : Dag),
    (xs.foldlM (fun obls x => raceWRCheck (lOf x) j rj obls (wOf x)) obls).run d = .ok (obls', d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
      ∀ x ∈ xs, (wOf x).1 ≠ j → ¬ (holds V (wOf x).2 ∧ holds V rj)
  | [], obls, obls', d, d', h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ _ hx => by simp at hx⟩
  | x :: xs, obls, obls', d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨ob1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s1, ho1, v1⟩ := raceWRCheck_ok (m0 := m0) h1
    obtain ⟨s2, ho2, v2⟩ := fold_raceWR lOf wOf j rj xs ob1 obls' d1 d' h2
    refine ⟨s1.trans s2, fun o ho => ho2 o (ho1 o ho), fun V mf hc hob y hy hne => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact v1 V mf (hc.mono s2) (fun o ho => hob o (ho2 o ho)) hne
    · exact v2 V mf hc hob y hy hne

theorem fold_raceWR_outer {m0 : Loc → UInt8} {α β : Type} (lsOf : α → List β)
    (lOf : α → β → Loc) (wOf : β → Nat × Arg) (rjOf : α → Arg) (j : Nat) :
    ∀ (xs : List α) (obls obls' : Array (Arg × String)) (d d' : Dag),
    (xs.foldlM (fun obls a => (lsOf a).foldlM (fun obls b => raceWRCheck (lOf a b) j (rjOf a) obls (wOf b)) obls) obls).run d =
      .ok (obls', d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
      ∀ a ∈ xs, ∀ b ∈ lsOf a, (wOf b).1 ≠ j → ¬ (holds V (wOf b).2 ∧ holds V (rjOf a))
  | [], obls, obls', d, d', h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ _ ha => by simp at ha⟩
  | a :: xs, obls, obls', d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨ob1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s1, ho1, v1⟩ := fold_raceWR (m0 := m0) (lOf a) wOf j (rjOf a) (lsOf a) obls ob1 d d1 h1
    obtain ⟨s2, ho2, v2⟩ := fold_raceWR_outer lsOf lOf wOf rjOf j xs ob1 obls' d1 d' h2
    refine ⟨s1.trans s2, fun o ho => ho2 o (ho1 o ho), fun V mf hc hob a' ha' b hb hne => ?_⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact v1 V mf (hc.mono s2) (fun o ho => hob o (ho2 o ho)) b hb hne
    · exact v2 V mf hc hob a' ha' b hb hne

theorem raceWWThread_inner {m0 : Loc → UInt8} (sums : Array TSum) (j : Nat)
    (seen0 : Std.HashMap Loc (Arg × Nat)) :
    ∀ (ls : List Loc) (acc acc' : WWAcc) (d d' : Dag),
    (ls.foldlM (m := DM) (fun (acc : WWAcc) (l : Loc) => do
      let g := sums[j]!.wcond.getD l (Arg.imm 0)
      if g == Arg.imm 0 then pure acc
      else
        let (seen', obls') ← match seen0.get? l with
          | none => pure (acc.seen.insert l (g, j), acc.obls)
          | some (prev, i) =>
            if prev == Arg.imm 1 && g == Arg.imm 1 then
              throw s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"
            else
              let both ← dm (·.and1 prev g)
              let ok ← dm (·.not1 both)
              let u ← dm (·.or1 prev g)
              pure (acc.seen.insert l (u, i),
                acc.obls.push (ok, s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"))
        let ws := (acc.writers.getD l #[]).push (j, g)
        let rws := (acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, g)
        pure { seen := seen', writers := acc.writers.insert l ws,
               regWriters := acc.regWriters.insert (l.space, l.alloc) rws, obls := obls' }) acc).run d =
      Except.ok (acc', d') →
    d.Sub d' ∧ (∀ o ∈ acc.obls, o ∈ acc'.obls) ∧
    (∀ l e, e ∈ acc.writers.getD l #[] → e ∈ acc'.writers.getD l #[]) ∧
    (∀ r e, e ∈ acc.regWriters.getD r #[] → e ∈ acc'.regWriters.getD r #[]) ∧
    (∀ V mf, d'.Cons V m0 mf →
      (∀ l, (∃ p0, seen0.get? l = some p0 ∧ holds V p0.1) →
        (∃ p, acc.seen.get? l = some p ∧ holds V p.1) →
        ∃ p', acc'.seen.get? l = some p' ∧ holds V p'.1) ∧
      (∀ l, (∃ p, acc.seen.get? l = some p ∧ holds V p.1) →
        (l ∈ ls → holds V (sums[j]!.wcond.getD l (.imm 0))) →
        ∃ p', acc'.seen.get? l = some p' ∧ holds V p'.1) ∧
      (∀ l ∈ ls, holds V (sums[j]!.wcond.getD l (.imm 0)) →
        ((∀ o ∈ acc'.obls, holds V o.1) → ∀ p0, seen0.get? l = some p0 → ¬ holds V p0.1) ∧
        (∃ p', acc'.seen.get? l = some p' ∧ holds V p'.1) ∧
        (∃ e ∈ acc'.writers.getD l #[], e.1 = j ∧ holds V e.2) ∧
        (∃ e ∈ acc'.regWriters.getD (l.space, l.alloc) #[], e.1 = l ∧ e.2.1 = j ∧ holds V e.2.2)))
  | [], acc, acc', d, d', h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun V mf _ =>
      ⟨fun _ _ hp => hp, fun _ hp _ => hp, fun _ hl => by simp at hl⟩⟩
  | l :: ls, acc, acc', d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨acc1, d1, h1, h2⟩ := DM.bind_ok h
    have hstep : d.Sub d1 ∧ (∀ o ∈ acc.obls, o ∈ acc1.obls) ∧
        (∀ l' e, e ∈ acc.writers.getD l' #[] → e ∈ acc1.writers.getD l' #[]) ∧
        (∀ r e, e ∈ acc.regWriters.getD r #[] → e ∈ acc1.regWriters.getD r #[]) ∧
        (∀ l', l' ≠ l → acc1.seen.get? l' = acc.seen.get? l') ∧
        (∀ V mf, d1.Cons V m0 mf →
          ((∃ p0, seen0.get? l = some p0 ∧ holds V p0.1) →
            (∃ p, acc.seen.get? l = some p ∧ holds V p.1) →
            ∃ p', acc1.seen.get? l = some p' ∧ holds V p'.1) ∧
          (holds V (sums[j]!.wcond.getD l (.imm 0)) →
            ((∀ o ∈ acc1.obls, holds V o.1) → ∀ p0, seen0.get? l = some p0 → ¬ holds V p0.1) ∧
            (∃ p', acc1.seen.get? l = some p' ∧ holds V p'.1) ∧
            (∃ e ∈ acc1.writers.getD l #[], e.1 = j ∧ holds V e.2) ∧
            (∃ e ∈ acc1.regWriters.getD (l.space, l.alloc) #[], e.1 = l ∧ e.2.1 = j ∧ holds V e.2.2))) := by
      split at h1
      · rename_i hg0
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
        have hg0' : sums[j]!.wcond.getD l (.imm 0) = .imm 0 := by simpa using hg0
        refine ⟨Dag.Sub.refl _, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ => rfl,
          fun V mf _ => ⟨fun _ hp => hp,
            fun h => by rw [hg0'] at h; exact (not_holds_imm0 V h).elim⟩⟩
      · rename_i hne0
        let g := sums[j]!.wcond.getD l (.imm 0)
        have hpair : ∃ seen' obls', acc1 = WWAcc.mk seen'
              (acc.writers.insert l ((acc.writers.getD l #[]).push (j, g)))
              (acc.regWriters.insert (l.space, l.alloc) ((acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, g)))
              obls' ∧ d.Sub d1 ∧ (∀ o ∈ acc.obls, o ∈ obls') ∧
            (∀ l', l' ≠ l → seen'.get? l' = acc.seen.get? l') ∧
            (∀ V mf, d1.Cons V m0 mf →
              (∀ p0, seen0.get? l = some p0 → holds V p0.1 → ∃ p', seen'.get? l = some p' ∧ holds V p'.1) ∧
              (holds V g →
                ((∀ o ∈ obls', holds V o.1) → ∀ p0, seen0.get? l = some p0 → ¬ holds V p0.1) ∧
                (∃ p', seen'.get? l = some p' ∧ holds V p'.1))) := by
          split at h1
          · rename_i hs0
            obtain ⟨⟨seen', obls'⟩, d2, hb, hp⟩ := DM.bind_ok h1
            obtain ⟨he, rfl⟩ := DM.pure_ok hb
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
            refine ⟨_, _, rfl, Dag.Sub.refl _, fun _ h => h, fun l' hl' => ?_, fun V mf _ => ?_⟩
            · simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, show (l == l') = false by
                simp only [beq_eq_false_iff_ne]; exact fun e => hl' e.symm]
            · refine ⟨fun p0 hp0 _ => (by rw [hs0] at hp0; cases hp0), fun hvg =>
                ⟨fun _ p0 hp0 => (by rw [hs0] at hp0; cases hp0),
                 ⟨(g, j), by simp [g], hvg⟩⟩⟩
          · rename_i prev i hs0
            split at h1
            · obtain ⟨_, _, hthrow, _⟩ := DM.bind_ok h1
              exact (DM.throw_ok hthrow).elim
            · obtain ⟨both, da, ha, h1⟩ := DM.bind_ok h1
              obtain ⟨ok, db, hok, h1⟩ := DM.bind_ok h1
              obtain ⟨u, dc, hu, h1⟩ := DM.bind_ok h1
              obtain ⟨⟨seen', obls'⟩, d2, hb, hp⟩ := DM.bind_ok h1
              obtain ⟨he, rfl⟩ := DM.pure_ok hb
              simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
              obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
              obtain ⟨sa, va⟩ := and1_val (DM.dm_ok ha)
              obtain ⟨sb, vb⟩ := not1_val (DM.dm_ok hok)
              obtain ⟨sc, vc⟩ := or1_val (DM.dm_ok hu)
              refine ⟨_, _, rfl, sa.trans (sb.trans sc), fun o ho => Array.mem_push.mpr (.inl ho),
                fun l' hl' => ?_, fun V mf hc => ?_⟩
              · simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, show (l == l') = false by
                  simp only [beq_eq_false_iff_ne]; exact fun e => hl' e.symm]
              · have hc_b := hc.mono sc
                have hc_a := hc_b.mono sb
                refine ⟨fun p0 hp0 hvp0 => ?_, fun hvg => ⟨fun hob p0 hp0 hvp0 => ?_, ?_⟩⟩
                · rw [hs0] at hp0; cases hp0
                  exact ⟨(u, i), by simp, (vc V m0 mf hc).mpr (.inl hvp0)⟩
                · rw [hs0] at hp0; cases hp0
                  have hnb : ¬ holds V both := (vb V m0 mf hc_b).mp (hob _ Array.mem_push_self)
                  exact hnb ((va V m0 mf hc_a).mpr ⟨hvp0, hvg⟩)
                · exact ⟨(u, i), by simp, (vc V m0 mf hc).mpr (.inr hvg)⟩
        obtain ⟨seen', obls', rfl, s1, ho1, hoth, hV1⟩ := hpair
        refine ⟨s1, ho1, fun l' e he => ?_, fun r e he => ?_, hoth, fun V mf hc => ?_⟩
        · by_cases el : l' = l
          · subst el
            rw [getD_of_get? (v := (acc.writers.getD l' #[]).push (j, g)) (by simp)]
            exact Array.mem_push.mpr (.inl he)
          · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
              Std.HashMap.get?_insert, show (l == l') = false by
                simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm]
            simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using he
        · by_cases er : r = (l.space, l.alloc)
          · subst er
            rw [getD_of_get? (v := (acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, g)) (by simp)]
            exact Array.mem_push.mpr (.inl he)
          · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
              Std.HashMap.get?_insert, show ((l.space, l.alloc) == r) = false by
                simp only [beq_eq_false_iff_ne]; exact fun e => er e.symm]
            simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using he
        · obtain ⟨hprev, hnow⟩ := hV1 V mf hc
          refine ⟨fun ⟨p0, hp0, hvp0⟩ _ => hprev p0 hp0 hvp0,
            fun hvg => ⟨(hnow hvg).1, (hnow hvg).2, ?_, ?_⟩⟩
          · exact ⟨(j, g), by
              rw [getD_of_get? (v := (acc.writers.getD l #[]).push (j, g)) (by simp)]
              exact Array.mem_push_self, rfl, hvg⟩
          · exact ⟨(l, j, g), by
              rw [getD_of_get? (v := (acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, g)) (by simp)]
              exact Array.mem_push_self, rfl, rfl, hvg⟩
    obtain ⟨s1, ho1, hw1, hrw1, hoth1, hV1⟩ := hstep
    obtain ⟨s2, ho2, hw2, hrw2, hV2⟩ := raceWWThread_inner sums j seen0 ls acc1 acc' d1 d' h2
    refine ⟨s1.trans s2, fun o ho => ho2 o (ho1 o ho),
      fun l' e he => hw2 l' e (hw1 l' e he),
      fun r e he => hrw2 r e (hrw1 r e he), fun V mf hc => ?_⟩
    obtain ⟨h1prev, h1now⟩ := hV1 V mf (hc.mono s2)
    obtain ⟨h2prev, h2keep, h2now⟩ := hV2 V mf hc
    refine ⟨fun l' hp0 hp => ?_, fun l' hp hmem => ?_, fun l' hl' hvg => ?_⟩
    · by_cases el : l' = l
      · subst el; exact h2prev l' hp0 (h1prev hp0 hp)
      · obtain ⟨p, hp1, hvp⟩ := hp
        exact h2prev l' hp0 ⟨p, by rw [hoth1 l' el]; exact hp1, hvp⟩
    · by_cases el : l' = l
      · subst el
        have hvg : holds V (sums[j]!.wcond.getD l' (.imm 0)) := hmem List.mem_cons_self
        exact h2keep l' (h1now hvg).2.1 (fun _ => hvg)
      · obtain ⟨p, hp1, hvp⟩ := hp
        exact h2keep l' ⟨p, by rw [hoth1 l' el]; exact hp1, hvp⟩
          (fun hls => hmem (List.mem_cons_of_mem l hls))
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · obtain ⟨hnob, hseen, hwr, hrwr⟩ := h1now hvg
        refine ⟨fun hob => hnob (fun o ho => hob o (ho2 o ho)),
          h2keep l' hseen (fun _ => hvg),
          let ⟨e, he, h1, h2⟩ := hwr; ⟨e, hw2 l' e he, h1, h2⟩,
          let ⟨e, he, h1, h2, h3⟩ := hrwr; ⟨e, hrw2 (l'.space, l'.alloc) e he, h1, h2, h3⟩⟩
      · exact h2now l' hl' hvg

/-- Write-write fold across threads `0 ..< k`. -/
theorem raceWW_fold {m0 : Loc → UInt8} (sums : Array TSum) :
    ∀ k (_hk : k ≤ sums.size) (ww : WWAcc) (d d' : Dag),
    ((List.range k).foldlM (raceWWThread sums) {}).run d = .ok (ww, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
      (∀ i < k, ∀ l ∈ sums[i]!.wset, holds V (sums[i]!.wcond.getD l (.imm 0)) →
        (∃ p, ww.seen.get? l = some p ∧ holds V p.1) ∧
        (∃ e ∈ ww.writers.getD l #[], e.1 = i ∧ holds V e.2) ∧
        (∃ e ∈ ww.regWriters.getD (l.space, l.alloc) #[], e.1 = l ∧ e.2.1 = i ∧ holds V e.2.2)) ∧
      ((∀ o ∈ ww.obls, holds V o.1) →
        ∀ i j, i < k → j < k → i ≠ j → ∀ l,
          l ∈ sums[i]!.wset → holds V (sums[i]!.wcond.getD l (.imm 0)) →
          ¬ (l ∈ sums[j]!.wset ∧ holds V (sums[j]!.wcond.getD l (.imm 0))))
  | 0, _, ww, d, d', h => by
    simp only [List.range_zero, List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ => ⟨fun _ hi => by omega, fun _ _ _ hi => by omega⟩⟩
  | k + 1, hk, ww, d, d', h => by
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨ww0, d0, h0, hrest⟩ := DM.bind_ok h
    simp only [List.foldlM_cons, List.foldlM_nil] at hrest
    obtain ⟨ww1, d1, h1, hlast⟩ := DM.bind_ok hrest
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
    obtain ⟨s0, hinv0⟩ := raceWW_fold sums k (by omega) ww0 d d0 h0
    obtain ⟨s1, ho1, hw1, hrw1, hV1⟩ := raceWWThread_inner (m0 := m0) sums k ww0.seen _ ww0 ww d0 d' h1
    refine ⟨s0.trans s1, fun V mf hc => ?_⟩
    obtain ⟨h0seen, h0disj⟩ := hinv0 V mf (hc.mono s1)
    obtain ⟨h1prev, _, h1now⟩ := hV1 V mf hc
    refine ⟨fun i hi l hl hvg => ?_, fun hob i j hi hj hij l hli hvgi ⟨hlj, hvgj⟩ => ?_⟩
    · by_cases eik : i = k
      · subst eik
        obtain ⟨-, hseen, hwr, hrwr⟩ := h1now l (Std.HashSet.mem_toList.mpr hl) hvg
        exact ⟨hseen, hwr, hrwr⟩
      · obtain ⟨hseen0, ⟨e1, he1, h1a, h1b⟩, ⟨e2, he2, h2a, h2b, h2c⟩⟩ := h0seen i (by omega) l hl hvg
        exact ⟨h1prev l hseen0 hseen0, ⟨e1, hw1 l e1 he1, h1a, h1b⟩,
          ⟨e2, hrw1 (l.space, l.alloc) e2 he2, h2a, h2b, h2c⟩⟩
    · have hob0 : ∀ o ∈ ww0.obls, holds V o.1 := fun o ho => hob o (ho1 o ho)
      by_cases eik : i = k
      · subst eik
        obtain ⟨hseen0, -, -⟩ := h0seen j (by omega) l hlj hvgj
        obtain ⟨p0, hp0, hvp0⟩ := hseen0
        exact (h1now l (Std.HashSet.mem_toList.mpr hli) hvgi).1 hob p0 hp0 hvp0
      · by_cases ejk : j = k
        · subst ejk
          obtain ⟨hseen0, -, -⟩ := h0seen i (by omega) l hli hvgi
          obtain ⟨p0, hp0, hvp0⟩ := hseen0
          exact (h1now l (Std.HashSet.mem_toList.mpr hlj) hvgj).1 hob p0 hp0 hvp0
        · exact h0disj hob0 i j (by omega) (by omega) hij l hli hvgi ⟨hlj, hvgj⟩

/-- **Soundness of `raceCheck`**: when `raceCheck sums` succeeds and its obligations hold under `V`,
no byte written by thread `i` (with active write guard under `V`) is written (with active guard),
read (with active read guard), or in a gathered region of any other thread `j ≠ i`. -/
theorem raceCheck_ok {m0 : Loc → UInt8} {sums : Array TSum} {d d' : Dag}
    {robs : Array (Arg × String)} (h : (raceCheck sums).run d = .ok (robs, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ robs, holds V o.1) →
      ∀ {i j : Nat} (hi : i < sums.size) (hj : j < sums.size), i ≠ j →
        ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
          (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
          (¬ (a ∈ sums[j].reads ∧ holds V (sums[j].rcond.getD a (.imm 0)))) ∧
          (a.space, a.alloc) ∉ sums[j].regions := by
  unfold raceCheck at h
  obtain ⟨ww, d1, hww, hwr⟩ := DM.bind_ok h
  obtain ⟨sww, vww⟩ := raceWW_fold (m0 := m0) sums sums.size (Nat.le_refl _) ww d d1 hww
  suffices hwr_ok : ∀ (js : List Nat) (ob0 ob1 : Array (Arg × String)) (da db : Dag),
      (js.foldlM (m := DM) (fun (obls : Array (Arg × String)) (j : Nat) => do
        let obls ← sums[j]!.reads.toList.foldlM (fun obls l =>
          (ww.writers.getD l #[]).toList.foldlM (raceWRCheck l j (sums[j]!.rcond.getD l (.imm 0))) obls) obls
        sums[j]!.regions.toList.foldlM (fun obls (as, al) =>
          (ww.regWriters.getD (as, al) #[]).toList.foldlM (fun obls (l, i, gi) =>
            raceWRCheck l j (.imm 1) obls (i, gi)) obls) obls) ob0).run da = Except.ok (ob1, db) →
      da.Sub db ∧ (∀ o ∈ ob0, o ∈ ob1) ∧
      ∀ V mf, db.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
        ∀ j ∈ js,
          (∀ l ∈ sums[j]!.reads, ∀ e ∈ ww.writers.getD l #[], e.1 ≠ j →
            ¬ (holds V e.2 ∧ holds V (sums[j]!.rcond.getD l (.imm 0)))) ∧
          (∀ r ∈ sums[j]!.regions, ∀ e ∈ ww.regWriters.getD r #[], e.2.1 ≠ j → ¬ holds V e.2.2) by
    obtain ⟨swr, howr, vwr⟩ := hwr_ok (List.range sums.size) ww.obls robs d1 d' hwr
    refine ⟨sww.trans swr, fun V mf hc hob i j hi hj hij a ha hva => ?_⟩
    obtain ⟨hseen, hdisj⟩ := vww V mf (hc.mono swr)
    have hob_ww : ∀ o ∈ ww.obls, holds V o.1 := fun o ho => hob o (howr o ho)
    have hsi : sums[i]! = sums[i] := getElem!_pos sums i hi
    have hsj : sums[j]! = sums[j] := getElem!_pos sums j hj
    obtain ⟨-, ⟨e1, he1, he1i, he1v⟩, ⟨e2, he2, -, he2i, he2v⟩⟩ :=
      hseen i hi a (by rw [hsi]; exact ha) (by rw [hsi]; exact hva)
    obtain ⟨hrd, hreg⟩ := vwr V mf hc hob j (List.mem_range.mpr hj)
    refine ⟨fun ⟨haj, hvaj⟩ => hdisj hob_ww i j hi hj hij a
        (by rw [hsi]; exact ha) (by rw [hsi]; exact hva) ⟨by rw [hsj]; exact haj, by rw [hsj]; exact hvaj⟩,
      fun ⟨hraj, hrcj⟩ => hrd a (by rw [hsj]; exact hraj) e1 he1 (by omega) ⟨he1v, by rw [hsj]; exact hrcj⟩,
      fun hregj => hreg (a.space, a.alloc) (by rw [hsj]; exact hregj) e2 he2 (by omega) he2v⟩
  intro js
  induction js with
  | nil =>
    intro ob0 ob1 da db he
    simp only [List.foldlM_nil] at he; obtain ⟨rfl, rfl⟩ := DM.pure_ok he
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ _ hj => by simp at hj⟩
  | cons j js ih =>
    intro ob0 ob1 da db he
    simp only [List.foldlM_cons] at he
    obtain ⟨obM, dM, hstep, hrest⟩ := DM.bind_ok he
    obtain ⟨obR, dR, hreads, hregs⟩ := DM.bind_ok hstep
    obtain ⟨sR, hoR, vR⟩ := fold_raceWR_outer (m0 := m0) (fun l => (ww.writers.getD l #[]).toList)
      (fun l _ => l) id (fun l => sums[j]!.rcond.getD l (.imm 0)) j _ ob0 obR da dR hreads
    obtain ⟨sG, hoG, vG⟩ := fold_raceWR_outer (m0 := m0) (fun r => (ww.regWriters.getD r #[]).toList)
      (fun _ e => e.1) (fun e => (e.2.1, e.2.2)) (fun _ => .imm 1) j _ obR obM dR dM hregs
    obtain ⟨srest, horest, vrest⟩ := ih obM ob1 dM db hrest
    refine ⟨sR.trans (sG.trans srest), fun o ho => horest o (hoG o (hoR o ho)),
      fun V mf hc hob j' hj' => ?_⟩
    rcases List.mem_cons.mp hj' with rfl | hj'
    · refine ⟨fun l hl e he hne => ?_, fun r hr e he hne hve => ?_⟩
      · exact vR V mf (hc.mono (sG.trans srest)) (fun o ho => hob o (horest o (hoG o ho)))
          l (Std.HashSet.mem_toList.mpr hl) e (Array.mem_toList_iff.mpr he) hne
      · exact vG V mf (hc.mono srest) (fun o ho => hob o (horest o ho))
          r (Array.mem_toList_iff.mpr hr) e (Array.mem_toList_iff.mpr he) hne ⟨hve, holds_one V⟩
    · exact vrest V mf hc hob j' hj'

/-! ## Intervals and SIMD-group collectives -/

/-- A successful `bind`: both parts succeed. -/
theorem run_bind_ok {α β : Type} {x : DM α} {g : α → DM β} {d d'' : Dag} {b : β}
    (h : (x >>= g).run d = .ok (b, d'')) :
    ∃ a d1, x.run d = .ok (a, d1) ∧ (g a).run d1 = .ok (b, d'') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run d with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem proj_rd {σ T C R : Type} {step : σ → PAct σ Loc UInt8 T C R} {s : σ} {a : Loc}
    {k : UInt8 → σ} (h : proj step s = .rd a k) : step s = .rd a k := by
  unfold proj at h; cases hs : step s <;> rw [hs] at h <;> cases h; rfl

theorem proj_wr {σ T C R : Type} {step : σ → PAct σ Loc UInt8 T C R} {s : σ} {a : Loc}
    {v : UInt8} {n : σ} (h : proj step s = .wr a v n) : step s = .wr a v n := by
  unfold proj at h; cases hs : step s <;> rw [hs] at h <;> cases h; rfl

/-- Lift a thread's projected `Steps` into instrumented `XStar` steps, bounding new writes and
reads in `H' i` by `W` and `R`. -/
theorem steps_to_xstar {σ T C R : Type} (K : Kernel σ Loc UInt8 Nat T C R Nat)
    {S0 : Nat → σ} {m0 : Loc → UInt8} {c : XCfg σ Loc UInt8 T C Nat} {i : Nat}
    (hstar : XStar K (XCfg.start S0 m0) c) (hi : i ∈ K.ids) :
    ∀ (k : Nat) (x' : σ) (M' : Loc → UInt8) (W R : Loc → Prop),
      GroupLink.Steps (proj K.step) (c.S i, c.m) k (x', M') W R →
      ∃ H', XStar K c ⟨upd c.S i x', M', H'⟩ ∧
        (∀ j, j ≠ i → H' j = c.H j) ∧
        (∀ a, HWrites K S0 m0 i (H' i) a → HWrites K S0 m0 i (c.H i) a ∨ W a) ∧
        (∀ a, HReads K S0 m0 i (H' i) a → HReads K S0 m0 i (c.H i) a ∨ R a)
  | 0, x', M', W, R, h => by
    obtain ⟨h1, -⟩ := h
    simp only [soloN, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨c.H, ?_, fun _ _ => rfl, fun _ hw => .inl hw, fun _ hr => .inl hr⟩
    rw [Sem.Group.upd_eq_self rfl]; exact Star.refl _
  | k + 1, x', M', W, R, h => by
    obtain ⟨h1, h2⟩ := h
    change (soloN (proj K.step) k (c.S i, c.m)).bind (soloStep (proj K.step)) = some (x', M') at h1
    cases hsk : soloN (proj K.step) k (c.S i, c.m) with
    | none => rw [hsk] at h1; cases h1
    | some sm1 =>
      obtain ⟨s1, m1⟩ := sm1
      rw [hsk] at h1
      dsimp only [Option.bind] at h1
      obtain ⟨H1, hst1, hoth1, hw1, hr1⟩ :=
        steps_to_xstar K hstar hi k s1 m1 W R ⟨hsk, fun j hj => h2 j (by omega)⟩
      have hwf1 := (xstar_inv K S0 m0 (hstar.trans hst1)).1 i hi
      obtain ⟨mi1, hrep1⟩ := hwf1.1
      simp only [upd_same] at hrep1
      have hstepk := h2 k (Nat.lt_succ_self k) s1 m1 hsk
      cases hp : proj K.step s1 with
      | halt => unfold soloStep at h1; dsimp only at h1; rw [hp] at h1; cases h1
      | rd a cont =>
        unfold soloStep at h1; dsimp only at h1; rw [hp] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have hst : K.step s1 = .rd a cont := proj_rd hp
        have hRa : R a := hstepk.2 a cont hp
        have hxstep : XStep K ⟨upd c.S i s1, m1, H1⟩
            ⟨upd (upd c.S i s1) i (cont (m1 a)), m1, upd H1 i (.rd (m1 a) :: H1 i)⟩ :=
          XStep.rd hi (by simp only [upd_same]; exact hst)
        rw [Sem.Group.upd_upd] at hxstep
        refine ⟨upd H1 i (.rd (m1 a) :: H1 i), hst1.tail hxstep, ?_, ?_, ?_⟩
        · intro j hj; rw [upd_other _ _ hj]; exact hoth1 j hj
        · intro a' ⟨q, e, p, s, mi, v, n, hq, hrp, hwr⟩
          simp only [upd_same] at hq
          rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
          · rw [hrep1] at hrp; cases hrp; rw [hst] at hwr; cases hwr
          · exact hw1 a' ⟨q', e, p, s, mi, v, n, hq', hrp, hwr⟩
        · intro a' ⟨q, e, p, s, mi, kk, hq, hrp, hrd⟩
          simp only [upd_same] at hq
          rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
          · rw [hrep1] at hrp; cases hrp; rw [hst] at hrd; cases hrd; exact .inr hRa
          · exact hr1 a' ⟨q', e, p, s, mi, kk, hq', hrp, hrd⟩
      | wr a v nx =>
        unfold soloStep at h1; dsimp only at h1; rw [hp] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have hst : K.step s1 = .wr a v nx := proj_wr hp
        have hWa : W a := hstepk.1 a v nx hp
        have hxstep : XStep K ⟨upd c.S i s1, m1, H1⟩
            ⟨upd (upd c.S i s1) i nx, upd m1 a v, upd H1 i (.wr :: H1 i)⟩ :=
          XStep.wr hi (by simp only [upd_same]; exact hst)
        rw [Sem.Group.upd_upd] at hxstep
        refine ⟨upd H1 i (.wr :: H1 i), hst1.tail hxstep, ?_, ?_, ?_⟩
        · intro j hj; rw [upd_other _ _ hj]; exact hoth1 j hj
        · intro a' ⟨q, e, p, s, mi, v', n', hq, hrp, hwr⟩
          simp only [upd_same] at hq
          rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
          · rw [hrep1] at hrp; cases hrp; rw [hst] at hwr; cases hwr; exact .inr hWa
          · exact hw1 a' ⟨q', e, p, s, mi, v', n', hq', hrp, hwr⟩
        · intro a' ⟨q, e, p, s, mi, kk, hq, hrp, hrd⟩
          simp only [upd_same] at hq
          rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
          · rw [hrep1] at hrp; cases hrp; rw [hst] at hrd; cases hrd
          · exact hr1 a' ⟨q', e, p, s, mi, kk, hq', hrp, hrd⟩

/-- Where a thread stops, as its merged summary says. -/
def GEndOK {M : Type} (V : Nat → PBV) (e : PEnd) (th : STh)
    (x : MTh CTh M) : Prop :=
  match e with
  | .done => ∃ th', x = ⟨.done th', 0, #[]⟩
  | .barrier prio line _ => ∃ th' f, x = ⟨.barrier line prio f th', 0, #[]⟩ ∧ GThOK V th th'
  | .coll site prio coll args dst _ =>
    ∃ th' argsC k, x = ⟨.coll site prio coll argsC th' k, 0, #[]⟩ ∧
      SVsOK V args.toList argsC.toList ∧ GThOK V th th' ∧
      ∀ o : Sem.Group.Out,
        match dst with
        | some r => ∀ sv', SVOK V sv' o.val →
            GThOK V { th with regs := th.regs.setIfInBounds r sv' } (k th' o)
        | none => GThOK V th (k th' o)
  | .fault _ | .join .. => False

/-- The recorded histories of threads `0 ..< n` are bounded by `sums[base + i]!` and in bounds `L`. -/
def HistOK {σ T C R : Type} (V : Nat → PBV) (L : Launch) (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m0 : Loc → UInt8) (sums : Array TSum) (base n : Nat)
    (H : Nat → List (Ev UInt8 T C Nat)) : Prop :=
  ∀ i < n, ∀ a,
    (HWrites K S0 m0 i (H i) a → a ∈ sums[base + i]!.wset ∧ holds V (sums[base + i]!.wcond.getD a (.imm 0))) ∧
    (HReads K S0 m0 i (H i) a →
      (a ∈ sums[base + i]!.reads ∧ holds V (sums[base + i]!.rcond.getD a (.imm 0))) ∨
      (a.space, a.alloc) ∈ sums[base + i]!.regions) ∧
    (HWrites K S0 m0 i (H i) a ∨ HReads K S0 m0 i (H i) a → InB L a)

theorem hwrites_nil {σ T C R : Type} (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m0 : Loc → UInt8) (i : Nat) (a : Loc) : ¬ HWrites K S0 m0 i [] a := by
  rintro ⟨q, e, p, _, _, _, _, hq, _, _⟩
  cases q <;> simp at hq

theorem hreads_nil {σ T C R : Type} (K : Kernel σ Loc UInt8 Nat T C R Nat)
    (S0 : Nat → σ) (m0 : Loc → UInt8) (i : Nat) (a : Loc) : ¬ HReads K S0 m0 i [] a := by
  rintro ⟨q, e, p, _, _, _, hq, _, _⟩
  cases q <;> simp at hq

/-- The race check gives `Phases.RaceFree` and `HistIn (InB L)` from `HistOK`. -/
theorem raceFree_of_histOK {σ T C R : Type} {V : Nat → PBV} {L : Launch}
    {K : Kernel σ Loc UInt8 Nat T C R Nat} {S0 : Nat → σ} {m0 : Loc → UInt8}
    {sums : Array TSum} {n base : Nat} {H : Nat → List (Ev UInt8 T C Nat)}
    (hids : K.ids = List.range n)
    (hrf : ∀ {i j : Nat} (hi : i < sums.size) (hj : j < sums.size), i ≠ j →
      ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
        (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
        (¬ (a ∈ sums[j].reads ∧ holds V (sums[j].rcond.getD a (.imm 0)))) ∧
        (a.space, a.alloc) ∉ sums[j].regions)
    (hsz : base + n ≤ sums.size)
    (hh : HistOK V L K S0 m0 sums base n H) :
    RaceFree K S0 m0 H ∧ HistIn (InB L) K S0 m0 H := by
  refine ⟨fun i hi j hj hij a hw => ?_, fun i hi a ha => ?_⟩
  · rw [hids, List.mem_range] at hi hj
    obtain ⟨hwa, hwca⟩ := (hh i hi a).1 hw
    rw [getElem!_pos sums _ (by omega)] at hwa hwca
    obtain ⟨n1, n2, n3⟩ := hrf (i := base + i) (j := base + j) (by omega) (by omega) (by omega) a hwa hwca
    have ej : sums[base + j]! = sums[base + j] := getElem!_pos sums _ (by omega)
    refine ⟨fun hr => ?_, fun hw' => n1 (ej ▸ (hh j hj a).1 hw')⟩
    rcases (hh j hj a).2.1 hr with ⟨h1, h2⟩ | h
    · exact n2 ⟨ej ▸ h1, ej ▸ h2⟩
    · exact n3 (ej ▸ h)
  · rw [hids, List.mem_range] at hi
    exact (hh i hi a).2.2 ha

/-- What `runInterval` carries: the summaries so far, shared memory, obligations. -/
abbrev IvAcc := Array TSum × Std.HashMap Loc Arg × Array (Arg × String)

section
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
  {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8}

/-- One thread of an interval (the body of `runInterval`'s fold). -/
def StepF (c : Code) (L : Launch) (init : Loc → DM Arg) (f : IvAcc → STh → DM IvAcc) : Prop :=
  ∀ acc th d r d', (f acc th).run d = .ok (r, d') → ∃ ps dx s,
    (explore c L acc.2.1 init (L.cap + 2) { th }).run d = .ok (ps, dx) ∧
    (merge acc.2.1 init ps).run dx = .ok (s, d') ∧
    r = (acc.1.push s, applyWrites acc.2.1 s.writes, acc.2.2 ++ s.obls)

/-- Threads `l` run one after another from `acc`: thread `i` is model thread `i0 + i` in
`kernel (nxOf M c p L.cap) n` and its summary is at `acc.1.size + i`. -/
theorem fold_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    (l.foldlM f acc).run d = .ok (r, d') →
    d.Sub d' ∧ (∀ o ∈ acc.2.2, o ∈ r.2.2) ∧ r.1.size = acc.1.size + l.length ∧
    (∀ k, k < acc.1.size → r.1[k]! = acc.1[k]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (i0 n : Nat) (cth : Nat → CTh) (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
      (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
      i0 + l.length ≤ n →
      XStar (kernel (nxOf M c p L.cap) n) (XCfg.start S0 mStart) cfg →
      (∀ i (hi : i < l.length), GThOK V l[i] (cth (i0 + i))) →
      (∀ i < l.length, cfg.S (i0 + i) = ⟨nxOf M c p L.cap (cth (i0 + i)), 0, #[]⟩) →
      (∀ i < l.length, cfg.H (i0 + i) = []) →
      MemOK V m0 tg acc.2.1.get? cfg.m →
      ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) n) cfg cfg' ∧
        (∀ j, ¬ (i0 ≤ j ∧ j < i0 + l.length) → cfg'.S j = cfg.S j ∧ cfg'.H j = cfg.H j) ∧
        MemOK V m0 tg r.2.1.get? cfg'.m ∧
        (∀ i < l.length, ∀ a,
          (HWrites (kernel (nxOf M c p L.cap) n) S0 mStart (i0 + i) (cfg'.H (i0 + i)) a →
            a ∈ r.1[acc.1.size + i]!.wset ∧ holds V (r.1[acc.1.size + i]!.wcond.getD a (.imm 0))) ∧
          (HReads (kernel (nxOf M c p L.cap) n) S0 mStart (i0 + i) (cfg'.H (i0 + i)) a →
            (a ∈ r.1[acc.1.size + i]!.reads ∧ holds V (r.1[acc.1.size + i]!.rcond.getD a (.imm 0))) ∨
              (a.space, a.alloc) ∈ r.1[acc.1.size + i]!.regions) ∧
          (HWrites (kernel (nxOf M c p L.cap) n) S0 mStart (i0 + i) (cfg'.H (i0 + i)) a ∨
           HReads (kernel (nxOf M c p L.cap) n) S0 mStart (i0 + i) (cfg'.H (i0 + i)) a → InB L a)) ∧
        (∀ i < l.length, GEndOK V r.1[acc.1.size + i]!.endAt r.1[acc.1.size + i]!.th
          (cfg'.S (i0 + i)))
  | [], acc, d, r, d', h => by
    simp only [List.foldlM_nil] at h
    cases h
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl, ?_⟩
    intro V mf _ _ i0 n cth S0 mStart cfg _ _ _ _ _ hmem
    exact ⟨cfg, Star.refl _, fun _ _ => ⟨rfl, rfl⟩, hmem,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | th :: l, acc, d, r, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨acc1, d1, h1, h2⟩ := run_bind_ok h
    obtain ⟨ps, dx, s, hx, hm, rfl⟩ := hf acc th d acc1 d1 h1
    obtain ⟨hsub1, hsem1⟩ := thread_sim (M := M) hc hcap hS hinit hx hm
    obtain ⟨hsub2, hob2, hsz2, hpre2, hsem2⟩ := fold_sim hc hcap hS hinit hf l _ d1 r d' h2
    simp only [Array.size_push] at hsz2 hpre2
    have hpre : ∀ k, k < acc.1.size → r.1[k]! = acc.1[k]! := fun k hk => by
      rw [hpre2 k (by omega)]
      rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k hk, Array.getElem_push_lt]
    have hrs : r.1[acc.1.size]! = s := by
      rw [hpre2 _ (by omega), getElem!_pos _ _ (by simp), Array.getElem_push_eq]
    refine ⟨hsub1.trans hsub2, fun o ho => hob2 o (Array.mem_append_left _ ho),
      by simp only [List.length_cons]; omega, hpre, ?_⟩
    intro V mf hcons hobl i0 n cth S0 mStart cfg hbn hstar hth hS hH0 hmem
    have hcons1 : d1.Cons V m0 mf := Dag.Cons.mono hsub2 hcons
    have hobs : ∀ o ∈ s.obls, holds V o.1 := fun o ho => hobl o (hob2 o (Array.mem_append_right _ ho))
    obtain ⟨k, x', M', W, R, hsteps, hW, hR, hB, hmem', -, hend⟩ :=
      hsem1 V mf hcons1 hobs (cth i0) cfg.m (hth 0 (by simp)) hmem
    have hS0 : cfg.S i0 = ⟨nxOf M c p L.cap (cth i0), 0, #[]⟩ := by simpa using hS 0 (by simp)
    have hH0_i0 : cfg.H i0 = [] := by simpa using hH0 0 (by simp)
    let K := kernel (nxOf M c p L.cap) n
    have hi0 : i0 ∈ K.ids := by simp only [K, kernel, List.mem_range]; simp only [List.length_cons] at hbn; omega
    obtain ⟨H1, hx1, hoth1, hW1, hR1⟩ :=
      steps_to_xstar K hstar hi0 k x' M' W R (by rw [hS0]; exact hsteps)
    let cfg1 : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat := ⟨upd cfg.S i0 x', M', H1⟩
    obtain ⟨cfg', hx2, hframe, hmem'', hfp2, hends⟩ :=
      hsem2 V mf hcons hobl (i0 + 1) n cth S0 mStart cfg1
        (by simp only [List.length_cons] at hbn; omega)
        (hstar.trans hx1)
        (fun i hi => by
          have := hth (i + 1) (by simp; omega)
          simpa [show i0 + (i + 1) = i0 + 1 + i by omega] using this)
        (fun i hi => by
          simp only [cfg1]
          rw [upd_other _ _ (by omega)]
          have := hS (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        (fun i hi => by
          simp only [cfg1, hoth1 (i0 + 1 + i) (by omega)]
          have := hH0 (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        hmem'
    simp only [Array.size_push] at hfp2 hends
    refine ⟨cfg', hx1.trans hx2, ?_, hmem'', ?_, ?_⟩
    · intro j hj
      simp only [List.length_cons] at hj
      obtain ⟨hsf, hhf⟩ := hframe j (by omega)
      refine ⟨?_, ?_⟩
      · rw [hsf]; simp only [cfg1]; rw [upd_other _ _ (by omega)]
      · rw [hhf]; exact hoth1 j (by omega)
    · intro i hi a
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hrs]
        have hHi0 : cfg'.H i0 = H1 i0 := (hframe i0 (by omega)).2
        rw [hHi0]
        have hw' : HWrites K S0 mStart i0 (H1 i0) a → W a := fun hw =>
          (hW1 a hw).elim (fun h0 => (hwrites_nil K S0 mStart i0 a (hH0_i0 ▸ h0)).elim) id
        have hr' : HReads K S0 mStart i0 (H1 i0) a → R a := fun hr =>
          (hR1 a hr).elim (fun h0 => (hreads_nil K S0 mStart i0 a (hH0_i0 ▸ h0)).elim) id
        exact ⟨fun hw => hW a (hw' hw), fun hr => hR a (hr' hr),
          fun h => hB a (h.elim (fun hw => .inl (hw' hw)) (fun hr => .inr (hr' hr)))⟩
      | succ i =>
        have := hfp2 i (by simp at hi; omega) a
        rwa [show acc.1.size + (i + 1) = acc.1.size + 1 + i by omega,
          show i0 + (i + 1) = i0 + 1 + i by omega]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hrs, Nat.add_zero, (hframe i0 (by omega)).1]
        simp only [cfg1, upd_same]
        exact hend
      | succ i =>
        have := hends i (by simp at hi; omega)
        rwa [show acc.1.size + (i + 1) = acc.1.size + 1 + i by omega,
          show i0 + (i + 1) = i0 + 1 + i by omega]

/-- `runInterval` is a fold of `StepF` steps. -/
theorem runInterval_fold {ths : Array STh} {shared : Std.HashMap Loc Arg}
    {obls : Array (Arg × String)} {d d' : Dag} {r : IvAcc}
    (h : (runInterval c L init ths shared obls).run d = .ok (r, d')) :
    ∃ f, StepF c L init f ∧ (ths.toList.foldlM f (#[], shared, obls)).run d = .ok (r, d') := by
  unfold runInterval at h
  refine ⟨_, ?_, h⟩
  intro acc th d r d' h
  obtain ⟨sums, shared, obls⟩ := acc
  obtain ⟨ps, dx, h1, h2⟩ := run_bind_ok h
  obtain ⟨s, d2, h3, h4⟩ := run_bind_ok h2
  cases h4
  exact ⟨ps, dx, s, h1, h3, rfl⟩

/-- An interval: an instrumented run `XStar` with `HistOK` footprints and `GEndOK` stops. -/
theorem interval_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {ths : Array STh} {shared sh1 : Std.HashMap Loc Arg}
    {obls ob1 : Array (Arg × String)} {sums : Array TSum} {d d1 : Dag}
    (h : (runInterval c L init ths shared obls).run d = .ok ((sums, sh1, ob1), d1)) :
    d.Sub d1 ∧ (∀ o ∈ obls, o ∈ ob1) ∧ sums.size = ths.size ∧
    ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V ths[j] (cths j)) →
      MemOK V m0 tg shared.get? Mm →
      let S0 := fun j => (⟨nxOf M c p L.cap (cths j), 0, #[]⟩ : MTh CTh M)
      ∃ cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) ths.size) (XCfg.start S0 Mm) cfg ∧
        (∀ j, ths.size ≤ j → cfg.S j = S0 j) ∧
        MemOK V m0 tg sh1.get? cfg.m ∧
        HistOK V L (kernel (nxOf M c p L.cap) ths.size) S0 Mm sums 0 ths.size cfg.H ∧
        (∀ i < ths.size, GEndOK V sums[i]!.endAt sums[i]!.th (cfg.S i)) := by
  obtain ⟨f, hf, h⟩ := runInterval_fold h
  obtain ⟨hsub, hob, hsz, -, hsem⟩ := fold_sim (M := M) hc hcap hS hinit hf ths.toList _ d _ d1 h
  simp only [Array.length_toList, List.size_toArray, List.length_nil, Nat.zero_add] at hsz hsem
  refine ⟨hsub, hob, hsz, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
  let S0 : Nat → MTh CTh M := fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩
  obtain ⟨cfg, hstar, hframe, hmem', hhist, hend⟩ :=
    hsem V mf hcons hobl 0 ths.size cths S0 Mm (XCfg.start S0 Mm)
      (by simp) (Star.refl _)
      (fun i hi => by simpa using hth i (by simpa using hi))
      (fun _ _ => rfl) (fun _ _ => rfl) hmem
  refine ⟨cfg, hstar, fun j hj => (hframe j (by omega)).1, hmem', ?_, ?_⟩
  · intro i hi a
    simpa using hhist i hi a
  · intro i hi
    simpa using hend i hi

/-! ## Combining sub-rounds and firing SIMD-group collectives -/

private theorem hset_foldl_insert (s : Std.HashSet Loc) (l : Loc) :
    ∀ (xs : List Loc) (acc : Std.HashSet Loc),
      (l ∈ acc ∨ l ∈ xs) → l ∈ xs.foldl (·.insert ·) acc
  | [], acc, h => h.elim id (fun hm => by simp at hm)
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply hset_foldl_insert s l xs (acc.insert x)
    rcases h with ha | hm
    · exact .inl (Std.HashSet.mem_insert.mpr (.inr ha))
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true l)))
      · exact .inr hm'

private theorem hset_fold_mem (s1 s2 : Std.HashSet Loc) (l : Loc) :
    (l ∈ s1 ∨ l ∈ s2) → l ∈ s2.fold (·.insert ·) s1 := by
  intro h
  rw [Std.HashSet.fold_eq_foldl_toList]
  exact hset_foldl_insert s1 l s2.toList s1 (h.imp id Std.HashSet.mem_toList.mpr)

theorem mergeCondMap_ok {src : Std.HashMap Loc Arg} :
    ∀ (ls : List Loc) (wc0 wc : Std.HashMap Loc Arg) (d d' : Dag),
    (mergeCondMap ls src wc0).run d = .ok (wc, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ a,
      (holds V (wc0.getD a (.imm 0)) ∨ (a ∈ ls ∧ holds V (src.getD a (.imm 0)))) →
      holds V (wc.getD a (.imm 0))
  | [], wc0, wc, d, d', h => by
    simp only [mergeCondMap, List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ ha => ha.elim id (fun ⟨hm, _⟩ => by simp at hm)⟩
  | l :: ls, wc0, wc, d, d', h => by
    simp only [mergeCondMap, List.foldlM_cons] at h
    obtain ⟨wc1, d1, h1, h2⟩ := run_bind_ok h
    have hstep : d.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ a,
        (holds V (wc0.getD a (.imm 0)) ∨ (a = l ∧ holds V (src.getD a (.imm 0)))) →
        holds V (wc1.getD a (.imm 0)) := by
      cases hget : wc0.get? l with
      | none =>
        rw [hget] at h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
        refine ⟨Dag.Sub.refl _, fun V mf _ a ha => ?_⟩
        by_cases hal : a = l
        · subst hal
          rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget] at ha
          rw [getD_of_get? (v := src.getD a (.imm 0)) (by simp)]
          rcases ha with h0 | ⟨-, hg⟩
          · exact (not_holds_imm0 V h0).elim
          · exact hg
        · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
              Std.HashMap.get?_insert, show (l == a) = false by
                simp only [beq_eq_false_iff_ne]; exact fun e => hal e.symm]
          rcases ha with h0 | ⟨he, _⟩
          · simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using h0
          · exact (hal he).elim
      | some g0 =>
        rw [hget] at h1
        dsimp only at h1
        split at h1
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
          refine ⟨Dag.Sub.refl _, fun V mf _ a ha => ?_⟩
          by_cases hal : a = l
          · subst hal
            rw [getD_of_get? (v := .imm 1) (by simp)]
            simp [holds, Arg.val]
          · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                Std.HashMap.get?_insert, show (l == a) = false by
                  simp only [beq_eq_false_iff_ne]; exact fun e => hal e.symm]
            rcases ha with h0 | ⟨he, _⟩
            · simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using h0
            · exact (hal he).elim
        · split at h1
          · rename_i hg0
            obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
            refine ⟨Dag.Sub.refl _, fun V mf _ a ha => ?_⟩
            rcases ha with h0 | ⟨rfl, hg⟩
            · exact h0
            · have : src.getD a (.imm 0) = .imm 0 := by simpa using hg0
              rw [this] at hg; exact (not_holds_imm0 V hg).elim
          · split at h1
            · rename_i hg00
              obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
              refine ⟨Dag.Sub.refl _, fun V mf _ a ha => ?_⟩
              by_cases hal : a = l
              · subst hal
                rw [getD_of_get? (v := src.getD a (.imm 0)) (by simp)]
                rcases ha with h0 | ⟨-, hg⟩
                · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget] at h0
                  have : g0 = .imm 0 := by simpa using hg00
                  rw [this] at h0; exact (not_holds_imm0 V h0).elim
                · exact hg
              · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                    Std.HashMap.get?_insert, show (l == a) = false by
                      simp only [beq_eq_false_iff_ne]; exact fun e => hal e.symm]
                rcases ha with h0 | ⟨he, _⟩
                · simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using h0
                · exact (hal he).elim
            · obtain ⟨u, du, hu, hp⟩ := run_bind_ok h1
              obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
              obtain ⟨su, vu⟩ := or1_val (DM.dm_ok hu)
              refine ⟨su, fun V mf hc a ha => ?_⟩
              by_cases hal : a = l
              · subst hal
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget] at ha
                rw [getD_of_get? (v := u) (by simp), vu V m0 mf hc]
                rcases ha with h0 | ⟨-, hg⟩
                · exact .inl h0
                · exact .inr hg
              · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                    Std.HashMap.get?_insert, show (l == a) = false by
                      simp only [beq_eq_false_iff_ne]; exact fun e => hal e.symm]
                rcases ha with h0 | ⟨he, _⟩
                · simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using h0
                · exact (hal he).elim
    obtain ⟨s2, v2⟩ := mergeCondMap_ok (src := src) ls wc1 wc d1 d' h2
    refine ⟨hstep.1.trans s2, fun V mf hc a ha => v2 V mf hc a ?_⟩
    rcases ha with h0 | ⟨hm, hg⟩
    · exact .inl (hstep.2 V mf (hc.mono s2) a (.inl h0))
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact .inl (hstep.2 V mf (hc.mono s2) a (.inr ⟨rfl, hg⟩))
      · exact .inr ⟨hm', hg⟩

theorem fp_addM_ok {fp fp' : Fp} {sums : Array TSum} {d d' : Dag}
    (h : (fp.addM sums).run d = .ok (fp', d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
      FpSub V fp fp' ∧
      (∀ i < sums.size, ∀ a,
        ((a ∈ sums[i]!.reads ∧ holds V (sums[i]!.rcond.getD a (.imm 0))) ∨
          (a.space, a.alloc) ∈ sums[i]!.regions) → FpR V fp' a) ∧
      (∀ i < sums.size, ∀ a,
        a ∈ sums[i]!.wset ∧ holds V (sums[i]!.wcond.getD a (.imm 0)) → FpW V fp' a) := by
  have hlist : ∀ (l : List TSum) (fp0 fp1 : Fp) (da db : Dag),
      (l.foldlM (m := DM) (fun fp s => do
        let wcond ← mergeCondMap s.wset.toList s.wcond fp.wcond
        let rcond ← mergeCondMap s.reads.toList s.rcond fp.rcond
        pure ({ reads := s.reads.fold (fun r l => r.insert l) fp.reads
                writes := s.wset.fold (fun w l => w.insert l) fp.writes
                wcond, rcond
                regions := fp.regions ++ s.regions } : Fp)) fp0).run da = .ok (fp1, db) →
      da.Sub db ∧ ∀ V mf, db.Cons V m0 mf →
        FpSub V fp0 fp1 ∧
        (∀ s ∈ l, ∀ a, ((a ∈ s.reads ∧ holds V (s.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ s.regions) → FpR V fp1 a) ∧
        (∀ s ∈ l, ∀ a, a ∈ s.wset ∧ holds V (s.wcond.getD a (.imm 0)) → FpW V fp1 a) := by
    intro l
    induction l with
    | nil =>
      intro fp0 fp1 da db h0
      simp only [List.foldlM_nil] at h0; obtain ⟨rfl, rfl⟩ := DM.pure_ok h0
      exact ⟨Dag.Sub.refl _, fun V _ _ => ⟨FpSub.refl V _, fun _ hm => by simp at hm, fun _ hm => by simp at hm⟩⟩
    | cons s l ih =>
      intro fp0 fp1 da db h0
      simp only [List.foldlM_cons] at h0
      obtain ⟨fpm, dm, h1, h2⟩ := run_bind_ok h0
      obtain ⟨wc, d1, hwc, h1'⟩ := run_bind_ok h1
      obtain ⟨rc, d2, hrc, hp⟩ := run_bind_ok h1'
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      obtain ⟨swc, vwc⟩ := mergeCondMap_ok (m0 := m0) (src := s.wcond) s.wset.toList fp0.wcond wc da d1 hwc
      obtain ⟨src, vrc⟩ := mergeCondMap_ok (m0 := m0) (src := s.rcond) s.reads.toList fp0.rcond rc d1 dm hrc
      obtain ⟨s2, v2⟩ := ih _ fp1 dm db h2
      refine ⟨swc.trans (src.trans s2), fun V mf hc => ?_⟩
      obtain ⟨hsub2, hr2, hw2⟩ := v2 V mf hc
      let fpM : Fp := { reads := s.reads.fold (fun r l => r.insert l) fp0.reads, writes := s.wset.fold (fun w l => w.insert l) fp0.writes, wcond := wc, rcond := rc, regions := fp0.regions ++ s.regions }
      have hsub1 : FpSub V fp0 fpM := by
        refine ⟨fun a ha => ?_, fun a ⟨ha, hg⟩ => ?_⟩
        · rcases ha with ⟨hr, hrg⟩ | hreg
          · exact .inl ⟨hset_fold_mem fp0.reads s.reads a (.inl hr), vrc V mf (hc.mono s2) a (.inl hrg)⟩
          · exact .inr (Array.mem_append.mpr (.inl hreg))
        · exact ⟨hset_fold_mem fp0.writes s.wset a (.inl ha), vwc V mf (hc.mono (src.trans s2)) a (.inl hg)⟩
      refine ⟨hsub1.trans hsub2, fun s' hs' a ha => ?_, fun s' hs' a ⟨ha, hg⟩ => ?_⟩
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · apply hsub2.1
          rcases ha with ⟨hr, hrg⟩ | hreg
          · exact .inl ⟨hset_fold_mem fp0.reads s'.reads a (.inr hr),
              vrc V mf (hc.mono s2) a (.inr ⟨Std.HashSet.mem_toList.mpr hr, hrg⟩)⟩
          · exact .inr (Array.mem_append.mpr (.inr hreg))
        · exact hr2 s' hs' a ha
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hsub2.2 a ⟨hset_fold_mem fp0.writes s'.wset a (.inr ha),
            vwc V mf (hc.mono (src.trans s2)) a (.inr ⟨Std.HashSet.mem_toList.mpr ha, hg⟩)⟩
        · exact hw2 s' hs' a ⟨ha, hg⟩
  unfold Fp.addM at h
  obtain ⟨s1, v1⟩ := hlist sums.toList fp fp' d d' h
  refine ⟨s1, fun V mf hc => ?_⟩
  obtain ⟨hsub, hrl, hwl⟩ := v1 V mf hc
  refine ⟨hsub, fun i hi a ha => ?_, fun i hi a ha => ?_⟩
  · rw [getElem!_pos sums i hi] at ha
    exact hrl sums[i] (Array.getElem_mem_toList hi) a ha
  · rw [getElem!_pos sums i hi] at ha
    exact hwl sums[i] (Array.getElem_mem_toList hi) a ha

/-- `combineTSum` unions footprints and disjunctively combines write and read guards. -/
theorem combineTSum_ok {prev cur s' : TSum} {d d' : Dag}
    (h : (combineTSum prev cur).run d = .ok (s', d')) :
    d.Sub d' ∧ s'.endAt = cur.endAt ∧ s'.th = cur.th ∧ s'.obls = cur.obls ∧
    (∀ a, a ∈ prev.reads ∨ a ∈ cur.reads → a ∈ s'.reads) ∧
    (∀ a, a ∈ prev.wset ∨ a ∈ cur.wset → a ∈ s'.wset) ∧
    (∀ r, r ∈ prev.regions ∨ r ∈ cur.regions → r ∈ s'.regions) ∧
    ∀ V mf, d'.Cons V m0 mf →
      (∀ a, ((a ∈ prev.wset ∧ holds V (prev.wcond.getD a (.imm 0))) ∨
             (a ∈ cur.wset ∧ holds V (cur.wcond.getD a (.imm 0)))) →
        a ∈ s'.wset ∧ holds V (s'.wcond.getD a (.imm 0))) ∧
      (∀ a, ((a ∈ prev.reads ∧ holds V (prev.rcond.getD a (.imm 0))) ∨
             (a ∈ cur.reads ∧ holds V (cur.rcond.getD a (.imm 0)))) →
        a ∈ s'.reads ∧ holds V (s'.rcond.getD a (.imm 0))) := by
  unfold combineTSum at h
  obtain ⟨wc, d1, hwc, h1⟩ := run_bind_ok h
  obtain ⟨rc, d2, hrc, hp⟩ := run_bind_ok h1
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
  obtain ⟨swc, vwc⟩ := mergeCondMap_ok (m0 := m0) (src := cur.wcond) cur.wset.toList prev.wcond wc d d1 hwc
  obtain ⟨src, vrc⟩ := mergeCondMap_ok (m0 := m0) (src := cur.rcond) cur.reads.toList prev.rcond rc d1 d' hrc
  refine ⟨swc.trans src, rfl, rfl, rfl,
    fun a ha => hset_fold_mem prev.reads cur.reads a ha,
    fun a ha => hset_fold_mem prev.wset cur.wset a ha,
    fun r hr => Array.mem_append.mpr hr,
    fun V mf hc => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · rcases ha with ⟨hpw, hpg⟩ | ⟨hcw, hcg⟩
    · exact ⟨hset_fold_mem prev.wset cur.wset a (.inl hpw), vwc V mf (hc.mono src) a (.inl hpg)⟩
    · exact ⟨hset_fold_mem prev.wset cur.wset a (.inr hcw),
        vwc V mf (hc.mono src) a (.inr ⟨Std.HashSet.mem_toList.mpr hcw, hcg⟩)⟩
  · rcases ha with ⟨hpr, hpg⟩ | ⟨hcr, hcg⟩
    · exact ⟨hset_fold_mem prev.reads cur.reads a (.inl hpr), vrc V mf hc a (.inl hpg)⟩
    · exact ⟨hset_fold_mem prev.reads cur.reads a (.inr hcr),
        vrc V mf hc a (.inr ⟨Std.HashSet.mem_toList.mpr hcr, hcg⟩)⟩

/-- `groupCollSpec` finds the unique collective `(s0, c0)` waiting in a SIMD group, or confirms
none of its lanes wait at a collective. -/
theorem groupCollSpec_ok {sums : Array TSum} {base lim : Nat}
    {spec : Option (Nat × Group.Coll)} {d d' : Dag}
    (h : (groupCollSpec sums base lim).run d = .ok (spec, d')) :
    d' = d ∧
    (match spec with
     | none => ∀ l < lim, ∀ site prio coll args dst pc,
         sums[base + l]!.endAt ≠ .coll site prio coll args dst pc
     | some (s0, c0) =>
         (∃ l0 < lim, ∃ prio args dst pc, sums[base + l0]!.endAt = .coll s0 prio c0 args dst pc) ∧
         (∀ l < lim, sums[base + l]!.endAt = .done ∨
           ∃ prio args dst pc, sums[base + l]!.endAt = .coll s0 prio c0 args dst pc)) := by
  unfold groupCollSpec at h
  obtain ⟨sp, d1, hfold, hrest⟩ := run_bind_ok h
  have hfold_ok : ∀ (ls : List Nat) (sp0 sp1 : Option (Nat × Group.Coll)) (da db : Dag),
      (ls.foldlM (m := DM) (fun spec l =>
        match sums[base + l]!.endAt with
        | .coll site _ coll _ _ _ =>
          match spec with
          | none => pure (some (site, coll))
          | some (s0, c0) =>
            if site == s0 && coll == c0 then pure (some (s0, c0))
            else throw "lanes of a SIMD group wait at different collectives"
        | _ => pure spec) sp0).run da = .ok (sp1, db) →
      db = da ∧
      (sp1 = none → sp0 = none ∧ ∀ l ∈ ls, ∀ site prio coll args dst pc,
        sums[base + l]!.endAt ≠ .coll site prio coll args dst pc) ∧
      (∀ s0 c0, sp1 = some (s0, c0) →
        sp0 = some (s0, c0) ∨ ∃ l0 ∈ ls, ∃ prio args dst pc,
          sums[base + l0]!.endAt = .coll s0 prio c0 args dst pc) := by
    intro ls
    induction ls with
    | nil =>
      intro sp0 sp1 da db hf
      simp only [List.foldlM_nil] at hf
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hf
      exact ⟨rfl, fun h0 => ⟨h0, fun _ hm => by simp at hm⟩, fun _ _ hs => .inl hs⟩
    | cons l ls ih =>
      intro sp0 sp1 da db hf
      simp only [List.foldlM_cons] at hf
      obtain ⟨sp', d', h1, h2⟩ := run_bind_ok hf
      obtain ⟨hd2, hn2, hs2⟩ := ih sp' sp1 d' db h2
      cases he : sums[base + l]!.endAt with
      | done | barrier _ _ _ | fault _ | join _ _ _ =>
        rw [he] at h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
        refine ⟨hd2, fun h0 => ?_, fun s0 c0 hs => ?_⟩
        · obtain ⟨hsp0, hall⟩ := hn2 h0
          refine ⟨hsp0, fun l' hl' site prio coll args dst pc hce => ?_⟩
          rcases List.mem_cons.mp hl' with rfl | hl'
          · rw [he] at hce; cases hce
          · exact hall l' hl' site prio coll args dst pc hce
        · rcases hs2 s0 c0 hs with h | ⟨l0, hl0, hex⟩
          · exact .inl h
          · exact .inr ⟨l0, List.mem_cons_of_mem _ hl0, hex⟩
      | coll site prio coll args dst pc =>
        rw [he] at h1
        cases sp0 with
        | none =>
          obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
          refine ⟨hd2, fun h0 => ?_, fun s0 c0 hs => ?_⟩
          · obtain ⟨hc, _⟩ := hn2 h0; cases hc
          · rcases hs2 s0 c0 hs with h | ⟨l0, hl0, hex⟩
            · cases h; exact .inr ⟨l, List.mem_cons_self, prio, args, dst, pc, he⟩
            · exact .inr ⟨l0, List.mem_cons_of_mem _ hl0, hex⟩
        | some p0 =>
          obtain ⟨s0', c0'⟩ := p0
          dsimp only at h1
          split at h1
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok h1
            refine ⟨hd2, fun h0 => ?_, fun s0 c0 hs => ?_⟩
            · obtain ⟨hc, _⟩ := hn2 h0; cases hc
            · rcases hs2 s0 c0 hs with h | ⟨l0, hl0, hex⟩
              · exact .inl h
              · exact .inr ⟨l0, List.mem_cons_of_mem _ hl0, hex⟩
          · exact (DM.throw_ok h1).elim
  obtain ⟨rfl, hnone, hsome⟩ := hfold_ok (List.range lim) none sp d d1 hfold
  cases sp with
  | none =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hrest
    refine ⟨rfl, fun l hl => (hnone rfl).2 l (List.mem_range.mpr hl)⟩
  | some p0 =>
    obtain ⟨s0, c0⟩ := p0
    dsimp only at hrest
    split at hrest
    · rename_i hok
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hrest
      refine ⟨rfl, ?_, ?_⟩
      · rcases hsome s0 c0 rfl with hc | ⟨l0, hl0, hex⟩
        · cases hc
        · exact ⟨l0, List.mem_range.mp hl0, hex⟩
      · intro l hl
        have hokl := List.all_eq_true.mp hok l (List.mem_range.mpr hl)
        cases he : sums[base + l]!.endAt with
        | done => exact .inl rfl
        | coll site prio coll args dst pc =>
          rw [he] at hokl
          simp only [Bool.and_eq_true, beq_iff_eq] at hokl
          obtain ⟨rfl, rfl⟩ := hokl
          exact .inr ⟨prio, args, dst, pc, rfl⟩
        | barrier _ _ _ => rw [he] at hokl; cases hokl
        | fault _ => rw [he] at hokl; cases hokl
        | join _ _ _ => rw [he] at hokl; cases hokl
    · exact (DM.throw_ok hrest).elim

/-- Folding `Group.slots`'s step over a list with distinct lane indices (`j % SIMD`). -/
private theorem slots_foldl_spec :
    ∀ (cs : List (Nat × CA)) (arr : Array (Option (Array Val))),
    (cs.map (fun p => p.1 % SIMD)).Nodup →
    (cs.foldl (fun a (j, _, v) => a.set! (j % SIMD) (some v)) arr).size = arr.size ∧
    ∀ l < arr.size,
      (∀ j c v, (j, (c, v)) ∈ cs → j % SIMD = l →
        (cs.foldl (fun a (j, _, v) => a.set! (j % SIMD) (some v)) arr)[l]! = some v) ∧
      ((∀ p ∈ cs, p.1 % SIMD ≠ l) →
        (cs.foldl (fun a (j, _, v) => a.set! (j % SIMD) (some v)) arr)[l]! = arr[l]!)
  | [], arr, _ => ⟨rfl, fun _ _ => ⟨fun _ _ _ hm => by simp at hm, fun _ => rfl⟩⟩
  | (j0, (c0, v0)) :: rest, arr, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hni, hnd'⟩ := hnd
    obtain ⟨hsz, hspec⟩ := slots_foldl_spec rest (arr.set! (j0 % SIMD) (some v0)) hnd'
    simp only [List.foldl_cons]
    refine ⟨hsz.trans (Sem.Group.size_set! _ _ _), fun l hl => ?_⟩
    have hl' : l < (arr.set! (j0 % SIMD) (some v0)).size := by rw [Sem.Group.size_set!]; exact hl
    obtain ⟨hin, hout⟩ := hspec l hl'
    refine ⟨fun j c v hm hmod => ?_, fun hne => ?_⟩
    · rcases List.mem_cons.mp hm with h0 | hm'
      · cases h0
        have hnot : ∀ p ∈ rest, p.1 % SIMD ≠ l := fun p hp he =>
          hni (List.mem_map.mpr ⟨p, hp, he.trans hmod.symm⟩)
        rw [hout hnot, Sem.Group.getElem!_set!, hmod]
        simp [hl]
      · exact hin j c v hm' hmod
    · have hne0 : j0 % SIMD ≠ l := hne (j0, (c0, v0)) List.mem_cons_self
      have hner : ∀ p ∈ rest, p.1 % SIMD ≠ l := fun p hp => hne p (List.mem_cons_of_mem _ hp)
      rw [hout hner, Sem.Group.getElem!_set!]
      simp [hne0]

/-- A collective step (`fireH`) only adds `.coll` events, so it preserves `HistOK`. -/
theorem fireH_histOK {σ T C R : Type} {V : Nat → PBV} {L : Launch}
    {K : Kernel σ Loc UInt8 Nat T C R Nat} {S0 : Nat → σ} {m0 : Loc → UInt8}
    {sums : Array TSum} {n : Nat} {x : XCfg σ Loc UInt8 T C Nat}
    (hids : K.ids = List.range n)
    (hstar : XStar K (XCfg.start S0 m0) x)
    (hH : HistOK V L K S0 m0 sums 0 n x.H) (g : Nat) (t : T) :
    HistOK V L K S0 m0 sums 0 n (fireH K x.S x.H g t) := by
  have hWf := (xstar_inv K S0 m0 hstar).1
  intro i hi a
  cases hp : part K x.S g i with
  | none => rw [fireH_of_none K hp]; exact hH i hi a
  | some cj =>
    rw [fireH_of_some K hp]
    obtain ⟨hiK, _, t', k', hst⟩ := part_eq_some K hp
    obtain ⟨⟨mi', hrep⟩, _⟩ := hWf i hiK
    have hnw : HWrites K S0 m0 i (.coll (t, part K x.S g) :: x.H i) a →
        HWrites K S0 m0 i (x.H i) a := by
      rintro ⟨q, e, p, s, mi, v, nx, hq, hrp, hwr⟩
      rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
      · rw [hrep] at hrp; cases hrp; rw [hst] at hwr; cases hwr
      · exact ⟨q', e, p, s, mi, v, nx, hq', hrp, hwr⟩
    have hnr : HReads K S0 m0 i (.coll (t, part K x.S g) :: x.H i) a →
        HReads K S0 m0 i (x.H i) a := by
      rintro ⟨q, e, p, s, mi, kk, hq, hrp, hrd⟩
      rcases cons_eq_append_cons hq with ⟨_, _, rfl⟩ | ⟨q', _, hq'⟩
      · rw [hrep] at hrp; cases hrp; rw [hst] at hrd; cases hrd
      · exact ⟨q', e, p, s, mi, kk, hq', hrp, hrd⟩
    exact ⟨fun hw => (hH i hi a).1 (hnw hw), fun hr => (hH i hi a).2.1 (hnr hr),
      fun h => (hH i hi a).2.2 (h.imp hnw hnr)⟩

/-- Helper: folding `resumed` in `fireCollGroup` collects exactly the waiting lanes of group `g`. -/
private theorem resumed_foldl_spec (sums : Array TSum) (outs : Array SV) (base : Nat) :
    ∀ (ls : List Nat) (acc : Array (Nat × STh)),
    ls.Pairwise (· < ·) → (∀ p ∈ acc, p.1 < base ∨ ∀ l ∈ ls, p.1 ≠ base + l) →
    (acc.toList.map (·.1)).Nodup →
    let res := ls.foldl (fun (acc : Array (Nat × STh)) l =>
      let j := base + l
      match sums[j]!.endAt with
      | .coll _ _ _ _ dst _ =>
        let th := sums[j]!.th
        let th' := match dst with
          | some r => { th with regs := th.regs.setIfInBounds r outs[l]! }
          | none => th
        acc.push (j, th')
      | _ => acc) acc
    (res.toList.map (·.1)).Nodup ∧
    (∀ p, p ∈ res ↔ p ∈ acc ∨
      ∃ l ∈ ls, ∃ site prio coll args dst pc,
        sums[base + l]!.endAt = .coll site prio coll args dst pc ∧
        p.1 = base + l ∧
        p.2 = match dst with
          | some r => { sums[base + l]!.th with regs := sums[base + l]!.th.regs.setIfInBounds r outs[l]! }
          | none => sums[base + l]!.th)
  | [], acc, _, _, hnd => ⟨hnd, fun p => by simp⟩
  | l :: ls, acc, hpw, hdisj, hnd => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hlt, hpw'⟩ := hpw
    simp only [List.foldl_cons]
    cases he : sums[base + l]!.endAt with
    | done | barrier _ _ _ | fault _ | join _ _ _ =>
      obtain ⟨hnd', hmem'⟩ := resumed_foldl_spec sums outs base ls acc hpw'
        (fun p hp => (hdisj p hp).imp id (fun h l' hl' => h l' (List.mem_cons_of_mem _ hl'))) hnd
      refine ⟨hnd', fun p => ?_⟩
      rw [hmem']
      constructor
      · rintro (ha | ⟨l', hl', rest⟩)
        · exact .inl ha
        · exact .inr ⟨l', List.mem_cons_of_mem _ hl', rest⟩
      · rintro (ha | ⟨l', hl', site, prio, coll, args, dst, pc, he', rest⟩)
        · exact .inl ha
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · rw [he] at he'; cases he'
          · exact .inr ⟨l', hl'', site, prio, coll, args, dst, pc, he', rest⟩
    | coll site prio coll args dst pc =>
      let th' := match dst with
        | some r => { sums[base + l]!.th with regs := sums[base + l]!.th.regs.setIfInBounds r outs[l]! }
        | none => sums[base + l]!.th
      have hnot_in : base + l ∉ acc.toList.map (·.1) := by
        intro hm
        obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hm
        rcases hdisj p (Array.mem_toList_iff.mp hp) with hlt0 | hne
        · omega
        · exact hne l List.mem_cons_self hp1
      have hnd1 : ((acc.push (base + l, th')).toList.map (·.1)).Nodup := by
        rw [Array.toList_push, List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun e => hnot_in (e ▸ hx)⟩
      have hdisj1 : ∀ p ∈ acc.push (base + l, th'), p.1 < base ∨ ∀ l' ∈ ls, p.1 ≠ base + l' := by
        intro p hp
        rcases Array.mem_push.mp hp with ha | rfl
        · exact (hdisj p ha).imp id (fun h l' hl' => h l' (List.mem_cons_of_mem _ hl'))
        · exact .inr fun l' hl' => by have := hlt l' hl'; omega
      obtain ⟨hnd', hmem'⟩ := resumed_foldl_spec sums outs base ls (acc.push (base + l, th')) hpw' hdisj1 hnd1
      refine ⟨hnd', fun p => ?_⟩
      rw [hmem']
      constructor
      · rintro (ha | ⟨l', hl', rest⟩)
        · rcases Array.mem_push.mp ha with ha' | rfl
          · exact .inl ha'
          · exact .inr ⟨l, List.mem_cons_self, site, prio, coll, args, dst, pc, he, rfl, rfl⟩
        · exact .inr ⟨l', List.mem_cons_of_mem _ hl', rest⟩
      · rintro (ha | ⟨l', hl', site', prio', coll', args', dst', pc', he', hp1, hp2⟩)
        · exact .inl (Array.mem_push.mpr (.inl ha))
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · rw [he] at he'; cases he'
            have hp_eq : p = (base + l', th') := Prod.ext hp1 hp2
            exact .inl (hp_eq ▸ Array.mem_push_self)
          · exact .inr ⟨l', hl'', site', prio', coll', args', dst', pc', he', hp1, hp2⟩

/-- **Firing one SIMD group's collective (`fireCollGroup`)** is zero or one `XStep.coll` step. -/
theorem fireCollGroup_ok {sums : Array TSum} {g : Nat} {obls obls' : Array (Arg × String)}
    {resumed : Array (Nat × STh)} {d d' : Dag}
    (h : (fireCollGroup sums g obls).run d = .ok ((resumed, obls'), d')) :
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    (resumed.toList.map (·.1)).Nodup ∧
    (∀ q ∈ resumed, q.1 < sums.size ∧ q.1 / SIMD = g) ∧
    (∀ j < sums.size, j / SIMD = g →
      ((∃ q ∈ resumed, q.1 = j) ↔
        ∃ site prio coll args dst pc, sums[j]!.endAt = .coll site prio coll args dst pc)) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
    ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
      (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
      XStar (kernel (nxOf M c p L.cap) sums.size) (XCfg.start S0 mStart) cfg →
      HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg.H →
      (∀ j < sums.size, j / SIMD = g → GEndOK V sums[j]!.endAt sums[j]!.th (cfg.S j)) →
      ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) sums.size) cfg cfg' ∧
        cfg'.m = cfg.m ∧
        HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg'.H ∧
        (∀ j, j / SIMD ≠ g → cfg'.S j = cfg.S j) ∧
        (∀ q ∈ resumed, ∃ cth, GThOK V q.2 cth ∧ cfg'.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩) ∧
        (∀ j < sums.size, j / SIMD = g → (∀ q ∈ resumed, q.1 ≠ j) → cfg'.S j = cfg.S j) := by
  unfold fireCollGroup at h
  obtain ⟨spec, d1, hsp, hrest⟩ := run_bind_ok h
  obtain ⟨rfl, hspec⟩ := groupCollSpec_ok hsp
  let base := g * SIMD
  let lim := min SIMD (sums.size - base)
  cases spec with
  | none =>
    obtain ⟨heq, rfl⟩ := DM.pure_ok hrest
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨Dag.Sub.refl _, fun _ ho => ho, by simp, fun _ hp => by simp at hp, ?_, ?_⟩
    · intro j hj hg
      have hl : j - base < lim := by
        simp only [lim, base, SIMD] at hg ⊢; omega
      have hbl : base + (j - base) = j := by simp only [base, SIMD] at hg ⊢; omega
      constructor
      · rintro ⟨_, hp, _⟩; simp at hp
      · rintro ⟨site, prio, coll, args, dst, pc, he⟩
        exact (hspec (j - base) hl site prio coll args dst pc
          (by rwa [show g * SIMD + (j - base) = j from hbl])).elim
    · intro V mf _ _ S0 mStart cfg _ hH _
      exact ⟨cfg, Star.refl _, rfl, hH, fun _ _ => rfl, fun _ hp => by simp at hp, fun _ _ _ _ => rfl⟩
  | some sc =>
    obtain ⟨s0, c0⟩ := sc
    obtain ⟨hex_l0, hall_l⟩ := hspec
    obtain ⟨⟨outs, ob1⟩, d2, hsm, hpure⟩ := run_bind_ok hrest
    obtain ⟨heq, rfl⟩ := DM.pure_ok hpure
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hcomb := runSM_ok hsm
    obtain ⟨hsle, houtsSz, hsym⟩ := symCombine_ok hcomb
    have hres := resumed_foldl_spec sums outs base (List.range lim) #[] List.pairwise_lt_range
      (fun _ hp => by simp at hp) (by simp)
    obtain ⟨hnd, hrmem⟩ := hres
    have hmem_iff : ∀ q, q ∈ (List.range lim).foldl (fun (acc : Array (Nat × STh)) l =>
        let j := base + l
        match sums[j]!.endAt with
        | .coll _ _ _ _ dst _ =>
          let th := sums[j]!.th
          let th' := match dst with
            | some r => { th with regs := th.regs.setIfInBounds r outs[l]! }
            | none => th
          acc.push (j, th')
        | _ => acc) #[] ↔
        ∃ l < lim, ∃ site prio coll args dst pc,
          sums[base + l]!.endAt = .coll site prio coll args dst pc ∧
          q.1 = base + l ∧
          q.2 = match dst with
            | some r => { sums[base + l]!.th with regs := sums[base + l]!.th.regs.setIfInBounds r outs[l]! }
            | none => sums[base + l]!.th := by
      intro q
      rw [hrmem q]
      simp only [Array.not_mem_empty, false_or, List.mem_range]
    refine ⟨hsle.1, hsle.2, hnd, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨l, hl, _, _, _, _, _, _, _, hq1, _⟩ := (hmem_iff q).mp hq
      have hl_lt : l < SIMD := Nat.lt_of_lt_of_le hl (Nat.min_le_left _ _)
      have hbl_lt : base + l < sums.size := by simp only [lim, base] at hl ⊢; omega
      exact ⟨by omega, by rw [hq1]; simp only [base, SIMD] at hl_lt ⊢; omega⟩
    · intro j hj hg
      have hl : j - base < lim := by simp only [lim, base, SIMD] at hg ⊢; omega
      have hbl : base + (j - base) = j := by simp only [base, SIMD] at hg ⊢; omega
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨l, _, site, prio, coll, args, dst, pc, he, hq1, _⟩ := (hmem_iff q).mp hq
        exact ⟨site, prio, coll, args, dst, pc, hq1 ▸ he⟩
      · rintro ⟨site, prio, coll, args, dst, pc, he⟩
        let th' := match dst with
          | some r => { sums[j]!.th with regs := sums[j]!.th.regs.setIfInBounds r outs[j - base]! }
          | none => sums[j]!.th
        refine ⟨(j, th'), (hmem_iff (j, th')).mpr
          ⟨j - base, hl, site, prio, coll, args, dst, pc, by rwa [hbl], hbl.symm, by simp [th', hbl]⟩, rfl⟩
    · intro V mf hc hobl S0 mStart cfg hstar hH hend
      let K := kernel (nxOf M c p L.cap) sums.size
      -- build `XStep.coll`
      obtain ⟨l0, hl0, prio0, args0, dst0, pc0, he0⟩ := hex_l0
      have hl0_32 : l0 < SIMD := Nat.lt_of_lt_of_le hl0 (Nat.min_le_left _ _)
      have hj0_lt : base + l0 < sums.size := by simp only [lim, base] at hl0 ⊢; omega
      have hj0_g : (base + l0) / SIMD = g := by simp only [base, SIMD] at hl0_32 ⊢; omega
      have hge0 := hend (base + l0) hj0_lt hj0_g
      rw [he0] at hge0
      obtain ⟨th0', argsC0, k0, hx0, -, -, -⟩ := hge0
      have hex : ∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (cfg.S j) = .coll s0 c k :=
        ⟨base + l0, List.mem_range.mpr hj0_lt, hj0_g, (c0, argsC0),
          fun o => ⟨nxOf M c p L.cap (k0 th0' o), 0, #[]⟩, by rw [hx0]; rfl⟩
      have hall : ∀ j ∈ K.ids, K.gid j = g →
          K.step (cfg.S j) = .halt ∨ ∃ c k, K.step (cfg.S j) = .coll s0 c k := by
        intro j hj hg
        have hj' : j < sums.size := List.mem_range.mp hj
        have hg' : j / SIMD = g := hg
        have hl : j - base < lim := by simp only [lim, base, SIMD] at hg' ⊢; omega
        have hbl : base + (j - base) = j := by simp only [base, SIMD] at hg' ⊢; omega
        have hge := hend j hj' hg'
        rcases hall_l (j - base) hl with hd | ⟨prio, args, dst, pc, hc'⟩
        · rw [hbl] at hd; rw [hd] at hge
          obtain ⟨th', hx⟩ := hge
          exact .inl (by rw [hx]; rfl)
        · rw [hbl] at hc'; rw [hc'] at hge
          obtain ⟨th', argsC, k, hx, -, -, -⟩ := hge
          exact .inr ⟨(c0, argsC), fun o => ⟨nxOf M c p L.cap (k th' o), 0, #[]⟩, by rw [hx]; rfl⟩
      have hstep : XStep K cfg ⟨fire K cfg.S g s0, cfg.m, fireH K cfg.S cfg.H g s0⟩ :=
        XStep.coll hex hall
      -- connect `contribs K (part K cfg.S g)` and `act`
      let cs := contribs K (part K cfg.S g)
      let act : Array (Option (Array SV)) :=
        (Array.range SIMD).map fun l =>
          if l < lim then
            match sums[base + l]!.endAt with
            | .coll _ _ _ args _ _ => some args
            | _ => none
          else none
      have hcs_mem : ∀ j ca, (j, ca) ∈ cs ↔
          j < sums.size ∧ j / SIMD = g ∧ part K cfg.S g j = some ca := by
        intro j ca
        simp only [cs, contribs, List.mem_filterMap]
        rw [show K.ids = List.range sums.size from rfl]
        constructor
        · rintro ⟨j', hj', hmap⟩
          rw [List.mem_range] at hj'
          cases hp : part K cfg.S g j' with
          | none => rw [hp] at hmap; cases hmap
          | some ca' =>
            rw [hp] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            obtain ⟨rfl, rfl⟩ := hmap
            exact ⟨hj', (part_eq_some K hp).2.1, hp⟩
        · rintro ⟨hj, hg, hp⟩
          exact ⟨j, List.mem_range.mpr hj, by rw [hp]; rfl⟩
      have hcs_nd : (cs.map (fun q => q.1 % SIMD)).Nodup := by
        have hnodup_j : (cs.map (·.1)).Nodup := by
          have hsub : List.Sublist (cs.map (·.1)) (List.range sums.size) := by
            have : ∀ (l : List Nat),
                List.Sublist ((l.filterMap fun j => (part K cfg.S g j).map (fun c => (j, c))).map (·.1)) l := by
              intro l
              induction l with
              | nil => simp
              | cons a l ih =>
                simp only [List.filterMap_cons]
                cases part K cfg.S g a with
                | none => exact List.Sublist.cons a ih
                | some c => simp only [Option.map_some, List.map_cons]; exact List.Sublist.cons_cons a ih
            exact this (List.range sums.size)
          exact List.Nodup.sublist hsub List.nodup_range
        have hdiv_all : ∀ q ∈ cs, q.1 / SIMD = g := fun q hq => ((hcs_mem q.1 q.2).mp hq).2.1
        have haux : ∀ (l : List (Nat × CA)), (l.map (·.1)).Nodup → (∀ q ∈ l, q.1 / SIMD = g) →
            (l.map (fun q => q.1 % SIMD)).Nodup := by
          intro l
          induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons x xs ih =>
            intro hnd' hgd
            rw [List.map_cons, List.nodup_cons] at hnd' ⊢
            refine ⟨fun hm => ?_, ih hnd'.2 (fun q hq => hgd q (List.mem_cons_of_mem _ hq))⟩
            obtain ⟨y, hy, hym⟩ := List.mem_map.mp hm
            have hgx : x.1 / SIMD = g := hgd x List.mem_cons_self
            have hgy : y.1 / SIMD = g := hgd y (List.mem_cons_of_mem _ hy)
            have hxy : y.1 = x.1 := by
              rw [← Nat.div_add_mod y.1 SIMD, ← Nat.div_add_mod x.1 SIMD, hgy, hgx, hym]
            exact hnd'.1 (List.mem_map.mpr ⟨y, hy, hxy⟩)
        exact haux cs hnodup_j hdiv_all
      obtain ⟨hsl_sz, hsl_get⟩ := slots_foldl_spec cs (Array.replicate SIMD none) hcs_nd
      simp only [Array.size_replicate] at hsl_sz hsl_get
      have hactOK : ActOK V act (Sem.Group.slots cs) := by
        refine ⟨by simp [act], hsl_sz, fun l hl => ?_⟩
        have hact_l : act[l]! = if l < lim then
            match sums[base + l]!.endAt with
            | .coll _ _ _ args _ _ => some args
            | _ => none
          else none := by
          rw [getElem!_pos act l (by simp [act, hl])]
          simp [act, hl]
        rw [hact_l]
        by_cases hll : l < lim
        · simp only [hll, ↓reduceIte]
          have hbl_lt : base + l < sums.size := by simp only [lim, base] at hll ⊢; omega
          have hbl_g : (base + l) / SIMD = g := by simp only [base, SIMD] at hl ⊢; omega
          have hbl_m : (base + l) % SIMD = l := by simp only [base, SIMD] at hl ⊢; omega
          have hge := hend (base + l) hbl_lt hbl_g
          rcases hall_l l hll with hd | ⟨prio, args, dst, pc, hc'⟩
          · rw [hd] at hge ⊢
            obtain ⟨th', hx⟩ := hge
            have hnone : ∀ q ∈ cs, q.1 % SIMD ≠ l := by
              intro ⟨j, ca⟩ hq hjm
              obtain ⟨hj, hg, hp⟩ := (hcs_mem j ca).mp hq
              have hjeq : j = base + l := by
                have := Nat.div_add_mod j SIMD
                simp only [base, SIMD] at hg hjm hl ⊢; omega
              subst hjeq
              have := part_none_of_halt K (S := cfg.S) (j := base + l) (g := g) (by rw [hx]; rfl)
              rw [this] at hp; cases hp
            unfold Sem.Group.slots
            rw [(hsl_get l hl).2 hnone, getElem!_pos _ l (by simp [hl]), Array.getElem_replicate]
            trivial
          · rw [hc'] at hge ⊢
            obtain ⟨th', argsC, k, hx, hargs, -, -⟩ := hge
            have hp : part K cfg.S g (base + l) = some (c0, argsC) :=
              part_of_coll K (List.mem_range.mpr hbl_lt) hbl_g (by rw [hx]; rfl)
            have hmem_c : (base + l, (c0, argsC)) ∈ cs := (hcs_mem _ _).mpr ⟨hbl_lt, hbl_g, hp⟩
            unfold Sem.Group.slots
            rw [(hsl_get l hl).1 (base + l) c0 argsC hmem_c hbl_m]
            exact hargs
        · simp only [hll, ↓reduceIte]
          have hnone : ∀ q ∈ cs, q.1 % SIMD ≠ l := by
            intro ⟨j, ca⟩ hq hjm
            obtain ⟨hj, hg, _⟩ := (hcs_mem j ca).mp hq
            have : j = base + l := by
              have := Nat.div_add_mod j SIMD
              simp only [base, SIMD] at hg hjm hl ⊢; omega
            simp only [lim, base] at hll; omega
          unfold Sem.Group.slots
          rw [(hsl_get l hl).2 hnone, getElem!_pos _ l (by simp [hl]), Array.getElem_replicate]
          trivial
      have hhead : (cs.head?.map (·.2.1)).getD default = c0 := by
        have hne : cs ≠ [] := by
          intro hemp
          have hp0 : part K cfg.S g (base + l0) = some (c0, argsC0) :=
            part_of_coll K (List.mem_range.mpr hj0_lt) hj0_g (by rw [hx0]; rfl)
          have hmem0 := (hcs_mem _ _).mpr ⟨hj0_lt, hj0_g, hp0⟩
          rw [hemp] at hmem0; cases hmem0
        cases hcs : cs with
        | nil => exact (hne hcs).elim
        | cons x xs =>
          obtain ⟨j, c', argsC'⟩ := x
          have hmem : (j, (c', argsC')) ∈ cs := by rw [hcs]; exact List.mem_cons_self
          obtain ⟨hj, hg, hp⟩ := (hcs_mem j (c', argsC')).mp hmem
          have hl : j - base < lim := by simp only [lim, base, SIMD] at hg ⊢; omega
          have hbl : base + (j - base) = j := by simp only [base, SIMD] at hg ⊢; omega
          have hge := hend j hj hg
          rcases hall_l (j - base) hl with hd | ⟨prio, args, dst, pc, hc'⟩
          · rw [hbl] at hd; rw [hd] at hge
            obtain ⟨th', hx⟩ := hge
            have := part_none_of_halt K (S := cfg.S) (j := j) (g := g) (by rw [hx]; rfl)
            rw [this] at hp; cases hp
          · rw [hbl] at hc'; rw [hc'] at hge
            obtain ⟨th', argsC, k, hx, -, -, -⟩ := hge
            have hp' : part K cfg.S g j = some (c0, argsC) :=
              part_of_coll K (List.mem_range.mpr hj) hg (by rw [hx]; rfl)
            rw [hp'] at hp; cases hp
            rfl
      obtain ⟨outsC, hcollC, houtsCSz, houtsOK⟩ :=
        hsym ⟨V, m0, mf⟩ ⟨hc, fun o ho => hobl o ho⟩ (Sem.Group.slots cs) hactOK
      have hcombC : Sem.Group.combine cs = .ok outsC := by
        unfold Sem.Group.combine; rw [hhead]; exact hcollC
      refine ⟨⟨fire K cfg.S g s0, cfg.m, fireH K cfg.S cfg.H g s0⟩,
        Star.tail (Star.refl _) hstep, rfl,
        fireH_histOK rfl hstar hH g s0, ?_, ?_, ?_⟩
      · intro j hjg
        have hp : part K cfg.S g j = none := part_none_of_not K (fun h => hjg h.2)
        exact fire_of_none K hp
      · intro q hq
        obtain ⟨l, hl, site, prio, coll, args, dst, pc, he, hq1, hq2⟩ := (hmem_iff q).mp hq
        have hl_32 : l < SIMD := Nat.lt_of_lt_of_le hl (Nat.min_le_left _ _)
        have hbl_lt : base + l < sums.size := by simp only [lim, base] at hl ⊢; omega
        have hbl_g : (base + l) / SIMD = g := by simp only [base, SIMD] at hl_32 ⊢; omega
        have hbl_m : (base + l) % SIMD = l := by simp only [base, SIMD] at hl_32 ⊢; omega
        have hge := hend (base + l) hbl_lt hbl_g
        rcases hall_l l hl with hd | ⟨prio', args', dst', pc', hc'⟩
        · rw [hd] at he; cases he
        · rw [hc'] at he; cases he
          rw [hc'] at hge
          obtain ⟨th', argsC, k, hx, -, -, hcont⟩ := hge
          have hst : K.step (cfg.S (base + l)) = .coll s0 (c0, argsC)
              (fun o => ⟨nxOf M c p L.cap (k th' o), 0, #[]⟩) := by rw [hx]; rfl
          have hfire : fire K cfg.S g s0 (base + l) =
              ⟨nxOf M c p L.cap (k th' (K.comb s0 cs (base + l))), 0, #[]⟩ :=
            fire_of_coll K (List.mem_range.mpr hbl_lt) hbl_g hst
          have hcomb_j : K.comb s0 cs (base + l) = outsC[l]! := by
            show (match Sem.Group.combine cs with | .ok o => o[(base + l) % SIMD]! | .error _ => default) = _
            rw [hcombC, hbl_m]
          rw [hcomb_j] at hfire
          have hon : (act[l]!).isSome = true := by
            rw [getElem!_pos act l (by simp [act, hl_32])]
            simp only [act, Array.getElem_map, Array.getElem_range, hl, ↓reduceIte]
            rw [hc']; rfl
          have hsv_out : SVOK V outs[l]! outsC[l]!.val := by
            rcases houtsOK l hl_32 hon with hsync | ⟨_, _, hsv⟩
            · have heq_o := symCombine_sync hsync hcomb
              rw [heq_o, getElem!_pos _ l (by simp [hl_32]), Array.getElem_replicate]
              trivial
            · exact hsv
          refine ⟨k th' outsC[l]!, ?_, by rw [hq1]; exact hfire⟩
          rw [hq2]
          cases dst with
          | none => exact hcont outsC[l]!
          | some r => exact hcont outsC[l]! outs[l]! hsv_out
      · intro j hj hg hnot
        have hl : j - base < lim := by simp only [lim, base, SIMD] at hg ⊢; omega
        have hbl : base + (j - base) = j := by simp only [base, SIMD] at hg ⊢; omega
        have hge := hend j hj hg
        rcases hall_l (j - base) hl with hd | ⟨prio, args, dst, pc, hc'⟩
        · rw [hbl] at hd; rw [hd] at hge
          obtain ⟨th', hx⟩ := hge
          exact fire_of_none K (part_none_of_halt K (by rw [hx]; rfl))
        · exfalso
          rw [hbl] at hc'
          let th' := match dst with
            | some r => { sums[j]!.th with regs := sums[j]!.th.regs.setIfInBounds r outs[j - base]! }
            | none => sums[j]!.th
          have hm := (hmem_iff (j, th')).mpr
            ⟨j - base, hl, s0, prio, c0, args, dst, pc, by rwa [hbl], hbl.symm, by simp [th', hbl]⟩
          exact hnot (j, th') hm rfl

/-- **Firing all SIMD groups (`fireCollGroups`)**. -/
theorem fireCollGroups_ok {sums : Array TSum} {obls obls' : Array (Arg × String)}
    {active : Array (Nat × STh)} {d d' : Dag}
    (h : (fireCollGroups sums obls).run d = .ok ((active, obls'), d')) :
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    (active.toList.map (·.1)).Nodup ∧
    (∀ p ∈ active, p.1 < sums.size) ∧
    (∀ j < sums.size, (∃ p ∈ active, p.1 = j) ↔
      ∃ site prio coll args dst pc, sums[j]!.endAt = .coll site prio coll args dst pc) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
    ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
      (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
      XStar (kernel (nxOf M c p L.cap) sums.size) (XCfg.start S0 mStart) cfg →
      HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg.H →
      (∀ j < sums.size, GEndOK V sums[j]!.endAt sums[j]!.th (cfg.S j)) →
      ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) sums.size) cfg cfg' ∧
        cfg'.m = cfg.m ∧
        HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg'.H ∧
        (∀ q ∈ active, ∃ cth, GThOK V q.2 cth ∧ cfg'.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩) ∧
        (∀ j < sums.size, (∀ q ∈ active, q.1 ≠ j) →
          cfg'.S j = cfg.S j ∧ GEndOK V sums[j]!.endAt sums[j]!.th (cfg'.S j) ∧
          ∀ site prio coll args dst pc, sums[j]!.endAt ≠ .coll site prio coll args dst pc) := by
  unfold fireCollGroups at h
  suffices hfold : ∀ (gs : List Nat) (acc : Array (Nat × STh)) (ob0 : Array (Arg × String))
      (da : Dag) (res : Array (Nat × STh)) (ob1 : Array (Arg × String)) (db : Dag),
      gs.Nodup → (∀ q ∈ acc, q.1 < sums.size ∧ q.1 / SIMD ∉ gs) →
      (acc.toList.map (·.1)).Nodup →
      (gs.foldlM (m := DM) (fun (acc, obls) g => do
        let (r, obls) ← fireCollGroup sums g obls
        pure (acc ++ r, obls)) (acc, ob0)).run da = .ok ((res, ob1), db) →
      da.Sub db ∧ (∀ o ∈ ob0, o ∈ ob1) ∧
      (res.toList.map (·.1)).Nodup ∧
      (∀ q ∈ res, q.1 < sums.size ∧ (q ∈ acc ∨ q.1 / SIMD ∈ gs)) ∧
      (∀ q ∈ acc, q ∈ res) ∧
      (∀ j < sums.size, j / SIMD ∈ gs →
        ((∃ q ∈ res, q.1 = j) ↔
          ∃ site prio coll args dst pc, sums[j]!.endAt = .coll site prio coll args dst pc)) ∧
      ∀ V mf, db.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
      ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
        (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
        XStar (kernel (nxOf M c p L.cap) sums.size) (XCfg.start S0 mStart) cfg →
        HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg.H →
        (∀ j < sums.size, j / SIMD ∈ gs → GEndOK V sums[j]!.endAt sums[j]!.th (cfg.S j)) →
        ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
          XStar (kernel (nxOf M c p L.cap) sums.size) cfg cfg' ∧
          cfg'.m = cfg.m ∧
          HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg'.H ∧
          (∀ j, j / SIMD ∉ gs → cfg'.S j = cfg.S j) ∧
          (∀ q ∈ res, q.1 / SIMD ∈ gs →
            ∃ cth, GThOK V q.2 cth ∧ cfg'.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩) ∧
          (∀ j < sums.size, j / SIMD ∈ gs → (∀ q ∈ res, q.1 ≠ j) → cfg'.S j = cfg.S j) by
    let ng := (sums.size + SIMD - 1) / SIMD
    have hmem_ng : ∀ j < sums.size, j / SIMD ∈ List.range ng := fun j hj => by
      rw [List.mem_range]; simp only [ng, SIMD]; omega
    obtain ⟨hsub, hob, hnd, hlt, -, hiff, hsem⟩ :=
      hfold (List.range ng) #[] obls d active obls' d' List.nodup_range
        (fun _ hp => by simp at hp) (by simp) h
    refine ⟨hsub, hob, hnd, fun p hp => (hlt p hp).1,
      fun j hj => hiff j hj (hmem_ng j hj), fun V mf hc hobl S0 mStart cfg hstar hH hend => ?_⟩
    obtain ⟨cfg', hx, hm, hH', -, hres, hkeep⟩ :=
      hsem V mf hc hobl S0 mStart cfg hstar hH (fun j hj _ => hend j hj)
    refine ⟨cfg', hx, hm, hH', fun p hp => hres p hp (hmem_ng p.1 (hlt p hp).1),
      fun j hj hnot => ?_⟩
    have hkeq := hkeep j hj (hmem_ng j hj) hnot
    refine ⟨hkeq, hkeq ▸ hend j hj, fun site prio coll args dst pc he => ?_⟩
    obtain ⟨p, hp, hp1⟩ := (hiff j hj (hmem_ng j hj)).mpr ⟨site, prio, coll, args, dst, pc, he⟩
    exact hnot p hp hp1
  intro gs
  induction gs with
  | nil =>
    intro acc ob0 da res ob1 db _ _ hnd hf
    simp only [List.foldlM_nil] at hf
    obtain ⟨heq, rfl⟩ := DM.pure_ok hf
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    refine ⟨Dag.Sub.refl _, fun _ ho => ho, hnd, fun p hp => ⟨?_, .inl hp⟩, fun _ hp => hp,
      fun _ _ hg => by simp at hg,
      fun _ _ _ _ _ _ cfg _ hH _ => ⟨cfg, Star.refl _, rfl, hH, fun _ _ => rfl,
        fun _ _ hg => by simp at hg, fun _ _ hg => by simp at hg⟩⟩
    · rename_i hacc; exact (hacc p hp).1
  | cons g gs ih =>
    intro acc ob0 da res ob1 db hnd_gs hacc hnd_acc hf
    rw [List.nodup_cons] at hnd_gs
    obtain ⟨hg_ni, hnd_gs'⟩ := hnd_gs
    simp only [List.foldlM_cons] at hf
    obtain ⟨⟨acc1, obM⟩, dM, hstep, hrest⟩ := run_bind_ok hf
    obtain ⟨⟨r, obM'⟩, dM', hfg, hpure⟩ := run_bind_ok hstep
    obtain ⟨heq, rfl⟩ := DM.pure_ok hpure
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨s1, hob1, hnd_r, hr_lt, hr_iff, hsem1⟩ := fireCollGroup_ok (M := M) (c := c) (p := p) (L := L) hfg
    have hnd_acc1 : ((acc ++ r).toList.map (·.1)).Nodup := by
      rw [Array.toList_append, List.map_append]
      refine List.nodup_append.mpr ⟨hnd_acc, hnd_r, fun x hx y hy he => ?_⟩
      subst he
      obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p2, hp2, hp12⟩ := List.mem_map.mp hy
      have h1 := (hacc p1 (Array.mem_toList_iff.mp hp1)).2
      have h2 := (hr_lt p2 (Array.mem_toList_iff.mp hp2)).2
      rw [hp12] at h2
      exact h1 (h2 ▸ List.mem_cons_self)
    have hacc1 : ∀ p ∈ acc ++ r, p.1 < sums.size ∧ p.1 / SIMD ∉ gs := by
      intro p hp
      rcases Array.mem_append.mp hp with ha | hr
      · obtain ⟨h1, h2⟩ := hacc p ha
        exact ⟨h1, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩
      · obtain ⟨h1, h2⟩ := hr_lt p hr
        exact ⟨h1, fun hm => hg_ni (h2 ▸ hm)⟩
    obtain ⟨s2, hob2, hnd_res, hres_lt, hacc_in, hiff2, hsem2⟩ :=
      ih (acc ++ r) obM dM res ob1 db hnd_gs' hacc1 hnd_acc1 hrest
    refine ⟨s1.trans s2, fun o ho => hob2 o (hob1 o ho), hnd_res, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hlt, hor⟩ := hres_lt p hp
      refine ⟨hlt, ?_⟩
      rcases hor with ha | hgs
      · rcases Array.mem_append.mp ha with ha' | hr
        · exact .inl ha'
        · exact .inr ((hr_lt p hr).2 ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ hgs)
    · intro p hp; exact hacc_in p (Array.mem_append_left _ hp)
    · intro j hj hgj
      rcases List.mem_cons.mp hgj with rfl | hgj'
      · rw [← hr_iff j hj rfl]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨-, hor⟩ := hres_lt p hp
          rcases hor with ha | hgs
          · rcases Array.mem_append.mp ha with ha' | hr
            · exact ((hacc p ha').2 List.mem_cons_self).elim
            · exact ⟨p, hr, rfl⟩
          · exact (hg_ni hgs).elim
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p, hacc_in p (Array.mem_append_right _ hp), rfl⟩
      · exact hiff2 j hj hgj'
    · intro V mf hc hobl S0 mStart cfg hstar hH hend
      obtain ⟨cfg1, hx1, hm1, hH1, hoth1, hr1, hkeep1⟩ :=
        hsem1 V mf (hc.mono s2) (fun o ho => hobl o (hob2 o ho)) S0 mStart cfg hstar hH
          (fun j hj hg => hend j hj (hg ▸ List.mem_cons_self))
      obtain ⟨cfg2, hx2, hm2, hH2, hoth2, hr2, hkeep2⟩ :=
        hsem2 V mf hc hobl S0 mStart cfg1 (hstar.trans hx1) hH1
          (fun j hj hgs => by
            have hne : j / SIMD ≠ g := fun e => hg_ni (e ▸ hgs)
            rw [hoth1 j hne]; exact hend j hj (List.mem_cons_of_mem _ hgs))
      refine ⟨cfg2, hx1.trans hx2, hm2.trans hm1, hH2, ?_, ?_, ?_⟩
      · intro j hjni
        have hne : j / SIMD ≠ g := fun e => hjni (e ▸ List.mem_cons_self)
        have hni' : j / SIMD ∉ gs := fun hm => hjni (List.mem_cons_of_mem _ hm)
        rw [hoth2 j hni', hoth1 j hne]
      · intro p hp hpg
        rcases List.mem_cons.mp hpg with hg | hgs
        · have hpr : p ∈ r := by
            rcases (hres_lt p hp).2 with ha | hgs'
            · rcases Array.mem_append.mp ha with ha' | hr
              · exact ((hacc p ha').2 (hg ▸ List.mem_cons_self)).elim
              · exact hr
            · exact (hg_ni (hg ▸ hgs')).elim
          obtain ⟨cth, hgt, hs1⟩ := hr1 p hpr
          have hni' : p.1 / SIMD ∉ gs := fun hm => hg_ni (hg ▸ hm)
          exact ⟨cth, hgt, by rw [hoth2 p.1 hni']; exact hs1⟩
        · exact hr2 p hp hgs
      · intro j hj hjg hnot
        rcases List.mem_cons.mp hjg with hg | hgs
        · have hni' : j / SIMD ∉ gs := fun hm => hg_ni (hg ▸ hm)
          rw [hoth2 j hni']
          exact hkeep1 j hj hg (fun p hp => hnot p (hacc_in p (Array.mem_append_right _ hp)))
        · have hne : j / SIMD ≠ g := fun e => hg_ni (e ▸ hgs)
          rw [hkeep2 j hj hgs hnot, hoth1 j hne]

/-- **Re-running resumed threads (`runSubRound`)** updates `sums`, shared memory, `XStar`, and `HistOK`. -/
theorem runSubRound_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {active : Array (Nat × STh)} {sums sums' : Array TSum}
    {shared sh' : Std.HashMap Loc Arg} {obls ob' : Array (Arg × String)} {d d' : Dag}
    (hnd : (active.toList.map (·.1)).Nodup)
    (hlt : ∀ q ∈ active, q.1 < sums.size)
    (h : (runSubRound c L init active sums shared obls).run d = .ok ((sums', sh', ob'), d')) :
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ ob') ∧ sums'.size = sums.size ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ ob', holds V o.1) →
    ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
      (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
      XStar (kernel (nxOf M c p L.cap) sums.size) (XCfg.start S0 mStart) cfg →
      MemOK V m0 tg shared.get? cfg.m →
      HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg.H →
      (∀ q ∈ active, ∃ cth, GThOK V q.2 cth ∧ cfg.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩) →
      (∀ j < sums.size, (∀ q ∈ active, q.1 ≠ j) → GEndOK V sums[j]!.endAt sums[j]!.th (cfg.S j)) →
      ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) sums.size) cfg cfg' ∧
        MemOK V m0 tg sh'.get? cfg'.m ∧
        HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums' 0 sums.size cfg'.H ∧
        (∀ j, sums.size ≤ j → cfg'.S j = cfg.S j) ∧
        (∀ j < sums.size, GEndOK V sums'[j]!.endAt sums'[j]!.th (cfg'.S j)) := by
  unfold runSubRound at h
  suffices hfold : ∀ (act : List (Nat × STh)) (sums0 sums1 : Array TSum)
      (sh0 sh1 : Std.HashMap Loc Arg) (ob0 ob1 : Array (Arg × String)) (da db : Dag),
      (act.map (·.1)).Nodup → (∀ q ∈ act, q.1 < sums0.size) →
      (act.foldlM (m := DM) (fun (sums, shared, obls) (j, th) => do
        let ps ← explore c L shared init (L.cap + 2) { th }
        let s ← merge shared init ps
        let shared := s.writes.foldl (fun sh (l, a) => sh.insert l a) shared
        let s' ← combineTSum sums[j]! s
        pure (sums.set! j s', shared, obls ++ s.obls)) (sums0, sh0, ob0)).run da =
        .ok ((sums1, sh1, ob1), db) →
      da.Sub db ∧ (∀ o ∈ ob0, o ∈ ob1) ∧ sums1.size = sums0.size ∧
      ∀ V mf, db.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
      ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
        (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
        XStar (kernel (nxOf M c p L.cap) sums0.size) (XCfg.start S0 mStart) cfg →
        MemOK V m0 tg sh0.get? cfg.m →
        HistOK V L (kernel (nxOf M c p L.cap) sums0.size) S0 mStart sums0 0 sums0.size cfg.H →
        (∀ q ∈ act, ∃ cth, GThOK V q.2 cth ∧ cfg.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩) →
        (∀ j < sums0.size, (∀ q ∈ act, q.1 ≠ j) → GEndOK V sums0[j]!.endAt sums0[j]!.th (cfg.S j)) →
        ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
          XStar (kernel (nxOf M c p L.cap) sums0.size) cfg cfg' ∧
          MemOK V m0 tg sh1.get? cfg'.m ∧
          HistOK V L (kernel (nxOf M c p L.cap) sums0.size) S0 mStart sums1 0 sums0.size cfg'.H ∧
          (∀ j, sums0.size ≤ j → cfg'.S j = cfg.S j) ∧
          (∀ j < sums0.size, GEndOK V sums1[j]!.endAt sums1[j]!.th (cfg'.S j)) by
    obtain ⟨sub, hob, hsz, sem⟩ := hfold active.toList sums sums' shared sh' obls ob' d d' hnd
      (fun q hq => hlt q (Array.mem_toList_iff.mp hq)) h
    refine ⟨sub, hob, hsz, fun V mf hc hobl S0 mStart cfg hstar hmem hH hact hend =>
      sem V mf hc hobl S0 mStart cfg hstar hmem hH
        (fun q hq => hact q (Array.mem_toList_iff.mp hq))
        (fun j hj hnot => hend j hj (fun q hq => hnot q (Array.mem_toList_iff.mpr hq)))⟩
  intro act
  induction act with
  | nil =>
    intro sums0 sums1 sh0 sh1 ob0 ob1 da db _ _ hf
    simp only [List.foldlM_nil] at hf
    obtain ⟨heq, rfl⟩ := DM.pure_ok hf
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, rfl, fun _ _ _ _ _ _ cfg _ hmem hH _ hend =>
      ⟨cfg, Star.refl _, hmem, hH, fun _ _ => rfl, fun j hj => hend j hj (fun _ h => by simp at h)⟩⟩
  | cons q rest ih =>
    intro sums0 sums1 sh0 sh1 ob0 ob1 da db hnd_a hlt_a hf
    obtain ⟨j0, th0⟩ := q
    simp only [List.map_cons, List.nodup_cons] at hnd_a
    obtain ⟨hj0_ni, hnd_r⟩ := hnd_a
    have hj0_lt : j0 < sums0.size := hlt_a (j0, th0) List.mem_cons_self
    simp only [List.foldlM_cons] at hf
    obtain ⟨⟨sumsM, shM, obM⟩, dM, h1, h2⟩ := run_bind_ok hf
    obtain ⟨ps, dx, hx, h1⟩ := run_bind_ok h1
    obtain ⟨s, d1, hm, h1⟩ := run_bind_ok h1
    obtain ⟨s', d2, hcb, hp⟩ := run_bind_ok h1
    obtain ⟨heq, rfl⟩ := DM.pure_ok hp
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨subT, semT⟩ := thread_sim (M := M) hc hcap hS hinit hx hm
    obtain ⟨subC, hce, hcth, -, hcr, hcw, hcreg, hccond⟩ := combineTSum_ok (m0 := m0) hcb
    have hszM : (sums0.set! j0 s').size = sums0.size := Sem.Group.size_set! _ _ _
    obtain ⟨subR, hobR, hszR, semR⟩ := ih (sums0.set! j0 s') sums1 _ sh1 _ ob1 dM db hnd_r
      (fun q hq => by rw [hszM]; exact hlt_a q (List.mem_cons_of_mem _ hq)) h2
    refine ⟨subT.trans (subC.trans subR), fun o ho => hobR o (Array.mem_append_left _ ho),
      hszR.trans hszM, fun V mf hcons hobl S0 mStart cfg hstar hmem hH hact hend => ?_⟩
    obtain ⟨cth0, hgth0, hS0⟩ := hact (j0, th0) List.mem_cons_self
    have hobs : ∀ o ∈ s.obls, holds V o.1 :=
      fun o ho => hobl o (hobR o (Array.mem_append_right _ ho))
    obtain ⟨k, x', M', W, R, hsteps, hW, hR, hB, hmem', -, hend0⟩ :=
      semT V mf ((hcons.mono subR).mono subC) hobs cth0 cfg.m hgth0 hmem
    let K := kernel (nxOf M c p L.cap) sums0.size
    have hj0_K : j0 ∈ K.ids := by simp [K, kernel, hj0_lt]
    obtain ⟨H1, hx1, hoth1, hW1, hR1⟩ :=
      steps_to_xstar K hstar hj0_K k x' M' W R (by rw [hS0]; exact hsteps)
    let cfg1 : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat := ⟨upd cfg.S j0 x', M', H1⟩
    have hH1 : HistOK V L K S0 mStart (sums0.set! j0 s') 0 sums0.size H1 := by
      intro i hi a
      simp only [Nat.zero_add, Sem.Group.getElem!_set!]
      by_cases hij : j0 = i
      · subst hij
        simp only [true_and, hj0_lt, ↓reduceIte]
        have hprev := hH j0 hj0_lt a
        simp only [Nat.zero_add] at hprev
        refine ⟨fun hw => ?_, fun hr => ?_, fun h => ?_⟩
        · rcases hW1 a hw with h0 | hnew
          · exact (hccond V mf (hcons.mono subR)).1 a (.inl (hprev.1 h0))
          · exact (hccond V mf (hcons.mono subR)).1 a (.inr (hW a hnew))
        · rcases hR1 a hr with h0 | hnew
          · rcases hprev.2.1 h0 with hr0 | hreg0
            · exact .inl ((hccond V mf (hcons.mono subR)).2 a (.inl hr0))
            · exact .inr (hcreg _ (.inl hreg0))
          · rcases hR a hnew with hrn | hregn
            · exact .inl ((hccond V mf (hcons.mono subR)).2 a (.inr hrn))
            · exact .inr (hcreg _ (.inr hregn))
        · rcases h with hw | hr
          · rcases hW1 a hw with h0 | hnew
            · exact hprev.2.2 (.inl h0)
            · exact hB a (.inl hnew)
          · rcases hR1 a hr with h0 | hnew
            · exact hprev.2.2 (.inr h0)
            · exact hB a (.inr hnew)
      · have hne : i ≠ j0 := fun e => hij e.symm
        simp only [hij, false_and, ↓reduceIte]
        rw [hoth1 i hne]
        simpa using hH i hi a
    have hact1 : ∀ q ∈ rest, ∃ cth, GThOK V q.2 cth ∧ cfg1.S q.1 = ⟨nxOf M c p L.cap cth, 0, #[]⟩ := by
      intro q hq
      have hne : q.1 ≠ j0 := fun e => hj0_ni (List.mem_map.mpr ⟨q, hq, e⟩)
      obtain ⟨cth, hgt, hSq⟩ := hact q (List.mem_cons_of_mem _ hq)
      exact ⟨cth, hgt, by simp only [cfg1, upd_other _ _ hne]; exact hSq⟩
    have hend1 : ∀ j < sums0.size, (∀ q ∈ rest, q.1 ≠ j) →
        GEndOK V (sums0.set! j0 s')[j]!.endAt (sums0.set! j0 s')[j]!.th (cfg1.S j) := by
      intro j hj hnot
      rw [Sem.Group.getElem!_set!]
      by_cases hje : j0 = j
      · subst hje
        simp only [true_and, hj0_lt, ↓reduceIte, cfg1, upd_same, hce, hcth]
        exact hend0
      · have hne : j ≠ j0 := fun e => hje e.symm
        simp only [hje, false_and, ↓reduceIte, cfg1, upd_other _ _ hne]
        refine hend j hj fun q hq => ?_
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hje
        · exact hnot q hq'
    simp only [K] at hx1 hH1
    rw [← hszM] at hx1 hstar hH1 hend1
    obtain ⟨cfg2, hx2, hmem2, hH2, hframe2, hend2⟩ :=
      semR V mf hcons hobl S0 mStart cfg1 (hstar.trans hx1) hmem' hH1 hact1 hend1
    rw [hszM] at hx1 hx2 hH2 hframe2 hend2
    refine ⟨cfg2, hx1.trans hx2, hmem2, hH2, fun j hj => ?_, hend2⟩
    rw [hframe2 j hj]
    simp only [cfg1]
    rw [upd_other _ _ (show j ≠ j0 by omega)]

/-- **Collective round loop (`runEpochLoop`)**: resolves all SIMD-group collective rounds in an
interval, returning an `XStar` ending with no thread waiting at a collective (unless a fault path
terminated the run). -/
theorem runEpochLoop_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) :
    ∀ (fuel : Nat) (sums sums' : Array TSum) (shared sh' : Std.HashMap Loc Arg)
      (obls ob' : Array (Arg × String)) (uc uc' : Bool) (d d' : Dag),
    (runEpochLoop c L init fuel sums shared obls uc).run d = .ok ((sums', sh', ob', uc'), d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ ob') ∧ sums'.size = sums.size ∧
    (uc = true → uc' = true) ∧
    (uc' = false → uc = false ∧ sums' = sums ∧ sh' = shared ∧ ob' = obls ∧ d' = d) ∧
    (sums'.any (·.endAt matches .fault _) = true ∨
      sums'.any (·.endAt matches .coll ..) = false) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ ob', holds V o.1) →
    ∀ (S0 : Nat → MTh CTh M) (mStart : Loc → UInt8)
      (cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat),
      XStar (kernel (nxOf M c p L.cap) sums.size) (XCfg.start S0 mStart) cfg →
      MemOK V m0 tg shared.get? cfg.m →
      HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums 0 sums.size cfg.H →
      (∀ j < sums.size, GEndOK V sums[j]!.endAt sums[j]!.th (cfg.S j)) →
      ∃ cfg' : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
        XStar (kernel (nxOf M c p L.cap) sums.size) cfg cfg' ∧
        MemOK V m0 tg sh'.get? cfg'.m ∧
        HistOK V L (kernel (nxOf M c p L.cap) sums.size) S0 mStart sums' 0 sums.size cfg'.H ∧
        (∀ j, sums.size ≤ j → cfg'.S j = cfg.S j) ∧
        (∀ j < sums.size, GEndOK V sums'[j]!.endAt sums'[j]!.th (cfg'.S j))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp only [runEpochLoop] at h; cases h
  | fuel + 1, sums, sums', shared, sh', obls, ob', uc, uc', d, d', h => by
    simp only [runEpochLoop] at h
    split at h
    · rename_i hf
      obtain ⟨heq, rfl⟩ := DM.pure_ok h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨Dag.Sub.refl _, fun _ ho => ho, rfl, id, fun h0 => ⟨h0, rfl, rfl, rfl, rfl⟩,
        .inl hf, fun _ _ _ _ _ _ cfg _ hmem hH hend =>
        ⟨cfg, Star.refl _, hmem, hH, fun _ _ => rfl, hend⟩⟩
    · split at h
      · rename_i hnc
        obtain ⟨heq, rfl⟩ := DM.pure_ok h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        have hnc' : sums'.any (fun x => match x.endAt with | .coll .. => true | _ => false) = false := by
          simp at hnc ⊢
          intro i hi
          have h0 := hnc i hi
          cases he : sums'[i].endAt <;> simp_all
        exact ⟨Dag.Sub.refl _, fun _ ho => ho, rfl, id, fun h0 => ⟨h0, rfl, rfl, rfl, rfl⟩,
          .inr hnc', fun _ _ _ _ _ _ cfg _ hmem hH hend =>
          ⟨cfg, Star.refl _, hmem, hH, fun _ _ => rfl, hend⟩⟩
      · obtain ⟨⟨active, ob1⟩, d1, hfg, hrest⟩ := run_bind_ok h
        obtain ⟨⟨sums1, sh1, ob2⟩, d2, hsr, hrec⟩ := run_bind_ok hrest
        obtain ⟨s1, hob1, hnd, hlt, -, hsem1⟩ :=
          fireCollGroups_ok (M := M) (c := c) (p := p) (L := L) hfg
        obtain ⟨s2, hob2, hsz1, hsem2⟩ :=
          runSubRound_sim (M := M) hc hcap hS hinit hnd hlt hsr
        obtain ⟨s3, hob3, hsz3, huc3, _, hstop, hsem3⟩ :=
          runEpochLoop_sim hc hcap hS hinit fuel sums1 sums' sh1 sh' ob2 ob' true uc' d2 d' hrec
        have huc'_true : uc' = true := huc3 rfl
        refine ⟨s1.trans (s2.trans s3), fun o ho => hob3 o (hob2 o (hob1 o ho)),
          hsz3.trans hsz1, fun _ => huc'_true, (fun hf => by rw [huc'_true] at hf; cases hf),
          hstop, fun V mf hcons hobl S0 mStart cfg hstar hmem hH hend => ?_⟩
        obtain ⟨cfg1, hx1, hm1, hH1, hact1, hkeep1⟩ :=
          hsem1 V mf ((hcons.mono s3).mono s2) (fun o ho => hobl o (hob3 o (hob2 o ho)))
            S0 mStart cfg hstar hH hend
        obtain ⟨cfg2, hx2, hmem2, hH2, hframe2, hend2⟩ :=
          hsem2 V mf (hcons.mono s3) (fun o ho => hobl o (hob3 o ho))
            S0 mStart cfg1 (hstar.trans hx1) (hm1 ▸ hmem) hH1 hact1
            (fun j hj hnot => (hkeep1 j hj hnot).2.1)
        rw [← hsz1] at hx1 hx2 hstar hH2 hframe2 hend2
        obtain ⟨cfg3, hx3, hmem3, hH3, hframe3, hend3⟩ :=
          hsem3 V mf hcons hobl S0 mStart cfg2 ((hstar.trans hx1).trans hx2) hmem2 hH2 hend2
        rw [hsz1] at hstar hx1 hx2 hx3 hH3 hframe2 hframe3 hend3
        refine ⟨cfg3, (hx1.trans hx2).trans hx3, hmem3, hH3, fun j hj => ?_, hend3⟩
        have h1_out : cfg1.S j = cfg.S j := by
          have hj_not : j ∉ (kernel (nxOf M c p L.cap) sums.size).ids := by simp [kernel]; omega
          have hfr1 := (xstar_frame (kernel (nxOf M c p L.cap) sums.size) (hstar.trans hx1) j hj_not).1
          have hfr0 := (xstar_frame (kernel (nxOf M c p L.cap) sums.size) hstar j hj_not).1
          rw [hfr1, hfr0]
        rw [hframe3 j hj, hframe2 j hj, h1_out]

/-- `PEnd`'s derived `==` on `.done` and `.barrier` is equality. -/
theorem pend_eq_done {a : PEnd} (h : (a == .done) = true) : a = .done := by
  cases a <;> simp_all [BEq.beq, instBEqPEnd.beq]

theorem pend_eq_barrier {a : PEnd} {prio line pc : Nat}
    (h : (a == .barrier prio line pc) = true) : a = .barrier prio line pc := by
  cases a <;> simp_all [BEq.beq, instBEqPEnd.beq]

/-- `runFrom` succeeds: a `RunIn` that ends with every thread returned. -/
theorem runFrom_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) :
    ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (usedColl : Bool) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp usedColl).run d = .ok (res, d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ res.obls) ∧
    ∀ V mf, d'.Cons V m0 mf → FpSub V fp res.fp ∧
      ((∀ o ∈ res.obls, holds V o.1) →
      ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V ths[j] (cths j)) →
        MemOK V m0 tg shared.get? Mm →
        ∃ fin, RunFp (InB L) (FpR V res.fp) (FpW V res.fp) (kernel (nxOf M c p L.cap) ths.size)
            (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm fin ∧
          (∀ j < ths.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
          MemOK V m0 tg res.mem.get? fin.2)
  | 0, iv, ths, shared, obls, fp, usedColl, d, res, d', h => by
    simp only [runFrom] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, usedColl, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums0, sh0, ob0⟩, d0, h1, h2⟩ := run_bind_ok h
    clear h
    obtain ⟨hsub1, hob1, hsz0, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1
    obtain ⟨⟨sums, sh1, ob1, uc1⟩, d1, hloop, h2⟩ := run_bind_ok h2
    obtain ⟨hsubL, hobL, hszL, -, -, -, hsemL⟩ :=
      runEpochLoop_sim (M := M) hc hcap hS hinit _ _ _ _ _ _ _ _ _ _ _ hloop
    have hsz : sums.size = ths.size := hszL.trans hsz0
    dsimp only at h2
    split at h2
    · rename_i hany
      obtain ⟨fp1, dFp, hfp, hpure⟩ := run_bind_ok h2
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
      obtain ⟨hsubFp, hfpV⟩ := fp_addM_ok (m0 := m0) hfp
      refine ⟨hsub1.trans (hsubL.trans hsubFp), fun o ho => hobL o (hob1 o ho),
        fun V mf hcons => ⟨(hfpV V mf hcons).1, fun hobl cths Mm hth hmem => ?_⟩⟩
      exfalso
      obtain ⟨cfg0, hst0, -, hmem0, hH0, hend0⟩ :=
        hsem1 V mf ((hcons.mono hsubFp).mono hsubL) (fun o ho => hobl o (hobL o ho)) cths Mm hth hmem
      rw [← hsz0] at hst0 hH0 hend0
      obtain ⟨cfg, -, -, -, -, hend⟩ := hsemL V mf (hcons.mono hsubFp) hobl _ _ cfg0 hst0 hmem0 hH0 hend0
      obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
      have := hend i (by omega)
      rw [getElem!_pos sums i hi] at this
      revert this hfi
      cases sums[i].endAt <;> simp [GEndOK]
    obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
    obtain ⟨hsubRc, hrf⟩ := raceCheck_ok (m0 := m0) hrc
    obtain ⟨fp1, dFp, hfp, h2⟩ := run_bind_ok h2
    obtain ⟨hsubFp, hfpV⟩ := fp_addM_ok (m0 := m0) hfp
    split at h2
    · rename_i hall
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine ⟨hsub1.trans (hsubL.trans (hsubRc.trans hsubFp)),
        fun o ho => Array.mem_append.mpr (.inl (hobL o (hob1 o ho))),
        fun V mf hcons => ?_⟩
      obtain ⟨hfpSub, hfpR, hfpW⟩ := hfpV V mf hcons
      refine ⟨hfpSub, fun hobl cths Mm hth hmem => ?_⟩
      have hconsRc := hcons.mono hsubFp
      obtain ⟨cfg0, hst0, -, hmem0, hH0, hend0⟩ :=
        hsem1 V mf ((hconsRc.mono hsubRc).mono hsubL)
          (fun o ho => hobl o (Array.mem_append.mpr (.inl (hobL o ho)))) cths Mm hth hmem
      rw [← hsz0] at hst0 hH0 hend0
      obtain ⟨cfg, hstL, hmem', hH', -, hend⟩ :=
        hsemL V mf (hconsRc.mono hsubRc)
          (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) _ _ cfg0 hst0 hmem0 hH0 hend0
      rw [hsz0] at hst0 hstL hH' hend
      have hd : ∀ i < ths.size, ∃ th', cfg.S i = ⟨.done th', 0, #[]⟩ := by
        intro i hi
        have := hend i hi
        have he : sums[i]!.endAt = .done := by
          rw [getElem!_pos sums i (by omega)]; exact pend_eq_done (Array.all_eq_true.mp hall i (by omega))
        rw [he] at this; exact this
      have hrfH := raceFree_of_histOK (K := kernel (nxOf M c p L.cap) ths.size) (L := L)
        rfl (hrf V mf hconsRc (fun o ho => hobl o (Array.mem_append.mpr (.inr ho))))
        (n := ths.size) (base := 0) (by omega) (by simpa using hH')
      refine ⟨(cfg.S, cfg.m), .last cfg (hst0.trans hstL) ?_ hrfH.1 hrfH.2 ?_ ?_, hd, hmem'⟩
      · intro i hi
        obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
        rw [he]; rfl
      · intro i hi a hr
        have hi' : i < ths.size := List.mem_range.mp hi
        exact hfpR i (by omega) a (by simpa using (hH' i hi' a).2.1 hr)
      · intro i hi a hw
        have hi' : i < ths.size := List.mem_range.mp hi
        exact hfpW i (by omega) a (by simpa using (hH' i hi' a).1 hw)
    split at h2
    · split at h2
      · rename_i prio line pc _ hall
        obtain ⟨hsub2, hob2, hsem2⟩ := runFrom_sim hc hcap hS hinit fuel _ _ _ _ _ _ _ _ _ h2
        refine ⟨hsub1.trans (hsubL.trans (hsubRc.trans (hsubFp.trans hsub2))),
          fun o ho => hob2 o (Array.mem_append.mpr (.inl (hobL o (hob1 o ho)))), ?_⟩
        intro V mf hcons
        have hconsFp := hcons.mono hsub2
        have hconsRc := hconsFp.mono hsubFp
        obtain ⟨hfpSub, hfpR, hfpW⟩ := hfpV V mf hconsFp
        obtain ⟨hfp2, hrun2⟩ := hsem2 V mf hcons
        refine ⟨hfpSub.trans hfp2, fun hobl cths Mm hth hmem => ?_⟩
        have hobl_ob1 : ∀ o ∈ ob1, holds V o.1 :=
          fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inl ho)))
        have hobl_rc : ∀ o ∈ robs, holds V o.1 :=
          fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inr ho)))
        obtain ⟨cfg0, hst0, hframe0, hmem0, hH0, hend0⟩ :=
          hsem1 V mf ((hconsRc.mono hsubRc).mono hsubL)
            (fun o ho => hobl_ob1 o (hobL o ho)) cths Mm hth hmem
        rw [← hsz0] at hst0 hH0 hend0
        obtain ⟨cfg, hstL, hmem', hH', hframeL, hend⟩ :=
          hsemL V mf (hconsRc.mono hsubRc) hobl_ob1 _ _ cfg0 hst0 hmem0 hH0 hend0
        rw [hsz0] at hst0 hstL hH' hframeL hend
        have hbar : ∀ i < ths.size, ∃ th', ∃ f, cfg.S i = ⟨.barrier line prio f th', 0, #[]⟩ ∧
            GThOK V sums[i]!.th th' := by
          intro i hi
          have := hend i hi
          have he : sums[i]!.endAt = .barrier prio line pc := by
            rw [getElem!_pos sums i (by omega)]
            exact pend_eq_barrier (Array.all_eq_true.mp hall i (by omega))
          rw [he] at this; exact this
        let cths' : Nat → CTh := fun j =>
          if hj : j < ths.size then Classical.choose (hbar j hj) else cths j
        have hc' : ∀ j (hj : j < ths.size), ∃ f,
            cfg.S j = ⟨.barrier line prio f (cths' j), 0, #[]⟩ ∧ GThOK V sums[j]!.th (cths' j) := by
          intro j hj
          simp only [cths', hj, dite_true]
          exact Classical.choose_spec (hbar j hj)
        obtain ⟨fin, hfin, hdone, hmemf⟩ := hrun2 hobl cths' cfg.m
          (fun j hj => by
            obtain ⟨-, -, hg⟩ := hc' j (by simp at hj; omega)
            rw [getElem!_pos sums j (by simp at hj; omega)] at hg
            simpa using hg)
          hmem'
        rw [Array.size_map, hsz] at hfin hdone
        have hrfH := raceFree_of_histOK (K := kernel (nxOf M c p L.cap) ths.size) (L := L)
          rfl (hrf V mf hconsRc hobl_rc)
          (n := ths.size) (base := 0) (by omega) (by simpa using hH')
        refine ⟨fin, .next cfg line (hst0.trans hstL) ?_ hrfH.1 hrfH.2 ?_ ?_ ?_, hdone, hmemf⟩
        · intro i hi
          obtain ⟨f, he, -⟩ := hc' i (List.mem_range.mp hi)
          rw [he]; exact ⟨_, rfl⟩
        · intro i hi a hr
          have hi' : i < ths.size := List.mem_range.mp hi
          exact hfp2.1 a (hfpR i (by omega) a (by simpa using (hH' i hi' a).2.1 hr))
        · intro i hi a hw
          have hi' : i < ths.size := List.mem_range.mp hi
          exact hfp2.2 a (hfpW i (by omega) a (by simpa using (hH' i hi' a).1 hw))
        · have : barFire (kernel (nxOf M c p L.cap) ths.size) cfg.S =
              fun j => ⟨nxOf M c p L.cap (cths' j), 0, #[]⟩ := by
            funext j
            unfold barFire
            split
            · rename_i hj
              obtain ⟨f, he, -⟩ := hc' j (List.mem_range.mp hj)
              rw [he]; rfl
            · rename_i hj
              have hj' : ths.size ≤ j := by
                have : ¬ j < ths.size := fun h => hj (List.mem_range.mpr h)
                omega
              rw [hframeL j hj', hframe0 j hj']
              have : ¬ j < ths.size := by omega
              simp [cths', this]
          rw [this]; exact hfin
      · cases h2
    · cases h2

/-- `runFrom` counts the intervals it runs and preserves `usedColl = true`. -/
theorem runFrom_iv_coll : ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (usedColl : Bool) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp usedColl).run d = .ok (res, d') →
    iv < res.intervals ∧ (usedColl = true → res.usedColl = true)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp only [runFrom] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, usedColl, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums0, sh0, ob0⟩, d0, -, h2⟩ := run_bind_ok h
    obtain ⟨⟨sums, sh1, ob1, uc1⟩, d1, hloop, h2⟩ := run_bind_ok h2
    have huc_mono : usedColl = true → uc1 = true :=
      have haux : ∀ (f : Nat) (s0 s1 : Array TSum) (m0 m1 : Std.HashMap Loc Arg)
          (o0 o1 : Array (Arg × String)) (u0 u1 : Bool) (da db : Dag),
          (runEpochLoop c L init f s0 m0 o0 u0).run da = .ok ((s1, m1, o1, u1), db) →
          u0 = true → u1 = true := by
        intro f; induction f with
        | zero => intro _ _ _ _ _ _ _ _ _ _ hl; simp only [runEpochLoop] at hl; cases hl
        | succ f ih =>
          intro s0 s1 m0 m1 o0 o1 u0 u1 da db hl hu
          simp only [runEpochLoop] at hl
          split at hl
          · obtain ⟨heq, _⟩ := DM.pure_ok hl; simp only [Prod.mk.injEq] at heq; exact heq.2.2.2 ▸ hu
          · split at hl
            · obtain ⟨heq, _⟩ := DM.pure_ok hl; simp only [Prod.mk.injEq] at heq; exact heq.2.2.2 ▸ hu
            · obtain ⟨_, _, _, hl⟩ := run_bind_ok hl
              obtain ⟨_, _, _, hl⟩ := run_bind_ok hl
              exact ih _ _ _ _ _ _ _ _ _ _ hl rfl
      haux _ _ _ _ _ _ _ _ _ _ _ hloop
    dsimp only at h2
    split at h2
    · obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
      cases h2; exact ⟨by simp, huc_mono⟩
    obtain ⟨robs, d2, -, h2⟩ := run_bind_ok h2
    split at h2
    · obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
      cases h2; exact ⟨by simp, huc_mono⟩
    split at h2
    · split at h2
      · obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
        obtain ⟨hiv, huc⟩ := runFrom_iv_coll fuel _ _ _ _ _ _ _ _ _ h2
        exact ⟨by omega, fun ht => huc (huc_mono ht)⟩
      · obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
        cases h2
    · obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
      cases h2

theorem take_sum_succ : ∀ (l : List Nat) (g : Nat) (hg : g < l.length),
    (l.take (g + 1)).sum = (l.take g).sum + l[g]
  | [], g, hg => absurd hg (Nat.not_lt_zero _)
  | x :: l, 0, _ => by simp
  | x :: l, g + 1, hg => by
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    rw [take_sum_succ l g (by simpa using hg)]; omega

theorem take_sum_le : ∀ (l : List Nat) (g : Nat), (l.take g).sum ≤ l.sum
  | [], g => by simp
  | x :: l, 0 => by simp
  | x :: l, g + 1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    have := take_sum_le l g; omega

/-- Consecutive blocks of a fold of `StepF` steps (`sizes` threads each). -/
theorem blocks_aux (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (sizes : List Nat) (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    l.length = sizes.sum → (l.foldlM f acc).run d = .ok (r, d') →
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8),
      (∀ i (hi : i < l.length), GThOK V l[i] (cths (acc.1.size + i))) →
      MemOK V m0 tg acc.2.1.get? Mm →
      ∃ ms : Nat → Loc → UInt8, ms 0 = Mm ∧ MemOK V m0 tg r.2.1.get? (ms sizes.length) ∧
        ∀ g (hg : g < sizes.length),
          let S0g := fun j => (⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩ : MTh CTh M)
          ∃ cfg : XCfg (MTh CTh M) Loc UInt8 Nat CA Nat,
            cfg.m = ms (g + 1) ∧
            XStar (kernel (nxOf M c p L.cap) sizes[g]) (XCfg.start S0g (ms g)) cfg ∧
            HistOK V L (kernel (nxOf M c p L.cap) sizes[g]) S0g (ms g) r.1
              (acc.1.size + (sizes.take g).sum) sizes[g] cfg.H ∧
            (∀ i < sizes[g], GEndOK V r.1[acc.1.size + (sizes.take g).sum + i]!.endAt
              r.1[acc.1.size + (sizes.take g).sum + i]!.th (cfg.S i))
  | [], l, acc, d, r, d', hl, h => by
    intro V mf _ _ cths Mm _ hmem
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨fun _ => Mm, rfl, hmem, fun g hg => absurd hg (Nat.not_lt_zero _)⟩
  | s0 :: sizes, l, acc, d, r, d', hl, h => by
    intro V mf hcons hobl cths Mm hth hmem
    simp only [List.sum_cons] at hl
    rw [← List.take_append_drop s0 l, List.foldlM_append] at h
    obtain ⟨mid, dm, h1, h2⟩ := run_bind_ok h
    obtain ⟨-, -, hszA, -, hsemA⟩ := fold_sim (M := M) hc hcap hS hinit hf _ acc d mid dm h1
    obtain ⟨hsubB, hobB, -, hpreB, -⟩ := fold_sim (M := M) hc hcap hS hinit hf _ mid dm r d' h2
    have hlen1 : (l.take s0).length = s0 := by simp; omega
    rw [hlen1] at hszA
    let S0A : Nat → MTh CTh M := fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + j)), 0, #[]⟩
    obtain ⟨cfgA, hstarA, -, hmemA, hhistA, hendA⟩ :=
      hsemA V mf (Dag.Cons.mono hsubB hcons) (fun o ho => hobl o (hobB o ho)) 0 s0
        (fun j => cths (acc.1.size + j)) S0A Mm (XCfg.start S0A Mm)
        (by omega) (Star.refl _)
        (fun i hi => by
          have := hth i (by simp at hi; omega)
          simpa using this)
        (fun _ _ => rfl) (fun _ _ => rfl) hmem
    obtain ⟨ms', hms0, hmsl, hblk⟩ := blocks_aux hc hcap hS hinit hf sizes (l.drop s0) mid dm r d'
      (by simp; omega) h2 V mf hcons hobl cths cfgA.m
      (fun i hi => by
        have := hth (s0 + i) (by simp at hi; omega)
        simpa [hszA, Nat.add_assoc] using this)
      hmemA
    refine ⟨fun g => match g with | 0 => Mm | g + 1 => ms' g, rfl, by simpa using hmsl, ?_⟩
    intro g hg
    cases g with
    | zero =>
      simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      refine ⟨cfgA, hms0.symm, hstarA, ?_, ?_⟩
      · intro i hi a
        rw [hpreB _ (by omega)]
        simpa [hlen1] using hhistA i (by rw [hlen1]; exact hi) a
      · intro i hi
        rw [hpreB _ (by omega)]
        simpa [hlen1] using hendA i (by rw [hlen1]; exact hi)
    | succ g =>
      obtain ⟨cfg, hm, hst, hhi, hend⟩ := hblk g (by simpa using hg)
      have hoff : mid.1.size + (sizes.take g).sum = acc.1.size + ((s0 :: sizes).take (g + 1)).sum := by
        simp only [List.take_succ_cons, List.sum_cons, hszA]; omega
      rw [hoff] at hst hhi hend
      exact ⟨cfg, hm, hst, hhi, hend⟩

-- MAIN

/-- **A threadgroup.** -/
theorem runGroup_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∃ fin, RunIn (InB L) (kernel (nxOf M c p L.cap) th0.size)
          (fun j => ⟨nxOf M c p L.cap (ths j), 0, #[]⟩) Mm fin ∧
        (∀ j < th0.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 tg res.mem.get? fin.2 := by
  unfold runGroup at h
  obtain ⟨hsub, -, hsem⟩ := runFrom_sim (M := M) hc hcap hS hinit _ _ _ _ _ _ _ _ _ _ h
  refine ⟨hsub, fun V mf hcons hobl ths Mm hth hmem => ?_⟩
  obtain ⟨fin, hfin, hdone, hmemf⟩ := (hsem V mf hcons).2 hobl ths Mm hth (by
    intro l; have := hmem l; simpa [Std.HashMap.get?_eq_getElem?] using this)
  exact ⟨fin, hfin.toRunIn, hdone, hmemf⟩

/-- **Threadgroups without barriers or collectives**: a run of one interval with `usedColl = false`,
split into consecutive blocks of `sizes` threads; block `g` starts at thread `(sizes.take g).sum`,
on memory `ms g`, with pairwise disjoint read/write footprints `(Rg g, Wg g)`. -/
theorem runGroup_blocks (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d'))
    (h1 : res.intervals = 1) (hnc : res.usedColl = false) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∀ sizes : List Nat, sizes.sum = th0.size →
      ∃ (ms : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
        ms 0 = Mm ∧ MemOK V m0 tg res.mem.get? (ms sizes.length) ∧
        (∀ g h, g < sizes.length → h < sizes.length → g ≠ h → ∀ a,
          Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
        ∀ g (hg : g < sizes.length), ∃ fin, fin.2 = ms (g + 1) ∧
          RunFp (InB L) (Rg g) (Wg g) (kernel (nxOf M c p L.cap) sizes[g])
            (fun j => ⟨nxOf M c p L.cap (ths ((sizes.take g).sum + j)), 0, #[]⟩) (ms g) fin ∧
          (∀ j < sizes[g], ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
  unfold runGroup at h
  cases hmx : L.maxIntervals with
  | zero => rw [hmx] at h; simp only [runFrom] at h; cases h
  | succ fuel =>
  rw [hmx] at h
  simp only [runFrom] at h
  obtain ⟨⟨sums0, sh0, ob0⟩, d0, h1i, h2⟩ := run_bind_ok h
  clear h
  obtain ⟨hsub1, hob1, hsz0, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1i
  obtain ⟨⟨sums, sh1, ob1, uc1⟩, d1, hloop, h2⟩ := run_bind_ok h2
  obtain ⟨-, -, -, -, hnoC, -, -⟩ :=
    runEpochLoop_sim (M := M) hc hcap hS hinit _ _ _ _ _ _ _ _ _ _ _ hloop
  have hemp : ∀ {V : Nat → PBV} {Mm : Loc → UInt8}, MemOK V m0 tg (fun _ => none) Mm →
      MemOK V m0 tg ({} : Std.HashMap Loc Arg).get? Mm := fun hmem l => by
    have := hmem l
    simpa [Std.HashMap.get?_eq_getElem?] using this
  dsimp only at h2
  split at h2
  · rename_i hany
    obtain ⟨fp1, dFp, hfp, hpure⟩ := run_bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨hsubFp, -⟩ := fp_addM_ok (m0 := m0) hfp
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hnoC hnc
    refine ⟨hsub1.trans hsubFp, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
    exfalso
    obtain ⟨_, _, _, -, -, hend⟩ := hsem1 V mf (hcons.mono hsubFp) hobl cths Mm hth (hemp hmem)
    obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
    have := hend i (by omega)
    rw [getElem!_pos sums i hi] at this
    revert this hfi
    cases sums[i].endAt <;> simp [GEndOK]
  obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
  obtain ⟨hsubRc, hrf⟩ := raceCheck_ok (m0 := m0) hrc
  obtain ⟨fp1, dFp, hfp, h2⟩ := run_bind_ok h2
  obtain ⟨hsubFp, -⟩ := fp_addM_ok (m0 := m0) hfp
  split at h2
  · rename_i hall
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hnoC hnc
    refine ⟨hsub1.trans (hsubRc.trans hsubFp), fun V mf hcons hobl ths Mm hth hmem sizes hsum => ?_⟩
    have hconsRc := hcons.mono hsubFp
    obtain ⟨f, hf, hfold⟩ := runInterval_fold h1i
    obtain ⟨ms, hms0, hmsl, hblk⟩ := blocks_aux (M := M) hc hcap hS hinit hf sizes th0.toList (#[], {}, #[]) d _ _
      (by simp [hsum]) hfold V mf (hconsRc.mono hsubRc)
      (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) ths Mm
      (fun i hi => by simpa using hth i (by simpa using hi)) (hemp hmem)
    have hrfV : ∀ {i j : Nat} (_ : i < sums.size) (_ : j < sums.size), i ≠ j →
        ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
          (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
          (¬ (a ∈ sums[j].reads ∧ holds V (sums[j].rcond.getD a (.imm 0)))) ∧
          (a.space, a.alloc) ∉ sums[j].regions :=
      hrf V mf hconsRc (fun o ho => hobl o (Array.mem_append.mpr (.inr ho)))
    let Rg : Nat → Loc → Prop := fun g a =>
      ∃ i < sizes.getD g 0,
        (a ∈ sums[(sizes.take g).sum + i]!.reads ∧ holds V (sums[(sizes.take g).sum + i]!.rcond.getD a (.imm 0))) ∨
        (a.space, a.alloc) ∈ sums[(sizes.take g).sum + i]!.regions
    let Wg : Nat → Loc → Prop := fun g a =>
      ∃ i < sizes.getD g 0,
        a ∈ sums[(sizes.take g).sum + i]!.wset ∧ holds V (sums[(sizes.take g).sum + i]!.wcond.getD a (.imm 0))
    have htake_mono : ∀ (g1 g2 : Nat), g1 ≤ g2 → (sizes.take g1).sum ≤ (sizes.take g2).sum := by
      intro g1 g2 hle
      have hsplit : sizes.take g2 = sizes.take g1 ++ (sizes.drop g1).take (g2 - g1) := by
        rw [← List.take_append_drop g1 (sizes.take g2), List.take_take, Nat.min_eq_left hle,
          List.drop_take]
      rw [hsplit, List.sum_append]; omega
    have hdisj_idx : ∀ g h (hg : g < sizes.length) (hh : h < sizes.length), g ≠ h →
        ∀ i < sizes[g], ∀ j < sizes[h], (sizes.take g).sum + i ≠ (sizes.take h).sum + j := by
      intro g h hg hh hne i hi j hj
      by_cases hlt : g < h
      · have h1 := take_sum_succ sizes g hg
        have h2 := htake_mono (g + 1) h (by omega)
        omega
      · have h1 := take_sum_succ sizes h hh
        have h2 := htake_mono (h + 1) g (by omega)
        omega
    refine ⟨ms, Rg, Wg, hms0, hmsl, fun g h hg hh hne a ⟨i, hi, hwa, hwca⟩ => ?_, fun g hg => ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some] at hi
      have hgb : (sizes.take g).sum + sizes[g] ≤ sums.size := by
        rw [← take_sum_succ sizes g hg, hsz0, ← hsum]; exact take_sum_le _ _
      have hhb : (sizes.take h).sum + sizes[h] ≤ sums.size := by
        rw [← take_sum_succ sizes h hh, hsz0, ← hsum]; exact take_sum_le _ _
      rw [getElem!_pos sums _ (by omega)] at hwa hwca
      refine ⟨fun ⟨j, hj, hrj⟩ => ?_, fun ⟨j, hj, hwj, hwcj⟩ => ?_⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some] at hj
        have hne' := hdisj_idx g h hg hh hne i hi j hj
        obtain ⟨-, n2, n3⟩ := hrfV (by omega) (by omega) hne' a hwa hwca
        rw [getElem!_pos sums _ (by omega)] at hrj
        rcases hrj with h1 | h2
        · exact n2 h1
        · exact n3 h2
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some] at hj
        have hne' := hdisj_idx g h hg hh hne i hi j hj
        obtain ⟨n1, -, -⟩ := hrfV (by omega) (by omega) hne' a hwa hwca
        rw [getElem!_pos sums _ (by omega)] at hwj hwcj
        exact n1 ⟨hwj, hwcj⟩
    · obtain ⟨cfg, hcm, hstar, hH, hend⟩ := hblk g hg
      simp only [List.size_toArray, List.length_nil, Nat.zero_add] at hstar hH hend
      have hbound : (sizes.take g).sum + sizes[g] ≤ sums.size := by
        rw [← take_sum_succ sizes g hg, hsz0, ← hsum]; exact take_sum_le _ _
      have hd : ∀ i < sizes[g], ∃ th', cfg.S i = ⟨.done th', 0, #[]⟩ := by
        intro i hi
        have := hend i hi
        have he : sums[(sizes.take g).sum + i]!.endAt = .done := by
          rw [getElem!_pos sums _ (by omega)]
          exact pend_eq_done (Array.all_eq_true.mp hall _ (by omega))
        rw [he] at this; exact this
      have hrfH := raceFree_of_histOK (K := kernel (nxOf M c p L.cap) sizes[g]) (L := L)
        rfl hrfV hbound hH
      refine ⟨(cfg.S, cfg.m), hcm, .last cfg hstar ?_ hrfH.1 hrfH.2 ?_ ?_, hd⟩
      · intro i hi
        obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
        rw [he]; rfl
      · intro i hi a hr
        have hi' : i < sizes[g] := List.mem_range.mp hi
        exact ⟨i, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] using hi',
          (hH i hi' a).2.1 hr⟩
      · intro i hi a hw
        have hi' : i < sizes[g] := List.mem_range.mp hi
        exact ⟨i, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] using hi',
          (hH i hi' a).1 hw⟩
  split at h2
  · split at h2
    · have := (runFrom_iv_coll _ _ _ _ _ _ _ _ _ _ h2).1; omega
    · cases h2
  · cases h2

end

end AIRLean.Prove
