import AIRLean.Prove.RunSem
import AIRLean.Prove.Launch
import AIRLean.Phases

/-!
# A threadgroup in prove mode: the interpreter's sequential run

`runGroup_sim`: when the symbolic run of a threadgroup (`runGroup`) succeeds and its obligations
hold under consistent node values, the threads it stands for have a sequential run in the sense
of `Phases.SeqRun` (thread after thread in each barrier interval, the race check `SeqDRF`
passing, all at the same barrier or all returned), every byte it reads or writes in bounds
(`SeqRunIn`), ending with every thread returned and the memory the symbolic final bytes
describe. `Phases.phased_seq_det` then makes it the end of every complete execution.
`runGroup_blocks`: a run of one barrier interval (no barrier) splits into consecutive blocks of
threads, each a sequential run of its own on the memory the earlier blocks left: the
threadgroups of a launch without barriers.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-- The bytes the solo runs of an interval read or write are in `B`. -/
def StartsIn {σ : Type} (step : σ → Act σ Loc UInt8) (B : Loc → Prop) (S0 : Nat → σ)
    (starts : List (Nat × (Loc → UInt8))) : Prop :=
  ∀ q ∈ starts, ∀ a, Writes step (S0 q.1, q.2) a ∨ Reads step (S0 q.1, q.2) a → B a

/-- `Phases.SeqRun` whose solo runs access only bytes of `B`. -/
inductive SeqRunIn {σ T C R : Type} (B : Loc → Prop) (K : Kernel σ Loc UInt8 Nat T C R Nat) :
    (Nat → σ) → (Loc → UInt8) → Config σ Loc UInt8 Nat → Prop
  | last {S0 : Nat → σ} {m0 M : Loc → UInt8} {starts : List (Nat × (Loc → UInt8))} {S' : Nat → σ} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      StartsIn (proj K.step) B S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, K.step (S' i) = .halt) →
      SeqRunIn B K S0 m0 (S', M)
  | next {S0 : Nat → σ} {m0 M : Loc → UInt8} {starts : List (Nat × (Loc → UInt8))} {S' : Nat → σ}
      {t : T} {fin : Config σ Loc UInt8 Nat} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      StartsIn (proj K.step) B S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, ∃ n, K.step (S' i) = .bar t n) →
      SeqRunIn B K (barFire K S') M fin → SeqRunIn B K S0 m0 fin

theorem SeqRunIn.seqRun {σ T C R : Type} {B : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {S0 : Nat → σ} {m0 : Loc → UInt8} {fin : Config σ Loc UInt8 Nat}
    (h : SeqRunIn B K S0 m0 fin) : SeqRun K S0 m0 fin := by
  induction h with
  | last hs hd _ hr hh => exact .last hs hd hr hh
  | next hs hd _ hr hb _ ih => exact .next hs hd hr hb ih

/-! ## Thread starts -/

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
  | undef ty =>
    simp only [SV.ofVal] at h
    split at h
    · cases h; trivial
    · cases h
  | vec es => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial
  | agg es => simp [SV.ofVal] at h; obtain ⟨-, rfl⟩ := h; trivial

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
theorem symStart_ok {t : Eval.Thread} {s : STh} (h : symStart t = .ok s) (V : Nat → PBV) {kfi : Nat}
    (hfn : t.fn = kfi) (hst : t.stack = []) (hpc : t.pc = 0) (hsteps : t.steps = 0) :
    ThOK V kfi s t := by
  simp only [symStart, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i rs hm
    cases h
    obtain ⟨hlen, hall⟩ := mapM_ofVal (fun v sv hv => by
      split at hv
      · cases hv; assumption
      · cases hv) _ rs hm
    refine ⟨hpc, hfn, hst, ⟨by simp [hlen], fun i h1 h2 => ?_⟩, by simp [hsteps]⟩
    have := hall i (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_toArray, Array.getElem_toList] at this ⊢
    exact gofVal_ok this V

/-! ## The race check -/

/-- `raceWRCheck` keeps earlier obligations and ensures `i ≠ j → ¬ holds V gi`. -/
theorem raceWRCheck_ok {m0 : Loc → UInt8} {l : Loc} {j : Nat} {obls obls' : Array (Arg × String)}
    {w : Nat × Arg} {d d' : Dag}
    (h : (raceWRCheck l j obls w).run d = .ok (obls', d')) :
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) → w.1 ≠ j → ¬ holds V w.2 := by
  obtain ⟨i, gi⟩ := w
  unfold raceWRCheck at h
  dsimp only at h
  split at h
  · rename_i hij
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hij' : i = j := by simpa using hij
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ hne => (hne hij').elim⟩
  · split at h
    · exact (DM.throw_ok h).elim
    · obtain ⟨ok, d1, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      obtain ⟨s1, v1⟩ := not1_val (DM.dm_ok h1)
      refine ⟨s1, fun o ho => Array.mem_push.mpr (.inl ho), fun V mf hc hob _ => ?_⟩
      exact (v1 V m0 mf hc).mp (hob _ Array.mem_push_self)

theorem fold_raceWR {m0 : Loc → UInt8} {α : Type} (lOf : α → Loc) (wOf : α → Nat × Arg) (j : Nat) :
    ∀ (xs : List α) (obls obls' : Array (Arg × String)) (d d' : Dag),
    (xs.foldlM (fun obls x => raceWRCheck (lOf x) j obls (wOf x)) obls).run d = .ok (obls', d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
      ∀ x ∈ xs, (wOf x).1 ≠ j → ¬ holds V (wOf x).2
  | [], obls, obls', d, d', h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ _ hx => by simp at hx⟩
  | x :: xs, obls, obls', d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨ob1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s1, ho1, v1⟩ := raceWRCheck_ok (m0 := m0) h1
    obtain ⟨s2, ho2, v2⟩ := fold_raceWR lOf wOf j xs ob1 obls' d1 d' h2
    refine ⟨s1.trans s2, fun o ho => ho2 o (ho1 o ho), fun V mf hc hob y hy hne => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact v1 V mf (hc.mono s2) (fun o ho => hob o (ho2 o ho)) hne
    · exact v2 V mf hc hob y hy hne

theorem fold_raceWR_outer {m0 : Loc → UInt8} {α β : Type} (lsOf : α → List β)
    (lOf : α → β → Loc) (wOf : β → Nat × Arg) (j : Nat) :
    ∀ (xs : List α) (obls obls' : Array (Arg × String)) (d d' : Dag),
    (xs.foldlM (fun obls a => (lsOf a).foldlM (fun obls b => raceWRCheck (lOf a b) j obls (wOf b)) obls) obls).run d =
      .ok (obls', d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ obls') ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ obls', holds V o.1) →
      ∀ a ∈ xs, ∀ b ∈ lsOf a, (wOf b).1 ≠ j → ¬ holds V (wOf b).2
  | [], obls, obls', d, d', h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ ho => ho, fun _ _ _ _ _ ha => by simp at ha⟩
  | a :: xs, obls, obls', d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨ob1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨s1, ho1, v1⟩ := fold_raceWR (m0 := m0) (lOf a) wOf j (lsOf a) obls ob1 d d1 h1
    obtain ⟨s2, ho2, v2⟩ := fold_raceWR_outer lsOf lOf wOf j xs ob1 obls' d1 d' h2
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
read, or in a gathered region of any other thread `j ≠ i`. -/
theorem raceCheck_ok {m0 : Loc → UInt8} {sums : Array TSum} {d d' : Dag}
    {robs : Array (Arg × String)} (h : (raceCheck sums).run d = .ok (robs, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ robs, holds V o.1) →
      ∀ {i j : Nat} (hi : i < sums.size) (hj : j < sums.size), i ≠ j →
        ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
          (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
          a ∉ sums[j].reads ∧ (a.space, a.alloc) ∉ sums[j].regions := by
  unfold raceCheck at h
  obtain ⟨ww, d1, hww, hwr⟩ := DM.bind_ok h
  obtain ⟨sww, vww⟩ := raceWW_fold (m0 := m0) sums sums.size (Nat.le_refl _) ww d d1 hww
  -- fold over `j ∈ List.range sums.size` for write-read and write-region checks
  suffices hwr_ok : ∀ (js : List Nat) (ob0 ob1 : Array (Arg × String)) (da db : Dag),
      (js.foldlM (m := DM) (fun (obls : Array (Arg × String)) (j : Nat) => do
        let obls ← sums[j]!.reads.toList.foldlM (fun obls l =>
          (ww.writers.getD l #[]).toList.foldlM (raceWRCheck l j) obls) obls
        sums[j]!.regions.toList.foldlM (fun obls (as, al) =>
          (ww.regWriters.getD (as, al) #[]).toList.foldlM (fun obls (l, i, gi) =>
            raceWRCheck l j obls (i, gi)) obls) obls) ob0).run da = Except.ok (ob1, db) →
      da.Sub db ∧ (∀ o ∈ ob0, o ∈ ob1) ∧
      ∀ V mf, db.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
        ∀ j ∈ js,
          (∀ l ∈ sums[j]!.reads, ∀ e ∈ ww.writers.getD l #[], e.1 ≠ j → ¬ holds V e.2) ∧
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
      fun hraj => hrd a (by rw [hsj]; exact hraj) e1 he1 (by omega) he1v,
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
      (fun l _ => l) id j _ ob0 obR da dR hreads
    obtain ⟨sG, hoG, vG⟩ := fold_raceWR_outer (m0 := m0) (fun r => (ww.regWriters.getD r #[]).toList)
      (fun _ e => e.1) (fun e => (e.2.1, e.2.2)) j _ obR obM dR dM hregs
    obtain ⟨srest, horest, vrest⟩ := ih obM ob1 dM db hrest
    refine ⟨sR.trans (sG.trans srest), fun o ho => horest o (hoG o (hoR o ho)),
      fun V mf hc hob j' hj' => ?_⟩
    rcases List.mem_cons.mp hj' with rfl | hj'
    · refine ⟨fun l hl e he hne => ?_, fun r hr e he hne => ?_⟩
      · exact vR V mf (hc.mono (sG.trans srest)) (fun o ho => hob o (horest o (hoG o ho)))
          l (Std.HashSet.mem_toList.mpr hl) e (Array.mem_toList_iff.mpr he) hne
      · exact vG V mf (hc.mono srest) (fun o ho => hob o (horest o ho))
          r (Array.mem_toList_iff.mpr hr) e (Array.mem_toList_iff.mpr he) hne
    · exact vrest V mf hc hob j' hj'

/-! ## Intervals -/

/-- A successful `bind`: both parts succeed. -/
theorem run_bind_ok {α β : Type} {x : DM α} {g : α → DM β} {d d'' : Dag} {b : β}
    (h : (x >>= g).run d = .ok (b, d'')) :
    ∃ a d1, x.run d = .ok (a, d1) ∧ (g a).run d1 = .ok (b, d'') := by
  simp only [StateT.run_bind] at h
  cases hx : x.run d with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- Where a thread stops, as its merged summary says. -/
def GEndOK {M : Type} (V : Nat → PBV) (kfi : Nat) (e : PEnd) (th : STh)
    (x : MTh CTh M) : Prop :=
  match e with
  | .done => ∃ th', x = ⟨.done th', 0, #[]⟩
  | .barrier prio line _ => ∃ th' f, x = ⟨.barrier line prio f th', 0, #[]⟩ ∧ GThOK V kfi th th'
  | .fault _ => False

/-- The footprints of a solo run from `q` are those of summary `ts`, in bounds. -/
def FpOK {σ : Type} (V : Nat → PBV) (L : Launch) (step : σ → Act σ Loc UInt8) (S0 : Nat → σ) (ts : TSum)
    (q : Nat × (Loc → UInt8)) : Prop :=
  ∀ a, (Writes step (S0 q.1, q.2) a → a ∈ ts.wset ∧ holds V (ts.wcond.getD a (.imm 0))) ∧
    (Reads step (S0 q.1, q.2) a → a ∈ ts.reads ∨ (a.space, a.alloc) ∈ ts.regions) ∧
    (Writes step (S0 q.1, q.2) a ∨ Reads step (S0 q.1, q.2) a → InB L a)

/-- What `runInterval` carries: the summaries so far, shared memory, obligations. -/
abbrev IvAcc := Array TSum × Std.HashMap Loc Arg × Array (Arg × String)

section
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {kfi : Nat} {L : Launch}
  {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8}

/-- One thread of an interval (the body of `runInterval`'s fold). -/
def StepF (c : Code) (L : Launch) (init : Loc → DM Arg) (f : IvAcc → STh → DM IvAcc) : Prop :=
  ∀ acc th d r d', (f acc th).run d = .ok (r, d') → ∃ ps dx s,
    (explore c L acc.2.1 init (L.cap + 2) { th }).run d = .ok (ps, dx) ∧
    (merge acc.2.1 init ps).run dx = .ok (s, d') ∧
    r = (acc.1.push s, applyWrites acc.2.1 s.writes, acc.2.2 ++ s.obls)

/-- Threads `l` run one after another from `acc`: thread `i` is model thread `i0 + i` and its
summary is at `acc.1.size + i`. -/
theorem fold_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    (l.foldlM f acc).run d = .ok (r, d') →
    d.Sub d' ∧ (∀ o ∈ acc.2.2, o ∈ r.2.2) ∧ r.1.size = acc.1.size + l.length ∧
    (∀ k, k < acc.1.size → r.1[k]! = acc.1[k]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (i0 : Nat) (ids : List Nat) (cth : Nat → CTh) (S : Nat → MTh CTh M) (Mm : Loc → UInt8),
      (∀ i < l.length, i0 + i ∈ ids) →
      (∀ i (hi : i < l.length), GThOK V kfi l[i] (cth (i0 + i))) →
      (∀ i < l.length, S (i0 + i) = ⟨nxOf M c p L.cap (cth (i0 + i)), 0, #[]⟩) →
      MemOK V m0 tg acc.2.1.get? Mm →
      ∃ starts M' S',
        Seq (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cth j), 0, #[]⟩)
          (List.range' i0 l.length) Mm starts M' ∧
        Reach (proj (kstep (nxOf M c p L.cap))) ids (S, Mm) (S', M') ∧
        (∀ j, ¬ (i0 ≤ j ∧ j < i0 + l.length) → S' j = S j) ∧
        MemOK V m0 tg r.2.1.get? M' ∧
        (∀ q ∈ starts, ∃ i < l.length, q.1 = i0 + i ∧
          FpOK V L (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cth j), 0, #[]⟩)
            r.1[acc.1.size + i]! q) ∧
        (∀ i < l.length, GEndOK V kfi r.1[acc.1.size + i]!.endAt r.1[acc.1.size + i]!.th
          (S' (i0 + i)))
  | [], acc, d, r, d', h => by
    simp only [List.foldlM_nil] at h
    cases h
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl, ?_⟩
    intro V mf _ _ i0 ids cth S Mm _ _ _ hmem
    exact ⟨[], Mm, S, .nil Mm, .refl _, fun _ _ => rfl, hmem, fun _ h => (nomatch h),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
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
    intro V mf hcons hobl i0 ids cth S Mm hids hth hS hmem
    have hcons1 : d1.Cons V m0 mf := Dag.Cons.mono hsub2 hcons
    have hobs : ∀ o ∈ s.obls, holds V o.1 := fun o ho => hobl o (hob2 o (Array.mem_append_right _ ho))
    obtain ⟨k, x', M', W, R, hsteps, hW, hR, hB, hmem', -, hend⟩ :=
      hsem1 V mf hcons1 hobs (cth i0) Mm (hth 0 (by simp)) hmem
    have hhalt : proj (kstep (nxOf M c p L.cap)) x' = .halt := by
      split at hend
      · obtain ⟨th', rfl⟩ := hend; rfl
      · obtain ⟨th', f, rfl, -⟩ := hend; rfl
      · exact hend.elim
    obtain ⟨starts, M'', S'', hseq, hreach, hframe, hmem'', hfp, hends⟩ :=
      hsem2 V mf hcons hobl (i0 + 1) ids cth (upd S i0 x') M'
        (fun i hi => by
          have := hids (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        (fun i hi => by
          have := hth (i + 1) (by simp; omega)
          simpa [show i0 + (i + 1) = i0 + 1 + i by omega] using this)
        (fun i hi => by
          rw [upd_other _ _ (by omega)]
          have := hS (i + 1) (by simp; omega)
          rwa [show i0 + (i + 1) = i0 + 1 + i by omega] at this)
        hmem'
    simp only [Array.size_push] at hfp hends
    have hS0 : S i0 = ⟨nxOf M c p L.cap (cth i0), 0, #[]⟩ := by simpa using hS 0 (by simp)
    have hfoot := GroupLink.footprint_of_halt _ hsteps hhalt
    refine ⟨(i0, Mm) :: starts, M'', S'', ?_, ?_, ?_, hmem'', ?_, ?_⟩
    · rw [List.length_cons, List.range'_succ]
      exact .cons hsteps.1 hhalt hseq
    · refine Reach.trans _ _ ?_ hreach
      exact solo_reach _ _ (by simpa using hids 0 (by simp)) (by rw [hS0]; exact hsteps.1)
    · intro j hj
      simp only [List.length_cons] at hj
      rw [hframe j (by omega), upd_other _ _ (by omega)]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨0, by simp, by simp, ?_⟩
        rw [Nat.add_zero, hrs]
        intro a
        refine ⟨fun h => hW a (hfoot.1 a h), fun h => hR a (hfoot.2 a h), fun h => hB a ?_⟩
        rcases h with h | h
        · exact Or.inl (hfoot.1 a h)
        · exact Or.inr (hfoot.2 a h)
      · obtain ⟨i, hi, hq1, hfq⟩ := hfp q hq
        refine ⟨i + 1, by simp; omega, by omega, ?_⟩
        rwa [show acc.1.size + (i + 1) = acc.1.size + 1 + i by omega]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hrs, Nat.add_zero, hframe i0 (by omega), upd_same]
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

/-- An interval: the threads one after another (`Seq`), an interleaving (`Reach`), the
footprints and ends their summaries give. -/
theorem interval_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {ths : Array STh} {shared sh1 : Std.HashMap Loc Arg}
    {obls ob1 : Array (Arg × String)} {sums : Array TSum} {d d1 : Dag}
    (h : (runInterval c L init ths shared obls).run d = .ok ((sums, sh1, ob1), d1)) :
    d.Sub d1 ∧ (∀ o ∈ obls, o ∈ ob1) ∧ sums.size = ths.size ∧
    ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V kfi ths[j] (cths j)) →
      MemOK V m0 tg shared.get? Mm →
      ∃ starts M' S',
        Seq (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩)
          (List.range ths.size) Mm starts M' ∧
        Reach (proj (kstep (nxOf M c p L.cap))) (List.range ths.size)
          (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩, Mm) (S', M') ∧
        (∀ j, ths.size ≤ j → S' j = ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) ∧
        MemOK V m0 tg sh1.get? M' ∧
        (∀ q ∈ starts, ∃ i < ths.size, q.1 = i ∧
          FpOK V L (proj (kstep (nxOf M c p L.cap))) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩)
            sums[i]! q) ∧
        (∀ i < ths.size, GEndOK V kfi sums[i]!.endAt sums[i]!.th (S' i)) := by
  obtain ⟨f, hf, h⟩ := runInterval_fold h
  obtain ⟨hsub, hob, hsz, -, hsem⟩ := fold_sim (M := M) hc hcap hS hinit hf ths.toList _ d _ d1 h
  simp only [Array.length_toList, List.size_toArray, List.length_nil, Nat.zero_add] at hsz hsem
  refine ⟨hsub, hob, hsz, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
  obtain ⟨starts, M', S', hseq, hreach, hframe, hmem', hfp, hend⟩ :=
    hsem V mf hcons hobl 0 (List.range ths.size) cths
      (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm
      (fun i hi => by simpa using hi) (fun i hi => by simpa using hth i (by simpa using hi))
      (fun i hi => rfl) hmem
  rw [← List.range_eq_range'] at hseq
  refine ⟨starts, M', S', hseq, hreach, fun j hj => hframe j (by omega), hmem', ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, hq1, hf⟩ := hfp q hq
    exact ⟨i, hi, by simpa using hq1, by simpa using hf⟩
  · intro i hi
    simpa using hend i hi

/-- `PEnd`'s derived `==` is equality. -/
theorem pend_eq {a b : PEnd} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq, instBEqPEnd.beq]

/-- The race check gives `SeqDRF` and the footprints are in bounds. -/
theorem drf_of {σ : Type} {V : Nat → PBV} {step : σ → Act σ Loc UInt8} {S0 : Nat → σ}
    {sums : Array TSum}
    (hrf : ∀ {i j : Nat} (hi : i < sums.size) (hj : j < sums.size), i ≠ j →
      ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
        (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
        a ∉ sums[j].reads ∧ (a.space, a.alloc) ∉ sums[j].regions)
    {starts : List (Nat × (Loc → UInt8))} {n base : Nat}
    (hsz : base + n ≤ sums.size)
    (hfp : ∀ q ∈ starts, ∃ i < n, q.1 = i ∧ FpOK V L step S0 sums[base + i]! q) :
    SeqDRF step S0 starts ∧ StartsIn step (InB L) S0 starts := by
  refine ⟨fun p hp q hq hpq a hw => ?_, fun q hq a ha => ?_⟩
  · obtain ⟨ip, hip, hp1, hfp'⟩ := hfp p hp
    obtain ⟨iq, hiq, hq1, hfq⟩ := hfp q hq
    obtain ⟨hwa, hwca⟩ := (hfp' a).1 hw
    rw [getElem!_pos sums _ (by omega)] at hwa hwca
    obtain ⟨n1, n2, n3⟩ := hrf (i := base + ip) (j := base + iq) (by omega) (by omega)
      (by omega) a hwa hwca
    have e : sums[base + iq]! = sums[base + iq] := getElem!_pos sums _ (by omega)
    refine ⟨fun hr => ?_, fun hw' => n1 (e ▸ (hfq a).1 hw')⟩
    rcases (hfq a).2.1 hr with h | h
    · exact n2 (e ▸ h)
    · exact n3 (e ▸ h)
  · obtain ⟨i, -, -, hf⟩ := hfp q hq
    exact (hf a).2.2 ha

/-- `runFrom` succeeds: a `SeqRunIn` that ends with every thread returned. -/
theorem runFrom_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) :
    ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp).run d = .ok (res, d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ res.obls) ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V kfi ths[j] (cths j)) →
      MemOK V m0 tg shared.get? Mm →
      ∃ fin, SeqRunIn (InB L) (kernel (nxOf M c p L.cap) ths.size)
          (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm fin ∧
        (∀ j < ths.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 tg res.mem.get? fin.2
  | 0, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    cases h
  | fuel + 1, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums, sh1, ob1⟩, d1, h1, h2⟩ := run_bind_ok h
    clear h
    obtain ⟨hsub1, hob1, hsz, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1
    dsimp only at h2
    split at h2
    · rename_i hany
      cases h2
      refine ⟨hsub1, hob1, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
      exfalso
      obtain ⟨_, _, _, -, -, -, -, -, hend⟩ := hsem1 V mf hcons hobl cths Mm hth hmem
      obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
      have := hend i (by omega)
      rw [getElem!_pos sums i hi] at this
      revert this hfi
      cases sums[i].endAt <;> simp [GEndOK]
    obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
    obtain ⟨hsubRc, hrf⟩ := raceCheck_ok (m0 := m0) hrc
    split at h2
    · rename_i hall
      cases h2
      refine ⟨hsub1.trans hsubRc, fun o ho => Array.mem_append.mpr (.inl (hob1 o ho)),
        fun V mf hcons hobl cths Mm hth hmem => ?_⟩
      obtain ⟨starts, M', S', hseq, hreach, -, hmem', hfp, hend⟩ :=
        hsem1 V mf (hcons.mono hsubRc) (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) cths Mm hth hmem
      have hd : ∀ i < ths.size, ∃ th', S' i = ⟨.done th', 0, #[]⟩ := by
        intro i hi
        have := hend i hi
        have he : sums[i]!.endAt = .done := by
          rw [getElem!_pos sums i (by omega)]; exact pend_eq (Array.all_eq_true.mp hall i (by omega))
        rw [he] at this; exact this
      have hdrf := drf_of (L := L)
        (hrf V mf hcons (fun o ho => hobl o (Array.mem_append.mpr (.inr ho))))
        (n := ths.size) (base := 0) (by omega)
        (fun q hq => by obtain ⟨i, hi, h1, h2⟩ := hfp q hq; exact ⟨i, hi, h1, by simpa using h2⟩)
      refine ⟨(S', M'), .last hseq hdrf.1 hdrf.2 hreach ?_, hd, hmem'⟩
      intro i hi
      obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
      rw [he]; rfl
    split at h2
    · split at h2
      · rename_i prio line pc _ hall
        obtain ⟨hsub2, hob2, hsem2⟩ := runFrom_sim hc hcap hS hinit fuel _ _ _ _ _ _ _ _ h2
        refine ⟨hsub1.trans (hsubRc.trans hsub2),
          fun o ho => hob2 o (Array.mem_append.mpr (.inl (hob1 o ho))), ?_⟩
        intro V mf hcons hobl cths Mm hth hmem
        have hcons2 := hcons.mono hsub2
        have hobl_ob1 : ∀ o ∈ ob1, holds V o.1 :=
          fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inl ho)))
        have hobl_rc : ∀ o ∈ robs, holds V o.1 :=
          fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inr ho)))
        obtain ⟨starts, M', S', hseq, hreach, hframe, hmem', hfp, hend⟩ :=
          hsem1 V mf (hcons2.mono hsubRc) hobl_ob1 cths Mm hth hmem
        have hbar : ∀ i < ths.size, ∃ th', ∃ f, S' i = ⟨.barrier line prio f th', 0, #[]⟩ ∧
            GThOK V kfi sums[i]!.th th' := by
          intro i hi
          have := hend i hi
          have he : sums[i]!.endAt = .barrier prio line pc := by
            rw [getElem!_pos sums i (by omega)]
            exact pend_eq (Array.all_eq_true.mp hall i (by omega))
          rw [he] at this; exact this
        let cths' : Nat → CTh := fun j =>
          if hj : j < ths.size then Classical.choose (hbar j hj) else cths j
        have hc' : ∀ j (hj : j < ths.size), ∃ f,
            S' j = ⟨.barrier line prio f (cths' j), 0, #[]⟩ ∧ GThOK V kfi sums[j]!.th (cths' j) := by
          intro j hj
          simp only [cths', hj, dite_true]
          exact Classical.choose_spec (hbar j hj)
        obtain ⟨fin, hfin, hdone, hmemf⟩ := hsem2 V mf hcons hobl cths' M'
          (fun j hj => by
            obtain ⟨-, -, hg⟩ := hc' j (by simp at hj; omega)
            rw [getElem!_pos sums j (by simp at hj; omega)] at hg
            simpa using hg)
          hmem'
        rw [Array.size_map, hsz] at hfin hdone
        have hdrf := drf_of (L := L) (hrf V mf hcons2 hobl_rc)
          (n := ths.size) (base := 0) (by omega)
          (fun q hq => by obtain ⟨i, hi, h1, h2⟩ := hfp q hq; exact ⟨i, hi, h1, by simpa using h2⟩)
        refine ⟨fin, .next (t := line) hseq hdrf.1 hdrf.2 hreach ?_ ?_, hdone, hmemf⟩
        · intro i hi
          obtain ⟨f, he, -⟩ := hc' i (List.mem_range.mp hi)
          rw [he]; exact ⟨_, rfl⟩
        · have : barFire (kernel (nxOf M c p L.cap) ths.size) S' =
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
              rw [hframe j hj']
              have : ¬ j < ths.size := by omega
              simp [cths', this]
          rw [this]; exact hfin
      · cases h2
    · cases h2

/-- `runFrom` counts the intervals it runs. -/
theorem runFrom_iv : ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (d : Dag) (res : GRes) (d' : Dag),
    (runFrom c L init fuel iv ths shared obls fp).run d = .ok (res, d') → iv < res.intervals
  | 0, iv, ths, shared, obls, fp, d, res, d', h => by simp only [runFrom] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, d, res, d', h => by
    simp only [runFrom] at h
    obtain ⟨⟨sums, sh1, ob1⟩, d1, -, h2⟩ := run_bind_ok h
    dsimp only at h2
    split at h2
    · cases h2; simp
    obtain ⟨robs, d2, -, h2⟩ := run_bind_ok h2
    split at h2
    · cases h2; simp
    split at h2
    · split at h2
      · have := runFrom_iv fuel _ _ _ _ _ _ _ _ h2; omega
      · cases h2
    · cases h2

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
theorem blocks_aux (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {f : IvAcc → STh → DM IvAcc} (hf : StepF c L init f) :
    ∀ (sizes : List Nat) (l : List STh) (acc : IvAcc) (d : Dag) (r : IvAcc) (d' : Dag),
    l.length = sizes.sum → (l.foldlM f acc).run d = .ok (r, d') →
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ r.2.2, holds V o.1) →
    ∀ (cths : Nat → CTh) (Mm : Loc → UInt8),
      (∀ i (hi : i < l.length), GThOK V kfi l[i] (cths (acc.1.size + i))) →
      MemOK V m0 tg acc.2.1.get? Mm →
      ∃ ms : Nat → Loc → UInt8, ms 0 = Mm ∧ MemOK V m0 tg r.2.1.get? (ms sizes.length) ∧
        ∀ g (hg : g < sizes.length), ∃ starts S',
          Seq (proj (kstep (nxOf M c p L.cap)))
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩)
            (List.range sizes[g]) (ms g) starts (ms (g + 1)) ∧
          Reach (proj (kstep (nxOf M c p L.cap))) (List.range sizes[g])
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩, ms g)
            (S', ms (g + 1)) ∧
          (∀ q ∈ starts, ∃ i < sizes[g], q.1 = i ∧ FpOK V L (proj (kstep (nxOf M c p L.cap)))
            (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + (sizes.take g).sum + j)), 0, #[]⟩)
            r.1[acc.1.size + (sizes.take g).sum + i]! q) ∧
          (∀ i < sizes[g], GEndOK V kfi r.1[acc.1.size + (sizes.take g).sum + i]!.endAt
            r.1[acc.1.size + (sizes.take g).sum + i]!.th (S' i))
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
    obtain ⟨startsA, M1, S1, hseqA, hreachA, -, hmemA, hfpA, hendA⟩ :=
      hsemA V mf (Dag.Cons.mono hsubB hcons) (fun o ho => hobl o (hobB o ho)) 0 (List.range s0)
        (fun j => cths (acc.1.size + j)) (fun j => ⟨nxOf M c p L.cap (cths (acc.1.size + j)), 0, #[]⟩)
        Mm (fun i hi => by simp at hi ⊢; omega)
        (fun i hi => by
          have := hth i (by simp at hi; omega)
          simpa using this)
        (fun i hi => rfl) hmem
    obtain ⟨ms', hms0, hmsl, hblk⟩ := blocks_aux hc hcap hS hinit hf sizes (l.drop s0) mid dm r d'
      (by simp; omega) h2 V mf hcons hobl cths M1
      (fun i hi => by
        have := hth (s0 + i) (by simp at hi; omega)
        simpa [hszA, Nat.add_assoc] using this)
      hmemA
    refine ⟨fun g => match g with | 0 => Mm | g + 1 => ms' g, rfl, by simpa using hmsl, ?_⟩
    intro g hg
    cases g with
    | zero =>
      simp only [List.take_zero, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      rw [hlen1, ← List.range_eq_range'] at hseqA
      refine ⟨startsA, S1, by simpa [hms0] using hseqA, by simpa [hms0] using hreachA, ?_, ?_⟩
      · intro q hq
        obtain ⟨i, hi, hq1, hfq⟩ := hfpA q hq
        rw [hlen1] at hi
        refine ⟨i, hi, by simpa using hq1, ?_⟩
        rw [hpreB _ (by omega)]
        simpa using hfq
      · intro i hi
        rw [hpreB _ (by omega)]
        have := hendA i (by rw [hlen1]; exact hi)
        simpa using this
    | succ g =>
      obtain ⟨starts, S', hs, hr, hfp, hend⟩ := hblk g (by simpa using hg)
      have hoff : mid.1.size + (sizes.take g).sum = acc.1.size + ((s0 :: sizes).take (g + 1)).sum := by
        simp only [List.take_succ_cons, List.sum_cons, hszA]; omega
      rw [hoff] at hs hr hfp hend
      exact ⟨starts, S', hs, hr, hfp, hend⟩

-- MAIN

/-- **A threadgroup.** -/
theorem runGroup_sim (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V kfi th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∃ fin, SeqRunIn (InB L) (kernel (nxOf M c p L.cap) th0.size)
          (fun j => ⟨nxOf M c p L.cap (ths j), 0, #[]⟩) Mm fin ∧
        (∀ j < th0.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 tg res.mem.get? fin.2 := by
  unfold runGroup at h
  obtain ⟨hsub, -, hsem⟩ := runFrom_sim (M := M) hc hcap hS hinit _ _ _ _ _ _ _ _ _ h
  refine ⟨hsub, fun V mf hcons hobl ths Mm hth hmem => hsem V mf hcons hobl ths Mm hth ?_⟩
  intro l
  have := hmem l
  simpa [Std.HashMap.get?_eq_getElem?] using this

/-- **Threadgroups without barriers**: a run of one interval, split into consecutive blocks of
`sizes` threads; block `g` starts at thread `(sizes.take g).sum`, on memory `ms g`. -/
theorem runGroup_blocks (hc : c.code = (p.fns.getD kfi default).code) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroup c L init th0).run d = .ok (res, d')) (h1 : res.intervals = 1) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V kfi th0[j] (ths j)) →
      MemOK V m0 tg (fun _ => none) Mm →
      ∀ sizes : List Nat, sizes.sum = th0.size →
      ∃ ms : Nat → Loc → UInt8, ms 0 = Mm ∧ MemOK V m0 tg res.mem.get? (ms sizes.length) ∧
        ∀ g (hg : g < sizes.length), ∃ fin, fin.2 = ms (g + 1) ∧
          SeqRunIn (InB L) (kernel (nxOf M c p L.cap) sizes[g])
            (fun j => ⟨nxOf M c p L.cap (ths ((sizes.take g).sum + j)), 0, #[]⟩) (ms g) fin ∧
          (∀ j < sizes[g], ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
  unfold runGroup at h
  cases hmx : L.maxIntervals with
  | zero => rw [hmx] at h; simp only [runFrom] at h; cases h
  | succ fuel =>
  rw [hmx] at h
  simp only [runFrom] at h
  obtain ⟨⟨sums, sh1, ob1⟩, d1, h1i, h2⟩ := run_bind_ok h
  clear h
  obtain ⟨hsub1, hob1, hsz, hsem1⟩ := interval_sim (M := M) hc hcap hS hinit h1i
  have hemp : ∀ {V : Nat → PBV} {Mm : Loc → UInt8}, MemOK V m0 tg (fun _ => none) Mm →
      MemOK V m0 tg ({} : Std.HashMap Loc Arg).get? Mm := fun hmem l => by
    have := hmem l
    simpa [Std.HashMap.get?_eq_getElem?] using this
  dsimp only at h2
  split at h2
  · rename_i hany
    cases h2
    refine ⟨hsub1, fun V mf hcons hobl cths Mm hth hmem => ?_⟩
    exfalso
    obtain ⟨_, _, _, -, -, -, -, -, hend⟩ := hsem1 V mf hcons hobl cths Mm hth (hemp hmem)
    obtain ⟨i, hi, hfi⟩ := Array.any_eq_true.mp hany
    have := hend i (by omega)
    rw [getElem!_pos sums i hi] at this
    revert this hfi
    cases sums[i].endAt <;> simp [GEndOK]
  obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
  obtain ⟨hsubRc, hrf⟩ := raceCheck_ok (m0 := m0) hrc
  split at h2
  · rename_i hall
    cases h2
    refine ⟨hsub1.trans hsubRc, fun V mf hcons hobl ths Mm hth hmem sizes hsum => ?_⟩
    obtain ⟨f, hf, hfold⟩ := runInterval_fold h1i
    obtain ⟨ms, hms0, hmsl, hblk⟩ := blocks_aux (M := M) hc hcap hS hinit hf sizes th0.toList (#[], {}, #[]) d _ _
      (by simp [hsum]) hfold V mf (hcons.mono hsubRc)
      (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) ths Mm
      (fun i hi => by simpa using hth i (by simpa using hi)) (hemp hmem)
    refine ⟨ms, hms0, hmsl, fun g hg => ?_⟩
    obtain ⟨starts, S', hseq, hreach, hfp, hend⟩ := hblk g hg
    simp only [List.size_toArray, List.length_nil, Nat.zero_add] at hseq hreach hfp hend
    have hbound : (sizes.take g).sum + sizes[g] ≤ sums.size := by
      rw [← take_sum_succ sizes g hg, hsz, ← hsum]; exact take_sum_le _ _
    have hd : ∀ i < sizes[g], ∃ th', S' i = ⟨.done th', 0, #[]⟩ := by
      intro i hi
      have := hend i hi
      have he : sums[(sizes.take g).sum + i]!.endAt = .done := by
        rw [getElem!_pos sums _ (by omega)]
        exact pend_eq (Array.all_eq_true.mp hall _ (by omega))
      rw [he] at this; exact this
    have hdrf := drf_of (L := L)
      (hrf V mf hcons (fun o ho => hobl o (Array.mem_append.mpr (.inr ho))))
      (n := sizes[g]) (base := (sizes.take g).sum) hbound hfp
    refine ⟨(S', ms (g + 1)), rfl, .last hseq hdrf.1 hdrf.2 hreach ?_, hd⟩
    intro i hi
    obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi)
    rw [he]; rfl
  split at h2
  · split at h2
    · have := runFrom_iv _ _ _ _ _ _ _ _ _ h2; omega
    · cases h2
  · cases h2

end

end AIRLean.Prove
