import AIRLean.Prove.RunSemCore
import AIRLean.Prove.RunSemMem
import AIRLean.Prove.RunSemMerge

/-!
# One thread's barrier interval in prove mode

Top-level symbolic exploration and thread simulation (`ex_diamond`, `exploreUntil_sim`,
`explore_sim`, `exploreUntil_noJoin`, `thread_sim`). Core definitions and control-flow/load/store/
gather lemmas live in `Prove/RunSemCore.lean`, scatter/private/bulk/`simdgroup_matrix` lemmas in
`Prove/RunSemMem.lean`, and path-merge/join lemmas in `Prove/RunSemMerge.lean`.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc MTh kstep writeN)

/-! ## Diamond IPDOM merge (`ex_join_stop`, `ex_diamond`) and `exploreUntil_sim` -/

section Diamond
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

local macro "dm_throw" h:ident : tactic =>
  `(tactic| (split at $h:ident; rotate_left; · first | exact (DM.throw_ok $h:ident).elim | exact (DM.throw_ok (DM.bind_ok $h:ident).choose_spec.choose_spec.1).elim))

local macro "step_fault" h:ident : tactic =>
  `(tactic| (split at $h:ident; · (rcases DM.pure_ok $h:ident with ⟨h1, h2⟩; subst h1; subst h2; apply ex_step_fault <;> assumption)))

local macro "priv_alloc" h:ident th1:ident al:ident hlo:ident hhi:ident ha_eq:ident : tactic =>
  `(tactic| (
    dm_throw $h:ident
    obtain ⟨$hlo:ident, $hhi:ident⟩ : ($th1:ident).priv.base ≤ $al:ident ∧
        $al:ident < ($th1:ident).priv.base + ($th1:ident).priv.allocs.size := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using
        ‹(decide (($th1:ident).priv.base ≤ $al:ident) && decide ($al:ident < ($th1:ident).priv.base + ($th1:ident).priv.allocs.size)) = true›
    have $ha_eq:ident : ($th1:ident).priv.allocs[$al:ident - ($th1:ident).priv.base]! =
        ($th1:ident).priv.allocs[$al:ident - ($th1:ident).priv.base]'(by omega) :=
      getElem!_pos ($th1:ident).priv.allocs ($al:ident - ($th1:ident).priv.base) (by omega)))

/-- Stopping at the target join point `(sfn, spc, sdp)` of `exploreUntil`. -/
theorem ex_join_stop {sfn spc sdp : Nat} {pa : Path} {d : Dag} :
    ExOK M c p L shared tg m0 (some (sfn, spc, sdp)) pa d d #[(pa, .join sfn spc sdp)] := by
  refine ⟨Dag.Sub.refl _, fun q hq => ?_, fun V mf _ => ⟨fun h => ⟨_, Array.mem_singleton.mpr rfl, h⟩,
    by simp, fun q hq l => by rw [Array.mem_singleton.mp hq]; exact ⟨id, id⟩,
    fun q hq _ _ _ th Mm hth hmem _ hcont => ?_⟩⟩
  · rw [Array.mem_singleton.mp hq]
    exact ⟨Ext.refl pa, ⟨by simp, by simp⟩⟩
  · rw [Array.mem_singleton.mp hq] at hcont ⊢
    exact ⟨hcont sfn spc sdp th rfl hth, 0, _, Mm, fun _ => False, fun _ => False,
      GroupLink.Steps.refl _ _ _ _, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => by simp at h, hmem, fun _ _ => rfl, ⟨th, rfl, hth⟩⟩

set_option maxHeartbeats 600000 in
/-- Merging an acyclic diamond `(pT, pF)` at join point `(pa.th.fn, jpc, pa.th.stack.length)` and
continuing symbolically from the merged path `pm`. -/
theorem ex_diamond (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {stop : Option (Nat × Nat × Nat)} {pa pm : Path} {d d' d2 d3 d4 dM d1 : Dag}
    {a b ps : Array (Path × PEnd)} {x nx : Arg} {t f : STh} {jpc : Nat}
    {obls' : Array (Arg × String)} {visits' : Std.HashMap (Nat × Nat) Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.branch x t f, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hnx : d'.not1 x = (d2, nx))
    (IHa : ExOK M c p L shared tg m0 (some (pa.th.fn, jpc, pa.th.stack.length))
      { pa with th := t, conds := pa.conds.push x, obls := #[], regions := #[], visits := visits' } d2 d3 a)
    (IHb : ExOK M c p L shared tg m0 (some (pa.th.fn, jpc, pa.th.stack.length))
      { pa with th := f, conds := pa.conds.push nx, obls := #[], regions := #[], visits := visits' } d3 d4 b)
    (hmj : (tryMergeJoin shared init { pa with obls := obls', visits := visits' } (a ++ b) pa.th.fn jpc pa.th.stack.length).run d4 =
      .ok (.merged pm, dM))
    (IHm : ExOK M c p L shared tg m0 stop pm dM d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨sn, vn⟩ := not1_val hnx
  obtain ⟨sa, hexta, halla⟩ := IHa
  obtain ⟨sb, hextb, hallb⟩ := IHb
  obtain ⟨sm2, hext2, hall2⟩ := IHm
  let p0 : Path := { pa with obls := obls', visits := visits' }
  let want := PEnd.join pa.th.fn jpc pa.th.stack.length
  obtain ⟨hallWant, acc, d4a, hlive_pos, hfold, hbuild⟩ := tryMergeJoin_ok (m0 := m0) hmj
  obtain ⟨sfold, hO0, hR0, hRd1, hG0, hG1, hOb, ⟨ys, hsubY, hmapY, hinY⟩, hlvY⟩ :=
    mergeJoin_fold (m0 := m0) (acc0 := { obls := p0.obls, reads := p0.reads, regions := p0.regions, live := #[] })
      rfl hfold
  unfold mergeJoinBuild at hbuild
  obtain ⟨thM, d4b, hthM, hbuild⟩ := DM.bind_ok hbuild
  obtain ⟨writes, d4c, hwrs, hbuild⟩ := DM.bind_ok hbuild
  obtain ⟨wcond, d4d, hwcs, hbuild⟩ := DM.bind_ok hbuild
  obtain ⟨rcond, d4e, hrcs, hpure⟩ := DM.bind_ok hbuild
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
  obtain ⟨s4b, vthM⟩ := mergeTh_ok (m0 := m0) hthM
  obtain ⟨s4c, hwl, vw⟩ := DM.mapM_ok (WrP m0 tg shared acc.live)
    (fun l d e d' h => write_entry hinit h)
    (fun _ _ _ _ hp hs => wrP_mono hp hs) _ _ _ _ hwrs
  obtain ⟨s4d, vwc⟩ := cond_fold_ok (m0 := m0) (·.wcond) _ p0.wcond _ _ _ hwcs
  obtain ⟨s4e, vrc⟩ := cond_fold_ok (m0 := m0) (·.rcond) _ p0.rcond _ _ _ hrcs
  have sm : d4.Sub dM := sfold.trans (s4b.trans (s4c.trans (s4d.trans s4e)))
  have hlenY : acc.live.size = ys.length := by have := congrArg List.length hmapY; simpa using this
  have hli : ∀ i (h1 : i < acc.live.size) (h2 : i < ys.length), acc.live[i].1 = ys[i].1 := by
    intro i h1 h2; have := congrArg (fun l => l[i]?) hmapY
    simp only [List.getElem?_map, Array.getElem?_toList] at this
    rw [Array.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this; simpa using this
  have hlive_mem : ∀ i (hi : i < acc.live.size), ∃ q ∈ a ++ b, q.1 = acc.live[i].1 := fun i hi =>
    ⟨ys[i]'(by omega), Array.mem_toList_iff.mp (hsubY.subset (List.getElem_mem _)), (hli i hi (by omega)).symm⟩
  have hlive_ext_cond : ∀ q ∈ a ++ b, ∃ cs, q.1.conds = pa.conds ++ cs := fun q hq => by
    rcases Array.mem_append.mp hq with hqa | hqb
    · obtain ⟨cs, hcs⟩ := (hexta q hqa).1.conds; exact ⟨#[x] ++ cs, by rw [hcs]; simp⟩
    · obtain ⟨cs, hcs⟩ := (hextb q hqb).1.conds; exact ⟨#[nx] ++ cs, by rw [hcs]; simp⟩
  have hlive_worder : ∀ q ∈ a ++ b, ∀ l ∈ pa.worder, l ∈ q.1.worder := fun q hq l hl => by
    rcases Array.mem_append.mp hq with hqa | hqb
    · exact (hexta q hqa).1.worder l hl
    · exact (hextb q hqb).1.worder l hl
  let worder := writeOrder acc.live
  let wmap := writes.foldl (fun (m : Std.HashMap Loc Arg) (l, v) => m.insert l v) {}
  have hwmap_inv : ∀ l, l ∈ worder ↔ wmap.contains l := fun l => by
    rw [wmap_fold_contains]
    constructor
    · intro hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hl)
      have hj' : j < writes.length := by rw [hwl]; exact hj
      exact ⟨writes[j], List.getElem_mem hj', (vw j hj' hj).1⟩
    · rintro ⟨e, he, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hj' : j < worder.toList.length := by rw [← hwl]; exact hj
      rw [(vw j hj hj').1]; exact Array.mem_toList_iff.mp (List.getElem_mem hj')
  let pmVal : Path := Path.mk thM p0.conds acc.obls wmap worder wcond acc.reads rcond acc.regions
    (acc.live.foldl (fun (acc : Std.HashMap (Nat × Nat) Nat) (q, _) =>
      q.visits.fold (fun m k v => m.insert k (max (m.getD k 0) v)) acc) p0.visits) 3
  have hpm_ext : Ext pa pmVal := by
    refine ⟨⟨#[], by simp [pmVal, p0]⟩, fun o ho => hO0 o (hobl o ho), fun l hl => ?_,
      fun l hl => hR0 l hl, fun r hr => hG0 r hr, fun _ => hwmap_inv⟩
    obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem 0 hlive_pos
    exact writeOrder_mem (live := acc.live) (pe := acc.live[0]) (Array.getElem_mem hlive_pos)
      (by rw [← hq0eq]; exact hlive_worder q0 hq0 l hl)
  refine ⟨hsub.trans (sn.trans (sa.trans (sb.trans (sm.trans sm2)))),
    fun q hq => ⟨hpm_ext.trans (hext2 q hq).1, (hext2 q hq).2⟩, fun V mf hV => ?_⟩
  have hVd4e := hV.mono sm2; have hVd4d := hVd4e.mono s4e; have hVd4c := hVd4d.mono s4d
  have hVd4b := hVd4c.mono s4c; have hVd4a := hVd4b.mono s4b; have hVd4 := hVd4a.mono sfold
  have hVd3 := hVd4.mono sb; have hVd2 := hVd3.mono sa
  have hnot := vn V m0 mf hVd2
  obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hVd3
  obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hVd4
  obtain ⟨cov2, pw2, hwm2, fol2⟩ := hall2 V mf hV
  have hcond_pm : ∀ (f : Path → Std.HashMap Loc Arg) (ls : List Loc) (m : Std.HashMap Loc Arg),
      (∀ i0, Pick V (acc.live.map (·.2)) acc.live.size i0 →
        (∀ l ∈ ls, holds V (m.getD l (.imm 0)) ↔ holds V ((f acc.live[i0]!.1).getD l (.imm 0))) ∧
        (∀ l ∉ ls, m.get? l = (f p0).get? l)) →
      (∀ q ∈ a ++ b, ∀ l, holds V ((f pa).getD l (.imm 0)) → holds V ((f q.1).getD l (.imm 0))) →
      f p0 = f pa →
      ∀ l, holds V ((f pa).getD l (.imm 0)) → holds V (m.getD l (.imm 0)) := by
    intro f ls m hvm hmono hp0 l hl
    obtain ⟨i0, hpick⟩ := exists_pick V (acc.live.map (·.2)) hlive_pos
    obtain ⟨hinM, houtM⟩ := hvm i0 hpick
    by_cases hmem : l ∈ ls
    · rw [hinM l hmem]; obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem i0 hpick.1
      rw [getElem!_pos acc.live i0 hpick.1, ← hq0eq]; exact hmono q0 hq0 l hl
    · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, houtM l hmem, hp0]
      simpa [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?] using hl
  have hwc_pm := hcond_pm (·.wcond) worder.toList wcond (vwc V mf hVd4d)
    (fun q hq l => by rcases Array.mem_append.mp hq with hqa | hqb; exact (hwma q hqa l).1; exact (hwmb q hqb l).1) rfl
  have hrc_pm := hcond_pm (·.rcond) acc.reads.toList rcond (vrc V mf hVd4e)
    (fun q hq l => by rcases Array.mem_append.mp hq with hqa | hqb; exact (hwma q hqa l).2; exact (hwmb q hqb l).2) rfl
  refine ⟨cov2, pw2, fun q hq l => ⟨fun hl => (hwm2 q hq l).1 (hwc_pm l hl), fun hl => (hwm2 q hq l).2 (hrc_pm l hl)⟩,
    fun q2 hq2 hpc2 hob2 hnf2 th Mm hth hmem hw hcont2 => ?_⟩
  have hpc_pa : PC V pa := PC.of_ext (hpm_ext.trans (hext2 q2 hq2).1) hpc2
  have hob_acc : ∀ o ∈ acc.obls, holds V o.1 := fun o ho => hob2 o ((hext2 q2 hq2).1.obls o ho)
  obtain ⟨hob_p0, hob_arms⟩ := hOb V mf hVd4a hob_acc
  obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (sn.trans (sa.trans (sb.trans (sm.trans sm2)))) hV hob_p0 hth
  have pct : ∀ q ∈ a, PC V q.1 → holds V x := fun q hq h => PC.of_ext (hexta q hq).1 h x (by simp)
  have pcf : ∀ q ∈ b, PC V q.1 → ¬ holds V x := fun q hq h => hnot.mp (PC.of_ext (hextb q hq).1 h nx (by simp))
  have hpw_ab : (a ++ b).toList.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) := by
    rw [Array.toList_append, List.pairwise_append]
    exact ⟨pwa, pwb, fun q hq q' hq' ⟨h1, h2⟩ =>
      pcf q' (Array.mem_toList_iff.mp hq') h2 (pct q (Array.mem_toList_iff.mp hq) h1)⟩
  have hq1_ex : ∃ q1 ∈ a ++ b, PC V q1.1 ∧
      ((q1 ∈ a ∧ (x.val V 1).getLsbD 0 = true) ∨ (q1 ∈ b ∧ (x.val V 1).getLsbD 0 = false)) := by
    by_cases hxV : holds V x
    · obtain ⟨q1, hq1, hpc1⟩ := cova fun y hy => by
        simp only [Array.mem_push] at hy
        rcases hy with hy | rfl
        · exact hpc_pa y hy
        · exact hxV
      exact ⟨q1, Array.mem_append_left _ hq1, hpc1, .inl ⟨hq1, hxV⟩⟩
    · obtain ⟨q1, hq1, hpc1⟩ := covb fun y hy => by
        simp only [Array.mem_push] at hy
        rcases hy with hy | rfl
        · exact hpc_pa y hy
        · exact hnot.mpr hxV
      exact ⟨q1, Array.mem_append_right _ hq1, hpc1, .inr ⟨hq1, by simpa [holds] using hxV⟩⟩
  obtain ⟨q1, hq1_ab, hpc1, hq1_side⟩ := hq1_ex
  have hrel1 : RelPC V pa.conds.size q1.1 := (relPC_iff_pc (hlive_ext_cond q1 hq1_ab) hpc_pa).mpr hpc1
  obtain ⟨hq1_obls, hq1_nf⟩ := hob_arms q1 (Array.mem_toList_iff.mpr hq1_ab) hrel1
  have hq1_end : q1.2 = want := by
    rw [Array.all_eq_true] at hallWant
    obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hq1_ab)
    have hokW := hallWant idx (by simpa using hidx)
    rw [← Array.getElem_toList (h := by simpa using hidx), hidxEq, Bool.or_eq_true, PEnd.beq_join_iff] at hokW
    rcases hokW with hEq | hFlt
    · exact hEq
    · cases hq2 : q1.2 with | fault why => exact (hq1_nf why hq2).elim | _ => rw [hq2] at hFlt; cases hFlt
  obtain ⟨i0, hi0, hi0l, hl0, _, hpick⟩ := live_pick_spec (Pred := PC V) hmapY
    (fun i hi => by
      obtain ⟨qi, hqi, hqieq⟩ := hlive_mem i hi
      rw [getElem!_pos acc.live i hi, hlvY i hi V mf hVd4a, ← hqieq]
      exact relPC_iff_pc (hlive_ext_cond qi hqi) hpc_pa)
    (hpw_ab.sublist hsubY) (hinY q1 (Array.mem_toList_iff.mpr hq1_ab) hq1_nf) hpc1
  -- Continuation for `fola`/`folb`: `q1` ends at `.join`, and `fol2` runs from `pmVal`.
  have hcont1 : ∀ fn pc dp th_end, q1.2 = .join fn pc dp → GThOK V q1.1.th th_end →
      ∀ f, L.cap - th_end.t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f th_end = nxOf M c p L.cap th_end := fun _ _ _ th_end _ hth_end => by
    have hth_pm : GThOK V pmVal.th th_end :=
      vthM (by simp) (fun _ h => by simp at h) V mf hVd4b i0 hpick th_end (by rwa [hl0])
    let M_canon : Loc → UInt8 := fun l =>
      match PView pmVal shared l with | some a => UInt8.ofNat (a.val V 8).toNat | none => m0 l
    have hmem_canon : MemOK V m0 tg (PView pmVal shared) M_canon := fun l => by
      cases hv : PView pmVal shared l with
      | none => simp [M_canon, hv]
      | some a => simp only [M_canon, hv, UInt8.ofNat]; have := BitVec.isLt (a.val V 8); simp
    exact (fol2 q2 hq2 hpc2 hob2 hnf2 th_end M_canon hth_pm hmem_canon hwmap_inv hcont2).1
  have hfol1 : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) ∧
      ∃ k1 x1 M1 W1 R1,
        GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
          (⟨nxOf M c p L.cap { th with t := t' }, 0, #[]⟩, Mm) k1 (x1, M1) W1 R1 ∧
        (∀ a, W1 a → a ∈ q1.1.worder ∧ holds V (q1.1.wcond.getD a (.imm 0))) ∧
        (∀ a, R1 a → (a ∈ q1.1.reads ∧ holds V (q1.1.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ q1.1.regions) ∧
        (∀ a, W1 a ∨ R1 a → InB L a) ∧ MemOK V m0 tg (PView q1.1 shared) M1 ∧
        (∀ a, a ∉ q1.1.worder → M1 a = Mm a) ∧ EndOK (nxOf M c p L.cap) V q1.1 q1.2 x1 := by
    rcases hq1_side with ⟨hqa, hxt⟩ | ⟨hqb, hxf⟩
    · simp only [hxt, Bool.cond_true] at hok
      exact fola q1 hqa hpc1 hq1_obls hq1_nf { th with t := t' } Mm
        ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).1⟩ hmem hw hcont1
    · simp only [hxf, Bool.cond_false] at hok
      exact folb q1 hqb hpc1 hq1_obls hq1_nf { th with t := t' } Mm
        ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).2⟩ hmem hw hcont1
  obtain ⟨hgo1, k1, x1, M1, W1, R1, hstp1, hW1, hR1, hB1, hM1, hun1, hend1⟩ := hfol1
  obtain ⟨hgo_pa, hn⟩ := go_of_next hth.stage hth.spin hth.cap hlt he hgo1
  rw [hq1_end] at hend1
  obtain ⟨th_mid, rfl, hth_mid_q1⟩ := hend1
  have hth_mid : GThOK V pmVal.th th_mid :=
    vthM (by simp) (fun _ h => by simp at h) V mf hVd4b i0 hpick th_mid (by rwa [hl0])
  have hwq1 : WInv q1.1 := by
    rcases hq1_side with ⟨hqa, _⟩ | ⟨hqb, _⟩
    · exact (hexta q1 hqa).1.winv hw
    · exact (hextb q1 hqb).1.winv hw
  have hq1_wo_sub : ∀ l, l ∈ q1.1.worder → l ∈ worder := fun l hl =>
    writeOrder_mem (live := acc.live) (pe := acc.live[i0]'hi0l)
      (Array.getElem_mem hi0l) (by rw [← getElem!_pos acc.live i0 hi0l, hl0]; exact hl)
  have hmem_pm : MemOK V m0 tg (PView pmVal shared) M1 := fun l => by
    have hQ : ∀ e ∈ writes, e.1 = l → (M1 l).toNat = (e.2.val V 8).toNat := by
      intro e he hel; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
      rw [h3 V mf hVd4c i0 hpick, hl0, ← hel, h1]
      exact memOK_cb hM1 fun hnone => by
        have := h2 i0 hi0l; rw [← getElem!_pos acc.live i0 hi0l, hl0] at this; exact this hnone
    obtain ⟨hg1, hg2⟩ := wmap_fold_spec writes {} l (fun b => (M1 l).toNat = (b.val V 8).toNat) hQ
    by_cases hlW : l ∈ worder
    · obtain ⟨b, hb, hqb⟩ := hg1 ((wmap_fold_contains writes l).mp ((hwmap_inv l).mp hlW))
      have hview : PView pmVal shared l = some b := by simp only [PView, pmVal, wmap, hb]; rfl
      rw [hview]; exact hqb
    · have hneW : ∀ e ∈ writes, e.1 ≠ l := fun e he hel =>
        hlW ((hwmap_inv l).mpr ((wmap_fold_contains writes l).mpr ⟨e, he, hel⟩))
      have hnone : wmap.get? l = none := by
        simp only [wmap, hg2 hneW, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
      have hview : PView pmVal shared l = shared.get? l := by simp only [PView, pmVal, hnone]; rfl
      rw [hview]; have hv := hM1 l; rw [view_notin hwq1 (fun h => hlW (hq1_wo_sub l h))] at hv; exact hv
  obtain ⟨_, k2, x2, M2, W2, R2, hstp2, hW2, hR2, hB2, hM2, hun2, hend2⟩ :=
    fol2 q2 hq2 hpc2 hob2 hnf2 th_mid M1 hth_mid hmem_pm hwmap_inv hcont2
  refine ⟨hgo_pa, k1 + k2, x2, M2, fun a => W1 a ∨ W2 a, fun a => R1 a ∨ R2 a,
    by rw [hn]; exact GroupLink.Steps.trans _ hstp1 hstp2, ?_, ?_, ?_, hM2, ?_, hend2⟩
  · rintro l (h1 | h2)
    · obtain ⟨hl_wo, hl_wc⟩ := hW1 l h1; have hl_pm := hq1_wo_sub l hl_wo
      refine ⟨(hext2 q2 hq2).1.worder l hl_pm, (hwm2 q2 hq2 l).1 ?_⟩
      rw [(vwc V mf hVd4d i0 hpick).1 l (Array.mem_toList_iff.mpr hl_pm), hl0]; exact hl_wc
    · exact hW2 l h2
  · rintro l (h1 | h2)
    · rcases hR1 l h1 with ⟨hr, hrc⟩ | hrg
      · have hl_rd := hRd1 q1 (Array.mem_toList_iff.mpr hq1_ab) l hr
        refine .inl ⟨(hext2 q2 hq2).1.reads l hl_rd, (hwm2 q2 hq2 l).2 ?_⟩
        rw [(vrc V mf hVd4e i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]; exact hrc
      · exact .inr ((hext2 q2 hq2).1.regions _ (hG1 q1 (Array.mem_toList_iff.mpr hq1_ab) _ hrg))
    · exact hR2 l h2
  · rintro l ((h1 | h2) | (h1 | h2))
    · exact hB1 l (.inl h1)
    · exact hB2 l (.inl h2)
    · exact hB1 l (.inr h1)
    · exact hB2 l (.inr h2)
  · intro l hl
    rw [hun2 l hl, hun1 l (fun h => hl ((hext2 q2 hq2).1.worder l (hq1_wo_sub l h)))]


private theorem ex_branch_arm (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {x : Arg} {t f : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.branch x t f, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IHany : ∀ stop' pb d_i d_o ps_i,
      (exploreUntil c L shared init stop' fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop' pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let nx ← dm (·.not1 x)
        if pa'.conds.contains x then
          exploreUntil c L shared init stop fuel { pa' with th := t }
        else if pa'.conds.contains nx then
          exploreUntil c L shared init stop fuel { pa' with th := f }
        else
          let k := (pa'.th.fn, pa'.th.pc)
          let cnt := pa'.visits.getD k 0
          if cnt ≥ L.maxVisits then
            pure #[pathFault pa' "symbolic loop unroll bound exceeded"]
          else
            let visits' := pa'.visits.insert k (cnt + 1)
            let maxPc : Option Nat := stop.bind fun (sfn, spc, sdp) =>
              if pa'.th.fn == sfn && pa'.th.stack.length == sdp then some spc else none
            let code := (c.fns.getD pa'.th.fn default).code
            let merged? ← (show DM JoinMerge from do
              match diamondJoin code pa'.th.pc t.pc f.pc maxPc with
              | some jpc =>
                if t.fn == pa'.th.fn && f.fn == pa'.th.fn &&
                   t.stack.length == pa'.th.stack.length && f.stack.length == pa'.th.stack.length then
                  let stopJ := some (pa'.th.fn, jpc, pa'.th.stack.length)
                  let pT : Path := { pa' with th := t, conds := pa'.conds.push x, obls := #[], regions := #[], visits := visits' }
                  let pF : Path := { pa' with th := f, conds := pa'.conds.push nx, obls := #[], regions := #[], visits := visits' }
                  let a ← exploreUntil c L shared init stopJ fuel pT
                  let b ← exploreUntil c L shared init stopJ fuel pF
                  if a.size + b.size > L.maxPaths then throw "too many paths"
                  tryMergeJoin shared init { pa' with visits := visits' } (a ++ b) pa'.th.fn jpc pa'.th.stack.length
                else pure .fallback
              | none => pure .fallback)
            match merged? with
            | .merged pm => exploreUntil c L shared init stop fuel pm
            | .allFault pm => pure #[pathFault pm "every path in diamond faults"]
            | .fallback =>
              let a ← exploreUntil c L shared init stop fuel { pa' with th := t, conds := pa'.conds.push x, visits := visits' }
              let b ← exploreUntil c L shared init stop fuel { pa' with th := f, conds := pa'.conds.push nx, visits := visits' }
              if a.size + b.size > L.maxPaths then throw "too many paths"
              pure (a ++ b))).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  have IH := IHany stop
  dsimp only at hx
  obtain ⟨nx, d2, hn, hx⟩ := DM.bind_ok hx
  by_cases hcx : pa.conds.contains x = true
  · simp only [hcx, ↓reduceIte] at hx
    exact ex_branch_pruned hc hcap true hstep hsteps (DM.dm_ok hn)
      (Array.contains_iff_mem.mp hcx) (IH _ _ _ _ hx)
  have hcxF : pa.conds.contains x = false := Bool.eq_false_iff.mpr hcx
  simp only [hcxF, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases hcnx : pa.conds.contains nx = true
  · simp only [hcnx, ↓reduceIte] at hx
    exact ex_branch_pruned hc hcap false hstep hsteps (DM.dm_ok hn)
      (Array.contains_iff_mem.mp hcnx) (IH _ _ _ _ hx)
  have hcnxF : pa.conds.contains nx = false := Bool.eq_false_iff.mpr hcnx
  simp only [hcnxF, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases hcnt : pa.visits.getD (pa.th.fn, pa.th.pc) 0 ≥ L.maxVisits
  · simp only [hcnt, ↓reduceIte] at hx
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    obtain ⟨hsub, hobl⟩ := step_ext hstep
    obtain ⟨sn, _⟩ := not1_val (DM.dm_ok hn)
    exact ex_fault (hsub.trans sn) (Ext.of_obls hobl) rfl rfl (fun _ _ h => h)
  simp only [hcnt, ↓reduceIte] at hx
  let visits' := pa.visits.insert (pa.th.fn, pa.th.pc) (pa.visits.getD (pa.th.fn, pa.th.pc) 0 + 1)
  have hfallback : ∀ (dM : Dag), d2.Sub dM →
      (do
        let a ← exploreUntil c L shared init stop fuel
          { pa with th := t, conds := pa.conds.push x, obls := obls', visits := visits' }
        let b ← exploreUntil c L shared init stop fuel
          { pa with th := f, conds := pa.conds.push nx, obls := obls', visits := visits' }
        if a.size + b.size > L.maxPaths then (do throw "too many paths"; pure (a ++ b))
        else pure (a ++ b)).run dM = .ok (ps, d1) →
      ExOK M c p L shared tg m0 stop pa d d1 ps := by
    intro dM hsM hfb
    obtain ⟨a, d3, ha, hfb⟩ := DM.bind_ok hfb
    obtain ⟨b, d4, hb, hfb⟩ := DM.bind_ok hfb
    split at hfb
    · exact (DM.throw_ok (DM.bind_ok hfb).choose_spec.choose_spec.1).elim
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hfb
    exact ex_branch hc hcap hstep hsteps (DM.dm_ok hn) hsM (IH _ _ _ _ ha) (IH _ _ _ _ hb)
  obtain ⟨merged?, dM, hdj, hx1⟩ := DM.bind_ok hx
  cases hdj_opt : diamondJoin (c.fns.getD pa.th.fn default).code pa.th.pc t.pc f.pc
      (stop.bind fun (sfn, spc, sdp) => if pa.th.fn == sfn && pa.th.stack.length == sdp then some spc else none) with
  | none =>
    rw [hdj_opt] at hdj
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hdj
    exact hfallback dM (Dag.Sub.refl _) hx1
  | some jpc =>
    rw [hdj_opt] at hdj
    by_cases hsame : (t.fn == pa.th.fn && f.fn == pa.th.fn &&
        t.stack.length == pa.th.stack.length && f.stack.length == pa.th.stack.length) = true
    · simp only [hsame, ↓reduceIte] at hdj
      obtain ⟨a, d3, ha, hdj⟩ := DM.bind_ok hdj
      obtain ⟨b, d4, hb, hdj⟩ := DM.bind_ok hdj
      split at hdj
      · exact (DM.throw_ok (DM.bind_ok hdj).choose_spec.choose_spec.1).elim
      have hIa := IHany _ _ _ _ _ ha
      have hIb := IHany _ _ _ _ _ hb
      cases merged? with
      | merged pm =>
        exact ex_diamond hc hcap hinit hstep hsteps (DM.dm_ok hn) hIa hIb hdj (IH _ _ _ _ hx1)
      | allFault pm =>
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx1
        obtain ⟨acc, sfold, ⟨hO0, hR0, _, hG0, _⟩, rfl⟩ := tryMergeJoin_ok (m0 := m0) hdj
        obtain ⟨hsub, hobl⟩ := step_ext hstep; obtain ⟨sn, _⟩ := not1_val (DM.dm_ok hn)
        exact ex_fault (hsub.trans (sn.trans (hIa.1.trans (hIb.1.trans sfold))))
          ⟨⟨#[], by simp⟩, fun o ho => hO0 o (hobl o ho), fun _ h => h, hR0, hG0, id⟩ rfl rfl (fun _ _ h => h)
      | fallback =>
        exact hfallback dM (hIa.1.trans (hIb.1.trans (tryMergeJoin_ok (m0 := m0) hdj))) hx1
    · have hsameF : (t.fn == pa.th.fn && f.fn == pa.th.fn &&
          t.stack.length == pa.th.stack.length && f.stack.length == pa.th.stack.length) = false :=
        Bool.eq_false_iff.mpr hsame
      simp only [hsameF, Bool.false_eq_true, ↓reduceIte] at hdj
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hdj
      exact hfallback dM (Dag.Sub.refl _) hx1

private theorem ex_coll_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {site prio : Nat} {coll : Group.Coll} {args : Array SV}
    {dst : Option Nat} {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.coll site prio coll args dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hx : (pure #[({ pa with obls := obls', th := th1 }, PEnd.coll site prio coll args dst th1.pc)] :
      DM (Array (Path × PEnd))).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
  refine ex_end hc hcap hstep hsteps (by simp)
    fun V mf hV hob hnf th hth hlt hs => ?_
  obtain ⟨t', cargs, hcase, hok⟩ := hs
  rcases hcase with ⟨rfl, rfl, rfl, bargs, he⟩ | ⟨name, rty, consts, he, hco, hargs, hvoid, hnvoid⟩
  · have hnx := GroupLink.next_coll_barrier (M := M) (Concrete.ops c.L c.ftz) p
      (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he
    refine ⟨fun f hf => ?_, { th with t := t', pm := th.pm }, #[], _,
      by unfold nxOf; rw [hnx], trivial, ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_stop hth he (step_lane hstep)⟩,
      fun s hs' _ => gth_resumed_none hs' hs'.t hs'.lane⟩
    cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_coll_barrier (M := M) (Concrete.ops c.L c.ftz) p
        (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he f'
  · have hnx := GroupLink.next_coll_simd (M := M) (Concrete.ops c.L c.ftz) p
      (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he hco
    refine ⟨fun f hf => ?_, { th with t := t', pm := th.pm }, cargs, _,
      by unfold nxOf; rw [hnx], hargs, ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_stop hth he (step_lane hstep)⟩, fun s hs' o => ?_⟩
    · cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog]
        exact GroupLink.go_coll_simd (M := M) (Concrete.ops c.L c.ftz) p
          (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he hco f'
    · cases hv : (rty == .void) with
      | true =>
        have hdst : dst = none := hvoid hv
        subst hdst
        simp only [↓reduceIte]
        have hg := gth_resumed_none hs' hs'.t hs'.lane
        exact ⟨hg.t, hg.stage, hg.spin, hg.cap, hg.lane⟩
      | false =>
        have hdst : dst = some t'.pending := hnvoid hv
        subst hdst
        intro sv' hsv'
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hg := gth_resumed_some hs' hs'.t rfl hsv' hs'.lane
        exact ⟨hg.t, hg.stage, hg.spin, hg.cap, hg.lane⟩

private theorem ex_matLoad_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ety : Ty} {vn : Nat} {p0 p1 : SV} {dst : Nat} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matLoad ety vn p0 p1 dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr as al off0 := p0 | throw "simdgroup_matrix load address"
        let .ptr as1 al1 off1 := p1 | throw "simdgroup_matrix load address"
        unless as == as1 && al == al1 && 0 < as && as ≤ 3 && 2 ≤ vn do
          throw "simdgroup_matrix load address"
        let some S := L.sizes.get? (as, al) | throw "simdgroup_matrix load from an unknown allocation"
        let some (n, mk) := scalarOf ety | throw "simdgroup_matrix load element type"
        match ← matLoadElem shared init as al S n mk off0 pa' with
        | .error why => pure #[pathFault pa' why]
        | .ok (v0, p') =>
          match ← matLoadElem shared init as al S n mk off1 p' with
          | .error why => pure #[pathFault p' why]
          | .ok (v1, p'') =>
            let rv := SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)
            exploreUntil c L shared init stop fuel
              { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst rv } })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i as al off0
  dm_throw hx; rename_i as1 al1 off1
  dm_throw hx; rename_i hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩, hvn⟩ := hchk
  dm_throw hx; rename_i S hSz
  dm_throw hx; rename_i n mk hsc
  obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
  cases r0 with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; have hdEq := matLoadElem_err hr0; subst hdEq
    obtain ⟨hsub, hobl0⟩ := step_ext hstep
    exact ex_fault_gen hsub (Ext.of_obls hobl0) rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  | ok res0 =>
    rcases res0 with ⟨v0, p'⟩
    obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
    cases r1 with
    | error why =>
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; have hdEq := matLoadElem_err hr1; subst hdEq
      obtain ⟨hsub, hobl0⟩ := step_ext hstep
      obtain ⟨s0, e1, _, hcond1, _, _, hwc1, hrc1, _⟩ := matLoadElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
      exact ex_fault_gen (hsub.trans s0) ((Ext.of_obls hobl0).trans e1) hcond1
        (fun _ _ _ l h => hwc1.symm ▸ h) (fun V mf hV l h => hrc1 V mf hV l h)
    | ok res1 =>
      rcases res1 with ⟨v1, p''⟩
      exact ex_matLoad hc hcap hinit hS hstep hsteps has has3 hvn hSz hsc hr0 hr1 (IH _ _ _ _ hx)

private theorem ex_matStore_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ety : Ty} {v0 v1 p0 p1 : SV} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matStore ety v0 v1 p0 p1 th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr as al off0 := p0 | throw "simdgroup_matrix store address"
        let .ptr as1 al1 off1 := p1 | throw "simdgroup_matrix store address"
        unless as == as1 && al == al1 && 0 < as && as ≤ 3 do
          throw "simdgroup_matrix store address"
        if as == 2 then return #[pathFault pa' "write to read-only constant memory"]
        let some S := L.sizes.get? (as, al) | throw "simdgroup_matrix store to an unknown allocation"
        let some (n, _) := scalarOf ety | throw "simdgroup_matrix store element type"
        match ← matStoreElem shared init as al S n ety v0 off0 pa' with
        | .error why => pure #[pathFault pa' why]
        | .ok p' =>
          match ← matStoreElem shared init as al S n ety v1 off1 p' with
          | .error why => pure #[pathFault p' why]
          | .ok p'' => exploreUntil c L shared init stop fuel { p'' with th := th1 })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i as al off0
  dm_throw hx; rename_i as1 al1 off1
  dm_throw hx; rename_i hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩ := hchk
  step_fault hx
  dm_throw hx; rename_i S hSz
  dm_throw hx; rename_i n mk hsc
  obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
  cases r0 with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; have hdEq := matStoreElem_err hr0; subst hdEq
    obtain ⟨hsub, hobl0⟩ := step_ext hstep
    exact ex_fault_gen hsub (Ext.of_obls hobl0) rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  | ok p' =>
    obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
    cases r1 with
    | error why =>
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; have hdEq := matStoreElem_err hr1; subst hdEq
      obtain ⟨hsub, hobl0⟩ := step_ext hstep
      obtain ⟨s0, e1, _, hcond1, _, hrc1, _, hwc1, _⟩ := matStoreElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
      exact ex_fault_gen (hsub.trans s0) ((Ext.of_obls hobl0).trans e1) hcond1
        (fun V mf hV l h => hwc1 V mf hV l h) (fun _ _ _ l h => hrc1.symm ▸ h)
    | ok p'' =>
      exact ex_matStore hc hcap hinit hS hstep hsteps has has3 hSz hsc hr0 hr1 (IH _ _ _ _ hx)

private theorem ex_pload_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ty : Ty} {ptr : SV} {dst : Nat} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty ptr dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr 0 al off := ptr | throw "private load address"
        if al == 0 then return #[pathFault pa' "load through null"]
        unless th1.priv.base ≤ al && al < th1.priv.base + th1.priv.allocs.size do
          throw "private load from an unknown allocation"
        let idx := al - th1.priv.base
        let a := th1.priv.allocs[idx]!
        if !a.live then return #[pathFault pa' "load of a dead allocation"]
        match scalarOf ty with
        | some (n, mk) =>
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "load at a negative offset"]
            if o + n > a.size then return #[pathFault pa' "load out of bounds"]
            if !(List.range n).all (fun i => a.init.contains (o + i)) then
              return #[pathFault pa' "load of uninitialised private memory"]
            let bs := (Array.range n).map fun i => a.bytes.getD (o + i) (.imm 0)
            let v ← mk (← concatBytes bs)
            exploreUntil c L shared init stop fuel { pa' with th := { th1 with regs := th1.regs.setIfInBounds dst v } }
          | x =>
            if a.size < n then return #[pathFault pa' "load out of bounds"]
            if a.size > 2 ^ 63 then throw "private allocation too large"
            let cnt := a.size / n
            let (hitOf, more) ← gatherSel n cnt x
            let uobls ← privInitObls a.init n cnt hitOf
            let acc ← (List.range cnt).foldlM (fun acc jj => do
              let j := cnt - 1 - jj
              let bs := (Array.range n).map fun i => a.bytes.getD (j * n + i) (.imm 0)
              dm (·.ite (8 * n) (← hitOf j) (← concatBytes bs) acc)) (Arg.imm 0)
            let v ← mk acc
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more ++ uobls, th := { th1 with regs := th1.regs.setIfInBounds dst v } }
        | none =>
          let some n := codecSize c.L ty | throw "load of an unsupported type"
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "load at a negative offset"]
            if o + n > a.size then return #[pathFault pa' "load out of bounds"]
            if !(List.range n).all (fun i => a.init.contains (o + i)) then
              return #[pathFault pa' "load of uninitialised private memory"]
            let bs := (Array.range n).map fun i => a.bytes.getD (o + i) (.imm 0)
            let v ← decodeBytes c.L ty bs
            exploreUntil c L shared init stop fuel { pa' with th := { th1 with regs := th1.regs.setIfInBounds dst v } }
          | x =>
            if a.size < n then return #[pathFault pa' "load out of bounds"]
            if a.size > 2 ^ 63 then throw "private allocation too large"
            let cnt := a.size / n
            let (hitOf, more) ← gatherSel n cnt x
            let uobls ← privInitObls a.init n cnt hitOf
            let bs ← gatherBytes (fun off => pure (a.bytes.getD off (.imm 0))) n cnt hitOf
            let v ← decodeBytes c.L ty bs
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more ++ uobls, th := { th1 with regs := th1.regs.setIfInBounds dst v } })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i al off
  by_cases hal : (al == 0) = true
  · simp only [hal, ↓reduceIte] at hx; rcases DM.pure_ok hx with ⟨rfl, rfl⟩; exact ex_step_fault hc hcap hstep hsteps
  simp only [hal, Bool.false_eq_true, ↓reduceIte] at hx
  priv_alloc hx th1 al hlo hhi ha_eq
  step_fault hx; rename_i hnlv
  have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by rw [ha_eq] at hnlv; simpa using hnlv
  split at hx
  · rename_i n mk hsc
    cases off with
    | imm o =>
      dsimp only at hx; step_fault hx; step_fault hx; step_fault hx
      rename_i ho63 hon hninit
      rw [ha_eq] at hon hninit hx
      obtain ⟨acc, d2, hcat, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d3, hmk, hx⟩ := DM.bind_ok hx
      have hn0 := (priv_load_scalar c.L c.ftz hsc hmk).1
      have hsmk := (priv_load_scalar c.L c.ftz hsc hmk).2.1
      obtain ⟨scat, vcat⟩ := concatBytes_val (by simp; exact hn0) hcat
      have hI := IH _ _ _ _ hx
      refine ex_pload (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hsc hlo hhi hlv scat hmk rfl rfl (fun _ h => h)
        rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf hV _ => ?_) hI
      refine ⟨o, imm_toInt (by omega), by omega, priv_init_all_of_all hninit, ?_⟩
      have hv := vcat V m0 mf (hV.mono (hsmk.trans hI.1))
      rw [Array.size_map, Array.size_range] at hv; rw [hv]; congr 1; simp [vals8]
    | node id =>
      dsimp only at hx; step_fault hx
      split at hx; · exact (DM.throw_ok hx).elim
      rename_i hSn hS63
      rw [ha_eq] at hSn hS63 hx
      obtain ⟨⟨hitOf, more⟩, d2, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨uobls, d2u, huobls, hx⟩ := DM.bind_ok hx
      obtain ⟨acc, d3, hacc, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d4, hmk, hx⟩ := DM.bind_ok hx
      have hn0 := (priv_load_scalar c.L c.ftz hsc hmk).1
      have hsmk := (priv_load_scalar c.L c.ftz hsc hmk).2.1
      have hI := IH _ _ _ _ hx
      let a := th1.priv.allocs[al - th1.priv.base]
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
        hn0 (by dsimp [a]; omega) hgen
      obtain ⟨su, vu⟩ := privInitObls_ok Hit hh huobls
      obtain ⟨sg2, _, hgv⟩ := gather_val (w := 8 * n) (m0 := m0)
        (word := fun j => concatBytes ((Array.range n).map fun i => a.bytes.getD (j * n + i) (.imm 0)))
        Hit
        (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
          ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)))
        (fun _ => True) (fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩)
        (fun j d a' d' _ e => by
          obtain ⟨sc, vc⟩ := concatBytes_val (by simp; exact hn0) e
          refine ⟨sc, trivial, fun V mf hc => BitVec.eq_of_toNat_eq ?_⟩
          have hv := vc V m0 mf hc; rw [Array.size_map, Array.size_range] at hv
          rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
          · congr 1; simp [vals8]
          · simpa using leL_lt ((List.range n).map fun i => ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)
              (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)) hacc
      refine ex_pload (pl := { pa with obls := obls' ++ more ++ uobls, th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hsc hlo hhi hlv (sg.trans (su.trans sg2)) hmk rfl rfl
        (fun o h => Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl h)))) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (su.trans (sg2.trans (hsmk.trans hI.1))))
        (fun o h => hob o (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr h)))))
      have hinit0 := vu V m0 mf (hV.mono (sg2.trans (hsmk.trans hI.1)))
        (fun o h => hob o (Array.mem_append.mpr (.inr h))) j0 hj0 hhit0
      refine ⟨j0 * n, hoff, div_mul_succ_le hj0, hinit0, ?_⟩
      rw [hgv V mf (hV.mono (hsmk.trans hI.1)) j0 hj0 hhit0 hlt0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      simpa using leL_lt ((List.range n).map fun i => ((a.bytes.getD (j0 * n + i) (.imm 0)).val V 8).toNat)
        (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)
  · dm_throw hx; rename_i n hcsz
    cases off with
    | imm o =>
      dsimp only at hx; step_fault hx; step_fault hx; step_fault hx
      rename_i ho63 hon hninit
      rw [ha_eq] at hon hninit hx
      obtain ⟨sv, d2, hdec, hx⟩ := DM.bind_ok hx
      refine ex_pload_comp
        (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hcsz (by simp) hlo hhi hlv (Dag.Sub.refl _) hdec
        rfl rfl (fun _ h => h) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun _ _ _ _ => ⟨o, imm_toInt (by omega), by omega, priv_init_all_of_all hninit, fun i hi => by
          rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi),
            Array.getElem_map, Array.getElem_range]⟩) (IH _ _ _ _ hx)
    | node id =>
      dsimp only at hx; step_fault hx
      split at hx; · exact (DM.throw_ok hx).elim
      rename_i hSn hS63
      rw [ha_eq] at hSn hS63 hx
      obtain ⟨⟨hitOf, more⟩, d2, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨uobls, d2u, huobls, hx⟩ := DM.bind_ok hx
      obtain ⟨bs, d3, hgb, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d4, hdec, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      have hI := IH _ _ _ _ hx
      let a := th1.priv.allocs[al - th1.priv.base]
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
        hn0 (by dsimp [a]; omega) hgen
      obtain ⟨su, vu⟩ := privInitObls_ok Hit hh huobls
      obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Unit) (m0 := m0) Hit
        (fun _ _ => True) (fun _ V off => ((a.bytes.getD off (.imm 0)).val V 8).toNat)
        (fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩)
        (fun off d a' d' e => by obtain ⟨rfl, rfl⟩ := DM.pure_ok e; exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => rfl⟩) hgb
      have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
      refine ex_pload_comp
        (pl := { pa with obls := obls' ++ more ++ uobls, th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hcsz hbsz hlo hhi hlv (sg.trans (su.trans sgb)) hdec
        rfl rfl (fun o h => Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl h)))) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (su.trans (sgb.trans (hsdec.trans hI.1))))
        (fun o h => hob o (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr h)))))
      have hinit0 := vu V m0 mf (hV.mono (sgb.trans (hsdec.trans hI.1)))
        (fun o h => hob o (Array.mem_append.mpr (.inr h))) j0 hj0 hhit0
      exact ⟨j0 * n, hoff, div_mul_succ_le hj0, hinit0, fun i hi =>
        (vgb V mf (hV.mono (hsdec.trans hI.1)) () trivial j0 hj0 hhit0 hlt0 i hi).symm⟩

private theorem ex_pstore_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ty : Ty} {v ptr : SV} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v ptr th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr 0 al off := ptr | throw "private store address"
        if al == 0 then return #[pathFault pa' "store through null"]
        unless th1.priv.base ≤ al && al < th1.priv.base + th1.priv.allocs.size do
          throw "private store to an unknown allocation"
        let idx := al - th1.priv.base
        let a := th1.priv.allocs[idx]!
        if !a.live then return #[pathFault pa' "store of a dead allocation"]
        match scalarOf ty with
        | some (n, _) =>
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "store at a negative offset"]
            if o + n > a.size then return #[pathFault pa' "store out of bounds"]
            let bs ← storeBytes ty v n
            let bytes' := (List.range n).foldl (fun (m : Std.HashMap Nat Arg) i => m.insert (o + i) bs[i]!) a.bytes
            let init' := (List.range n).foldl (fun (s : Std.HashSet Nat) i => s.insert (o + i)) a.init
            let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
            exploreUntil c L shared init stop fuel { pa' with th := { th1 with priv := priv' } }
          | x =>
            if a.size < n then return #[pathFault pa' "store out of bounds"]
            if a.size > 2 ^ 63 then throw "private allocation too large"
            let bs ← storeBytes ty v n
            let cnt := a.size / n
            let (hitOf, more) ← selOf "store" n cnt x
            let bytes' ← privScatterStore a.bytes bs n cnt hitOf
            let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes' } }
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more, th := { th1 with priv := priv' } }
        | none =>
          let some n := codecSize c.L ty | throw "store of an unsupported type"
          unless isDense c.L ty do throw "private store of a padded composite type"
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "store at a negative offset"]
            if o + n > a.size then return #[pathFault pa' "store out of bounds"]
            let bs ← encodeBytes c.L ty v n
            let bytes' := (List.range n).foldl (fun (m : Std.HashMap Nat Arg) i => m.insert (o + i) bs[i]!) a.bytes
            let init' := (List.range n).foldl (fun (s : Std.HashSet Nat) i => s.insert (o + i)) a.init
            let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
            exploreUntil c L shared init stop fuel { pa' with th := { th1 with priv := priv' } }
          | x =>
            if a.size < n then return #[pathFault pa' "store out of bounds"]
            if a.size > 2 ^ 63 then throw "private allocation too large"
            let bs ← encodeBytes c.L ty v n
            let cnt := a.size / n
            let (hitOf, more) ← selOf "store" n cnt x
            let bytes' ← privScatterStore a.bytes bs n cnt hitOf
            let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes' } }
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more, th := { th1 with priv := priv' } })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i al off
  by_cases hal : (al == 0) = true
  · simp only [hal, ↓reduceIte] at hx; rcases DM.pure_ok hx with ⟨rfl, rfl⟩; exact ex_step_fault hc hcap hstep hsteps
  simp only [hal, Bool.false_eq_true, ↓reduceIte] at hx
  priv_alloc hx th1 al hlo hhi ha_eq
  step_fault hx; rename_i hnlv
  have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by rw [ha_eq] at hnlv; simpa using hnlv
  split at hx
  · rename_i n mk hsc
    cases off with
    | imm o =>
      dsimp only at hx; step_fault hx; step_fault hx
      rename_i ho63 hon; rw [ha_eq] at hon
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
      rw [setBytes_eq_set! th1.priv al _ _ hlo hhi, ha_eq] at hx
      have hI := IH _ _ _ _ hx
      let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) (th1.priv.allocs[al - th1.priv.base]).bytes
      let init' := (List.range n).foldl (fun s i => s.insert (o + i)) (th1.priv.allocs[al - th1.priv.base]).init
      obtain ⟨hin, hout⟩ := priv_foldl_insert (th1.priv.allocs[al - th1.priv.base]).bytes o (fun i => bs[i]!) n
      refine ex_pstore (pl := { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' init' } })
        hc hcap hstep hsteps hty hlo hhi hlv s2 rfl rfl (fun _ h => h)
        rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf hV _ => ?_) hI
      exact ⟨o, imm_toInt (by omega), by omega,
        fun i hi => by rw [hin i hi, getElem!_pos bs i (by omega)]; exact vbs V m0 mf (hV.mono hI.1) i (by omega),
        fun j _ hj => by rw [hout j hj], fun j _ hj hmem => priv_foldl_init _ o n j hmem hj⟩
    | node id =>
      dsimp only at hx; step_fault hx
      split at hx; · exact (DM.throw_ok hx).elim
      rename_i hSn hS63; rw [ha_eq] at hSn hS63
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 : 0 < n := by
        rcases hty with ⟨_, _, _, _, _, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
        · omega
        · cases k <;> simp [FKind.bits]
      let a := th1.priv.allocs[al - th1.priv.base]
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
        hn0 (by dsimp [a]; omega) (by simpa [ha_eq] using hgen)
      obtain ⟨s4, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh (by simpa [ha_eq] using hscat)
      rw [setBytes_eq_set! th1.priv al bytes' th1.priv.allocs[al - th1.priv.base]!.init hlo hhi, ha_eq] at hx
      have hI := IH _ _ _ _ hx
      refine ex_pstore (pl := { pa with obls := obls' ++ more, th := { th1 with priv := th1.priv.setBytes al bytes' a.init } })
        hc hcap hstep hsteps hty hlo hhi hlv (s2.trans (sg.trans s4)) rfl rfl
        (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono (s4.trans hI.1))
        (fun o h => hob o (Array.mem_append.mpr (.inr h)))
      obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
      exact ⟨j0 * n, hoff, div_mul_succ_le hj0,
        fun i hi => by rw [hin i hi, getElem!_pos bs i (by omega)]; exact vbs V m0 mf (hV.mono (sg.trans (s4.trans hI.1))) i (by omega),
        fun j _ hj => hout j hj, fun _ _ _ h => h⟩
  · dm_throw hx; rename_i n hcsz
    dm_throw hx; rename_i hdense
    cases off with
    | imm o =>
      dsimp only at hx; step_fault hx; step_fault hx
      rename_i ho63 hon; rw [ha_eq] at hon
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      rw [setBytes_eq_set! th1.priv al _ _ hlo hhi, ha_eq] at hx
      let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) (th1.priv.allocs[al - th1.priv.base]).bytes
      let init' := (List.range n).foldl (fun s i => s.insert (o + i)) (th1.priv.allocs[al - th1.priv.base]).init
      obtain ⟨hin, hout⟩ := priv_foldl_insert (th1.priv.allocs[al - th1.priv.base]).bytes o (fun i => bs[i]!) n
      exact ex_pstore_comp
        (pl := { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' init' } })
        hc hcap hstep hsteps hcsz hdense hlo hhi hlv hbs (Dag.Sub.refl _) rfl rfl (fun _ h => h)
        rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun _ _ _ _ => ⟨o, imm_toInt (by omega), by omega, fun i hi => by rw [hin i hi], fun j _ hj => by rw [hout j hj],
          fun j _ hj hmem => priv_foldl_init _ o n j hmem hj⟩) (IH _ _ _ _ hx)
    | node id =>
      dsimp only at hx; step_fault hx
      split at hx; · exact (DM.throw_ok hx).elim
      rename_i hSn hS63; rw [ha_eq] at hSn hS63
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      let a := th1.priv.allocs[al - th1.priv.base]
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) (by dsimp [a]; omega))
        hn0 (by dsimp [a]; omega) (by simpa [ha_eq] using hgen)
      obtain ⟨s4, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh (by simpa [ha_eq] using hscat)
      rw [setBytes_eq_set! th1.priv al bytes' th1.priv.allocs[al - th1.priv.base]!.init hlo hhi, ha_eq] at hx
      have hI := IH _ _ _ _ hx
      refine ex_pstore_comp
        (pl := { pa with obls := obls' ++ more, th := { th1 with priv := th1.priv.setBytes al bytes' a.init } })
        hc hcap hstep hsteps hcsz hdense hlo hhi hlv hbs (sg.trans s4) rfl rfl
        (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono (s4.trans hI.1))
        (fun o h => hob o (Array.mem_append.mpr (.inr h)))
      obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
      exact ⟨j0 * n, hoff, div_mul_succ_le hj0, hin, fun j _ hj => hout j hj, fun _ _ _ h => h⟩

private theorem ex_memset_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {v : Arg} {ptr : SV} {n : Nat} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v ptr n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr as al off := ptr | throw "memset address"
        let .imm o := off | throw "memset at a non-constant offset"
        if o ≥ 2 ^ 63 then return #[pathFault pa' "memset at a negative offset"]
        if as == 0 then
          if al == 0 then return #[pathFault pa' "memset through null"]
          unless th1.priv.base ≤ al && al < th1.priv.base + th1.priv.allocs.size do
            throw "private memset to an unknown allocation"
          let idx := al - th1.priv.base
          let a := th1.priv.allocs[idx]!
          if !a.live then return #[pathFault pa' "memset of a dead allocation"]
          if o + n > a.size then return #[pathFault pa' "memset out of bounds"]
          let bytes' := (List.range n).foldl (fun (m : Std.HashMap Nat Arg) i => m.insert (o + i) v) a.bytes
          let init' := (List.range n).foldl (fun (s : Std.HashSet Nat) i => s.insert (o + i)) a.init
          let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
          exploreUntil c L shared init stop fuel { pa' with th := { th1 with priv := priv' } }
        else
          unless 0 < as && as ≤ 3 do throw "memset address space"
          if as == 2 then return #[pathFault pa' "write to read-only constant memory"]
          let some S := L.sizes.get? (as, al) | throw "memset to an unknown allocation"
          if o + n > S then return #[pathFault pa' "memset out of bounds"]
          let (w, wo, wc) := (List.range n).foldl (fun ((w, wo, wc) : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
            let l : Loc := { space := as, alloc := al, off := o + i }
            (w.insert l v, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
            (pa'.writes, pa'.worder, pa'.wcond)
          exploreUntil c L shared init stop fuel { pa' with th := th1, writes := w, worder := wo, wcond := wc })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i as al off
  dm_throw hx; rename_i o
  step_fault hx; rename_i ho63
  split at hx
  · rename_i has0; have has0' : as = 0 := by simpa using has0
    subst has0'
    step_fault hx
    priv_alloc hx th1 al hlo hhi ha_eq
    step_fault hx; rename_i hnlv
    have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by rw [ha_eq] at hnlv; simpa using hnlv
    step_fault hx; rename_i hon
    rw [ha_eq] at hon
    rw [setBytes_eq_set! th1.priv al _ _ hlo hhi, ha_eq] at hx
    exact ex_memset_priv hc hcap hstep hsteps (by omega) hlo hhi hlv (by omega) (IH _ _ _ _ hx)
  · dm_throw hx; rename_i has
    have has' : 0 < as ∧ as ≤ 3 := by simpa using has
    step_fault hx
    dm_throw hx; rename_i S hSz
    step_fault hx; rename_i hon
    rw [storeStep_replicate v as al o n] at hx
    exact ex_memset_shared hc hcap hstep hsteps has'.1 has'.2 hSz (by omega) (by omega) (IH _ _ _ _ hx)

private theorem ex_memcpy_arm (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {dst src : SV} {n : Nat} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy dst src n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr asD alD offD := dst | throw "memcpy dst address"
        let .ptr asS alS offS := src | throw "memcpy src address"
        let .imm oD := offD | throw "memcpy dst at a non-constant offset"
        let .imm oS := offS | throw "memcpy src at a non-constant offset"
        if oS ≥ 2 ^ 63 || oD ≥ 2 ^ 63 then return #[pathFault pa' "memcpy at a negative offset"]
        match ← memcpyRead L shared init pa' th1 asS alS oS n with
        | .error why => return #[pathFault pa' why]
        | .ok (bs, p1) =>
          if asD == 0 then
            if alD == 0 then return #[pathFault p1 "memcpy write through null"]
            unless th1.priv.base ≤ alD && alD < th1.priv.base + th1.priv.allocs.size do
              throw "private memcpy write to an unknown allocation"
            let idx := alD - th1.priv.base
            let a := th1.priv.allocs[idx]!
            if !a.live then return #[pathFault p1 "memcpy write of a dead allocation"]
            if oD + n > a.size then return #[pathFault p1 "memcpy write out of bounds"]
            let bytes' := (List.range n).foldl (fun (m : Std.HashMap Nat Arg) i => m.insert (oD + i) bs[i]!) a.bytes
            let init' := (List.range n).foldl (fun (s : Std.HashSet Nat) i => s.insert (oD + i)) a.init
            let priv' := { th1.priv with allocs := th1.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
            exploreUntil c L shared init stop fuel { p1 with th := { th1 with priv := priv' } }
          else
            unless 0 < asD && asD ≤ 3 do throw "memcpy dst address space"
            if asD == 2 then return #[pathFault p1 "write to read-only constant memory"]
            let some S := L.sizes.get? (asD, alD) | throw "memcpy write to an unknown allocation"
            if oD + n > S then return #[pathFault p1 "memcpy write out of bounds"]
            let (w, wo, wc) := (List.range n).foldl (fun ((w, wo, wc) : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
              let l : Loc := { space := asD, alloc := alD, off := oD + i }
              (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
              (p1.writes, p1.worder, p1.wcond)
            exploreUntil c L shared init stop fuel { p1 with th := th1, writes := w, worder := wo, wcond := wc })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i asD alD offD
  dm_throw hx; rename_i asS alS offS
  dm_throw hx; rename_i oD
  dm_throw hx; rename_i oS
  step_fault hx; rename_i ho63
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ho63
  have hoS63 : oS < 2 ^ 63 := by omega
  have hoD63 : oD < 2 ^ 63 := by omega
  obtain ⟨srcRes, d2, hsrc, hx⟩ := DM.bind_ok hx
  cases srcRes with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    have hd1 := memcpyRead_err hsrc; subst hd1
    exact ex_step_fault hc hcap hstep hsteps
  | ok bsp =>
    obtain ⟨bs, p1⟩ := bsp
    unfold memcpyRead at hsrc
    by_cases hasS0 : asS = 0
    · subst hasS0
      simp only [beq_self_eq_true, ↓reduceIte] at hsrc
      split at hsrc; · cases (DM.pure_ok hsrc).1
      priv_alloc hsrc th1 alS hloS hhiS haS_eq
      split at hsrc; · cases (DM.pure_ok hsrc).1
      rename_i hnlvS
      have hlvS : (th1.priv.allocs[alS - th1.priv.base]).live = true := by rw [haS_eq] at hnlvS; simpa using hnlvS
      split at hsrc; · cases (DM.pure_ok hsrc).1
      split at hsrc; · cases (DM.pure_ok hsrc).1
      rename_i hbS hninitS
      rw [haS_eq] at hbS hninitS
      have hinitS := priv_init_all_of_all hninitS
      obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
      by_cases hasD0 : asD = 0
      · subst hasD0
        simp only [beq_self_eq_true, ↓reduceIte] at hx
        step_fault hx
        priv_alloc hx th1 alD hloD hhiD haD_eq
        step_fault hx; rename_i hnlvD
        have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by rw [haD_eq] at hnlvD; simpa using hnlvD
        step_fault hx; rename_i hbD
        rw [haD_eq] at hbD
        rw [setBytes_eq_set! th1.priv alD _ _ hloD hhiD, haD_eq, haS_eq] at hx
        exact ex_memcpy_pp hc hcap hstep hsteps hoD63 hoS63 hloS hhiS hlvS (by omega) hinitS
          hloD hhiD hlvD (by omega) (IH _ _ _ _ hx)
      · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
        dm_throw hx; rename_i hasD
        have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
        step_fault hx
        dm_throw hx; rename_i SD hSD
        step_fault hx; rename_i hoDS
        rw [haS_eq] at hx
        exact ex_memcpy_ps hc hcap hstep hsteps hasD'.1 hasD'.2 hSD hoD63 hoS63 (by omega)
          hloS hhiS hlvS (by omega) hinitS (IH _ _ _ _ hx)
    · simp only [beq_false_of_ne hasS0, Bool.false_eq_true, ↓reduceIte] at hsrc
      dm_throw hsrc; rename_i hasS
      have hasS' : 0 < asS ∧ asS ≤ 3 := by simpa using hasS
      dm_throw hsrc; rename_i SS hSS
      split at hsrc; · cases (DM.pure_ok hsrc).1
      rename_i hoSS
      obtain ⟨bl, d2', hbl, hsrc2⟩ := DM.bind_ok hsrc
      obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc2
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨hsub0, hobl0⟩ := step_ext hstep
      have hs_bl : d'.Sub d2 := (DM.mapM_ok (fun _ _ _ => True)
        (fun l d a d' e => ⟨(byte_val hinit e).1, trivial⟩) (fun _ _ _ _ _ _ => trivial) _ _ _ _ hbl).1
      let lsS := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
      obtain ⟨hcrS1, _, hcrS3, _⟩ := addConstReads_spec lsS pa.reads pa.rcond
      let p1' : Path := { pa with obls := obls', reads := (addConstReads lsS pa.reads pa.rcond).1, rcond := (addConstReads lsS pa.reads pa.rcond).2 }
      have hflt_p1 : ∀ why, ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1' why] := fun _ =>
        ex_fault (hsub0.trans hs_bl) ⟨⟨#[], by simp [p1']⟩, hobl0, fun _ h => h, hcrS1, fun _ h => h, id⟩ rfl rfl hcrS3
      by_cases hasD0 : asD = 0
      · subst hasD0
        simp only [beq_self_eq_true, ↓reduceIte] at hx
        split at hx; · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact hflt_p1 _
        priv_alloc hx th1 alD hloD hhiD haD_eq
        split at hx; · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact hflt_p1 _
        rename_i hnlvD
        have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by rw [haD_eq] at hnlvD; simpa using hnlvD
        split at hx; · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact hflt_p1 _
        rename_i hbD
        rw [haD_eq] at hbD
        rw [setBytes_eq_set! th1.priv alD _ _ hloD hhiD, haD_eq] at hx
        exact ex_memcpy_sp hc hcap hinit hstep hsteps hasS'.1 hasS'.2 hSS hoD63 hoS63 (by omega)
          hloD hhiD hlvD (by omega) hbl (IH _ _ _ _ hx)
      · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
        dm_throw hx; rename_i hasD
        have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
        split at hx; · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact hflt_p1 _
        dm_throw hx; rename_i SD hSD
        split at hx; · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact hflt_p1 _
        rename_i hoDS
        exact ex_memcpy_ss hc hcap hinit hstep hsteps hasS'.1 hasS'.2 hSS hasD'.1 hasD'.2 hSD
          hoD63 hoS63 (by omega) (by omega) hbl (IH _ _ _ _ hx)

private theorem ex_load_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ty : Ty} {ptr : SV} {dst : Nat} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.load ty ptr dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr as al off := ptr | throw "load address"
        unless 0 < as && as ≤ 3 do throw "load address space"
        let some S := L.sizes.get? (as, al) | throw "load from an unknown allocation"
        match scalarOf ty with
        | some (n, mk) =>
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "load at a negative offset"]
            if o + n > S then return #[pathFault pa' "load out of bounds"]
            let ls := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
            let bs := (← ls.toList.mapM (pa'.byte shared init)).toArray
            let v ← mk (← concatBytes bs)
            let (r, rc) := addConstReads ls pa'.reads pa'.rcond
            exploreUntil c L shared init stop fuel
              { pa' with reads := r, rcond := rc, th := { th1 with regs := th1.regs.setIfInBounds dst v } }
          | x =>
            if S < n then return #[pathFault pa' "load out of bounds"]
            let cnt := S / n
            let word (j : Nat) : DM Arg := do
              concatBytes (← (List.range n).mapM fun i =>
                pa'.byte shared init { space := as, alloc := al, off := j * n + i }).toArray
            let (hitOf, more) ← gatherSel n cnt x
            let acc ← (List.range cnt).foldlM (fun acc jj => do
              let j := cnt - 1 - jj
              dm (·.ite (8 * n) (← hitOf j) (← word j) acc)) (Arg.imm 0)
            let v ← mk acc
            let (r, rc) ← gatherReads pa' as al n cnt hitOf
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more, reads := r, rcond := rc,
                         th := { th1 with regs := th1.regs.setIfInBounds dst v } }
        | none =>
          let some n := codecSize c.L ty | throw "load of an unsupported type"
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "load at a negative offset"]
            if o + n > S then return #[pathFault pa' "load out of bounds"]
            let ls := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
            let bs := (← ls.toList.mapM (pa'.byte shared init)).toArray
            let v ← decodeBytes c.L ty bs
            let (r, rc) := addConstReads ls pa'.reads pa'.rcond
            exploreUntil c L shared init stop fuel
              { pa' with reads := r, rcond := rc, th := { th1 with regs := th1.regs.setIfInBounds dst v } }
          | x =>
            if S < n then return #[pathFault pa' "load out of bounds"]
            let cnt := S / n
            let (hitOf, more) ← gatherSel n cnt x
            let bs ← gatherBytes (fun off => pa'.byte shared init { space := as, alloc := al, off }) n cnt hitOf
            let v ← decodeBytes c.L ty bs
            let (r, rc) ← gatherReads pa' as al n cnt hitOf
            exploreUntil c L shared init stop fuel
              { pa' with obls := pa'.obls ++ more, reads := r, rcond := rc,
                         th := { th1 with regs := th1.regs.setIfInBounds dst v } })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i as al off
  dm_throw hx; rename_i has
  have has' : 0 < as ∧ as ≤ 3 := by simpa using has
  dm_throw hx; rename_i S hSz
  split at hx
  · rename_i n mk hsc
    split at hx
    · rename_i o
      step_fault hx; step_fault hx; rename_i ho63 hon
      obtain ⟨bl, d2, hbl, hx⟩ := DM.bind_ok hx
      obtain ⟨v0, d3, hcat, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d4, hmk, hx⟩ := DM.bind_ok hx
      have hn0 := (load_dec c.L c.ftz hsc hmk).1
      have hlen : ((Array.map (fun i => ({ space := as, alloc := al, off := o + i } : Loc))
          (Array.range n)).toList).length = n := by simp
      obtain ⟨sw, vw⟩ := word_val hinit (by omega) hbl hcat
      let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
      obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
      have hI := IH _ _ _ _ hx
      let plL : Path := { pa with obls := obls', reads := (addConstReads lsL pa.reads pa.rcond).1, rcond := (addConstReads lsL pa.reads pa.rcond).2, th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
      refine ex_load (pl := plL) hc hcap hstep hsteps hsc has'.1 has'.2 hSz sw hmk (Dag.Sub.refl _)
        rfl rfl (fun _ h => h) rfl rfl rfl hcr1 (fun _ h => h) (fun V _ _ => hcr3 V) ?_ hI
      refine fun V mf hV _ Mm hm => ⟨o, imm_toInt (by omega), by omega, fun i hi => .inl ?_, ?_⟩
      · have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
        exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
      · have := vw V mf (hV.mono ((load_dec c.L c.ftz hsc hmk).2.2.1.trans hI.1)) Mm hm
        rw [hlen] at this; rw [this]; congr 1; simp
    · rename_i x hxi
      step_fault hx; rename_i hSn
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨acc, d5, hacc, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d6, hmk, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨r', rc'⟩, d7, hgr, hx⟩ := DM.bind_ok hx
      have hn0 := (load_dec c.L c.ftz hsc hmk).1
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
      exact ex_gather2 hc hcap hinit Hit hstep hsteps hsc has'.1 has'.2 hSz sg hh hacc hmk rfl sgr (IH _ _ _ _ hx)
        (fun V mf hV hob => hsel V m0 mf hV hob)
        rfl rfl (fun o h => Array.mem_append.mpr (.inl h))
        (fun o h => Array.mem_append.mpr (.inr h)) rfl rfl rfl hgr1 (fun _ h => h)
        (fun V mf hc => (hgr3 V mf hc).1) hgr2 (fun V mf hc => (hgr3 V mf hc).2)
  · dm_throw hx; rename_i n hcsz
    split at hx
    · rename_i o
      step_fault hx; step_fault hx; rename_i ho63 hon
      obtain ⟨bl, d2, hbl, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d3, hdec, hx⟩ := DM.bind_ok hx
      obtain ⟨sbl, hlen, vbl⟩ := DM.mapM_ok
        (fun (l : Loc) (a : Arg) (dd : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), dd.Cons V m0 mf →
          ∀ Mm, MemOK V m0 tg (PView { pa with obls := obls' } shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
        (fun l dd a dd' e => byte_val hinit e)
        (fun _ _ _ _ hp hs V mf hc Mm hm => hp V mf (hc.mono hs) Mm hm) _ _ _ _ hbl
      have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
      let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
      obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
      have hI := IH _ _ _ _ hx
      let plC : Path := { pa with obls := obls', reads := (addConstReads lsL pa.reads pa.rcond).1, rcond := (addConstReads lsL pa.reads pa.rcond).2, th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
      refine ex_load_comp (pl := plC)
        hc hcap hstep hsteps hcsz (by simp [hlen]) has'.1 has'.2 hSz sbl hdec (Dag.Sub.refl _)
        rfl rfl (fun _ h => h) rfl rfl rfl hcr1 (fun _ h => h) (fun V _ _ => hcr3 V) ?_ hI
      refine fun V mf hV _ Mm hm => ⟨o, imm_toInt (by omega), by omega, fun i hi => .inl ?_, fun i hi => ?_⟩
      · have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
        exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
      · have hv := vbl i (by rw [hlen]; simp [hi]) (by simp [hi]) V mf (hV.mono (hsdec.trans hI.1)) Mm hm
        rw [getElem!_pos bl.toArray i (by simp [hlen, hi])]; simpa [List.getElem_toArray] using hv
    · rename_i x hxi
      step_fault hx; rename_i hSn
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bs, d4, hgb, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d5, hdec, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨r', rc'⟩, d6, hgr, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Loc → UInt8) (m0 := m0) Hit
        (fun Mm V => MemOK V m0 tg (PView pa shared) Mm)
        (fun Mm _ off => (Mm ⟨as, al, off⟩).toNat)
        (fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩)
        (fun off dd a' dd' e => by
          obtain ⟨sb, vb⟩ := byte_val hinit e
          exact ⟨sb, fun V mf hc Mm hm => (vb V mf hc Mm hm).symm⟩) hgb
      have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
      obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
      have hI := IH _ _ _ _ hx
      let plG : Path := { pa with obls := obls' ++ more, reads := r', rcond := rc', th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
      refine ex_load_comp (pl := plG)
        hc hcap hstep hsteps hcsz hbsz has'.1 has'.2 hSz (sg.trans sgb) hdec sgr
        rfl rfl (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl
        hgr1 (fun _ h => h) (fun V mf hc => (hgr3 V mf hc).1) ?_ hI
      refine fun V mf hV hob Mm hm => ?_
      obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sgb.trans (hsdec.trans (sgr.trans hI.1))))
        (fun o h => hob o (Array.mem_append.mpr (.inr h)))
      exact ⟨j0 * n, hoff, div_mul_succ_le hj0,
        fun i hi => .inl ⟨hgr2 j0 hj0 i hi, (hgr3 V mf (hV.mono hI.1)).2 j0 hj0 hhit0 i hi⟩,
        fun i hi => (vgb V mf (hV.mono (hsdec.trans (sgr.trans hI.1))) Mm hm j0 hj0 hhit0 hlt0 i hi).symm⟩

private theorem ex_store_arm (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {fuel : Nat} {stop : Option (Nat × Nat × Nat)} {pa : Path} {d d' d1 : Dag}
    {ps : Array (Path × PEnd)} {ty : Ty} {v ptr : SV} {th1 : STh}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v ptr th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ∀ pb d_i d_o ps_i,
      (exploreUntil c L shared init stop fuel pb).run d_i = .ok (ps_i, d_o) →
      ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hx : (let pa' : Path := { pa with obls := obls' }
      (do
        let .ptr as al off := ptr | throw "store address"
        unless 0 < as && as ≤ 3 do throw "store address space"
        if as == 2 then return #[pathFault pa' "write to read-only constant memory"]
        let some S := L.sizes.get? (as, al) | throw "store to an unknown allocation"
        match scalarOf ty with
        | some (n, _) =>
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "store at a negative offset"]
            if o + n > S then return #[pathFault pa' "store out of bounds"]
            let bs ← storeBytes ty v n
            let (w, wo, wc) := (List.range n).foldl (fun ((w, wo, wc) : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
              let l : Loc := { space := as, alloc := al, off := o + i }
              (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
              (pa'.writes, pa'.worder, pa'.wcond)
            exploreUntil c L shared init stop fuel { pa' with th := th1, writes := w, worder := wo, wcond := wc }
          | x =>
            if S < n then return #[pathFault pa' "store out of bounds"]
            let bs ← storeBytes ty v n
            let cnt := S / n
            let (hitOf, more) ← selOf "store" n cnt x
            let (w, wo, wc) ← scatterStore shared init pa' bs as al n cnt hitOf
            exploreUntil c L shared init stop fuel
              { pa' with th := th1, obls := pa'.obls ++ more, writes := w, worder := wo, wcond := wc }
        | none =>
          let some n := codecSize c.L ty | throw "store of an unsupported type"
          match off with
          | .imm o =>
            if o ≥ 2 ^ 63 then return #[pathFault pa' "store at a negative offset"]
            if o + n > S then return #[pathFault pa' "store out of bounds"]
            let bs ← encodeBytes c.L ty v n
            let (w, wo, wc) := (List.range n).foldl (fun ((w, wo, wc) : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
              let l : Loc := { space := as, alloc := al, off := o + i }
              (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
              (pa'.writes, pa'.worder, pa'.wcond)
            exploreUntil c L shared init stop fuel { pa' with th := th1, writes := w, worder := wo, wcond := wc }
          | x =>
            if S < n then return #[pathFault pa' "store out of bounds"]
            let bs ← encodeBytes c.L ty v n
            let cnt := S / n
            let (hitOf, more) ← selOf "store" n cnt x
            let (w, wo, wc) ← scatterStore shared init pa' bs as al n cnt hitOf
            exploreUntil c L shared init stop fuel
              { pa' with th := th1, obls := pa'.obls ++ more, writes := w, worder := wo, wcond := wc })).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  dsimp only at hx
  dm_throw hx; rename_i as al off
  dm_throw hx; rename_i has
  have has' : 0 < as ∧ as ≤ 3 := by simpa using has
  step_fault hx
  dm_throw hx; rename_i S hSz
  split at hx
  · rename_i n mk hsc
    split at hx
    · rename_i o
      step_fault hx; step_fault hx
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      exact ex_store hc hcap hstep hsteps hty has'.1 has'.2 hSz (by omega) (by omega) hby (IH _ _ _ _ hx)
    · rename_i offA hoffA
      step_fault hx; rename_i hSn
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨w, wo, wc⟩, d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 : 0 < n := by
        rcases hty with ⟨_, _, _, _, _, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
        · omega
        · cases k <;> simp [FKind.bits]
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      exact ex_scatter hc hcap hinit Hit hstep hsteps hty has'.1 has'.2 hSz hSn hby sg hh
        (fun V mf hV hob => hsel V m0 mf hV hob) hscat (IH _ _ _ _ hx)
  · dm_throw hx; rename_i n hcsz
    split at hx
    · rename_i o
      step_fault hx; step_fault hx
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      exact ex_store_comp hc hcap hstep hsteps hcsz has'.1 has'.2 hSz (by omega) (by omega) hbs (IH _ _ _ _ hx)
    · rename_i offA hoffA
      step_fault hx; rename_i hSn
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨w, wo, wc⟩, d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      exact ex_scatter_comp hc hcap hinit Hit hstep hsteps hcsz has'.1 has'.2 hSz hSn hbs sg hh
        (fun V mf hV hob => hsel V m0 mf hV hob) hscat (IH _ _ _ _ hx)

/-- **`exploreUntil`** (soundness with acyclic diamond IPDOM merging and bounded loop unrolling). -/
theorem exploreUntil_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) :
    ∀ fuel (stop : Option (Nat × Nat × Nat)) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd)),
    (exploreUntil c L shared init stop fuel pa).run d = .ok (ps, d1) →
    ExOK M c p L shared tg m0 stop pa d d1 ps
  | 0, _, pa, d, d1, ps, hx => by
    rw [exploreUntil] at hx
    exact (DM.throw_ok hx).elim
  | fuel + 1, stop, pa, d, d1, ps, hx => by
    have IHany := exploreUntil_sim hc hcap hinit hS fuel
    have IH := IHany stop
    rw [exploreUntil] at hx
    cases hhit : hitStop stop pa.th with
    | some e =>
      rw [hhit] at hx; obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      cases stop with
      | none => simp [hitStop] at hhit
      | some st => rcases st with ⟨sfn, spc, sdp⟩; simp only [hitStop] at hhit; split at hhit <;> cases hhit; exact ex_join_stop
    | none =>
      rw [hhit] at hx
      by_cases hsteps : 2 * pa.th.steps > L.cap
      · simp only [hsteps, ↓reduceIte] at hx; exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      simp only [hsteps, ↓reduceIte] at hx
      obtain ⟨⟨o, obls'⟩, d', h1, hx⟩ := DM.bind_ok hx
      have hstep := runSM_ok h1
      dsimp only at hx
      cases ho : o with
      | next th1 => rw [ho] at hstep hx; exact ex_next hc hcap hstep hsteps (IH _ _ _ _ hx)
      | branch x t f => rw [ho] at hstep hx; exact ex_branch_arm hc hcap hinit hstep hsteps IHany hx
      | switch cs dflt => rw [ho] at hstep hx; exact ex_switch hc hcap hstep hsteps IH hx
      | done =>
        rw [ho] at hstep hx; obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        refine ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp) fun V mf hV hob hnf th hth hlt ⟨t', rv, pm', he⟩ => ?_
        have := GroupLink.next_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he
        exact ⟨fun f hf => by cases f with | zero => omega | succ f' => exact GroupLink.go_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he f',
          _, by unfold nxOf; rw [this]⟩
      | fault why =>
        rw [ho] at hstep hx; obtain ⟨rfl, rfl⟩ := DM.pure_ok hx; exact ex_step_fault hc hcap hstep hsteps
      | barrier prio line th1 memFlags =>
        rw [ho] at hstep hx; obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        refine ex_end (bf := memFlags) hc hcap hstep hsteps (by simp) fun V mf hV hob hnf th hth hlt ⟨t', args, he, hok⟩ => ?_
        have := GroupLink.next_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he
        exact ⟨fun f hf => by cases f with | zero => omega | succ f' => exact GroupLink.go_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he f',
          GroupEval.resumed { th with t := t', pm := th.pm } none, _,
          by unfold nxOf; rw [this], gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))⟩
      | coll site prio coll args dst th1 => rw [ho] at hstep hx; exact ex_coll_arm hc hcap hstep hsteps hx
      | matLoad ety vn p0 p1 dst th1 => rw [ho] at hstep hx; exact ex_matLoad_arm hc hcap hinit hS hstep hsteps IH hx
      | matStore ety v0 v1 p0 p1 th1 => rw [ho] at hstep hx; exact ex_matStore_arm hc hcap hinit hS hstep hsteps IH hx
      | pload ty ptr dst th1 => rw [ho] at hstep hx; exact ex_pload_arm hc hcap hstep hsteps IH hx
      | pstore ty v ptr th1 => rw [ho] at hstep hx; exact ex_pstore_arm hc hcap hstep hsteps IH hx
      | memset v ptr n th1 => rw [ho] at hstep hx; exact ex_memset_arm hc hcap hstep hsteps IH hx
      | memcpy dst src n th1 => rw [ho] at hstep hx; exact ex_memcpy_arm hc hcap hinit hstep hsteps IH hx
      | load ty ptr dst th1 => rw [ho] at hstep hx; exact ex_load_arm hc hcap hinit hS hstep hsteps IH hx
      | store ty v ptr th1 => rw [ho] at hstep hx; exact ex_store_arm hc hcap hinit hS hstep hsteps IH hx

/-- Top-level `explore` (`exploreUntil` with `stop = none`) satisfies `ExOK` and never emits `.join`. -/
theorem explore_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    (fuel : Nat) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd))
    (hx : (explore c L shared init fuel pa).run d = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 none pa d d1 ps :=
  exploreUntil_sim hc hcap hinit hS fuel none pa d d1 ps hx

/-- Top-level `explore` never emits a local `.join` stop. -/
theorem exploreUntil_noJoin (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    (fuel : Nat) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd))
    (hx : (exploreUntil c L shared init none fuel pa).run d = .ok (ps, d1)) :
    ∀ q ∈ ps, ∀ fn pc dp, q.2 ≠ .join fn pc dp := fun q hq =>
  (exploreUntil_sim (M := Unit) hc hcap hinit hS fuel none pa d d1 ps hx).2.1 q hq |>.2.2 rfl

end Diamond

private def EndSplitRel (m0 : Loc → UInt8) (a : MAcc) (d4' : Dag) (endAt0 endAt e : PEnd) : Prop :=
  match endAt0, endAt, e with
  | .done, .done, .done => True
  | .barrier p1 l1 pc1, .barrier p2 l2 pc2, .barrier p3 l3 pc3 =>
      p1 = p2 ∧ l1 = l2 ∧ pc1 = pc2 ∧ p2 = p3 ∧ l2 = l3 ∧ pc2 = pc3
  | .coll _ _ _ _ _ _, .coll s2 p2 c2 a2 d2 pc2, .coll s3 p3 c3 a3 d3 pc3 =>
      s2 = s3 ∧ p2 = p3 ∧ c2 = c3 ∧ d2 = d3 ∧ pc2 = pc3 ∧ a2.size = a3.size ∧
      ∀ V mf, d4'.Cons V m0 mf → ∀ i0, Pick V (a.live.map (·.2)) a.live.size i0 →
        a.collArgs[i0]! = a3 → ∀ argsC : Array Val, SVsOK V a3.toList argsC.toList →
        SVsOK V a2.toList argsC.toList
  | _, _, _ => False

set_option maxHeartbeats 600000 in
/-- **One thread, one interval.** -/
theorem thread_sim {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog}
    (hc : ProgOK c p) {L : Launch} (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} (hinit : InitOK init tg m0)
    {shared : Std.HashMap Loc Arg} {s : STh} {d d1 d2 : Dag} {ps : Array (Path × PEnd)}
    {ts : TSum}
    (hx : (explore c L shared init (L.cap + 2) { th := s }).run d = .ok (ps, d1))
    (hm : (merge shared init ps).run d1 = .ok (ts, d2)) :
    d.Sub d2 ∧ ∀ V mf, d2.Cons V m0 mf → (∀ o ∈ ts.obls, holds V o.1) →
    ∀ (th : CTh) (Mm : Loc → UInt8), GThOK V s th → MemOK V m0 tg shared.get? Mm →
    ∃ k x' M' W R,
      GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
        (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) k (x', M') W R ∧
      (∀ a, W a → a ∈ ts.wset ∧ holds V (ts.wcond.getD a (.imm 0))) ∧
      (∀ a, R a → (a ∈ ts.reads ∧ holds V (ts.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ ts.regions) ∧
      (∀ a, W a ∨ R a → InB L a) ∧
      MemOK V m0 tg (applyWrites shared ts.writes).get? M' ∧
      (∀ a, ts.writes.any (·.1 == a) = false → M' a = Mm a) ∧
      match ts.endAt with
      | .done => ∃ th', x' = ⟨.done th', 0, #[]⟩
      | .barrier prio line _ => ∃ th' f, x' = ⟨.barrier line prio f th', 0, #[]⟩ ∧
          GThOK V ts.th th'
      | .coll site prio coll args dst _ =>
        ∃ th' argsC k, x' = ⟨.coll site prio coll argsC th' k, 0, #[]⟩ ∧
          SVsOK V args.toList argsC.toList ∧ GThOK V ts.th th' ∧
          ∀ o : Sem.Group.Out,
            match dst with
            | some r => ∀ sv', SVOK V sv' o.val →
                GThOK V { ts.th with regs := ts.th.regs.setIfInBounds r sv' } (k th' o)
            | none => GThOK V ts.th (k th' o)
      | .fault _ | .join .. => False := by
  obtain ⟨sx, hext, hall⟩ := explore_sim (M := M) (p := p) hc hcap hinit hS _ _ _ _ _ hx
  unfold merge at hm
  obtain ⟨a, d3, hf, hm1⟩ := DM.bind_ok hm
  clear hm
  have hnj : ∀ q ∈ ps.toList, ∀ fn pc dp, q.2 ≠ .join fn pc dp := fun q hq =>
    (hext q (Array.mem_toList_iff.mp hq)).2.2 rfl
  obtain ⟨sf, hr, hw, hg, hob, ⟨ys, hsub, hmap, hcasz, hin, hstop, hca⟩, hlive⟩ := merge_fold (m0 := m0) hnj hf
  -- the path whose condition holds, under `V`
  have key : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ a.obls, holds V o.1) →
      ∃ q ∈ ps, PC V q.1 ∧ (∀ o ∈ q.1.obls, holds V o.1) ∧ (∀ why, q.2 ≠ .fault why) ∧
        q ∈ ys ∧ ∃ e0, a.stop = some e0 ∧ e0.sameStop q.2 = true := by
    intro V mf hc3 hobl
    obtain ⟨q, hq, hpc⟩ := (hall V mf (hc3.mono sf)).1 (fun x hx => by simp at hx)
    obtain ⟨ho, hnf⟩ := hob V mf hc3 hobl q (by simpa using hq) hpc
    have hy := hin q (by simpa using hq) hnf
    exact ⟨q, hq, hpc, ho, hnf, hy, hstop q hy⟩
  dsimp only at hm1
  split at hm1
  rotate_left
  · rename_i hnone
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hm1
    refine ⟨sx.trans sf, fun V mf hc3 hobl => ?_⟩
    obtain ⟨q, -, -, -, -, -, e0, hst, -⟩ := key V mf hc3 hobl
    exact (hnone e0 hst).elim
  rename_i endAt0 hendAt0
  obtain ⟨thM, d4, hthM, hm2⟩ := DM.bind_ok hm1
  -- merged collective operands (when stopping at a collective)
  have hend_split : ∃ endAt d4', d4.Sub d4' ∧
      (∀ e : PEnd, endAt0.sameStop e = true → EndSplitRel m0 a d4' endAt0 endAt e) ∧
      (do
        let worder := writeOrder a.live
        let writes ← worder.toList.mapM fun l => do
          let vs ← a.live.toList.mapM fun (p, _) => p.byte shared init l
          pure (l, ← chain 8 (a.live.map (·.2)) vs.toArray)
        let wcond ← worder.toList.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
          let wcs := a.live.map fun (p, _) => p.wcond.getD l (.imm 0)
          let g ← if wcs.all (· == .imm 1) then pure (.imm 1) else chain 1 (a.live.map (·.2)) wcs
          pure (wc.insert l g)) {}
        let rcond ← a.reads.toList.foldlM (fun (rc : Std.HashMap Loc Arg) l => do
          let rcs := a.live.map fun (p, _) => p.rcond.getD l (.imm 0)
          let g ← if rcs.all (· == .imm 1) then pure (.imm 1) else chain 1 (a.live.map (·.2)) rcs
          pure (rc.insert l g)) {}
        let barFlags := a.live.foldl (fun acc (p, _) => acc &&& p.barFlags) 3
        pure ({ endAt, th := thM, writes := writes.toArray
                reads := a.reads, wset := a.wset, wcond, rcond, regions := a.regions, obls := a.obls,
                barFlags } : TSum) : DM TSum).run d4' =
        .ok (ts, d2) := by
    cases h0 : endAt0 with
    | done =>
      rw [h0] at hm2; simp only [bind] at hm2
      exact ⟨.done, d4, Dag.Sub.refl _, fun e hss => by rw [(sameStop_cases hss).1 rfl]; trivial, hm2⟩
    | barrier p1 l1 pc1 =>
      rw [h0] at hm2; simp only [bind] at hm2
      exact ⟨.barrier p1 l1 pc1, d4, Dag.Sub.refl _, fun e hss => by
        rw [(sameStop_cases hss).2.1 p1 l1 pc1 rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm2⟩
    | fault why =>
      rw [h0] at hm2; simp only [bind] at hm2
      exact ⟨.fault why, d4, Dag.Sub.refl _, fun e hss => ((sameStop_cases hss).2.2.2.1 why rfl).elim, hm2⟩
    | join fn jpc dp =>
      rw [h0] at hm2; simp only [bind] at hm2
      exact ⟨.join fn jpc dp, d4, Dag.Sub.refl _, fun e hss => ((sameStop_cases hss).2.2.2.2 fn jpc dp rfl).elim, hm2⟩
    | coll s1 p1 c1 a1 d1 pc1 =>
      rw [h0] at hm2; dsimp only at hm2
      obtain ⟨margs, d4', hmargs, hm2'⟩ := DM.bind_ok hm2
      obtain ⟨s4', hmlen, vmargs⟩ := mergeCollArgs_ok (m0 := m0) hcasz hmargs
      refine ⟨.coll s1 p1 c1 margs.toArray d1 pc1, d4', s4', fun e hss => ?_, hm2'⟩
      obtain ⟨a3, rfl, ha3sz⟩ := (sameStop_cases hss).2.2.1 s1 p1 c1 a1 d1 pc1 rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [hmlen, ha3sz],
        fun V mf hc i0 hp hca3 argsC hargsC => vmargs V mf hc i0 hp a3 argsC hca3 ha3sz hargsC⟩
  obtain ⟨s4, vthM⟩ := mergeTh_ok (m0 := m0) hthM
  obtain ⟨endAt, d4', s4', vendAt, hm2'⟩ := hend_split
  obtain ⟨writes, d5, hwrs, hm3⟩ := DM.bind_ok hm2'
  obtain ⟨wcond, d6, hwcs, hm4⟩ := DM.bind_ok hm3
  obtain ⟨rcond, d7, hrcs, hm5⟩ := DM.bind_ok hm4
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hm5
  obtain ⟨s5, hwl, vw⟩ := DM.mapM_ok (WrP m0 tg shared a.live)
    (fun l d e d' h => write_entry hinit h)
    (fun _ _ _ _ hp hs => wrP_mono hp hs) _ _ _ _ hwrs
  obtain ⟨s6, vwc⟩ := cond_fold_ok (m0 := m0) (·.wcond) _ {} _ _ _ hwcs
  obtain ⟨s7, vrc⟩ := cond_fold_ok (m0 := m0) (·.rcond) _ {} _ _ _ hrcs
  refine ⟨sx.trans (sf.trans (s4.trans (s4'.trans (s5.trans (s6.trans s7))))),
    fun V mf hc7 hobl th Mm hth hmem => ?_⟩
  have hc6 := hc7.mono s7
  have hc5 := hc6.mono s6
  have hc4' := hc5.mono s5
  have hc4 := hc4'.mono s4'
  have hc3 := hc4.mono s4
  obtain ⟨q, hq, hpc, hqo, hnf, hy, e0, hst, hss⟩ := key V mf hc3 hobl
  have hqps : q ∈ ps.toList := by simpa using hq
  have he0 : endAt0 = e0 := by rw [hendAt0] at hst; exact Option.some.inj hst
  subst he0
  obtain ⟨i0, hi0, hi0l, hl0, hyq!, hpick⟩ := live_pick_spec (Pred := PC V) hmap
    (fun i hi => by rw [getElem!_pos a.live i hi]; exact hlive i hi V mf hc3)
    ((hall V mf (hc3.mono sf)).2.1.sublist hsub) hy hpc
  have hfol := (hall V mf (hc3.mono sf)).2.2.2 q hq hpc hqo hnf th Mm hth
    (by rw [pempty_view]; exact hmem) (pempty_winv s)
    (fun fn pc dp _ hj => ((hext q hq).2.2 rfl fn pc dp hj).elim)
  obtain ⟨_, k, x', M', W, R, hstp, hW, hR, hB, hM, hun, hend⟩ := hfol
  have hwq : WInv q.1 := (hext q hq).1.winv (pempty_winv s)
  -- a byte the path writes is a key of the merged writes
  have hkey : ∀ l, l ∈ q.1.worder → writes.toArray.any (·.1 == l) = true := by
    intro l hl
    have hwo := writeOrder_mem (live := a.live) (pe := a.live[i0]'hi0l)
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 hi0l, hl0]; exact hl)
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hwo)
    have hj' : j < writes.length := by rw [hwl]; exact hj
    refine Array.any_eq_true.mpr ⟨j, by simpa using hj', ?_⟩
    simp only [List.getElem_toArray, beq_iff_eq]; rw [(vw j hj' hj).1, hjl]
  have hnot : ∀ l, writes.toArray.any (·.1 == l) = false → l ∉ q.1.worder := fun l h hl => by
    rw [hkey l hl] at h; cases h
  refine ⟨k, x', M', W, R, hstp, fun l h => ?_, fun l h => ?_, hB, fun l => ?_, fun l h => hun l (hnot l h), ?_⟩
  · obtain ⟨hwo_l, hwc_l⟩ := hW l h
    refine ⟨hw q hqps l hwo_l, ?_⟩
    have hwo_mem := writeOrder_mem (live := a.live) (pe := a.live[i0]'hi0l)
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 hi0l, hl0]; exact hwo_l)
    rw [(vwc V mf hc6 i0 hpick).1 l (Array.mem_toList_iff.mpr hwo_mem), hl0]; exact hwc_l
  · rcases hR l h with ⟨hr_l, hrc_l⟩ | hrg_l
    · have hl_rd := hr q hqps l hr_l
      refine .inl ⟨hl_rd, ?_⟩
      rw [(vrc V mf hc7 i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]; exact hrc_l
    · exact .inr (hg q hqps _ hrg_l)
  · have hQ : ∀ e ∈ writes.toArray, e.1 = l → (M' l).toNat = (e.2.val V 8).toNat := by
      intro e he hel; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using he)
      obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
      rw [h3 V mf hc5 i0 hpick, hl0, ← hel, h1]
      exact memOK_cb hM fun hn => by have := h2 i0 hi0l; rw [← getElem!_pos a.live i0 hi0l, hl0] at this; exact this hn
    obtain ⟨g1, g2⟩ := applyWrites_get shared writes.toArray l (fun b => (M' l).toNat = (b.val V 8).toNat) hQ
    cases hany : writes.toArray.any (·.1 == l)
    · have := g2 hany; unfold applyWrites at this ⊢; rw [this]
      have hv := hM l; rw [view_notin hwq (hnot l hany)] at hv; exact hv
    · obtain ⟨b, hb, hqb⟩ := g1 hany; unfold applyWrites at hb ⊢; rw [hb]; exact hqb
  · dsimp only; have hve := vendAt q.2 hss; revert hend hve; unfold EndOK EndSplitRel
    cases endAt0 <;> cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
    · rintro ⟨th', f, hx', hg'⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨th', f, hx', vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' (by rwa [hl0])⟩
    · rename_i _ _ _ _ _ _ _ _ _ a3 _ _
      rintro ⟨th', argsC, kC, hx', hargs, hg', hcont⟩ ⟨rfl, rfl, rfl, rfl, rfl, _, hmerge⟩
      have hca_i0 : a.collArgs[i0]! = a3 := by
        have := hca i0 (by omega) hi0; rw [← getElem!_pos ys i0 hi0, hyq!, hq2] at this
        rw [getElem!_pos a.collArgs i0 (by omega)]; exact this
      have hgM : GThOK V thM th' := vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' (by rwa [hl0])
      exact ⟨th', argsC, kC, hx', hmerge V mf hc4' i0 hpick hca_i0 argsC hargs, hgM, hcont thM hgM⟩
    · exact fun h _ => h


end AIRLean.Prove
