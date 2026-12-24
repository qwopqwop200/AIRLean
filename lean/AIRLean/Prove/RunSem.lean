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
  unfold tryMergeJoin at hmj
  dsimp only at hmj
  split at hmj
  rotate_left
  · obtain ⟨hEq, _⟩ := DM.pure_ok hmj; cases hEq
  rename_i hallWant
  obtain ⟨acc, d4a, hfold, hmj⟩ := DM.bind_ok hmj
  split at hmj
  · obtain ⟨hEq, _⟩ := DM.pure_ok hmj; cases hEq
  rename_i hneLive
  have hlive_pos : 0 < acc.live.size := by
    cases hsz : acc.live.size with
    | zero =>
      exfalso; apply hneLive
      simp [Array.isEmpty, hsz]
    | succ k => omega
  obtain ⟨d0, d4a', hget, hmj⟩ := DM.bind_ok hmj
  have hd0 : d0 = d4a ∧ d4a' = d4a := by
    change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
    simp only [Except.ok.injEq, Prod.mk.injEq] at hget
    exact ⟨hget.1.symm, hget.2.symm⟩
  obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
  cases hbuild : (mergeJoinBuild shared init p0 want acc).run d4a with
  | error err =>
    rw [hbuild] at hmj
    obtain ⟨h, _⟩ := DM.pure_ok hmj
    cases h
  | ok res =>
    rcases res with ⟨pm', dM'⟩
    rw [hbuild] at hmj
    obtain ⟨_, dM'', hset, hmj⟩ := DM.bind_ok hmj
    have hdM'' : dM'' = dM' := by
      change Except.ok ((), dM') = Except.ok (_, dM'') at hset
      simp only [Except.ok.injEq, Prod.mk.injEq] at hset
      exact hset.2.symm
    subst hdM''
    obtain ⟨h1, rfl⟩ := DM.pure_ok hmj
    cases h1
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
    have hlenY : acc.live.size = ys.length := by
      have := congrArg List.length hmapY; simpa using this
    have hli : ∀ i (h1 : i < acc.live.size) (h2 : i < ys.length), acc.live[i].1 = ys[i].1 := by
      intro i h1 h2
      have := congrArg (fun l => l[i]?) hmapY
      simp only [List.getElem?_map, Array.getElem?_toList] at this
      rw [Array.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
      simpa using this
    have hlive_mem : ∀ i (hi : i < acc.live.size), ∃ q ∈ a ++ b, q.1 = acc.live[i].1 := by
      intro i hi
      have hmemY : ys[i]'(by omega) ∈ (a ++ b).toList := hsubY.subset (List.getElem_mem _)
      exact ⟨ys[i]'(by omega), Array.mem_toList_iff.mp hmemY, (hli i hi (by omega)).symm⟩
    have hlive_ext_cond : ∀ q ∈ a ++ b, ∃ cs, q.1.conds = pa.conds ++ cs := by
      intro q hq
      rcases Array.mem_append.mp hq with hqa | hqb
      · obtain ⟨cs, hcs⟩ := (hexta q hqa).1.conds
        exact ⟨#[x] ++ cs, by rw [hcs]; simp⟩
      · obtain ⟨cs, hcs⟩ := (hextb q hqb).1.conds
        exact ⟨#[nx] ++ cs, by rw [hcs]; simp⟩
    have hlive_worder : ∀ q ∈ a ++ b, ∀ l ∈ pa.worder, l ∈ q.1.worder := by
      intro q hq l hl
      rcases Array.mem_append.mp hq with hqa | hqb
      · exact (hexta q hqa).1.worder l hl
      · exact (hextb q hqb).1.worder l hl
    let worder := writeOrder acc.live
    let wmap := writes.foldl (fun (m : Std.HashMap Loc Arg) (l, v) => m.insert l v) {}
    have hwmap_inv : ∀ l, l ∈ worder ↔ wmap.contains l := by
      intro l
      have hkeys : (∃ e ∈ writes, e.1 = l) ↔ l ∈ worder := by
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hj' : j < worder.toList.length := by rw [← hwl]; exact hj
          rw [(vw j hj hj').1]
          exact Array.mem_toList_iff.mp (List.getElem_mem hj')
        · intro hl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hl)
          have hj' : j < writes.length := by rw [hwl]; exact hj
          exact ⟨writes[j], List.getElem_mem hj', (vw j hj' hj).1⟩
      have hcont_fold : ∀ (ws : List (Loc × Arg)) (m : Std.HashMap Loc Arg),
          (ws.foldl (fun m (k, v) => m.insert k v) m).contains l = true ↔
          (∃ e ∈ ws, e.1 = l) ∨ m.contains l = true := by
        intro ws
        induction ws with
        | nil => intro m; simp
        | cons kv rest ih =>
          intro m
          rcases kv with ⟨k, v⟩
          rw [List.foldl_cons, ih (m.insert k v), Std.HashMap.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
          constructor
          · rintro (⟨e, he, hel⟩ | hkl | hm)
            · exact .inl ⟨e, .inr he, hel⟩
            · exact .inl ⟨(k, v), .inl rfl, hkl⟩
            · exact .inr hm
          · rintro (⟨e, rfl | he, hel⟩ | hm)
            · exact .inr (.inl hel)
            · exact .inl ⟨e, he, hel⟩
            · exact .inr (.inr hm)
      have hcf := hcont_fold writes {}
      simp only [Std.HashMap.contains_empty, Bool.false_eq_true, or_false] at hcf
      exact hkeys.symm.trans hcf.symm
    let pmVal : Path := Path.mk thM p0.conds acc.obls wmap worder wcond acc.reads rcond acc.regions
      (acc.live.foldl (fun (acc : Std.HashMap (Nat × Nat) Nat) (q, _) =>
        q.visits.fold (fun m k v => m.insert k (max (m.getD k 0) v)) acc) p0.visits) 3
    have hpm_ext : Ext pa pmVal := by
      refine ⟨⟨#[], by simp [pmVal, p0]⟩, fun o ho => hO0 o (hobl o ho), fun l hl => ?_,
        fun l hl => hR0 l hl, fun r hr => hG0 r hr, fun _ => hwmap_inv⟩
      obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem 0 hlive_pos
      have h0 : l ∈ acc.live[0].1.worder := by rw [← hq0eq]; exact hlive_worder q0 hq0 l hl
      exact writeOrder_mem (live := acc.live) (pe := acc.live[0]) (Array.getElem_mem hlive_pos) h0
    refine ⟨hsub.trans (sn.trans (sa.trans (sb.trans (sm.trans sm2)))),
      fun q hq => ⟨hpm_ext.trans (hext2 q hq).1, (hext2 q hq).2⟩, fun V mf hV => ?_⟩
    have hVd4e := hV.mono sm2
    have hVd4d := hVd4e.mono s4e
    have hVd4c := hVd4d.mono s4d
    have hVd4b := hVd4c.mono s4c
    have hVd4a := hVd4b.mono s4b
    have hVd4 := hVd4a.mono sfold
    have hVd3 := hVd4.mono sb
    have hVd2 := hVd3.mono sa
    have hnot := vn V m0 mf hVd2
    obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hVd3
    obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hVd4
    obtain ⟨cov2, pw2, hwm2, fol2⟩ := hall2 V mf hV
    have hwc_pm : ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (wcond.getD l (.imm 0)) := by
      intro l hl
      obtain ⟨i0, hpick⟩ := exists_pick V (acc.live.map (·.2)) hlive_pos
      obtain ⟨hinW, houtW⟩ := vwc V mf hVd4d i0 hpick
      by_cases hmemW : l ∈ worder.toList
      · rw [hinW l hmemW]
        obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem i0 hpick.1
        rw [getElem!_pos acc.live i0 hpick.1, ← hq0eq]
        rcases Array.mem_append.mp hq0 with hqa | hqb
        · exact (hwma q0 hqa l).1 hl
        · exact (hwmb q0 hqb l).1 hl
      · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, houtW l hmemW]
        simpa [p0, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?] using hl
    have hrc_pm : ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (rcond.getD l (.imm 0)) := by
      intro l hl
      obtain ⟨i0, hpick⟩ := exists_pick V (acc.live.map (·.2)) hlive_pos
      obtain ⟨hinR, houtR⟩ := vrc V mf hVd4e i0 hpick
      by_cases hmemR : l ∈ acc.reads.toList
      · rw [hinR l hmemR]
        obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem i0 hpick.1
        rw [getElem!_pos acc.live i0 hpick.1, ← hq0eq]
        rcases Array.mem_append.mp hq0 with hqa | hqb
        · exact (hwma q0 hqa l).2 hl
        · exact (hwmb q0 hqb l).2 hl
      · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, houtR l hmemR]
        simpa [p0, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?] using hl
    refine ⟨cov2, pw2, fun q hq l => ⟨fun hl => (hwm2 q hq l).1 (hwc_pm l hl), fun hl => (hwm2 q hq l).2 (hrc_pm l hl)⟩,
      fun q2 hq2 hpc2 hob2 hnf2 th Mm hth hmem hw hcont2 => ?_⟩
    have hpc_pa : PC V pa := PC.of_ext (hpm_ext.trans (hext2 q2 hq2).1) hpc2
    have hob_acc : ∀ o ∈ acc.obls, holds V o.1 := fun o ho => hob2 o ((hext2 q2 hq2).1.obls o ho)
    obtain ⟨hob_p0, hob_arms⟩ := hOb V mf hVd4a hob_acc
    have hob_obls' : ∀ o ∈ obls', holds V o.1 := hob_p0
    obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
      (sn.trans (sa.trans (sb.trans (sm.trans sm2)))) hV hob_obls' hth
    have hst := GroupLink.steps_of_next he
    have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he
    have hfol_step : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) →
        ∀ f, L.cap - th.t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f th = nxOf M c p L.cap th := fun hgo' f hf => by
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog] at hgo' ⊢
        rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
        unfold nxOf; rw [← hn]
    have pct : ∀ q ∈ a, PC V q.1 → holds V x := fun q hq h =>
      PC.of_ext (hexta q hq).1 h x (by simp)
    have pcf : ∀ q ∈ b, PC V q.1 → ¬ holds V x := fun q hq h =>
      hnot.mp (PC.of_ext (hextb q hq).1 h nx (by simp))
    have hpw_ab : (a ++ b).toList.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) := by
      rw [Array.toList_append, List.pairwise_append]
      exact ⟨pwa, pwb, fun q hq q' hq' ⟨h1, h2⟩ =>
        pcf q' (Array.mem_toList_iff.mp hq') h2 (pct q (Array.mem_toList_iff.mp hq) h1)⟩
    -- Pick the unique path `q1 ∈ a ++ b` whose path condition holds under `V`.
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
        have hxf : (x.val V 1).getLsbD 0 = false := by simpa [holds] using hxV
        exact ⟨q1, Array.mem_append_right _ hq1, hpc1, .inr ⟨hq1, hxf⟩⟩
    obtain ⟨q1, hq1_ab, hpc1, hq1_side⟩ := hq1_ex
    have hrel1 : RelPC V pa.conds.size q1.1 :=
      (relPC_iff_pc (hlive_ext_cond q1 hq1_ab) hpc_pa).mpr hpc1
    obtain ⟨hq1_obls, hq1_nf⟩ := hob_arms q1 (Array.mem_toList_iff.mpr hq1_ab) hrel1
    have hq1_end : q1.2 = want := by
      rw [Array.all_eq_true] at hallWant
      obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hq1_ab)
      have hokW := hallWant idx (by simpa using hidx)
      rw [← Array.getElem_toList (h := by simpa using hidx), hidxEq] at hokW
      simp only [Bool.or_eq_true] at hokW
      rcases hokW with hEq | hFlt
      · cases hq2 : q1.2 with
        | join fn pc dp =>
          rw [hq2] at hEq
          change (fn == pa.th.fn && (pc == jpc && dp == pa.th.stack.length)) = true at hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨h1, h2, h3⟩
          rw [h1, h2, h3]
        | _ =>
          rw [hq2] at hEq
          change false = true at hEq
          cases hEq
      · cases hq2 : q1.2 with
        | fault why => exact (hq1_nf why hq2).elim
        | _ => simp at hFlt
    have hq1_ys : q1 ∈ ys := hinY q1 (Array.mem_toList_iff.mpr hq1_ab) hq1_nf
    obtain ⟨i0, hi0, hyq1⟩ := List.getElem_of_mem hq1_ys
    have hl0 : acc.live[i0]!.1 = q1.1 := by
      rw [getElem!_pos acc.live i0 (by omega), hli i0 (by omega) hi0, hyq1]
    have hpw_ys : ys.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) := hpw_ab.sublist hsubY
    have hpick : Pick V (acc.live.map (·.2)) acc.live.size i0 := by
      refine ⟨by omega, fun _ => ?_, fun i hi => ?_⟩
      · rw [amap_get! (by omega), getElem!_pos acc.live i0 (by omega),
          hlvY i0 (by omega) V mf hVd4a, hli i0 (by omega) hi0, hyq1]
        exact hrel1
      · rw [amap_get! (by omega), getElem!_pos acc.live i (by omega),
          hlvY i (by omega) V mf hVd4a, hli i (by omega) (by omega)]
        intro hrel_i
        have hmem_i : ys[i]'(by omega) ∈ a ++ b :=
          Array.mem_toList_iff.mp (hsubY.subset (List.getElem_mem _))
        have hpc_i : PC V (ys[i]'(by omega)).1 :=
          (relPC_iff_pc (hlive_ext_cond _ hmem_i) hpc_pa).mp hrel_i
        exact List.pairwise_iff_getElem.mp hpw_ys i i0 (by omega) hi0 hi
          ⟨hpc_i, by rw [hyq1]; exact hpc1⟩
    -- Continuation for `fola`/`folb`: `q1` ends at `.join`, and `fol2` runs from `pmVal`.
    have hcont1 : ∀ fn pc dp th_end, q1.2 = .join fn pc dp → GThOK V q1.1.th th_end →
        ∀ f, L.cap - th_end.t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f th_end = nxOf M c p L.cap th_end := by
      intro fn pc dp th_end _ hth_end
      have hth_pm : GThOK V pmVal.th th_end :=
        vthM (by simp [want]) (fun _ h => by simp [want] at h) V mf hVd4b i0 hpick th_end (by rwa [hl0])
      let M_canon : Loc → UInt8 := fun l =>
        match PView pmVal shared l with
        | some a => UInt8.ofNat (a.val V 8).toNat
        | none => m0 l
      have hmem_canon : MemOK V m0 tg (PView pmVal shared) M_canon := by
        intro l
        cases hv : PView pmVal shared l with
        | none => simp [M_canon, hv]
        | some a =>
          simp only [M_canon, hv]
          have hlt8 : (a.val V 8).toNat < 256 := BitVec.isLt _
          simp [UInt8.ofNat]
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
    rw [hq1_end] at hend1
    obtain ⟨th_mid, rfl, hth_mid_q1⟩ := hend1
    have hth_mid : GThOK V pmVal.th th_mid :=
      vthM (by simp [want]) (fun _ h => by simp [want] at h) V mf hVd4b i0 hpick th_mid (by rwa [hl0])
    have hwq1 : WInv q1.1 := by
      rcases hq1_side with ⟨hqa, _⟩ | ⟨hqb, _⟩
      · exact (hexta q1 hqa).1.winv hw
      · exact (hextb q1 hqb).1.winv hw
    have hq1_wo_sub : ∀ l, l ∈ q1.1.worder → l ∈ worder := fun l hl =>
      writeOrder_mem (live := acc.live) (pe := acc.live[i0]'(by omega))
        (Array.getElem_mem (by omega)) (by rw [← getElem!_pos acc.live i0 (by omega), hl0]; exact hl)
    have hmem_pm : MemOK V m0 tg (PView pmVal shared) M1 := by
      intro l
      have hQ : ∀ e ∈ writes, e.1 = l → (M1 l).toNat = (e.2.val V 8).toNat := by
        intro e he hel
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
        rw [h3 V mf hVd4c i0 hpick, hl0, ← hel, h1]
        refine memOK_cb hM1 fun hnone => ?_
        have := h2 i0 (by omega)
        rw [← getElem!_pos acc.live i0 (by omega), hl0] at this
        exact this hnone
      obtain ⟨hg1, hg2⟩ := wmap_fold_spec writes {} l (fun b => (M1 l).toNat = (b.val V 8).toNat) hQ
      by_cases hlW : l ∈ worder
      · have hexW : ∃ e ∈ writes, e.1 = l := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hlW)
          have hj' : j < writes.length := by rw [hwl]; exact hj
          exact ⟨writes[j], List.getElem_mem hj', (vw j hj' hj).1⟩
        obtain ⟨b, hb, hqb⟩ := hg1 hexW
        have hview : PView pmVal shared l = some b := by
          simp only [PView, pmVal, wmap, hb]; rfl
        rw [hview]; exact hqb
      · have hneW : ∀ e ∈ writes, e.1 ≠ l := by
          intro e he hel
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hj' : j < worder.toList.length := by rw [← hwl]; exact hj
          have := (vw j hj hj').1
          rw [this] at hel
          exact hlW (hel ▸ Array.mem_toList_iff.mp (List.getElem_mem hj'))
        have hnone : wmap.get? l = none := by
          have h := hg2 hneW
          simp only [wmap, h, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
        have hview : PView pmVal shared l = shared.get? l := by
          simp only [PView, pmVal, hnone]; rfl
        rw [hview]
        have hnotq1 : l ∉ q1.1.worder := fun h => hlW (hq1_wo_sub l h)
        have hv := hM1 l
        rw [view_notin hwq1 hnotq1] at hv
        exact hv
    obtain ⟨_, k2, x2, M2, W2, R2, hstp2, hW2, hR2, hB2, hM2, hun2, hend2⟩ :=
      fol2 q2 hq2 hpc2 hob2 hnf2 th_mid M1 hth_mid hmem_pm hwmap_inv hcont2
    refine ⟨hfol_step hgo1, k1 + k2, x2, M2, fun a => W1 a ∨ W2 a, fun a => R1 a ∨ R2 a,
      ?_, ?_, ?_, ?_, hM2, ?_, hend2⟩
    · unfold nxOf at hstp1 hstp2 ⊢
      rw [hn]
      exact GroupLink.Steps.trans _ hstp1 hstp2
    · rintro l (h1 | h2)
      · obtain ⟨hl_wo, hl_wc⟩ := hW1 l h1
        have hl_pm : l ∈ worder := hq1_wo_sub l hl_wo
        refine ⟨(hext2 q2 hq2).1.worder l hl_pm, (hwm2 q2 hq2 l).1 ?_⟩
        rw [(vwc V mf hVd4d i0 hpick).1 l (Array.mem_toList_iff.mpr hl_pm), hl0]
        exact hl_wc
      · exact hW2 l h2
    · rintro l (h1 | h2)
      · rcases hR1 l h1 with ⟨hr, hrc⟩ | hrg
        · have hl_rd : l ∈ acc.reads := hRd1 q1 (Array.mem_toList_iff.mpr hq1_ab) l hr
          refine .inl ⟨(hext2 q2 hq2).1.reads l hl_rd, (hwm2 q2 hq2 l).2 ?_⟩
          rw [(vrc V mf hVd4e i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]
          exact hrc
        · exact .inr ((hext2 q2 hq2).1.regions _ (hG1 q1 (Array.mem_toList_iff.mpr hq1_ab) _ hrg))
      · exact hR2 l h2
    · rintro l ((h1 | h2) | (h1 | h2))
      · exact hB1 l (.inl h1)
      · exact hB2 l (.inl h2)
      · exact hB1 l (.inr h1)
      · exact hB2 l (.inr h2)
    · intro l hl
      have hl_pm : l ∉ worder := fun h => hl ((hext2 q2 hq2).1.worder l h)
      have hl_q1 : l ∉ q1.1.worder := fun h => hl_pm (hq1_wo_sub l h)
      rw [hun2 l hl, hun1 l hl_q1]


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
    have e0 : Ext pa { pa with obls := obls' } :=
      ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    exact ex_fault (hsub.trans sn) e0 rfl rfl (fun _ _ h => h)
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
        unfold tryMergeJoin at hdj
        dsimp only at hdj
        split at hdj
        rotate_left
        · obtain ⟨h, _⟩ := DM.pure_ok hdj; cases h
        obtain ⟨acc, d4a, hfold, hdj⟩ := DM.bind_ok hdj
        split at hdj
        · obtain ⟨hEq, rfl⟩ := DM.pure_ok hdj
          cases hEq
          obtain ⟨sfold, hO0, hR0, _, hG0, _, _, _, _⟩ :=
            mergeJoin_fold (m0 := m0)
              (acc0 := { obls := obls', reads := pa.reads, regions := pa.regions, live := #[] })
              rfl hfold
          obtain ⟨hsub, hobl⟩ := step_ext hstep
          obtain ⟨sn, _⟩ := not1_val (DM.dm_ok hn)
          have e0 : Ext pa { pa with obls := acc.obls, reads := acc.reads, regions := acc.regions, visits := visits' } :=
            ⟨⟨#[], by simp⟩, fun o ho => hO0 o (hobl o ho), fun _ h => h, hR0, hG0, id⟩
          exact ex_fault (hsub.trans (sn.trans (hIa.1.trans (hIb.1.trans sfold)))) e0 rfl rfl (fun _ _ h => h)
        · obtain ⟨d0, d4a', hget, hdj⟩ := DM.bind_ok hdj
          have hd0 : d0 = d4a ∧ d4a' = d4a := by
            change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
            simp only [Except.ok.injEq, Prod.mk.injEq] at hget
            exact ⟨hget.1.symm, hget.2.symm⟩
          obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
          cases hbuild : (mergeJoinBuild shared init { pa with obls := obls', visits := visits' }
              (.join pa.th.fn jpc pa.th.stack.length) acc).run d4a with
          | error err =>
            rw [hbuild] at hdj
            obtain ⟨h, _⟩ := DM.pure_ok hdj; cases h
          | ok res =>
            rcases res with ⟨pm', dM'⟩
            rw [hbuild] at hdj
            obtain ⟨_, dM'', _, hdj⟩ := DM.bind_ok hdj
            obtain ⟨h, _⟩ := DM.pure_ok hdj; cases h
      | fallback =>
        have hsM : d2.Sub dM := by
          unfold tryMergeJoin at hdj
          dsimp only at hdj
          split at hdj
          rotate_left
          · obtain ⟨_, rfl⟩ := DM.pure_ok hdj
            exact hIa.1.trans hIb.1
          obtain ⟨acc, d4a, hfold, hdj⟩ := DM.bind_ok hdj
          split at hdj
          · obtain ⟨h, _⟩ := DM.pure_ok hdj; cases h
          obtain ⟨sfold, _⟩ :=
            mergeJoin_fold (m0 := m0)
              (acc0 := { obls := obls', reads := pa.reads, regions := pa.regions, live := #[] })
              rfl hfold
          obtain ⟨d0, d4a', hget, hdj⟩ := DM.bind_ok hdj
          have hd0 : d0 = d4a ∧ d4a' = d4a := by
            change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
            simp only [Except.ok.injEq, Prod.mk.injEq] at hget
            exact ⟨hget.1.symm, hget.2.symm⟩
          obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
          cases hbuild : (mergeJoinBuild shared init { pa with obls := obls', visits := visits' }
              (.join pa.th.fn jpc pa.th.stack.length) acc).run d4a with
          | error err =>
            rw [hbuild] at hdj
            obtain ⟨_, rfl⟩ := DM.pure_ok hdj
            exact hIa.1.trans (hIb.1.trans sfold)
          | ok res =>
            rcases res with ⟨pm', dM'⟩
            rw [hbuild] at hdj
            obtain ⟨_, dM'', _, hdj⟩ := DM.bind_ok hdj
            obtain ⟨h, _⟩ := DM.pure_ok hdj; cases h
        exact hfallback dM hsM hx1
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
        simp only [hv, ↓reduceIte]
        have hg := gth_resumed_none hs' hs'.t hs'.lane
        exact ⟨hg.t, hg.stage, hg.spin, hg.cap, hg.lane⟩
      | false =>
        have hdst : dst = some t'.pending := hnvoid hv
        subst hdst
        intro sv' hsv'
        simp only [hv, Bool.false_eq_true, ↓reduceIte]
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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as al off0
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as1 al1 off1
  split at hx
  rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩, hvn⟩ := hchk
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i S hSz
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i n mk hsc
  obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
  cases r0 with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    have hdEq := matLoadElem_err hr0
    subst hdEq
    obtain ⟨hsub, hobl0⟩ := step_ext hstep
    have e0 : Ext pa { pa with obls := obls' } :=
      ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    exact ex_fault_gen hsub e0 rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  | ok res0 =>
    rcases res0 with ⟨v0, p'⟩
    obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
    cases r1 with
    | error why =>
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      have hdEq := matLoadElem_err hr1
      subst hdEq
      obtain ⟨hsub, hobl0⟩ := step_ext hstep
      obtain ⟨s0, e1, _, hcond1, _, _, hwc1, hrc1, _⟩ := matLoadElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
      have e0 : Ext pa { pa with obls := obls' } :=
        ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
      exact ex_fault_gen (hsub.trans s0) (e0.trans e1) hcond1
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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as al off0
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as1 al1 off1
  split at hx
  rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩ := hchk
  split at hx
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i S hSz
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i n mk hsc
  obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
  cases r0 with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    have hdEq := matStoreElem_err hr0
    subst hdEq
    obtain ⟨hsub, hobl0⟩ := step_ext hstep
    have e0 : Ext pa { pa with obls := obls' } :=
      ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    exact ex_fault_gen hsub e0 rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  | ok p' =>
    obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
    cases r1 with
    | error why =>
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      have hdEq := matStoreElem_err hr1
      subst hdEq
      obtain ⟨hsub, hobl0⟩ := step_ext hstep
      obtain ⟨s0, e1, _, hcond1, _, hrc1, _, hwc1, _⟩ := matStoreElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
      have e0 : Ext pa { pa with obls := obls' } :=
        ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
      exact ex_fault_gen (hsub.trans s0) (e0.trans e1) hcond1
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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i al off
  by_cases hal : (al == 0) = true
  · simp only [hal, ↓reduceIte] at hx
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  simp only [hal, Bool.false_eq_true, ↓reduceIte] at hx
  split at hx
  rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i hrange
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
  obtain ⟨hlo, hhi⟩ := hrange
  have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
  have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
    getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
  split at hx
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  rename_i hnlv
  have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
    rw [ha_eq] at hnlv; simpa using hnlv
  split at hx
  · rename_i n mk hsc
    cases off with
    | imm o =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon hninit
      rw [ha_eq] at hon hninit hx
      have hinit_all : ∀ i < n, o + i ∈ (th1.priv.allocs[al - th1.priv.base]).init := by
        have hall : (List.range n).all (fun i => (th1.priv.allocs[al - th1.priv.base]).init.contains (o + i)) = true := by
          simpa using hninit
        rw [List.all_eq_true] at hall
        exact fun i hi => Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))
      obtain ⟨acc, d2, hcat, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d3, hmk, hx⟩ := DM.bind_ok hx
      have hn0 := (priv_load_scalar c.L c.ftz hsc hmk).1
      have hsmk := (priv_load_scalar c.L c.ftz hsc hmk).2.1
      obtain ⟨scat, vcat⟩ := concatBytes_val (by simp; exact hn0) hcat
      have hI := IH _ _ _ _ hx
      refine ex_pload (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hsc hlo hhi hlv scat hmk rfl rfl (fun _ h => h)
        rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf hV _ => ?_) hI
      refine ⟨o, imm_toInt (by omega), by omega, hinit_all, ?_⟩
      have hv := vcat V m0 mf (hV.mono (hsmk.trans hI.1))
      rw [Array.size_map, Array.size_range] at hv
      rw [hv]; congr 1
      simp [vals8]
    | node id =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · exact (DM.throw_ok hx).elim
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
      have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
      have haSn : n ≤ a.size := by dsimp only [a]; omega
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
        hn0 (by omega) hgen
      obtain ⟨su, vu⟩ := privInitObls_ok Hit hh huobls
      have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
          ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
        fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
      obtain ⟨sg2, _, hgv⟩ := gather_val (w := 8 * n) (m0 := m0)
        (word := fun j => concatBytes ((Array.range n).map fun i => a.bytes.getD (j * n + i) (.imm 0)))
        Hit
        (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
          ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)))
        (fun _ => True) hh'
        (fun j d a' d' _ e => by
          obtain ⟨sc, vc⟩ := concatBytes_val (by simp; exact hn0) e
          refine ⟨sc, trivial, fun V mf hc => ?_⟩
          apply BitVec.eq_of_toNat_eq
          have hv := vc V m0 mf hc
          rw [Array.size_map, Array.size_range] at hv
          rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
          · congr 1; simp [vals8]
          · have := leL_lt ((List.range n).map fun i => ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)
              (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)
            simpa using this) hacc
      refine ex_pload (pl := { pa with obls := obls' ++ more ++ uobls, th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hsc hlo hhi hlv (sg.trans (su.trans sg2)) hmk rfl rfl
        (fun o h => Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl h)))) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (su.trans (sg2.trans (hsmk.trans hI.1))))
        (fun o h => hob o (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr h)))))
      have hinit0 := vu V m0 mf (hV.mono (sg2.trans (hsmk.trans hI.1)))
        (fun o h => hob o (Array.mem_append.mpr (.inr h))) j0 hj0 hhit0
      have hj0n : j0 * n + n ≤ a.size := by
        have := Nat.div_mul_le_self a.size n
        have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
        rw [Nat.succ_mul] at this; omega
      refine ⟨j0 * n, hoff, hj0n, hinit0, ?_⟩
      rw [hgv V mf (hV.mono (hsmk.trans hI.1)) j0 hj0 hhit0 hlt0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := leL_lt ((List.range n).map fun i => ((a.bytes.getD (j0 * n + i) (.imm 0)).val V 8).toNat)
        (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)
      simpa using this
  · split at hx
    rotate_left; · exact (DM.throw_ok hx).elim
    rename_i n hcsz
    cases off with
    | imm o =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon hninit
      rw [ha_eq] at hon hninit hx
      have hinit_all : ∀ i < n, o + i ∈ (th1.priv.allocs[al - th1.priv.base]).init := by
        have hall : (List.range n).all (fun i => (th1.priv.allocs[al - th1.priv.base]).init.contains (o + i)) = true := by
          simpa using hninit
        rw [List.all_eq_true] at hall
        exact fun i hi => Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))
      obtain ⟨sv, d2, hdec, hx⟩ := DM.bind_ok hx
      have hI := IH _ _ _ _ hx
      refine ex_pload_comp
        (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
        hc hcap hstep hsteps hcsz (by simp) hlo hhi hlv (Dag.Sub.refl _) hdec
        rfl rfl (fun _ h => h) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf _ _ => ⟨o, imm_toInt (by omega), by omega, hinit_all, fun i hi => by
          rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi),
            Array.getElem_map, Array.getElem_range]⟩) hI
    | node id =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · exact (DM.throw_ok hx).elim
      rename_i hSn hS63
      rw [ha_eq] at hSn hS63 hx
      obtain ⟨⟨hitOf, more⟩, d2, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨uobls, d2u, huobls, hx⟩ := DM.bind_ok hx
      obtain ⟨bs, d3, hgb, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d4, hdec, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      have hI := IH _ _ _ _ hx
      let a := th1.priv.allocs[al - th1.priv.base]
      have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
      have haSn : n ≤ a.size := by dsimp only [a]; omega
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
        hn0 (by omega) hgen
      obtain ⟨su, vu⟩ := privInitObls_ok Hit hh huobls
      have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
          ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
        fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
      obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Unit) (m0 := m0) Hit
        (fun _ _ => True) (fun _ V off => ((a.bytes.getD off (.imm 0)).val V 8).toNat)
        hh' (fun off d a' d' e => by
          obtain ⟨rfl, rfl⟩ := DM.pure_ok e
          exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => rfl⟩) hgb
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
      have hj0n : j0 * n + n ≤ a.size := by
        have := Nat.div_mul_le_self a.size n
        have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
        rw [Nat.succ_mul] at this; omega
      refine ⟨j0 * n, hoff, hj0n, hinit0, fun i hi => ?_⟩
      exact (vgb V mf (hV.mono (hsdec.trans hI.1)) () trivial j0 hj0 hhit0 hlt0 i hi).symm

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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i al off
  by_cases hal0 : al = 0
  · simp only [hal0, beq_self_eq_true, ↓reduceIte] at hx
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  simp only [beq_false_of_ne hal0, Bool.false_eq_true, ↓reduceIte] at hx
  split at hx
  rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i hrange
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
  obtain ⟨hlo, hhi⟩ := hrange
  have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
  have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
    getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
  split at hx
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  rename_i hnlv
  have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
    rw [ha_eq] at hnlv; simpa using hnlv
  split at hx
  · rename_i n mk hsc
    cases off with
    | imm o =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon
      rw [ha_eq] at hon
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
      refine ⟨o, imm_toInt (by omega), by omega, fun i hi => ?_, fun j _ hj => by rw [hout j hj],
        fun j _ hj hmem => priv_foldl_init _ o n j hmem hj⟩
      rw [hin i hi, getElem!_pos bs i (by omega)]
      exact vbs V m0 mf (hV.mono hI.1) i (by omega)
    | node id =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · exact (DM.throw_ok hx).elim
      rename_i hSn hS63
      rw [ha_eq] at hSn hS63
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 : 0 < n := by
        rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
        · omega
        · cases k <;> simp [FKind.bits]
      let a := th1.priv.allocs[al - th1.priv.base]
      have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
      have haSn : n ≤ a.size := by dsimp only [a]; omega
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
        hn0 (by omega) (by simpa [ha_eq] using hgen)
      obtain ⟨s4, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh (by simpa [ha_eq] using hscat)
      rw [setBytes_eq_set! th1.priv al bytes' th1.priv.allocs[al - th1.priv.base]!.init hlo hhi, ha_eq] at hx
      have hI := IH _ _ _ _ hx
      refine ex_pstore (pl := { pa with obls := obls' ++ more, th := { th1 with priv := th1.priv.setBytes al bytes' a.init } })
        hc hcap hstep hsteps hty hlo hhi hlv (s2.trans (sg.trans s4)) rfl rfl
        (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
        (fun V mf hV hob => ?_) hI
      obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono (s4.trans hI.1))
        (fun o h => hob o (Array.mem_append.mpr (.inr h)))
      have hj0n : j0 * n + n ≤ a.size := by
        have := Nat.div_mul_le_self a.size n
        have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
        rw [Nat.succ_mul] at this; omega
      obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
      refine ⟨j0 * n, hoff, hj0n, fun i hi => ?_, fun j _ hj => hout j hj, fun _ _ _ h => h⟩
      rw [hin i hi, getElem!_pos bs i (by omega)]
      exact vbs V m0 mf (hV.mono (sg.trans (s4.trans hI.1))) i (by omega)
  · split at hx
    rotate_left; · exact (DM.throw_ok hx).elim
    rename_i n hcsz
    split at hx
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
    rename_i hdense
    cases off with
    | imm o =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon
      rw [ha_eq] at hon
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      rw [setBytes_eq_set! th1.priv al _ _ hlo hhi, ha_eq] at hx
      have hI := IH _ _ _ _ hx
      let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) (th1.priv.allocs[al - th1.priv.base]).bytes
      let init' := (List.range n).foldl (fun s i => s.insert (o + i)) (th1.priv.allocs[al - th1.priv.base]).init
      obtain ⟨hin, hout⟩ := priv_foldl_insert (th1.priv.allocs[al - th1.priv.base]).bytes o (fun i => bs[i]!) n
      refine ex_pstore_comp
        (pl := { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' init' } })
        hc hcap hstep hsteps hcsz hdense hlo hhi hlv hbs (Dag.Sub.refl _) rfl rfl (fun _ h => h)
        rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf _ _ => ?_) hI
      refine ⟨o, imm_toInt (by omega), by omega, fun i hi => by rw [hin i hi], fun j _ hj => by rw [hout j hj],
        fun j _ hj hmem => priv_foldl_init _ o n j hmem hj⟩
    | node id =>
      dsimp only at hx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · exact (DM.throw_ok hx).elim
      rename_i hSn hS63
      rw [ha_eq] at hSn hS63
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      let a := th1.priv.allocs[al - th1.priv.base]
      have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
      have haSn : n ≤ a.size := by dsimp only [a]; omega
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
        hn0 (by omega) (by simpa [ha_eq] using hgen)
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
      have hj0n : j0 * n + n ≤ a.size := by
        have := Nat.div_mul_le_self a.size n
        have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
        rw [Nat.succ_mul] at this; omega
      obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
      exact ⟨j0 * n, hoff, hj0n, hin, fun j _ hj => hout j hj, fun _ _ _ h => h⟩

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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as al off
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i o
  split at hx
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  rename_i ho63
  split at hx
  · rename_i has0
    have has0' : as = 0 := by simpa using has0
    subst has0'
    split at hx
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    split at hx
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
    rename_i hrange
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    obtain ⟨hlo, hhi⟩ := hrange
    have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
    have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
      getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
    split at hx
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    rename_i hnlv
    have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
      rw [ha_eq] at hnlv; simpa using hnlv
    split at hx
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    rename_i hon
    rw [ha_eq] at hon
    rw [setBytes_eq_set! th1.priv al _ _ hlo hhi, ha_eq] at hx
    exact ex_memset_priv hc hcap hstep hsteps (by omega) hlo hhi hlv (by omega) (IH _ _ _ _ hx)
  · split at hx
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
    rename_i has
    have has' : 0 < as ∧ as ≤ 3 := by simpa using has
    split at hx
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    split at hx
    rotate_left; · exact (DM.throw_ok hx).elim
    rename_i S hSz
    split at hx
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    rename_i hon
    have hfold_eq : (List.range n).foldl (fun (x : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
        let l : Loc := { space := as, alloc := al, off := o + i }
        (x.1.insert l v, if x.1.contains l then x.2.1 else x.2.1.push l, x.2.2.insert l (.imm 1)))
        (pa.writes, pa.worder, pa.wcond) =
      (List.range n).foldl (storeStep (Array.replicate n v) as al o) (pa.writes, pa.worder, pa.wcond) := by
      have haux : ∀ k ≤ n, ∀ init0,
          (List.range k).foldl (fun (x : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
            let l : Loc := { space := as, alloc := al, off := o + i }
            (x.1.insert l v, if x.1.contains l then x.2.1 else x.2.1.push l, x.2.2.insert l (.imm 1))) init0 =
          (List.range k).foldl (storeStep (Array.replicate n v) as al o) init0 := by
        intro k hk
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro init0
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ih (by omega)]
          simp [storeStep, sloc, getElem!_pos (Array.replicate n v) k (by simp; omega)]
      exact haux n (Nat.le_refl _) _
    rw [hfold_eq] at hx
    exact ex_memset_shared hc hcap hstep hsteps has'.1 has'.2 hSz (by omega) (by omega)
      (IH _ _ _ _ hx)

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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i asD alD offD
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i asS alS offS
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i oD
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i oS
  by_cases ho63 : oS ≥ 2 ^ 63 ∨ oD ≥ 2 ^ 63
  · have hb : (decide (oS ≥ 2 ^ 63) || decide (oD ≥ 2 ^ 63)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact ho63
    simp only [hb, ↓reduceIte] at hx
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  have hoS63 : oS < 2 ^ 63 := by omega
  have hoD63 : oD < 2 ^ 63 := by omega
  have hb : (decide (oS ≥ 2 ^ 63) || decide (oD ≥ 2 ^ 63)) = false := by
    have h1 : decide (oS ≥ 2 ^ 63) = false := decide_eq_false (by omega)
    have h2 : decide (oD ≥ 2 ^ 63) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
  obtain ⟨srcRes, d2, hsrc, hx⟩ := DM.bind_ok hx
  unfold memcpyRead at hsrc
  cases srcRes with
  | error why =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    have hd1 : d1 = d' := by
      by_cases hasS0 : asS = 0
      · subst hasS0
        simp only [beq_self_eq_true, ↓reduceIte] at hsrc
        split at hsrc
        · exact (DM.pure_ok hsrc).2
        split at hsrc
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
        split at hsrc
        · exact (DM.pure_ok hsrc).2
        split at hsrc
        · exact (DM.pure_ok hsrc).2
        split at hsrc
        · exact (DM.pure_ok hsrc).2
        cases (DM.pure_ok hsrc).1
      · simp only [beq_false_of_ne hasS0, Bool.false_eq_true, ↓reduceIte] at hsrc
        split at hsrc
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
        split at hsrc
        rotate_left; · exact (DM.throw_ok hsrc).elim
        split at hsrc
        · exact (DM.pure_ok hsrc).2
        obtain ⟨_, _, _, hsrc'⟩ := DM.bind_ok hsrc
        cases (DM.pure_ok hsrc').1
    subst hd1
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  | ok bsp =>
    obtain ⟨bs, p1⟩ := bsp
    by_cases hasS0 : asS = 0
    · subst hasS0
      simp only [beq_self_eq_true, ↓reduceIte] at hsrc
      split at hsrc
      · cases (DM.pure_ok hsrc).1
      split at hsrc
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
      rename_i hrangeS
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeS
      obtain ⟨hloS, hhiS⟩ := hrangeS
      have hidxS : alS - th1.priv.base < th1.priv.allocs.size := by omega
      have haS_eq : th1.priv.allocs[alS - th1.priv.base]! = th1.priv.allocs[alS - th1.priv.base] :=
        getElem!_pos th1.priv.allocs (alS - th1.priv.base) hidxS
      split at hsrc
      · cases (DM.pure_ok hsrc).1
      rename_i hnlvS
      have hlvS : (th1.priv.allocs[alS - th1.priv.base]).live = true := by
        rw [haS_eq] at hnlvS; simpa using hnlvS
      split at hsrc
      · cases (DM.pure_ok hsrc).1
      split at hsrc
      · cases (DM.pure_ok hsrc).1
      rename_i hbS hninitS
      rw [haS_eq] at hbS hninitS
      have hinitS : ∀ i < n, oS + i ∈ (th1.priv.allocs[alS - th1.priv.base]).init := by
        have hall : (List.range n).all (fun i => (th1.priv.allocs[alS - th1.priv.base]).init.contains (oS + i)) = true := by
          simpa using hninitS
        rw [List.all_eq_true] at hall
        exact fun i hi => Std.HashSet.contains_iff_mem.mp (hall i (List.mem_range.mpr hi))
      obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      by_cases hasD0 : asD = 0
      · subst hasD0
        simp only [beq_self_eq_true, ↓reduceIte] at hx
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hrangeD
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeD
        obtain ⟨hloD, hhiD⟩ := hrangeD
        have hidxD : alD - th1.priv.base < th1.priv.allocs.size := by omega
        have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base] :=
          getElem!_pos th1.priv.allocs (alD - th1.priv.base) hidxD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hnlvD
        have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by
          rw [haD_eq] at hnlvD; simpa using hnlvD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hbD
        rw [haD_eq] at hbD
        rw [setBytes_eq_set! th1.priv alD _ _ hloD hhiD, haD_eq, haS_eq] at hx
        exact ex_memcpy_pp hc hcap hstep hsteps hoD63 hoS63 hloS hhiS hlvS (by omega) hinitS
          hloD hhiD hlvD (by omega) (IH _ _ _ _ hx)
      · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hasD
        have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i SD hSD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hoDS
        rw [haS_eq] at hx
        exact ex_memcpy_ps hc hcap hstep hsteps hasD'.1 hasD'.2 hSD hoD63 hoS63 (by omega)
          hloS hhiS hlvS (by omega) hinitS (IH _ _ _ _ hx)
    · simp only [beq_false_of_ne hasS0, Bool.false_eq_true, ↓reduceIte] at hsrc
      split at hsrc
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
      rename_i hasS
      have hasS' : 0 < asS ∧ asS ≤ 3 := by simpa using hasS
      split at hsrc
      rotate_left; · exact (DM.throw_ok hsrc).elim
      rename_i SS hSS
      split at hsrc
      · cases (DM.pure_ok hsrc).1
      rename_i hoSS
      obtain ⟨bl, d2', hbl, hsrc2⟩ := DM.bind_ok hsrc
      obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc2
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨hsub0, hobl0⟩ := step_ext hstep
      have hs_bl : d'.Sub d2 := (DM.mapM_ok (fun _ _ _ => True)
        (fun l d a d' e => ⟨(byte_val hinit e).1, trivial⟩) (fun _ _ _ _ _ _ => trivial) _ _ _ _ hbl).1
      let lsS := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
      obtain ⟨hcrS1, _, hcrS3, _⟩ := addConstReads_spec lsS pa.reads pa.rcond
      have he_p1 : Ext pa ({ pa with obls := obls', reads := (addConstReads lsS pa.reads pa.rcond).1, rcond := (addConstReads lsS pa.reads pa.rcond).2 } : Path) :=
        ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, hcrS1, fun _ h => h, id⟩
      by_cases hasD0 : asD = 0
      · subst hasD0
        simp only [beq_self_eq_true, ↓reduceIte] at hx
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hrangeD
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeD
        obtain ⟨hloD, hhiD⟩ := hrangeD
        have hidxD : alD - th1.priv.base < th1.priv.allocs.size := by omega
        have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base] :=
          getElem!_pos th1.priv.allocs (alD - th1.priv.base) hidxD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
        rename_i hnlvD
        have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by
          rw [haD_eq] at hnlvD; simpa using hnlvD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
        rename_i hbD
        rw [haD_eq] at hbD
        rw [setBytes_eq_set! th1.priv alD _ _ hloD hhiD, haD_eq] at hx
        exact ex_memcpy_sp hc hcap hinit hstep hsteps hasS'.1 hasS'.2 hSS hoD63 hoS63 (by omega)
          hloD hhiD hlvD (by omega) hbl (IH _ _ _ _ hx)
      · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hasD
        have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
        split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i SD hSD
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as al off
  split at hx
  rotate_left
  · first
      | exact (DM.throw_ok hx).elim
      | exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i has
  have has' : 0 < as ∧ as ≤ 3 := by simpa using has
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i S hSz
  split at hx
  · rename_i n mk hsc
    split at hx
    · rename_i o
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon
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
        rw [hlen] at this
        rw [this]
        congr 1
        simp
    · rename_i x hxi
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hSn
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨acc, d5, hacc, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d6, hmk, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨r', rc'⟩, d7, hgr, hx⟩ := DM.bind_ok hx
      have hn0 := (load_dec c.L c.ftz hsc hmk).1
      have hI := IH _ _ _ _ hx
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
      exact ex_gather2 hc hcap hinit Hit hstep hsteps hsc has'.1 has'.2 hSz sg hh hacc hmk rfl sgr hI
        (fun V mf hV hob => hsel V m0 mf hV hob)
        rfl rfl (fun o h => Array.mem_append.mpr (.inl h))
        (fun o h => Array.mem_append.mpr (.inr h)) rfl rfl rfl hgr1 (fun _ h => h)
        (fun V mf hc => (hgr3 V mf hc).1) hgr2 (fun V mf hc => (hgr3 V mf hc).2)
  · split at hx
    rotate_left; · exact (DM.throw_ok hx).elim
    rename_i n hcsz
    split at hx
    · rename_i o
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63 hon
      obtain ⟨bl, d2, hbl, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d3, hdec, hx⟩ := DM.bind_ok hx
      obtain ⟨sbl, hlen, vbl⟩ := DM.mapM_ok
        (fun (l : Loc) (a : Arg) (dd : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), dd.Cons V m0 mf →
          ∀ Mm, MemOK V m0 tg (PView { pa with obls := obls' } shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
        (fun l dd a dd' e => byte_val hinit e)
        (fun _ _ _ _ hp hs V mf hc Mm hm => hp V mf (hc.mono hs) Mm hm) _ _ _ _ hbl
      have hbsz : bl.toArray.size = n := by simp [hlen]
      have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
      let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
      obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
      have hI := IH _ _ _ _ hx
      let plC : Path := { pa with obls := obls', reads := (addConstReads lsL pa.reads pa.rcond).1, rcond := (addConstReads lsL pa.reads pa.rcond).2, th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
      refine ex_load_comp (pl := plC)
        hc hcap hstep hsteps hcsz hbsz has'.1 has'.2 hSz sbl hdec (Dag.Sub.refl _)
        rfl rfl (fun _ h => h) rfl rfl rfl hcr1 (fun _ h => h) (fun V _ _ => hcr3 V) ?_ hI
      refine fun V mf hV _ Mm hm => ⟨o, imm_toInt (by omega), by omega, fun i hi => .inl ?_, fun i hi => ?_⟩
      · have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
        exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
      · have hi1 : i < bl.length := by rw [hlen]; simp [hi]
        have hi2 : i < ((Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)).toList.length := by
          simp [hi]
        have hv := vbl i hi1 hi2 V mf (hV.mono (hsdec.trans hI.1)) Mm hm
        rw [getElem!_pos bl.toArray i (by omega)]
        simpa [List.getElem_toArray] using hv
    · rename_i x hxi
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hSn
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨bs, d4, hgb, hx⟩ := DM.bind_ok hx
      obtain ⟨sv, d5, hdec, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨r', rc'⟩, d6, hgr, hx⟩ := DM.bind_ok hx
      have hn0 := (codecSize_ok c.L c.ftz hcsz).1
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
          ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
        fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
      obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Loc → UInt8) (m0 := m0) Hit
        (fun Mm V => MemOK V m0 tg (PView pa shared) Mm)
        (fun Mm _ off => (Mm ⟨as, al, off⟩).toNat)
        hh' (fun off dd a' dd' e => by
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
      have hj0n : j0 * n + n ≤ S := by
        have := Nat.div_mul_le_self S n
        have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
        rw [Nat.succ_mul] at this; omega
      refine ⟨j0 * n, hoff, hj0n, fun i hi => .inl ⟨hgr2 j0 hj0 i hi, (hgr3 V mf (hV.mono hI.1)).2 j0 hj0 hhit0 i hi⟩, fun i hi => ?_⟩
      exact (vgb V mf (hV.mono (hsdec.trans (sgr.trans hI.1))) Mm hm j0 hj0 hhit0 hlt0 i hi).symm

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
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i as al off
  split at hx
  rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
  rename_i has
  have has' : 0 < as ∧ as ≤ 3 := by simpa using has
  split at hx
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
      fun V mf hV hob hnf => (hnf _ rfl).elim
  split at hx
  rotate_left; · exact (DM.throw_ok hx).elim
  rename_i S hSz
  split at hx
  · rename_i n mk hsc
    split at hx
    · rename_i o
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      exact ex_store hc hcap hstep hsteps hty has'.1 has'.2 hSz (by omega) (by omega) hby
        (IH _ _ _ _ hx)
    · rename_i offA hoffA
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hSn
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
      obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
      obtain ⟨⟨w, wo, wc⟩, d4, hscat, hx⟩ := DM.bind_ok hx
      have hn0 : 0 < n := by
        rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
        · omega
        · cases k <;> simp [FKind.bits]
      have hS' := hS _ _ hSz
      obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
        hn0 (by omega) hgen
      exact ex_scatter hc hcap hinit Hit hstep hsteps hty has'.1 has'.2 hSz hSn hby sg hh
        (fun V mf hV hob => hsel V m0 mf hV hob) hscat (IH _ _ _ _ hx)
  · split at hx
    rotate_left; · exact (DM.throw_ok hx).elim
    rename_i n hcsz
    split at hx
    · rename_i o
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
      exact ex_store_comp hc hcap hstep hsteps hcsz has'.1 has'.2 hSz (by omega) (by omega) hbs
        (IH _ _ _ _ hx)
    · rename_i offA hoffA
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hSn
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
    rcases (by
      cases hhit : hitStop stop pa.th with
      | some e =>
        rw [hhit] at hx
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        cases stop with
        | none => simp [hitStop] at hhit
        | some st =>
          rcases st with ⟨sfn, spc, sdp⟩
          simp only [hitStop] at hhit
          split at hhit
          · cases hhit; exact Or.inl ex_join_stop
          · cases hhit
      | none =>
        rw [hhit] at hx
        exact Or.inr hx
      : ExOK M c p L shared tg m0 stop pa d d1 ps ∨ _) with hdone | hx
    · exact hdone
    by_cases hsteps : 2 * pa.th.steps > L.cap
    · simp only [hsteps, ↓reduceIte] at hx
      obtain ⟨_, _, h1, _⟩ := DM.bind_ok hx
      exact (DM.throw_ok h1).elim
    simp only [hsteps, ↓reduceIte] at hx
    obtain ⟨⟨o, obls'⟩, d', h1, hx⟩ := DM.bind_ok hx
    have hstep := runSM_ok h1
    dsimp only at hx
    cases ho : o with
    | next th1 =>
      rw [ho] at hstep hx
      exact ex_next hc hcap hstep hsteps (IH _ _ _ _ hx)
    | branch x t f =>
      rw [ho] at hstep hx
      exact ex_branch_arm hc hcap hinit hstep hsteps IHany hx
    | switch cs dflt =>
      rw [ho] at hstep hx
      exact ex_switch hc hcap hstep hsteps IH hx
    | done =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      refine ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf th hth hlt hs => ?_
      obtain ⟨t', rv, pm', he⟩ := hs
      have := GroupLink.next_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he
      refine ⟨fun f hf => ?_, _, by unfold nxOf; rw [this]⟩
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog]
        exact GroupLink.go_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he f'
    | fault why =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    | barrier prio line th1 memFlags =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      refine ex_end (bf := memFlags) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf th hth hlt hs => ?_
      obtain ⟨t', args, he, hok⟩ := hs
      have := GroupLink.next_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he
      refine ⟨fun f hf => ?_, GroupEval.resumed { th with t := t', pm := th.pm } none, _,
        by unfold nxOf; rw [this], gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))⟩
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog]
        exact GroupLink.go_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he f'
    | coll site prio coll args dst th1 =>
      rw [ho] at hstep hx
      exact ex_coll_arm hc hcap hstep hsteps hx
    | matLoad ety vn p0 p1 dst th1 =>
      rw [ho] at hstep hx
      exact ex_matLoad_arm hc hcap hinit hS hstep hsteps IH hx
    | matStore ety v0 v1 p0 p1 th1 =>
      rw [ho] at hstep hx
      exact ex_matStore_arm hc hcap hinit hS hstep hsteps IH hx
    | pload ty ptr dst th1 =>
      rw [ho] at hstep hx
      exact ex_pload_arm hc hcap hstep hsteps IH hx
    | pstore ty v ptr th1 =>
      rw [ho] at hstep hx
      exact ex_pstore_arm hc hcap hstep hsteps IH hx
    | memset v ptr n th1 =>
      rw [ho] at hstep hx
      exact ex_memset_arm hc hcap hstep hsteps IH hx
    | memcpy dst src n th1 =>
      rw [ho] at hstep hx
      exact ex_memcpy_arm hc hcap hinit hstep hsteps IH hx
    | load ty ptr dst th1 =>
      rw [ho] at hstep hx
      exact ex_load_arm hc hcap hinit hS hstep hsteps IH hx
    | store ty v ptr th1 =>
      rw [ho] at hstep hx
      exact ex_store_arm hc hcap hinit hS hstep hsteps IH hx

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
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.done, d4, Dag.Sub.refl _, fun e hss => by rw [(sameStop_cases hss).1 rfl]; trivial, hm2⟩
    | barrier p1 l1 pc1 =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.barrier p1 l1 pc1, d4, Dag.Sub.refl _, fun e hss => by
        rw [(sameStop_cases hss).2.1 p1 l1 pc1 rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm2⟩
    | fault why =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.fault why, d4, Dag.Sub.refl _, fun e hss => ((sameStop_cases hss).2.2.2.1 why rfl).elim, hm2⟩
    | join fn jpc dp =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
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
  obtain ⟨i0, hi0, hyq⟩ := List.getElem_of_mem hy
  have hlen : a.live.size = ys.length := by
    have := congrArg List.length hmap; simpa using this
  have hli : ∀ i (h1 : i < a.live.size) (h2 : i < ys.length), a.live[i].1 = ys[i].1 := by
    intro i h1 h2
    have := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, Array.getElem?_toList] at this
    rw [Array.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    simpa using this
  have hl0 : a.live[i0]!.1 = q.1 := by
    rw [getElem!_pos a.live i0 (by omega), hli i0 (by omega) hi0, hyq]
  have hpw : ys.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) :=
    (hall V mf (hc3.mono sf)).2.1.sublist hsub
  have hpick : Pick V (a.live.map (·.2)) a.live.size i0 := by
    refine ⟨by omega, fun _ => ?_, fun i hi => ?_⟩
    · rw [amap_get! (by omega), getElem!_pos a.live i0 (by omega),
        hlive i0 (by omega) V mf hc3, hli i0 (by omega) hi0, hyq]
      exact hpc
    · rw [amap_get! (by omega), getElem!_pos a.live i (by omega),
        hlive i (by omega) V mf hc3, hli i (by omega) (by omega)]
      intro hpi
      exact List.pairwise_iff_getElem.mp hpw i i0 (by omega) hi0 hi ⟨hpi, by rw [hyq]; exact hpc⟩
  have hfol := (hall V mf (hc3.mono sf)).2.2.2 q hq hpc hqo hnf th Mm hth
    (by rw [pempty_view]; exact hmem) (pempty_winv s)
    (fun fn pc dp _ hj => ((hext q hq).2.2 rfl fn pc dp hj).elim)
  obtain ⟨_, k, x', M', W, R, hstp, hW, hR, hB, hM, hun, hend⟩ := hfol
  have hwq : WInv q.1 := (hext q hq).1.winv (pempty_winv s)
  -- a byte the path writes is a key of the merged writes
  have hkey : ∀ l, l ∈ q.1.worder → writes.toArray.any (·.1 == l) = true := by
    intro l hl
    have hwo := writeOrder_mem (live := a.live) (pe := a.live[i0]'(by omega))
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 (by omega), hl0]; exact hl)
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hwo)
    have hj' : j < writes.length := by rw [hwl]; exact hj
    refine Array.any_eq_true.mpr ⟨j, by simpa using hj', ?_⟩
    have := (vw j hj' hj).1
    simp only [List.getElem_toArray, beq_iff_eq]
    rw [this, hjl]
  have hnot : ∀ l, writes.toArray.any (·.1 == l) = false → l ∉ q.1.worder := by
    intro l h hl; rw [hkey l hl] at h; cases h
  refine ⟨k, x', M', W, R, hstp, fun l h => ?_,
    fun l h => ?_,
    hB, fun l => ?_, fun l h => hun l (hnot l h), ?_⟩
  · obtain ⟨hwo_l, hwc_l⟩ := hW l h
    refine ⟨hw q hqps l hwo_l, ?_⟩
    have hwo_mem := writeOrder_mem (live := a.live) (pe := a.live[i0]'(by omega))
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 (by omega), hl0]; exact hwo_l)
    rw [(vwc V mf hc6 i0 hpick).1 l (Array.mem_toList_iff.mpr hwo_mem), hl0]
    exact hwc_l
  · rcases hR l h with ⟨hr_l, hrc_l⟩ | hrg_l
    · have hl_rd : l ∈ a.reads := hr q hqps l hr_l
      refine .inl ⟨hl_rd, ?_⟩
      rw [(vrc V mf hc7 i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]
      exact hrc_l
    · exact .inr (hg q hqps _ hrg_l)
  · -- the memory after the merged writes
    have hQ : ∀ e ∈ writes.toArray, e.1 = l → (M' l).toNat = (e.2.val V 8).toNat := by
      intro e he hel
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using he)
      obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
      rw [h3 V mf hc5 i0 hpick, hl0, ← hel, h1]
      refine memOK_cb hM fun hn => ?_
      have := h2 i0 (by omega)
      rw [← getElem!_pos a.live i0 (by omega), hl0] at this
      exact this hn
    obtain ⟨g1, g2⟩ := applyWrites_get shared writes.toArray l
      (fun b => (M' l).toNat = (b.val V 8).toNat) hQ
    cases hany : writes.toArray.any (·.1 == l)
    · have := g2 hany
      unfold applyWrites at this ⊢
      rw [this]
      have hv := hM l
      rw [view_notin hwq (hnot l hany)] at hv
      exact hv
    · obtain ⟨b, hb, hqb⟩ := g1 hany
      unfold applyWrites at hb ⊢
      rw [hb]
      exact hqb
  · -- where the thread stops
    dsimp only
    have hve := vendAt q.2 hss
    revert hend hve
    unfold EndOK EndSplitRel
    cases endAt0 with
    | done =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      exact fun h _ => h
    | barrier p1 l1 pc1 =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      rintro ⟨th', f, hx', hg'⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨th', f, hx', vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' ?_⟩
      rwa [hl0]
    | coll s1 p1 c1 a1 d1 pc1 =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      rename_i _ _ _ _ _ _ _ _ _ a3 _ _
      rintro ⟨th', argsC, kC, hx', hargs, hg', hcont⟩ ⟨rfl, rfl, rfl, rfl, rfl, _, hmerge⟩
      have hca_i0 : a.collArgs[i0]! = a3 := by
        have := hca i0 (by omega) hi0
        rw [hyq, hq2] at this
        rw [getElem!_pos a.collArgs i0 (by omega)]
        exact this
      have hgM : GThOK V thM th' :=
        vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' (by rwa [hl0])
      refine ⟨th', argsC, kC, hx', hmerge V mf hc4' i0 hpick hca_i0 argsC hargs, hgM, fun o => ?_⟩
      exact hcont thM hgM o
    | fault why =>
      cases endAt <;> cases hq2 : q.2 <;> exact fun _ h => h.elim
    | join fn jpc dp =>
      cases endAt <;> cases hq2 : q.2 <;> exact fun _ h => h.elim


end AIRLean.Prove
