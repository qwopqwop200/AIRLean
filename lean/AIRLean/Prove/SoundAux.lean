import AIRLean.Prove.GroupSem
import AIRLean.Prove.Goal
import AIRLean.Symb.DivFact
import AIRLean.Prove.Prune
import AIRLean.Prove.ProofUtil

/-!
# Lemmas for `Prove.Sound`

* the shape of `symGoal` and `symLaunch` (`symGoal_parts`, `symLaunch_parts`);
* validity: `goal_holds` (the check behind `proved` makes the goal true under any consistent
  node values), with `prune_goal_before` (a well-formed pruned formula has its goal in the DAG);
* node values: `evalArr_size`, `evalV_past`, `evalV_var` (a `var` node that is neither an
  output nor opaque does not depend on the bytes after the launch), `wfB_sub`;
* phased runs depend only on the threads' starts (`runIn_congr`), a threadgroup of no
  thread changes nothing (`runIn_nil`, `star_nil`), and `group_end` (`phased_det`);
* the launch's threads (`symThreads_ok`: each symbolic start stands for its scheduler thread
  `Ctx.thAt`, the flattened (threadgroup, thread) list `Ctx.pairs`) and bytes (`initByte_ok`);
* the copy of the spec's DAG (`copySpec_val`): when the spec's DAG reads each node at most at its
  width (`Dag.typedB`), each copy has the value of its node under the bytes after the launch.
  The smart constructors' simplifications (`x + 0 = x`, ...) keep a value only at the node's
  width, so a read at a wider width could see other bits: without `typedB` the copy of an
  ill-typed spec DAG can differ from it.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Epoch
open AIRLean.Sem.Group (Loc MTh kstep kernel)

theorem dm_bind_ok {α β : Type} {x : DM α} {f : α → DM β} {d d'' : Dag} {b : β}
    (h : (x >>= f).run d = .ok (b, d'')) :
    ∃ a d', x.run d = .ok (a, d') ∧ (f a).run d' = .ok (b, d'') :=
  ProofUtil.stateExcept_bind_ok h

theorem dm_ok {f : Dag → Dag × Arg} {d d' : Dag} {a : Arg} (h : (dm f).run d = .ok (a, d')) :
    f d = (d', a) := by
  have h1 := ProofUtil.stateExcept_modifyGet_ok h
  exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)

theorem pure_ok {α : Type} {x a : α} {d d' : Dag} (h : (pure x : DM α).run d = .ok (a, d')) :
    x = a ∧ d = d' := by
  obtain ⟨h1, h2⟩ := ProofUtil.stateExcept_pure_ok h; exact ⟨h1.symm, h2.symm⟩

theorem get_ok {d d' a : Dag} (h : (get : DM Dag).run d = .ok (a, d')) : a = d ∧ d' = d :=
  ProofUtil.stateExcept_get_ok h

theorem throw_ok {α : Type} {e : String} {a : α} {d d' : Dag}
    (h : (throw e : DM α).run d = .ok (a, d')) : False :=
  ProofUtil.stateExcept_throw_ok h

/-! ## The goal's shape -/

theorem mapM_imp_val (pre : Arg) : ∀ (gs : List Arg) (d d' : Dag) (out : List Arg),
    (gs.mapM (m := DM) (fun g => dm (·.imp pre g))).run d = .ok (out, d') →
    d.Sub d' ∧ out.length = gs.length ∧
    ∀ V m0 mf, d'.Cons V m0 mf → ∀ k (hk : k < gs.length) (hk' : k < out.length),
      holds V out[k] ↔ (holds V pre → holds V gs[k])
  | [], d, d', out, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, rfl, fun _ _ _ _ _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  | g :: gs, d, d', out, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, d1, ha, hrest⟩ := dm_bind_ok h
    obtain ⟨as, d2, has, hp⟩ := dm_bind_ok hrest
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    obtain ⟨s1, v1⟩ := imp_val (dm_ok ha)
    obtain ⟨s2, hlen, v2⟩ := mapM_imp_val pre gs d1 d2 as has
    refine ⟨s1.trans s2, by simp [hlen], fun V m0 mf hV k hk hk' => ?_⟩
    cases k with
    | zero => exact v1 V m0 mf (hV.mono s2)
    | succ k' => exact v2 V m0 mf hV k' (by simpa using hk) (by simpa using hk')

theorem symGoal_parts {c : Ctx} {s : Sym} (hs : symGoal c = .ok s) :
    (specPart c).run default = .ok ((s.reqs, s.nReq, s.ens), s.specDag) ∧
    (∀ k l, s.specDag.outputs.get? k = some l → c.isTg l = false) ∧
    ∃ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) ∧
      (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) ∧ d3.Sub s.dag ∧
      (∀ V m0 mf, s.dag.Cons V m0 mf → (holds V s.goal ↔ ((∀ x ∈ s.reqs.toList, holds V x) →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e)))) ∧
      (∀ V m0 mf, s.dag.Cons V m0 mf →
        ((∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!) ↔
          ((∀ x ∈ s.reqs.toList, holds V x) →
            (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e)))) := by
  unfold symGoal at hs
  split at hs
  · rename_i s0 d h
    cases hs
    unfold symGoalM at h
    obtain ⟨⟨reqs, nReq, ens⟩, d1, h1, k1⟩ := dm_bind_ok h
    dsimp only at k1
    obtain ⟨sd, d1', hg, k2⟩ := dm_bind_ok k1
    obtain ⟨rfl, rfl⟩ := get_ok hg
    split at k2
    rotate_left
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok k2; exact (throw_ok h0).elim
    rename_i hnout
    have hout_dev : ∀ k l, d1'.outputs.get? k = some l → c.isTg l = false := by
      intro k l hk
      simp only [List.all_eq_true, Bool.not_eq_true'] at hnout
      exact hnout (k, l) (ProofUtil.hashMap_mem_toList_of_get? hk)
    obtain ⟨res, d2, h2, k3⟩ := dm_bind_ok k2
    obtain ⟨map, d3, h3, k4⟩ := dm_bind_ok k3
    obtain ⟨pre, d4, h4, k5⟩ := dm_bind_ok k4
    obtain ⟨obl, d5, h5, k6⟩ := dm_bind_ok k5
    obtain ⟨post, d6, h6, k7⟩ := dm_bind_ok k6
    obtain ⟨concl, d7, h7, k8⟩ := dm_bind_ok k7
    obtain ⟨goal, d8, h8, k9⟩ := dm_bind_ok k8
    obtain ⟨sgs, d9, h9, k10⟩ := dm_bind_ok k9
    obtain ⟨hx, rfl⟩ := pure_ok k10
    subst hx
    obtain ⟨s4, v4⟩ := all_val (dm_ok h4)
    obtain ⟨s5, v5⟩ := all_val (dm_ok h5)
    obtain ⟨s6, v6⟩ := all_val (dm_ok h6)
    obtain ⟨s7, v7⟩ := and1_val (dm_ok h7)
    obtain ⟨s8, v8⟩ := imp_val (dm_ok h8)
    obtain ⟨s9, hlen9, v9⟩ := mapM_imp_val pre _ d8 d9 sgs h9
    have s48 : d4.Sub d9 := s5.trans (s6.trans (s7.trans (s8.trans s9)))
    refine ⟨h1, hout_dev, d2, map, d3, h2, h3, s4.trans s48, ?_, ?_⟩
    · intro V m0 mf hV
      simp only
      rw [v8 V m0 mf (hV.mono s9), v7 V m0 mf (hV.mono (s8.trans s9)),
        v4 V m0 mf (hV.mono s48), v5 V m0 mf (hV.mono (s6.trans (s7.trans (s8.trans s9)))),
        v6 V m0 mf (hV.mono (s7.trans (s8.trans s9)))]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    · intro V m0 mf hV
      have hpre := v4 V m0 mf (hV.mono s48)
      let gs := res.obls.toList.map (·.1) ++ ens.toList.map (mapArg map)
      constructor
      · intro hall hreqs
        have hmem_all : ∀ g ∈ gs, holds V g := by
          intro g hg
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
          have hk' : k < sgs.toArray.size := by simpa [gs, hlen9] using hk
          have hsg := hall k hk'; rw [getElem!_pos sgs.toArray k hk'] at hsg
          exact ((v9 V m0 mf hV k hk (by simpa using hk')).mp (by simpa using hsg)) (hpre.mpr hreqs)
        exact ⟨fun o ho => hmem_all o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)),
          fun e he => hmem_all (mapArg map e) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
      · intro himp k hk
        have hk' : k < gs.length := by simpa [gs, hlen9] using hk
        rw [getElem!_pos sgs.toArray k hk]
        refine (v9 V m0 mf hV k hk' (by simpa using hk)).mpr fun hp => ?_
        obtain ⟨hobs, hens⟩ := himp (hpre.mp hp)
        rcases List.mem_append.mp (List.getElem_mem hk') with hm | hm
        · obtain ⟨o, ho, heq⟩ := List.mem_map.mp hm; exact heq ▸ hobs o ho
        · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm; exact heq ▸ hens e he
  · cases hs

/-- Shared symbolic-launch dispatch decomposition used by both `symLaunch_parts` (`Sound`) and
`symLaunchWith_parts` (`EquivSound`). -/
theorem symLaunchGen_parts {c : Ctx} {d d' : Dag} {res : GRes}
    {multi : DM GRes} {single : Array STh → DM GRes}
    (h : (do
      if c.cap = 0 then throw "no step budget"
      unless c.sizes.toList.all (·.2 ≤ 2 ^ 63) do throw "an allocation of 2^63 bytes or more"
      if c.groups.size > 1 && (c.hasBarrier || !c.setup.tgAllocs.isEmpty) then multi
      else do
        let initThs ← match c.symThreads with | .ok ths => pure ths | .error e => throw e
        let res ← single initThs
        if c.groups.size != 1 && (res.intervals != 1 || res.usedColl) then
          throw "threadgroups that wait at barriers or collectives"
        pure res).run d = .ok (res, d')) :
    0 < c.cap ∧ (∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) ∧
    ((∃ th0, c.symThreads = .ok th0 ∧ (single th0).run d = .ok (res, d') ∧
      (c.groups.size ≠ 1 → res.intervals = 1 ∧ res.usedColl = false) ∧
      (c.groups.size > 1 → c.setup.tgAllocs.isEmpty = true)) ∨
     multi.run d = .ok (res, d')) := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hcap
  split at h
  rotate_left
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i hsz
  have hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63 := fun k S hk => by
    simp only [List.all_eq_true, decide_eq_true_eq] at hsz
    exact hsz (k, S) (ProofUtil.hashMap_mem_toList_of_get? hk)
  refine ⟨Nat.pos_of_ne_zero hcap, hS, ?_⟩
  split at h
  · exact .inr h
  · rename_i hnot_multi
    left
    split at h
    · rename_i ths hths
      obtain ⟨_, _, h0, k0⟩ := dm_bind_ok h; obtain ⟨rfl, rfl⟩ := pure_ok h0
      obtain ⟨r, d4, h4, k4⟩ := dm_bind_ok k0
      split at k4
      · obtain ⟨_, _, h0, -⟩ := dm_bind_ok k4; exact (throw_ok h0).elim
      rename_i hint; obtain ⟨rfl, rfl⟩ := pure_ok k4
      refine ⟨ths, hths, h4, fun hne => ?_, fun hgt => ?_⟩
      · simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, not_and, not_or,
          Decidable.not_not, Bool.not_eq_true] at hint
        exact hint hne
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          not_and, not_or] at hnot_multi
        have := (hnot_multi hgt).2
        cases hte : c.setup.tgAllocs.isEmpty <;> simp_all
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim

theorem symLaunch_parts {c : Ctx} {d d' : Dag} {res : GRes} (h : (symLaunch c).run d = .ok (res, d')) :
    0 < c.cap ∧ (∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) ∧
    ((∃ th0, c.symThreads = .ok th0 ∧
      (runGroupFlags c.code { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } c.initByte th0).run d = .ok (res, d') ∧
      (c.groups.size ≠ 1 → res.intervals = 1 ∧ res.usedColl = false) ∧
      (c.groups.size > 1 → c.setup.tgAllocs.isEmpty = true)) ∨
     ∃ r1 d1 fps robs, (c.groupsFromFlags { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } c.groups.size 0
       { mem := {}, obls := #[], intervals := 0 } #[]).run d = .ok ((r1, fps), d1) ∧
       (c.crossRaceCheckSweep fps).run d1 = .ok (robs, d') ∧
       res = { r1 with obls := r1.obls ++ robs }) := by
  unfold symLaunch at h
  obtain ⟨hcap, hS, hcase⟩ := symLaunchGen_parts h
  refine ⟨hcap, hS, hcase.imp_right fun hm => ?_⟩
  obtain ⟨⟨r1, fps⟩, d1, h1, k1⟩ := dm_bind_ok hm; dsimp only at k1
  obtain ⟨robs, d2, hcr, k2⟩ := dm_bind_ok k1; obtain ⟨rfl, rfl⟩ := pure_ok k2
  exact ⟨r1, d1, fps, robs, h1, hcr, rfl⟩

/-! ## The pruned formula's goal -/

theorem needed_none (nodes : Array Node) : ∀ m (need : Array Bool),
    (∀ j, need.getD j false = false) → needed nodes m need = need
  | 0, _, _ => rfl
  | m + 1, need, h => by
    have : markArgs nodes need m = need := by
      unfold markArgs
      split
      · simp [h m]
      · rfl
    simp only [needed, this]
    exact needed_none nodes m need h

/-- A well-formed pruned formula has a goal in the DAG. -/
theorem prune_goal_before {nodes : Array Node} {goal : Arg} (h : (prune nodes goal).1.wf = true) :
    goal.before nodes.size = true := by
  cases goal with
  | imm => rfl
  | node g =>
    simp only [Arg.before, decide_eq_true_eq]
    apply Classical.byContradiction
    intro hg
    have hng : needGoal nodes.size (.node g) = Array.replicate nodes.size false := by
      simp only [needGoal]
      exact Array.setIfInBounds_eq_of_size_le (by simp; omega)
    have hnone : ∀ j, (Array.replicate nodes.size false).getD j false = false := by
      intro j; simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    have hkeep : ∀ (l : List Nat) (st : Array Nat × Array Node × Array Nat),
        l.foldl (keep nodes (Array.replicate nodes.size false)) st = st := by
      intro l
      induction l with
      | nil => intro st; rfl
      | cons j l ih =>
        intro st
        simp only [List.foldl_cons]
        have : keep nodes (Array.replicate nodes.size false) st j = st := by
          unfold keep; split
          · simp [hnone j]
          · rfl
        rw [this, ih]
    simp only [prune, hng, needed_none nodes _ _ hnone, hkeep, Prog.wf, renum, List.range_zero,
      Array.size_empty, List.all_nil, Arg.before, Bool.true_and, decide_eq_true_eq] at h
    omega

/-! ## Node values -/

/-- A node past the DAG has the empty value. -/
theorem evalV_past {d : Dag} {m0 mf : Loc → UInt8} {k : Nat} (hk : d.nodes.size ≤ k) :
    d.evalV m0 mf k = ⟨0#0⟩ :=
  preVals_getA_ge _ hk

/-- A `var` node that is neither an output nor an opaque operation does not depend on the bytes
after the launch. -/
theorem evalV_var {d : Dag} {m0 : Loc → UInt8} (mf mf' : Loc → UInt8) {k : Nat}
    (hk : k < d.nodes.size) (hv : d.nodes[k].op = .var) (ho : d.outputs.get? k = none)
    (hq : d.opq.get? k = none) : d.evalV m0 mf k = d.evalV m0 mf' k := by
  simp only [Dag.evalV, evalArr_eq]
  rw [preVals_getA _ hk, preVals_getA _ hk]
  simp only [Dag.valAt, getElem!_pos d.nodes k hk, Dag.valN, hv, ho, hq]
  cases d.inputs.get? k <;> rfl

/-! ## The DAG's checks -/

theorem wfB_iff {d : Dag} : d.wfB = true ↔ ∀ k (hk : k < d.nodes.size),
    (d.nodes[k].a.before k && d.nodes[k].b.before k && d.nodes[k].c.before k &&
      d.nodes[k].shapeOK &&
      (match d.inputs.get? k, d.outputs.get? k, d.opq.get? k with
        | some _, none, none | none, some _, none => d.nodes[k].op == .var && d.nodes[k].w == 8
        | none, none, some o => d.nodes[k].op == .var && d.nodes[k].w == o.width
        | none, none, none => true
        | _, _, _ => false)) = true := by
  simp only [Dag.wfB, List.all_eq_true, List.mem_range]
  constructor
  · intro h k hk
    have := h k hk
    rwa [getElem!_pos d.nodes k hk] at this
  · intro h k hk
    rw [getElem!_pos d.nodes k hk]
    exact h k hk

theorem wfB_before {d : Dag} (hw : d.wfB = true) (k : Nat) (hk : k < d.nodes.size) :
    d.nodes[k].a.before k ∧ d.nodes[k].b.before k ∧ d.nodes[k].c.before k := by
  have := wfB_iff.mp hw k hk
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2⟩

theorem wfB_out {d : Dag} (hw : d.wfB = true) {k : Nat} (hk : k < d.nodes.size) {l : Loc}
    (ho : d.outputs.get? k = some l) : d.nodes[k].w = 8 := by
  have := wfB_iff.mp hw k hk
  simp only [Bool.and_eq_true, ho] at this
  have h2 := this.2
  split at h2 <;> simp_all

theorem wfB_opq {d : Dag} (hw : d.wfB = true) {k : Nat} (hk : k < d.nodes.size) {o : Opq}
    (hq : d.opq.get? k = some o) : d.nodes[k].w = o.width ∧ d.nodes[k].op = .var := by
  have := wfB_iff.mp hw k hk
  simp only [Bool.and_eq_true, hq] at this
  have h2 := this.2
  split at h2 <;> simp_all

theorem wfB_sub {d d' : Dag} (hs : d.Sub d') (hw : d'.wfB = true) : d.wfB = true := by
  rw [wfB_iff] at hw ⊢
  intro k hk
  obtain ⟨hsz, hsub⟩ := hs
  obtain ⟨hn, hi, ho, hq⟩ := hsub k hk
  have hk' : k < d'.nodes.size := by omega
  have he : d'.nodes[k] = d.nodes[k] := by
    rw [Array.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hk] at hn
    exact Option.some.inj hn
  have := hw k hk'
  rwa [he, hi, ho, hq] at this

theorem proveOKSym_wfB {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hok : proveOKCore s proof = true) : s.dag.wfB = true := by
  unfold proveOKCore at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1

theorem proveOKSliced_wfB {s : Sym} {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hok : proveOKSlicedCore s proofs = true) : s.dag.wfB = true := by
  unfold proveOKSlicedCore at hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.1

/-- `checkGoalArg` with `Prog.withDivFacts` and LRAT verification makes goal `g` hold under
consistent node values. -/
theorem checkGoalArg_holds {d : Dag} {g : Arg} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hwf : d.wfB = true) (hok : checkGoalArg d.nodes g proof = true)
    {V : Nat → PBV} {m0 mf : Loc → UInt8} (hV : d.Cons V m0 mf) : holds V g := by
  unfold checkGoalArg at hok
  generalize hpr : prune d.nodes g = pr at hok
  obtain ⟨p, old⟩ := pr
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hpwf, hgoal⟩ := hok
  have hp1 : (prune d.nodes g).1 = p := by rw [hpr]
  split at hgoal
  · rename_i v hv
    cases hg : g with
    | node i =>
      rw [← hp1] at hv
      simp [prune, hg, renum] at hv
    | imm v' =>
      rw [← hp1] at hv
      simp only [prune, hg, renum, Arg.imm.injEq] at hv
      subst hv
      exact (holds_imm _ _).mpr (by simpa using hgoal)
  · suffices hall : ∀ env, p.holds env by
      rw [← hp1] at hall hpwf
      exact prune_sound d.nodes g V (wfB_before hwf) (prune_goal_before hpwf)
        (fun k hk => (hV k hk).1) (fun k hk hv => (hV k hk).2.1 hv) hall
    split at hgoal
    · rename_i v hrep
      split at hgoal
      · obtain ⟨hw, hh⟩ := p.holds_of_withDivFacts hpwf
        exact fun env => hh env (holds_of_simp_imm p.withDivFacts hw hrep hgoal env)
      · exact Prog.holds_of_check_divFacts p hpwf proof hgoal
    · exact Prog.holds_of_check_divFacts p hpwf proof hgoal

/-- Checking `proveHeaderOK` once and `checkGoalArg` once is equivalent to `proveOKSym`. -/
theorem proveOKSym_of_parts {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hh : proveHeaderOK s = true) (hg : checkGoalArg s.dag.nodes s.goal proof = true) :
    proveOKSym s proof = true := by
  unfold proveHeaderOK at hh
  unfold proveOKSym proveOKCore
  simp only [Bool.and_eq_true] at hh ⊢
  exact ⟨⟨hh.1, hg⟩, hh.2⟩

/-- Checking `proveHeaderOK` once and each slice's `checkGoalArg` once is equivalent to `proveOKSliced`. -/
theorem proveOKSliced_of_parts {s : Sym} {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hh : proveHeaderOK s = true) (hsz : proofs.size = s.sliceGoals.size)
    (hg : ∀ k < s.sliceGoals.size, checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]! = true) :
    proveOKSliced s proofs = true := by
  unfold proveHeaderOK at hh
  unfold proveOKSliced proveOKSlicedCore
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hh ⊢
  exact ⟨⟨⟨hh.1, hsz⟩, hg⟩, hh.2⟩

/-- The check behind `proved` makes the goal true under consistent node values. -/
theorem goal_holds {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hok : proveOKCore s proof = true) {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hV : s.dag.Cons V m0 mf) : holds V s.goal := by
  unfold proveOKCore at hok
  simp only [Bool.and_eq_true] at hok
  exact checkGoalArg_holds hok.1.1 hok.2 hV

/-- The per-goal sliced check makes every slice goal true under consistent node values. -/
theorem sliced_goals_hold {s : Sym} {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hok : proveOKSlicedCore s proofs = true) {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hV : s.dag.Cons V m0 mf) : ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]! := by
  unfold proveOKSlicedCore at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  intro k hk
  exact checkGoalArg_holds hok.1.1.1 (hok.2 k hk) hV

/-! ## Phased runs depend only on the threads' starts -/

section
variable {σ T C R : Type}

/-- `S` on `ids`, `S0` elsewhere. -/
def mixS (ids : List Nat) (S S0 : Nat → σ) (j : Nat) : σ := if j ∈ ids then S j else S0 j

theorem part_mixS {K : Kernel σ Loc UInt8 Nat T C R Nat} {S S0' : Nat → σ} {g : Nat} :
    part K (mixS K.ids S S0') g = part K S g := by
  funext j; unfold part mixS
  by_cases hj : j ∈ K.ids <;> simp [hj]

theorem xstar_congr {K : Kernel σ Loc UInt8 Nat T C R Nat} {c d : XCfg σ Loc UInt8 T C Nat}
    (h : XStar K c d) : ∀ S0' : Nat → σ, (∀ i ∈ K.ids, S0' i = c.S i) →
      XStar K ⟨S0', c.m, c.H⟩ ⟨mixS K.ids d.S S0', d.m, d.H⟩ := by
  induction h with
  | refl =>
    intro S0' he
    have : mixS K.ids c.S S0' = S0' := by
      funext j; unfold mixS; split
      · rename_i hj; exact (he j hj).symm
      · rfl
    rw [this]; exact .refl _
  | tail _ hs ih =>
    intro S0' he
    have ih := ih S0' he
    cases hs with
    | @rd S m H i a k hi hk =>
      have : mixS K.ids (upd S i (k (m a))) S0' = upd (mixS K.ids S S0') i (k (m a)) := by
        funext j; unfold mixS upd; by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [this]
      exact .tail ih (.rd hi (by simp only [mixS, hi, ite_true]; exact hk))
    | @wr S m H i a v n hi hk =>
      have : mixS K.ids (upd S i n) S0' = upd (mixS K.ids S S0') i n := by
        funext j; unfold mixS upd; by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [this]
      exact .tail ih (.wr hi (by simp only [mixS, hi, ite_true]; exact hk))
    | @coll S m H g t hex hall =>
      have hfire : mixS K.ids (fire K S g t) S0' = fire K (mixS K.ids S S0') g t := by
        funext j; unfold fire; rw [part_mixS]
        by_cases hj : j ∈ K.ids
        · simp only [mixS, hj, ite_true]
        · have hp : part K S g j = none := part_none_of_not K (fun h => hj h.1)
          simp only [hp, mixS, hj, ite_false]
      have hfireH : fireH K (mixS K.ids S S0') H g t = fireH K S H g t := by
        funext j; unfold fireH; rw [part_mixS]
      rw [hfire, ← hfireH]
      refine .tail ih (.coll ?_ ?_)
      · obtain ⟨j, hj, hg, c', k', hst⟩ := hex
        exact ⟨j, hj, hg, c', k', by simp only [mixS, hj, ite_true]; exact hst⟩
      · intro j hj hg
        simp only [mixS, hj, ite_true]
        exact hall j hj hg

private theorem interval_mixS_ok {B : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat}
    {S0 S0' : Nat → σ} {m0 : Loc → UInt8} {c : XCfg σ Loc UInt8 T C Nat}
    (he : ∀ i ∈ K.ids, S0' i = S0 i) (hx : XStar K (XCfg.start S0 m0) c)
    (hrf : RaceFree K S0 m0 c.H) (hin : HistIn B K S0 m0 c.H) :
    XStar K (XCfg.start S0' m0) ⟨mixS K.ids c.S S0', c.m, c.H⟩ ∧
    RaceFree K S0' m0 c.H ∧ HistIn B K S0' m0 c.H ∧
    (∀ i ∈ K.ids, ∀ a, HWrites K S0' m0 i (c.H i) a ↔ HWrites K S0 m0 i (c.H i) a) ∧
    (∀ i ∈ K.ids, ∀ a, HReads K S0' m0 i (c.H i) a ↔ HReads K S0 m0 i (c.H i) a) := by
  have hhw : ∀ i ∈ K.ids, ∀ a, HWrites K S0' m0 i (c.H i) a ↔ HWrites K S0 m0 i (c.H i) a :=
    fun i hi a => by simp only [HWrites, he i hi]
  have hhr : ∀ i ∈ K.ids, ∀ a, HReads K S0' m0 i (c.H i) a ↔ HReads K S0 m0 i (c.H i) a :=
    fun i hi a => by simp only [HReads, he i hi]
  refine ⟨xstar_congr hx S0' he, fun i hi j hj hij a hw => ?_, fun i hi a ha => ?_, hhw, hhr⟩
  · have ⟨h1, h2⟩ := hrf i hi j hj hij a ((hhw i hi a).mp hw)
    exact ⟨fun hr => h1 ((hhr j hj a).mp hr), fun hw' => h2 ((hhw j hj a).mp hw')⟩
  · exact hin i hi a (ha.imp (hhw i hi a).mp (hhr i hi a).mp)

theorem runFp_congr {B R' W' : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat} {S0 : Nat → σ}
    {m : Loc → UInt8} {fin : Config σ Loc UInt8 Nat} (h : RunFp B R' W' K S0 m fin) :
    ∀ S0' : Nat → σ, (∀ i ∈ K.ids, S0' i = S0 i) →
      ∃ fin', RunFp B R' W' K S0' m fin' ∧ fin'.2 = fin.2 ∧ ∀ i ∈ K.ids, fin'.1 i = fin.1 i := by
  induction h with
  | @last S0 m0 c hx hh hrf hin hR hW =>
    intro S0' he
    obtain ⟨hx', hrf', hin', hhw, hhr⟩ := interval_mixS_ok he hx hrf hin
    exact ⟨(mixS K.ids c.S S0', c.m), .last ⟨mixS K.ids c.S S0', c.m, c.H⟩ hx'
      (fun i hi => by simp only [mixS, hi, ite_true]; exact hh i hi) hrf' hin'
      (fun i hi a ha => hR i hi a ((hhr i hi a).mp ha))
      (fun i hi a ha => hW i hi a ((hhw i hi a).mp ha)),
      rfl, fun i hi => by simp [mixS, hi]⟩
  | @next S0 m0 fin c t hx hb hrf hin hR hW _ ih =>
    intro S0' he
    obtain ⟨hx', hrf', hin', hhw, hhr⟩ := interval_mixS_ok he hx hrf hin
    obtain ⟨fin', h1, h2, h3⟩ := ih (barFire K (mixS K.ids c.S S0')) (fun i hi => by simp [barFire, mixS, hi])
    exact ⟨fin', .next ⟨mixS K.ids c.S S0', c.m, c.H⟩ t hx'
      (fun i hi => by simp only [mixS, hi, ite_true]; exact hb i hi) hrf' hin'
      (fun i hi a ha => hR i hi a ((hhr i hi a).mp ha))
      (fun i hi a ha => hW i hi a ((hhw i hi a).mp ha)) h1, h2, h3⟩

theorem xstar_nil {K : Kernel σ Loc UInt8 Nat T C R Nat} (hK : K.ids = [])
    {c d : XCfg σ Loc UInt8 T C Nat} (h : XStar K c d) : d.m = c.m := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | rd hi => rw [hK] at hi; cases hi
    | wr hi => rw [hK] at hi; cases hi
    | coll hx => obtain ⟨j, hj, -⟩ := hx; rw [hK] at hj; cases hj

theorem runIn_nil {B : Loc → Prop} {K : Kernel σ Loc UInt8 Nat T C R Nat} (hK : K.ids = [])
    {S0 : Nat → σ} {m : Loc → UInt8} {fin : Config σ Loc UInt8 Nat} (h : RunIn B K S0 m fin) :
    fin.2 = m := by
  induction h with
  | last c hx => exact xstar_nil hK hx
  | next c _ hx _ _ _ _ ih => exact ih.trans (xstar_nil hK hx)

theorem star_nil {K : Kernel σ Loc UInt8 Nat T C R Nat} (hK : K.ids = [])
    {c d : Config σ Loc UInt8 Nat} (h : Star (PStep K) c d) : d.2 = c.2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | within hw =>
      cases hw with
      | rd hi => rw [hK] at hi; cases hi
      | wr hi => rw [hK] at hi; cases hi
      | coll hx => obtain ⟨j, hj, -⟩ := hx; rw [hK] at hj; cases hj
    | bar => exact ih

end

/-- A threadgroup's complete executions end where its phased run ends. -/
theorem group_end {M : Type} [Inhabited M] {nx : CTh → Group.Yield CTh M} {n : Nat}
    {B : Loc → Prop} {S0 : Nat → MTh CTh M} {m : Loc → UInt8}
    {fin : Config (MTh CTh M) Loc UInt8 Nat} (hr : RunIn B (kernel nx n) S0 m fin)
    (hdone : ∀ j < n, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) {d : Config (MTh CTh M) Loc UInt8 Nat}
    (hd : Star (PStep (kernel nx n)) (S0, m) d)
    (hh : ∀ j ∈ (kernel nx n).ids, (kernel nx n).step (d.1 j) = .halt) :
    (∀ j < n, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = fin.2 := by
  cases n with
  | zero =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [star_nil rfl hd, runIn_nil rfl hr]
  | succ n =>
    have := phased_det (kernel nx (n + 1)) (by simp [kernel]) hr.run d hd hh
    subst this
    exact ⟨hdone, rfl⟩

theorem memOK_init (V : Nat → PBV) (m0 : Loc → UInt8) (tg : Loc → Bool) :
    MemOK V m0 tg (fun _ => none) m0 := fun _ _ => rfl

theorem sum_one {β : Type} (f : β → Nat) : ∀ {L : List β} (h : L.length = 1),
    (L.map f).sum = f (L[0]'(by omega))
  | [x], _ => by simp

/-! ## The launch's threads -/

theorem mapM_ok {α β : Type} {f : α → Except String β} : ∀ {l : List α} {r : List β},
    l.mapM f = .ok r → r.length = l.length ∧
      ∀ i (h1 : i < l.length) (h2 : i < r.length), f l[i] = .ok r[i]
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i h1 => by simp at h1⟩
  | x :: xs, r, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h
      · rename_i ys hys
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_ok hys
        refine ⟨by simp [h1], fun i hi1 hi2 => ?_⟩
        cases i with
        | zero => exact hy
        | succ i => exact h2 i (by simpa using hi1) (by simpa using hi2)

theorem flatMap_idx {β : Type} (f : β → Nat) : ∀ (L : List β) (g j : Nat) (hg : g < L.length),
    j < f L[g] → (L.flatMap fun x => (List.range (f x)).map (x, ·))[((L.map f).take g).sum + j]? =
      some (L[g], j)
  | [], g, _, hg, _ => by simp at hg
  | x :: xs, 0, j, _, hj => by
    simp only [List.flatMap_cons, List.take_zero, List.sum_nil, Nat.zero_add]
    rw [List.getElem?_append_left (by simpa using hj)]
    simp only [List.getElem?_map, List.getElem?_range (show j < f x by simpa using hj)]
    rfl
  | x :: xs, g + 1, j, hg, hj => by
    simp only [List.flatMap_cons, List.map_cons, List.take_succ_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    rw [show f x + ((xs.map f).take g).sum + j - f x = ((xs.map f).take g).sum + j by omega]
    exact flatMap_idx f xs g j (by simpa using hg) hj

theorem flatMap_len {β : Type} (f : β → Nat) (L : List β) :
    (L.flatMap fun x => (List.range (f x)).map (x, ·)).length = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The (threadgroup, thread) pairs of the launch, in `symThreads`' order. -/
def Ctx.pairs (c : Ctx) : List ((Dim3 × Dim3) × Nat) :=
  c.groups.toList.flatMap fun g => (List.range (groupSize g)).map (g, ·)

/-- The scheduler thread of the `k`-th pair. -/
def Ctx.thAt (c : Ctx) (k : Nat) : CTh :=
  match c.pairs[k]? with
  | some (g, j) =>
    match c.startThread g j with
    | .ok t => mkThread t j
    | .error _ => default
  | none => default

theorem pairs_length (c : Ctx) : c.pairs.length = (c.groups.toList.map groupSize).sum :=
  flatMap_len _ _

theorem thAt_eq (c : Ctx) {g j : Nat} (hg : g < c.groups.size) (hj : j < groupSize c.groups[g]) :
    c.thAt (((c.groups.toList.map groupSize).take g).sum + j) =
      match c.startThread c.groups[g]! j with
      | .ok t => mkThread t j
      | .error _ => default := by
  have := flatMap_idx groupSize c.groups.toList g j (by simpa using hg) (by simpa using hj)
  simp only [Ctx.thAt, Ctx.pairs, this, Array.getElem_toList, getElem!_pos c.groups g hg]

private theorem startThread_spec {c : Ctx} {g : Dim3 × Dim3} {j : Nat} {t : Eval.Thread}
    (h : c.startThread g j = .ok t) :
    (t.fn = c.kfi ∧ t.stack = [] ∧ t.pc = 0 ∧ t.steps = 0 ∧ t.allocs = [] ∧ t.dst = 0 ∧ t.depth = 0) ∧
    t.ctx.simdWidth = Group.SIMD := by
  simp only [Ctx.startThread, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i th hth
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [Eval.start] at hth
      split at hth
      · split at hth
        · cases hth; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hth; cases hth
      · cases hth
    · cases h

theorem startThread_ok {c : Ctx} {g : Dim3 × Dim3} {j : Nat} {t : Eval.Thread}
    (h : c.startThread g j = .ok t) :
    t.fn = c.kfi ∧ t.stack = [] ∧ t.pc = 0 ∧ t.steps = 0 ∧ t.allocs = [] ∧ t.dst = 0 ∧ t.depth = 0 :=
  (startThread_spec h).1

theorem startThread_simdWidth {c : Ctx} {g : Dim3 × Dim3} {j : Nat} {t : Eval.Thread}
    (h : c.startThread g j = .ok t) :
    t.ctx.simdWidth = Group.SIMD :=
  (startThread_spec h).2

theorem symThreads_ok {c : Ctx} {th0 : Array STh} (h : c.symThreads = .ok th0) :
    th0.size = c.pairs.length ∧ ∀ V k (hk : k < th0.size), GThOK V th0[k] (c.thAt k) := by
  simp only [Ctx.symThreads, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := mapM_ok hr
    refine ⟨by simp [hlen, Ctx.pairs], fun V k hk => ?_⟩
    simp only [List.size_toArray] at hk
    have hk' : k < c.pairs.length := by simp only [Ctx.pairs]; omega
    have hf := hall k hk' hk
    simp only [List.getElem_toArray]
    have hp : c.pairs[k]? = some c.pairs[k] := List.getElem?_eq_getElem hk'
    unfold Ctx.thAt
    rw [hp]
    unfold Ctx.pairs at hp ⊢
    generalize (c.groups.toList.flatMap fun g => (List.range (groupSize g)).map (g, ·))[k] = p at hf
    obtain ⟨g, j⟩ := p
    simp only at hf ⊢
    split at hf
    · cases hf
    · rename_i t ht
      rw [ht]
      obtain ⟨-, hst, hpc, hsteps, hallocs, hdst, hdepth⟩ := startThread_ok ht
      exact ⟨symStart_ok hf V hst hpc hsteps hallocs hdst hdepth (by simp [firstId]; omega), rfl, rfl, rfl,
        (symStart_lane hf).symm, startThread_simdWidth ht⟩

/-- The bytes before the launch, as `initByte` gives them. -/
theorem initByte_ok {c : Ctx} {m0 : Loc → UInt8}
    (hfix : ∀ l v, c.fixedByte l = some v → (m0 l).toNat = v) : InitOK c.initByte c.isTg m0 := by
  intro l d r d' h
  unfold Ctx.initByte at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
  rename_i htg
  refine ⟨?_, by simpa using htg, ?_⟩ <;> split at h
  · rename_i v hv; obtain ⟨-, rfl⟩ := pure_ok h; exact Dag.Sub.refl d
  · exact (inputByte_val (dm_ok h)).1
  · rename_i v hv
    obtain ⟨rfl, rfl⟩ := pure_ok h
    intro V mf _
    have h1 := hfix l v hv
    have h2 := (m0 l).toNat_lt
    simp only [Arg.val, BitVec.toNat_ofNat]
    omega
  · exact fun V mf => (inputByte_val (dm_ok h)).2 V m0 mf

/-- Generic valuation lemma for final-byte lookup `match res.mem.get? l with | some a => pure a | none => init l`,
shared by `Sound.prove_sound_core` (`finalByte`) and `EquivSound.finalByteWith_val` (`finalByteWith`). -/
theorem finalByte_val_of_get? {init : Loc → DM Arg} {tg : Loc → Bool} {res : GRes}
    {m0 : Loc → UInt8} (hinit : InitOK init tg m0) {l : Loc} {d d' : Dag} {r : Arg}
    (h : (match res.mem.get? l with | some a => pure a | none => init l).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ M, MemOK V m0 tg res.mem.get? M →
      (res.mem.get? l = none → tg l = false) ∧ (r.val V 8).toNat = (M l).toNat := by
  cases hg : res.mem.get? l with
  | some a =>
    rw [hg] at h; obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Dag.Sub.refl _, fun V mf _ M hM => ⟨(by intro h'; cases h'), ?_⟩⟩
    have := hM l; rw [hg] at this; exact this.symm
  | none =>
    rw [hg] at h; obtain ⟨hs, htg, hv⟩ := hinit l d r d' h
    refine ⟨hs, fun V mf hV M hM => ⟨fun _ => htg, ?_⟩⟩
    have := hM l; rw [hg] at this; rw [hv V mf hV, this htg]

/-! ## Copies of the spec's nodes -/

theorem val_setWidth_le (a : Arg) (V : Nat → PBV) {w W : Nat} (h : w ≤ W) :
    (a.val V W).setWidth w = a.val V w := by
  cases a <;> simp [Arg.val, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_ofNat_of_le h]

theorem bv1_ext {x y : BitVec 1} (h : x.getLsbD 0 = y.getLsbD 0) : x = y := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  rw [show i = 0 by omega]; exact h

private theorem copyNode_bv1 {r : Arg} {d d' : Dag} {w : Nat} (hw : w = 1)
    {P : (Nat → PBV) → Prop} (hsub : d.Sub d')
    (hval : ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ P V))
    {f : (Nat → PBV) → BitVec 1}
    (hf : ∀ V, (f V).getLsbD 0 = true ↔ P V) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = (f V).setWidth w := by
  subst hw
  refine ⟨hsub, fun V m0 mf hc => bv1_ext ?_⟩
  simp only [BitVec.setWidth_eq]
  exact Bool.eq_iff_iff.mpr ((hval V m0 mf hc).trans (hf V).symm)

theorem copyNode_val {n : Node} (hv : n.op ≠ .var) {a b c r : Arg} {d d' : Dag}
    (h : (copyNode n a b c).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ (E : Nat → PBV) (k : Nat),
      a.val V (rdW n).1 = n.a.val E (rdW n).1 → b.val V (rdW n).2.1 = n.b.val E (rdW n).2.1 →
      c.val V (rdW n).2.2 = n.c.val E (rdW n).2.2 → r.val V n.w = n.sem k (fun _ => 0) E := by
  obtain ⟨op, w, aw, na, nb, nc⟩ := n
  cases op
  case var => exact absurd rfl hv
  case add | sub | mul | xor | shl | lshr | ashr =>
    obtain ⟨hs, hval⟩ := bin_val (by simp) (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩
  case const v =>
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ _ => BitVec.eq_of_toNat_eq (by simp [Arg.val, Node.sem])⟩
  case udiv | urem | sdiv | srem | smod | ult | ule | slt | sle | neg | not =>
    obtain ⟨hs, hval⟩ := node_val (by simp) (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩
  case zext =>
    obtain ⟨hs, hval⟩ := zext_val (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha _ _ => by simp only [rdW] at ha; rw [hval V m0 mf hc]; simp only [Node.sem, ha]⟩
  case sext =>
    obtain ⟨hs, hval⟩ := sext_val (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha _ _ => by simp only [rdW] at ha; rw [hval V m0 mf hc]; simp only [Node.sem, ha]⟩
  case extract lo =>
    obtain ⟨hs, hval⟩ := extract_val (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha _ _ => by simp only [rdW] at ha; rw [hval V m0 mf hc]; simp only [Node.sem, ha]⟩
  case concat =>
    obtain ⟨hs, hval⟩ := concat_val (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩
  case ite =>
    obtain ⟨hs, hval⟩ := ite_val (dm_ok h)
    exact ⟨hs, fun V m0 mf hc E k ha hb hcc => by simp only [rdW] at ha hb hcc; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb, hcc]⟩
  case eq =>
    simp only [copyNode] at h; split at h
    · rename_i hw1; have hw : w = 1 := by simpa using hw1
      obtain ⟨hs, hval⟩ := eq_val (dm_ok h)
      obtain ⟨hs', hbv⟩ := copyNode_bv1 hw hs hval (f := fun V => BitVec.ofBool (a.val V aw == b.val V aw)) (fun _ => by simp)
      exact ⟨hs', fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hbv V m0 mf hc]; subst hw; simp [Node.sem, ha, hb]⟩
    · obtain ⟨hs, hval⟩ := node_val (by simp) (dm_ok h)
      exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩
  case and =>
    simp only [copyNode] at h; split at h
    · rename_i hw1; have hw : w = 1 := by simpa using hw1
      obtain ⟨hs, hval⟩ := and1_val (dm_ok h)
      obtain ⟨hs', hbv⟩ := copyNode_bv1 hw hs hval (f := fun V => a.val V 1 &&& b.val V 1) (fun _ => by simp [holds])
      exact ⟨hs', fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hbv V m0 mf hc]; subst hw; simp [Node.sem, ha, hb]⟩
    · obtain ⟨hs, hval⟩ := bin_val (by simp) (dm_ok h)
      exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩
  case or =>
    simp only [copyNode] at h; split at h
    · rename_i hw1; have hw : w = 1 := by simpa using hw1
      obtain ⟨hs, hval⟩ := or1_val (dm_ok h)
      obtain ⟨hs', hbv⟩ := copyNode_bv1 hw hs hval (f := fun V => a.val V 1 ||| b.val V 1) (fun _ => by simp [holds])
      exact ⟨hs', fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hbv V m0 mf hc]; subst hw; simp [Node.sem, ha, hb]⟩
    · obtain ⟨hs, hval⟩ := bin_val (by simp) (dm_ok h)
      exact ⟨hs, fun V m0 mf hc E k ha hb _ => by simp only [rdW] at ha hb; rw [hval V m0 mf hc]; simp only [Node.sem, ha, hb]⟩

theorem typedB_at {d : Dag} (h : d.typedB = true) {k : Nat} (hk : k < d.nodes.size) :
    (match d.opq.get? k with
    | some o => d.rdOK d.nodes[k].a (o.argWidth 0) && d.rdOK d.nodes[k].b (o.argWidth 1) &&
        d.rdOK d.nodes[k].c (o.argWidth 2)
    | none => d.rdOK d.nodes[k].a (rdW d.nodes[k]).1 && d.rdOK d.nodes[k].b (rdW d.nodes[k]).2.1 &&
        d.rdOK d.nodes[k].c (rdW d.nodes[k]).2.2) = true := by
  simp only [Dag.typedB, List.all_eq_true, List.mem_range] at h
  have := h k hk
  rwa [getElem!_pos d.nodes k hk] at this

/-- One step of `copySpec`. -/
def copyStep (ds : Dag) (fin : Loc → DM Arg) (map : Array Arg) (k : Nat) : DM (Array Arg) := do
  let n := ds.nodes[k]!
  let r ← match ds.outputs.get? k with
    | some l => fin l
    | none =>
      if n.op == .var then
        match ds.opq.get? k with
        | some o => dm (·.opaque o (mapArg map n.a) (mapArg map n.b) (mapArg map n.c))
        | none => pure (.node k)
      else copyNode n (mapArg map n.a) (mapArg map n.b) (mapArg map n.c)
  pure (map.push r)

theorem copySpec_eq (ds : Dag) (fin : Loc → DM Arg) :
    copySpec ds fin = (List.range ds.nodes.size).foldlM (copyStep ds fin) #[] := rfl

section Copy
variable {ds Dfin : Dag} {F : Loc → DM Arg} {E V : Nat → PBV} {m0 mf' mfV : Loc → UInt8}
  {P : Prop}

/-- The copies of the nodes below `k` have the values of the nodes (at their widths). -/
def CopyGood (ds : Dag) (V E : Nat → PBV) (map : Array Arg) (k : Nat) : Prop :=
  ∀ j (hj : j < ds.nodes.size), j < k → ∀ w ≤ ds.nodes[j].w,
    (map.getD j (.imm 0)).val V w = (Arg.node j).val E w

theorem arg_agree {map : Array Arg} {k : Nat} (hg : CopyGood ds V E map k) {x : Arg} (hb : x.before k)
    {w : Nat} (ht : ds.rdOK x w) : (mapArg map x).val V w = x.val E w := by
  cases x with
  | imm v => rfl
  | node j =>
    simp only [Arg.before, decide_eq_true_eq] at hb
    simp only [Dag.rdOK] at ht
    split at ht
    · rename_i n hn
      obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
      exact hg j hj hb w (by simpa using ht)
    · cases ht

/-- A value at the node's width gives the values at smaller widths. -/
theorem good_of_top {r : Arg} {k W : Nat} (h : r.val V W = (Arg.node k).val E W) :
    ∀ w ≤ W, r.val V w = (Arg.node k).val E w := by
  intro w hw
  rw [← val_setWidth_le r V hw, ← val_setWidth_le (.node k) E hw, h]

/-- What the values of the copies need. -/
structure CopyOK (ds Dfin : Dag) (E V : Nat → PBV) (m0 mf' mfV : Loc → UInt8) : Prop where
  hE : ds.Cons E m0 mf'
  hwf : ds.wfB = true
  hty : ds.typedB = true
  hV : Dfin.Cons V m0 mfV
  hvar : ∀ k (hk : k < ds.nodes.size), ds.nodes[k].op = .var → ds.outputs.get? k = none →
    ds.opq.get? k = none → V k = E k

theorem copyStep_ok
    (hF : ∀ l d r d', (F l).run d = .ok (r, d') → d.Sub d' ∧
      (P → d'.Sub Dfin → (r.val V 8).toNat = (mf' l).toNat))
    {map map' : Array Arg} {k : Nat} (hk : k < ds.nodes.size) {d d' : Dag}
    (h : (copyStep ds F map k).run d = .ok (map', d')) :
    d.Sub d' ∧ ∃ r, map' = map.push r ∧ (CopyOK ds Dfin E V m0 mf' mfV → P → d'.Sub Dfin →
      CopyGood ds V E map k → ∀ w ≤ ds.nodes[k].w, r.val V w = (Arg.node k).val E w) := by
  unfold copyStep at h
  simp only [getElem!_pos ds.nodes k hk] at h
  split at h
  · rename_i l hl
    obtain ⟨r, d1, h1, k1⟩ := dm_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok k1
    obtain ⟨hs, hval⟩ := hF l d r d1 h1
    refine ⟨hs, r, rfl, fun hok hP hsub _ => ?_⟩
    obtain ⟨hEw, -, -, hEout, -⟩ := hok.hE k hk
    rw [wfB_out hok.hwf hk hl]
    apply good_of_top
    apply BitVec.eq_of_toNat_eq
    rw [hval hP hsub]
    have h8 : (E k).w = 8 := by rw [hEw, wfB_out hok.hwf hk hl]
    have := hEout l hl
    simp only [Arg.val, BitVec.toNat_setWidth]
    rw [← this, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_eq (E k).bv.isLt (by rw [h8])
  · rename_i hl
    split at h
    · rename_i hvk
      have hvk : ds.nodes[k].op = .var := by simpa using hvk
      split at h
      · rename_i o ho
        obtain ⟨r, d1, h1, k1⟩ := dm_bind_ok h
        obtain ⟨rfl, rfl⟩ := pure_ok k1
        obtain ⟨hs, hval⟩ := opaque_val (dm_ok h1)
        refine ⟨hs, r, rfl, fun hok _ hsub hg => ?_⟩
        obtain ⟨hEw, -, -, -, hEopq⟩ := hok.hE k hk
        have hbf := wfB_before hok.hwf k hk
        have htk := typedB_at hok.hty hk
        rw [ho] at htk
        simp only [Bool.and_eq_true] at htk
        have hev : o.evalA V (mapArg map ds.nodes[k].a) (mapArg map ds.nodes[k].b)
            (mapArg map ds.nodes[k].c) = o.evalA E ds.nodes[k].a ds.nodes[k].b ds.nodes[k].c := by
          simp only [Opq.evalA, arg_agree hg hbf.1 htk.1.1, arg_agree hg hbf.2.1 htk.1.2,
            arg_agree hg hbf.2.2 htk.2]
        have hW := (wfB_opq hok.hwf hk ho).1
        rw [hW]
        apply good_of_top
        apply BitVec.eq_of_toNat_eq
        rw [hval V m0 mfV (hok.hV.mono hsub), hev, ← hEopq o ho]
        simp only [Arg.val, BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt]
        exact lt_of_lt_of_eq (E k).bv.isLt (by rw [hEw, hW])
      · rename_i ho
        obtain ⟨r, d1, h1, k1⟩ := dm_bind_ok h
        obtain ⟨rfl, rfl⟩ := pure_ok k1
        obtain ⟨rfl, rfl⟩ := pure_ok h1
        refine ⟨Dag.Sub.refl _, _, rfl, fun hok _ _ _ w _ => ?_⟩
        simp only [Arg.val]; rw [hok.hvar k hk hvk hl ho]
    · rename_i hvk
      obtain ⟨r, d1, h1, k1⟩ := dm_bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok k1
      have hvk : ds.nodes[k].op ≠ .var := by simpa using hvk
      obtain ⟨hs, hval⟩ := copyNode_val hvk h1
      refine ⟨hs, r, rfl, fun hok _ hsub hg => good_of_top ?_⟩
      obtain ⟨-, hEsem, -, -, -⟩ := hok.hE k hk
      have hbf := wfB_before hok.hwf k hk
      have htk := typedB_at hok.hty hk
      have ho : ds.opq.get? k = none := by
        cases ho : ds.opq.get? k with
        | none => rfl
        | some o => exact absurd (wfB_opq hok.hwf hk ho).2 hvk
      rw [ho] at htk
      simp only [Bool.and_eq_true] at htk
      rw [hval V m0 mfV (hok.hV.mono hsub) E k (arg_agree hg hbf.1 htk.1.1)
        (arg_agree hg hbf.2.1 htk.1.2) (arg_agree hg hbf.2.2 htk.2)]
      simp only [Arg.val]
      rw [hEsem hvk]
      exact (BitVec.setWidth_eq _).symm

theorem copyFold
    (hF : ∀ l d r d', (F l).run d = .ok (r, d') → d.Sub d' ∧
      (P → d'.Sub Dfin → (r.val V 8).toNat = (mf' l).toNat)) :
    ∀ n k (map map' : Array Arg) (d d' : Dag), k + n = ds.nodes.size →
      ((List.range' k n).foldlM (copyStep ds F) map).run d = .ok (map', d') →
      d.Sub d' ∧ (CopyOK ds Dfin E V m0 mf' mfV → P → d'.Sub Dfin → map.size = k →
        CopyGood ds V E map k → map'.size = ds.nodes.size ∧ CopyGood ds V E map' ds.nodes.size)
  | 0, k, map, map', d, d', hn, h => by
    simp only [List.range'_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ hs hg => ⟨by omega, by rw [← hn]; exact hg⟩⟩
  | n + 1, k, map, map', d, d', hn, h => by
    simp only [List.range'_succ, List.foldlM_cons] at h
    obtain ⟨map1, d1, h1, k1⟩ := dm_bind_ok h
    obtain ⟨hs1, r, rfl, hr⟩ := copyStep_ok (Dfin := Dfin) (E := E) (mfV := mfV) hF (by omega) h1
    obtain ⟨hs2, hrest⟩ := copyFold hF n (k + 1) _ map' d1 d' (by omega) k1
    refine ⟨hs1.trans hs2, fun hok hP hsub hsz hg => hrest hok hP hsub (by simp [hsz]) ?_⟩
    intro j hj hjk w hw
    by_cases hjk' : j = k
    · subst hjk'
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, ite_true, Option.getD_some]
      exact hr hok hP (hs2.trans hsub) hg w hw
    · have hj' : j < map.size := by omega
      have := hg j hj (by omega) w hw
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, show j ≠ k from hjk',
        ite_false] at this ⊢
      exact this

/-- **The copy of the spec's DAG**: each copy has the value of its node. -/
theorem copySpec_val
    (hF : ∀ l d r d', (F l).run d = .ok (r, d') → d.Sub d' ∧
      (P → d'.Sub Dfin → (r.val V 8).toNat = (mf' l).toNat))
    {map : Array Arg} {d d' : Dag} (h : (copySpec ds F).run d = .ok (map, d')) :
    d.Sub d' ∧ (CopyOK ds Dfin E V m0 mf' mfV → P → d'.Sub Dfin →
      map.size = ds.nodes.size ∧ CopyGood ds V E map ds.nodes.size) := by
  rw [copySpec_eq, List.range_eq_range'] at h
  obtain ⟨hs, hg⟩ := copyFold hF _ 0 _ _ _ _ (by omega) h
  exact ⟨hs, fun hok hP hsub => hg hok hP hsub rfl (fun j _ hj => absurd hj (Nat.not_lt_zero _))⟩

end Copy

/-! ## Soundness of barrier-`mem_flags`-aware symbolic runs (`runFromFlags`, `runGroupFlags`) -/

section FlagsRun

variable {m0 : Loc → UInt8}

/-- `carrySums` preserves array length and produces per-thread summaries whose footprints and
guards are supersets of `sums`'s footprints and guards. -/
theorem carrySums_ok {carried sums out : Array TSum} {d d' : Dag}
    (h : (carrySums carried sums).run d = .ok (out, d')) :
    d.Sub d' ∧ out.size = sums.size ∧
    ∀ V mf, d'.Cons V m0 mf → ∀ i, i < sums.size →
      (∀ r, r ∈ sums[i]!.regions → r ∈ out[i]!.regions) ∧
      (∀ a, a ∈ sums[i]!.wset ∧ holds V (sums[i]!.wcond.getD a (.imm 0)) →
        a ∈ out[i]!.wset ∧ holds V (out[i]!.wcond.getD a (.imm 0))) ∧
      (∀ a, a ∈ sums[i]!.reads ∧ holds V (sums[i]!.rcond.getD a (.imm 0)) →
        a ∈ out[i]!.reads ∧ holds V (out[i]!.rcond.getD a (.imm 0))) := by
  unfold carrySums at h
  split at h
  · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, rfl, fun _ _ _ _ _ => ⟨fun _ hr => hr, fun _ hw => hw, fun _ hr => hr⟩⟩
  · let SumSub (V : Nat → PBV) (s1 s2 : TSum) : Prop :=
      (∀ r, r ∈ s1.regions → r ∈ s2.regions) ∧
      (∀ a, a ∈ s1.wset ∧ holds V (s1.wcond.getD a (.imm 0)) →
        a ∈ s2.wset ∧ holds V (s2.wcond.getD a (.imm 0))) ∧
      (∀ a, a ∈ s1.reads ∧ holds V (s1.rcond.getD a (.imm 0)) →
        a ∈ s2.reads ∧ holds V (s2.rcond.getD a (.imm 0)))
    let P (k : Nat) (acc : Array TSum) (da : Dag) : Prop :=
      acc.size = k ∧ ∀ V mf, da.Cons V m0 mf → ∀ i < k, SumSub V sums[i]! acc[i]!
    have ⟨hsub, hsz, hP⟩ := ProofUtil.stateExcept_foldlM_range_ok
      (Le := Dag.Sub) Dag.Sub.refl (fun h1 h2 => h1.trans h2) P
      ⟨by simp, fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
      (fun k _ acc da acc1 d1 ⟨hasz, hprev⟩ hstep => by
        have h1 : da.Sub d1 ∧ ∃ s', acc1 = acc.push s' ∧ ∀ V mf, d1.Cons V m0 mf → SumSub V sums[k]! s' := by
          split at hstep
          · obtain ⟨s', _, hcb, hp⟩ := run_bind_ok hstep; obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
            obtain ⟨hsubC, -, -, -, -, -, hregC, hvalC⟩ := combineTSum_ok (m0 := m0) hcb
            exact ⟨hsubC, s', rfl, fun V mf hc => ⟨fun r hr => hregC r (.inr hr),
              fun a ha => (hvalC V mf hc).1 a (.inr ha), fun a ha => (hvalC V mf hc).2 a (.inr ha)⟩⟩
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hstep
            exact ⟨Dag.Sub.refl _, sums[k]!, rfl, fun _ _ _ => ⟨fun _ hr => hr, fun _ hw => hw, fun _ hr => hr⟩⟩
        obtain ⟨hs1, s', rfl, hs'⟩ := h1
        refine ⟨hs1, by simp [hasz], fun V mf hc i hi => ?_⟩
        by_cases hik : i = k
        · subst hik
          have hget : (acc.push s')[i]! = s' := by
            rw [← hasz]; exact ProofUtil.array_getElem!_push_self (a := acc) (v := s')
          rw [hget]; exact hs' V mf hc
        · rw [ProofUtil.array_getElem!_push_lt (by omega)]; exact hprev V mf (hc.mono hs1) i (by omega))
      h
    exact ⟨hsub, hsz, hP⟩

/-- `runFromFlags` succeeds: a `RunFp` ending with every thread returned, matching `runFrom_sim`. -/
theorem runFromFlags_sim {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
    {init : Loc → DM Arg} {tg : Loc → Bool} (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0) :
    ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (usedColl : Bool) (carried : Array TSum)
      (d : Dag) (res : GRes) (d' : Dag),
    (runFromFlags c L init fuel iv ths shared obls fp usedColl carried).run d = .ok (res, d') →
    d.Sub d' ∧ (∀ o ∈ obls, o ∈ res.obls) ∧
    ∀ V mf, d'.Cons V m0 mf → FpSub V fp res.fp ∧
      ((∀ o ∈ res.obls, holds V o.1) →
      ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V ths[j] (cths j)) →
        MemOK V m0 tg shared.get? Mm →
        ∃ fin, RunFp (InB L) (FpR V res.fp) (FpW V res.fp) (kernel (nxOf M c p L.cap) ths.size)
            (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm fin ∧
          (∀ j < ths.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
          MemOK V m0 tg res.mem.get? fin.2)
  | 0, iv, ths, shared, obls, fp, usedColl, carried, d, res, d', h => by
    simp only [runFromFlags] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, usedColl, carried, d, res, d', h => by
    simp only [runFromFlags] at h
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
    obtain ⟨checked, dC, hcar, h2⟩ := run_bind_ok h2
    obtain ⟨hsubC, hszC, hcarV⟩ := carrySums_ok (m0 := m0) hcar
    obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
    obtain ⟨hsubRc, hrf⟩ := raceCheck_ok (m0 := m0) hrc
    obtain ⟨fp1, dFp, hfp, h2⟩ := run_bind_ok h2
    obtain ⟨hsubFp, hfpV⟩ := fp_addM_ok (m0 := m0) hfp
    have hrf_sums : ∀ V mf, d2.Cons V m0 mf → (∀ o ∈ robs, holds V o.1) →
        ∀ {i j : Nat} (_ : i < sums.size) (_ : j < sums.size), i ≠ j →
        ∀ a, a ∈ sums[i].wset → holds V (sums[i].wcond.getD a (.imm 0)) →
          (¬ (a ∈ sums[j].wset ∧ holds V (sums[j].wcond.getD a (.imm 0)))) ∧
          (¬ (a ∈ sums[j].reads ∧ holds V (sums[j].rcond.getD a (.imm 0)))) ∧
          (a.space, a.alloc) ∉ sums[j].regions := by
      intro V mf hcons2 hoblRc i j hi hj hne a hw hwc
      have hcC := hcons2.mono hsubRc
      have hci := hcarV V mf hcC i hi; have hcj := hcarV V mf hcC j hj
      rw [getElem!_pos sums i hi, getElem!_pos checked i (by omega)] at hci
      rw [getElem!_pos sums j hj, getElem!_pos checked j (by omega)] at hcj
      obtain ⟨hwC, hwcC⟩ := hci.2.1 a ⟨hw, hwc⟩
      obtain ⟨hnw, hnr, hnreg⟩ := hrf V mf hcons2 hoblRc (by omega) (by omega) hne a hwC hwcC
      exact ⟨fun h => hnw (hcj.2.1 a h), fun h => hnr (hcj.2.2 a h), fun h => hnreg (hcj.1 _ h)⟩
    have hRunIv : ∀ V mf, dFp.Cons V m0 mf → (∀ o ∈ ob1, holds V o.1) → (∀ o ∈ robs, holds V o.1) →
        ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < ths.size), GThOK V ths[j] (cths j)) →
          MemOK V m0 tg shared.get? Mm →
          ∃ cfg, XStar (kernel (nxOf M c p L.cap) ths.size)
              (XCfg.start (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm) cfg ∧
            MemOK V m0 tg sh1.get? cfg.m ∧
            RaceFree (kernel (nxOf M c p L.cap) ths.size) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm cfg.H ∧
            HistIn (InB L) (kernel (nxOf M c p L.cap) ths.size) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm cfg.H ∧
            (∀ i ∈ (kernel (nxOf M c p L.cap) ths.size).ids, ∀ a,
              HReads (kernel (nxOf M c p L.cap) ths.size) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm i (cfg.H i) a →
              FpR V fp1 a) ∧
            (∀ i ∈ (kernel (nxOf M c p L.cap) ths.size).ids, ∀ a,
              HWrites (kernel (nxOf M c p L.cap) ths.size) (fun j => ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) Mm i (cfg.H i) a →
              FpW V fp1 a) ∧
            (∀ j, ths.size ≤ j → cfg.S j = ⟨nxOf M c p L.cap (cths j), 0, #[]⟩) ∧
            (∀ i < ths.size, GEndOK V sums[i]!.endAt sums[i]!.th (cfg.S i)) := by
      intro V mf hconsFp hobl1 hoblRc cths Mm hth hmem
      have hconsRc := hconsFp.mono hsubFp
      obtain ⟨_, hfpR, hfpW⟩ := hfpV V mf hconsFp
      obtain ⟨cfg0, hst0, hframe0, hmem0, hH0, hend0⟩ :=
        hsem1 V mf (((hconsRc.mono hsubRc).mono hsubC).mono hsubL) (fun o ho => hobl1 o (hobL o ho)) cths Mm hth hmem
      rw [← hsz0] at hst0 hH0 hend0
      obtain ⟨cfg, hstL, hmem', hH', hframeL, hend⟩ :=
        hsemL V mf ((hconsRc.mono hsubRc).mono hsubC) hobl1 _ _ cfg0 hst0 hmem0 hH0 hend0
      rw [hsz0] at hst0 hstL hH' hframeL hend
      have hrfH := raceFree_of_histOK (K := kernel (nxOf M c p L.cap) ths.size) (L := L)
        rfl (hrf_sums V mf hconsRc hoblRc) (n := ths.size) (base := 0) (by omega) (by simpa using hH')
      exact ⟨cfg, hst0.trans hstL, hmem', hrfH.1, hrfH.2,
        fun i hi a hr => hfpR i (by have := List.mem_range.mp hi; omega) a (by simpa using (hH' i (List.mem_range.mp hi) a).2.1 hr),
        fun i hi a hw => hfpW i (by have := List.mem_range.mp hi; omega) a (by simpa using (hH' i (List.mem_range.mp hi) a).1 hw),
        fun j hj => (hframeL j hj).trans (hframe0 j hj), hend⟩
    split at h2
    · rename_i hall
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine ⟨hsub1.trans (hsubL.trans (hsubC.trans (hsubRc.trans hsubFp))),
        fun o ho => Array.mem_append.mpr (.inl (hobL o (hob1 o ho))),
        fun V mf hcons => ⟨(hfpV V mf hcons).1, fun hobl cths Mm hth hmem => ?_⟩⟩
      obtain ⟨cfg, hst, hmem', hrf1, hin1, hR1, hW1, _, hend⟩ :=
        hRunIv V mf hcons (fun o ho => hobl o (Array.mem_append.mpr (.inl ho)))
          (fun o ho => hobl o (Array.mem_append.mpr (.inr ho))) cths Mm hth hmem
      have hd : ∀ i < ths.size, ∃ th', cfg.S i = ⟨.done th', 0, #[]⟩ := fun i hi => by
        have := hend i hi
        have he : sums[i]!.endAt = .done := by
          rw [getElem!_pos sums i (by omega)]; exact pend_eq_done (Array.all_eq_true.mp hall i (by omega))
        rwa [he] at this
      exact ⟨(cfg.S, cfg.m), .last cfg hst (fun i hi => by obtain ⟨th', he⟩ := hd i (List.mem_range.mp hi); rw [he]; rfl)
        hrf1 hin1 hR1 hW1, hd, hmem'⟩
    split at h2
    · split at h2
      · rename_i prio line pc _ hall
        obtain ⟨hsub2, hob2, hsem2⟩ := runFromFlags_sim (M := M) hc hcap hS hinit fuel _ _ _ _ _ _ _ _ _ _ h2
        refine ⟨hsub1.trans (hsubL.trans (hsubC.trans (hsubRc.trans (hsubFp.trans hsub2)))),
          fun o ho => hob2 o (Array.mem_append.mpr (.inl (hobL o (hob1 o ho)))), fun V mf hcons => ?_⟩
        obtain ⟨hfp2, hrun2⟩ := hsem2 V mf hcons
        refine ⟨(hfpV V mf (hcons.mono hsub2)).1.trans hfp2, fun hobl cths Mm hth hmem => ?_⟩
        obtain ⟨cfg, hst, hmem', hrf1, hin1, hR1, hW1, hframe, hend⟩ :=
          hRunIv V mf (hcons.mono hsub2)
            (fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inl ho))))
            (fun o ho => hobl o (hob2 o (Array.mem_append.mpr (.inr ho)))) cths Mm hth hmem
        have hbar : ∀ i < ths.size, ∃ th', ∃ f, cfg.S i = ⟨.barrier line prio f th', 0, #[]⟩ ∧
            GThOK V sums[i]!.th th' := fun i hi => by
          have := hend i hi
          have he : sums[i]!.endAt = .barrier prio line pc := by
            rw [getElem!_pos sums i (by omega)]; exact pend_eq_barrier (Array.all_eq_true.mp hall i (by omega))
          rwa [he] at this
        let cths' : Nat → CTh := fun j => if hj : j < ths.size then Classical.choose (hbar j hj) else cths j
        have hc' : ∀ j (hj : j < ths.size), ∃ f,
            cfg.S j = ⟨.barrier line prio f (cths' j), 0, #[]⟩ ∧ GThOK V sums[j]!.th (cths' j) := fun j hj => by
          simp only [cths', hj, dite_true]; exact Classical.choose_spec (hbar j hj)
        obtain ⟨fin, hfin, hdone, hmemf⟩ := hrun2 hobl cths' cfg.m
          (fun j hj => by
            obtain ⟨-, -, hg⟩ := hc' j (by simp at hj; omega)
            rw [getElem!_pos sums j (by simp at hj; omega)] at hg; simpa using hg) hmem'
        rw [Array.size_map, hsz] at hfin hdone
        refine ⟨fin, .next cfg line hst (fun i hi => by obtain ⟨f, he, -⟩ := hc' i (List.mem_range.mp hi); rw [he]; exact ⟨_, rfl⟩)
          hrf1 hin1 (fun i hi a hr => hfp2.1 a (hR1 i hi a hr)) (fun i hi a hw => hfp2.2 a (hW1 i hi a hw)) ?_, hdone, hmemf⟩
        have : barFire (kernel (nxOf M c p L.cap) ths.size) cfg.S = fun j => ⟨nxOf M c p L.cap (cths' j), 0, #[]⟩ := by
          funext j; unfold barFire; split
          · rename_i hj; obtain ⟨f, he, -⟩ := hc' j (List.mem_range.mp hj); rw [he]; rfl
          · rename_i hj
            have hj' : ths.size ≤ j := by have : ¬ j < ths.size := fun h => hj (List.mem_range.mpr h); omega
            rw [hframe j hj']; simp [cths', show ¬ j < ths.size by omega]
        rw [this]; exact hfin
      · cases h2
    · cases h2

private theorem runEpochLoop_usedColl_mono {c : Code} {L : Launch} {init : Loc → DM Arg} :
    ∀ (f : Nat) (s0 s1 : Array TSum) (m0 m1 : Std.HashMap Loc Arg)
      (o0 o1 : Array (Arg × String)) (u0 u1 : Bool) (da db : Dag),
      (runEpochLoop c L init f s0 m0 o0 u0).run da = .ok ((s1, m1, o1, u1), db) →
      u0 = true → u1 = true
  | 0, _, _, _, _, _, _, _, _, _, _, h, _ => by simp only [runEpochLoop] at h; cases h
  | f + 1, _, _, _, _, _, _, _, _, _, _, h, hu0 => by
    simp only [runEpochLoop] at h
    split at h
    · obtain ⟨heq, -⟩ := DM.pure_ok h; simp only [Prod.mk.injEq] at heq; exact heq.2.2.2 ▸ hu0
    · split at h
      · obtain ⟨heq, -⟩ := DM.pure_ok h; simp only [Prod.mk.injEq] at heq; exact heq.2.2.2 ▸ hu0
      · obtain ⟨_, _, _, h⟩ := run_bind_ok h; obtain ⟨_, _, _, h⟩ := run_bind_ok h
        exact runEpochLoop_usedColl_mono f _ _ _ _ _ _ _ _ _ _ h rfl

/-- `runFromFlags` counts intervals and preserves `usedColl = true`. -/
theorem runFromFlags_iv_coll {c : Code} {L : Launch} {init : Loc → DM Arg} :
    ∀ (fuel iv : Nat) (ths : Array STh) (shared : Std.HashMap Loc Arg)
      (obls : Array (Arg × String)) (fp : Fp) (usedColl : Bool) (carried : Array TSum)
      (d : Dag) (res : GRes) (d' : Dag),
    (runFromFlags c L init fuel iv ths shared obls fp usedColl carried).run d = .ok (res, d') →
    iv < res.intervals ∧ (usedColl = true → res.usedColl = true)
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp only [runFromFlags] at h; cases h
  | fuel + 1, iv, ths, shared, obls, fp, usedColl, carried, d, res, d', h => by
    simp only [runFromFlags] at h
    obtain ⟨_, _, _, h2⟩ := run_bind_ok h
    obtain ⟨_, _, hloop, h2⟩ := run_bind_ok h2
    have huc := runEpochLoop_usedColl_mono _ _ _ _ _ _ _ _ _ _ _ hloop
    split at h2
    · obtain ⟨_, _, _, hp⟩ := run_bind_ok h2; obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      exact ⟨by dsimp; omega, huc⟩
    obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
    obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
    obtain ⟨_, _, _, h2⟩ := run_bind_ok h2
    split at h2
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h2; exact ⟨by dsimp; omega, huc⟩
    split at h2
    · split at h2
      · obtain ⟨hiv, huc2⟩ := runFromFlags_iv_coll fuel _ _ _ _ _ _ _ _ _ _ h2
        exact ⟨by omega, fun hu => huc2 (huc hu)⟩
      · cases h2
    · cases h2

private theorem runGroupFlags_eq_runGroup_of_one {c : Code} {L : Launch} {init : Loc → DM Arg}
    {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroupFlags c L init th0).run d = .ok (res, d')) (h1 : res.intervals = 1) :
    (runGroup c L init th0).run d = .ok (res, d') := by
  unfold runGroupFlags at h; unfold runGroup
  cases hmx : L.maxIntervals with
  | zero => rw [hmx] at h; simp only [runFromFlags] at h; cases h
  | succ fuel =>
    rw [hmx] at h
    simp only [runFromFlags, runFrom] at h ⊢
    obtain ⟨⟨sums0, sh0, ob0⟩, d0, h1i, h2⟩ := run_bind_ok h
    obtain ⟨⟨sums, sh1, ob1, uc1⟩, d1, hloop, h2⟩ := run_bind_ok h2
    simp only [StateT.run, bind, StateT.bind, Except.bind] at h1i hloop ⊢
    rw [h1i]; dsimp only; rw [hloop]; dsimp only
    split at h2
    · rename_i hany; simp only [hany, ↓reduceIte]; exact h2
    · rename_i hany; simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hcar0 : carrySums #[] sums = pure sums := rfl
      rw [hcar0, pure_bind] at h2
      obtain ⟨robs, d2, hrc, h2⟩ := run_bind_ok h2
      obtain ⟨fp1, dFp, hfp, h2⟩ := run_bind_ok h2
      simp only [StateT.run, bind, StateT.bind, Except.bind] at hrc hfp ⊢
      rw [hrc]; dsimp only; rw [hfp]; dsimp only
      split at h2
      · rename_i hall; simp only [hall, ↓reduceIte]; exact h2
      · rename_i hall; simp only [hall, Bool.false_eq_true, ↓reduceIte]
        split at h2
        · split at h2
          · have := (runFromFlags_iv_coll _ _ _ _ _ _ _ _ _ _ _ h2).1; omega
          · cases h2
        · cases h2

/-- **Threadgroups without barriers or collectives** (`runGroupFlags` version of `runGroup_blocks`). -/
theorem runGroupFlags_blocks {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
    {init : Loc → DM Arg} {tg : Loc → Bool} (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) (hinit : InitOK init tg m0)
    {th0 : Array STh} {d d' : Dag} {res : GRes}
    (h : (runGroupFlags c L init th0).run d = .ok (res, d'))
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
          (∀ j < sizes[g], ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) :=
  runGroup_blocks hc hcap hS hinit (runGroupFlags_eq_runGroup_of_one h h1) h1 hnc

end FlagsRun

end AIRLean.Prove
