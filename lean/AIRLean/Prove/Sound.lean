import AIRLean.Prove.Groups

/-!
# Prove mode is sound

`prove_sound`: if `proveCheck` answers `proved` (`symGoal c = .ok s` and `proveOKSym s proof`,
the check it makes before answering), then for every content `m0` of memory before the launch
that has the launch's fixed bytes and satisfies the spec's `require`s, and every sequence of
complete executions of the threadgroups in order (any schedule each: `Phases.PStep` of
`Group.kernel` with the interpreter's evaluator threads `GroupEval.next`, run until every thread
halts), every thread of every threadgroup returns, each threadgroup ends at the end of its
sequential run (whose accesses are in bounds), and the memory after the last one satisfies the
spec's `ensure`s.

The spec's meaning is its DAG (`Sym.specDag`, the spec elaborated on its own: `specPart`):
`Requires` and `Ensures` evaluate its conditions on the bytes before and after (`Dag.evalV`).

`proveOKSym` also checks `specTyped s`: the spec's DAG reads every node at most at its width and
each `ensure` is a node of width at least 1 (what `copySpec_val` needs: the smart constructors
keep a node's value at its own width).

The proof: under the node values `V` of the final DAG for the bytes before the launch (and any
after it), the goal holds (`goal_holds`), the `require`s hold (they are the spec DAG's values),
so the obligations and the copies of the `ensure`s hold. The obligations give the threadgroups'
sequential runs (`launch_runs`: `runGroup_sim` for one threadgroup, `runGroup_blocks` for
several without barriers, `groupsFrom_runs` for several with barriers), `phased_seq_det` makes every complete execution end where they end, and the final
bytes they describe make each copy of a spec node have its value (`copySpec_val`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-- The bytes the launch fixes (globals, buffers given by value) have their values. -/
def Ctx.Fixed (c : Ctx) (m0 : Loc → UInt8) : Prop :=
  ∀ l v, c.fixedByte l = some v → (m0 l).toNat = v

/-- The spec's `require`s hold on the bytes before the launch. -/
def Requires (s : Sym) (m0 : Loc → UInt8) : Prop :=
  ∀ a ∈ s.reqs, holds (s.specDag.evalV m0 (fun _ => 0)) a

/-- The spec's `ensure`s hold on the bytes before (`m0`) and after (`mf`) the launch. -/
def Ensures (s : Sym) (m0 mf : Loc → UInt8) : Prop :=
  ∀ a ∈ s.ens, holds (s.specDag.evalV m0 mf) a

/-- The spec's DAG is the spec elaborated on its own. -/
theorem symGoal_spec {c : Ctx} {s : Sym} (hs : symGoal c = .ok s) :
    (specPart c).run default = .ok ((s.reqs, s.nReq, s.ens), s.specDag) := (symGoal_parts hs).1

/-- The threadgroups' sequential runs, from the symbolic launch. -/
theorem launch_runs {c : Ctx} {res : GRes} {d d' : Dag} (M : Type) [Inhabited M]
    (h : (symLaunch c).run d = .ok (res, d')) {m0 : Loc → UInt8} (hfix : c.Fixed m0) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
      ∃ ms' : Nat → Loc → UInt8, ms' 0 = m0 ∧ MemOK V m0 c.isTg res.mem.get? (ms' c.groups.size) ∧
        ∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
          SeqRunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g) (ms' g)
            fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  obtain ⟨hcap, hS, hcase⟩ := symLaunch_parts h
  have hinit := initByte_ok hfix
  rcases hcase with ⟨th0, hth, hrg, hint⟩ | ⟨fps, hgs⟩
  rotate_left
  · -- threadgroups with barriers or threadgroup memory: one after another
    obtain ⟨hsub, -, hsem⟩ := groupsFrom_runs M hcap hS hinit _ _ _ _ _ _ _ _ hgs
    refine ⟨hsub, fun V mf hV hobl => ?_⟩
    obtain ⟨ms, hms, hmem, hgr⟩ := hsem V mf hV hobl m0 (fun l => by
      simp [Std.HashMap.get?_eq_getElem?])
    refine ⟨ms, hms, by simpa using hmem, fun g hg => ?_⟩
    obtain ⟨fin, h1, h2, h3⟩ := hgr g (Nat.zero_le _) (by omega)
    exact ⟨fin, h1, h2, h3⟩
  obtain ⟨hsz, hthok⟩ := symThreads_ok hth
  rw [pairs_length] at hsz
  by_cases hG : c.groups.size = 1
  · obtain ⟨hsub, hsim⟩ := runGroup_sim (M := M) (p := c.prog) (kfi := c.kfi) rfl hcap hS hinit hrg
    refine ⟨hsub, fun V mf hV hobl => ?_⟩
    obtain ⟨fin, hr, hdone, hmem⟩ := hsim V mf hV hobl c.thAt m0 (fun j hj => hthok V j hj)
      (memOK_init V m0 c.isTg)
    have hn : th0.size = groupSize c.groups[0]! := by
      rw [hsz, sum_one groupSize (by simpa using hG), getElem!_pos c.groups 0 (by omega)]
      rfl
    rw [hn] at hr hdone
    obtain ⟨fin', hr', h2, h1⟩ := seqRunIn_congr hr (c.start M 0) (fun i hi => by
      have hi : i < groupSize c.groups[0]! := by simpa [kernel] using hi
      have := thAt_eq c (g := 0) (j := i) (by omega)
        (by rwa [getElem!_pos c.groups 0 (by omega)] at hi)
      simp only [List.take_zero, List.sum_nil, Nat.zero_add] at this
      rw [this]; rfl)
    refine ⟨fun g => if g = 0 then m0 else fin.2, rfl, by simpa [hG] using hmem, fun g hg => ?_⟩
    have hg0 : g = 0 := by omega
    subst hg0
    refine ⟨fin', by simpa using h2, hr', fun j hj => ?_⟩
    rw [h1 j (by simpa [kernel] using hj)]
    exact hdone j hj
  · obtain ⟨hsub, hsim⟩ := runGroup_blocks (M := M) (p := c.prog) (kfi := c.kfi) rfl hcap hS hinit hrg
      (hint hG)
    refine ⟨hsub, fun V mf hV hobl => ?_⟩
    obtain ⟨ms', h0, hmem, hblk⟩ := hsim V mf hV hobl c.thAt m0 (fun j hj => hthok V j hj)
      (memOK_init V m0 c.isTg) (c.groups.toList.map groupSize) hsz.symm
    simp only [List.length_map, Array.length_toList] at hmem
    refine ⟨ms', h0, hmem, fun g hg => ?_⟩
    obtain ⟨fin, h2, hr, hdone⟩ := hblk g (by simpa using hg)
    have hn : (c.groups.toList.map groupSize)[g]'(by simpa using hg) = groupSize c.groups[g]! := by
      simp [getElem!_pos c.groups g hg]
    rw [hn] at hr hdone
    obtain ⟨fin', hr', h2', h1⟩ := seqRunIn_congr hr (c.start M g) (fun i hi => by
      have hi : i < groupSize c.groups[g]! := by simpa [kernel] using hi
      have := thAt_eq c (g := g) (j := i) hg (by rwa [getElem!_pos c.groups g hg] at hi)
      rw [this]; rfl)
    refine ⟨fin', by rw [h2', h2], hr', fun j hj => ?_⟩
    rw [h1 j (by simpa [kernel] using hj)]
    exact hdone j hj

/-- **Prove mode is sound.** -/
theorem prove_sound {c : Ctx} {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symGoal c = .ok s) (hok : proveOKSym s proof = true)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (ms : Nat → Loc → UInt8) (h0 : ms 0 = m0)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    (∀ g < c.groups.size,
      (∃ fin, SeqRunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g)
        (ms g) fin) ∧
      ∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
        (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms (g + 1)) ∧
    Ensures s m0 (ms c.groups.size) := by
  simp only [proveOKSym, Bool.and_eq_true] at hok
  obtain ⟨hok, hty⟩ := hok
  obtain ⟨-, d2, map, d3, hl, hcp, hs3, hgoal⟩ := symGoal_parts hs
  have hwf := proveOKSym_wfB hok
  simp only [specTyped, Bool.and_eq_true, Array.all_eq_true'] at hty
  obtain ⟨htyD, htyE⟩ := hty
  -- the node values: the bytes before the launch, and any bytes after it
  let V := s.dag.evalV m0 (fun _ => 0)
  have hV : s.dag.Cons V m0 (fun _ => 0) := evalV_cons hwf
  -- the spec's DAG with the bytes after the launch
  let G := c.groups.size
  let E := s.specDag.evalV m0 (ms G)
  obtain ⟨hsub2, hruns⟩ := launch_runs M hl hfix
  have hinit := initByte_ok hfix
  have hFs : ∀ l d r d', (finalByte c s.res l).run d = .ok (r, d') → d.Sub d' ∧
      (MemOK V m0 c.isTg s.res.mem.get? (ms G) → d'.Sub s.dag →
        (r.val V 8).toNat = (ms G l).toNat) := by
    intro l d r d' h
    unfold finalByte at h
    split at h
    · rename_i a ha
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨Dag.Sub.refl _, fun hmem _ => ?_⟩
      have := hmem l
      rw [ha] at this
      exact this.symm
    · rename_i ha
      obtain ⟨hs', htg, hval⟩ := hinit l d r d' h
      refine ⟨hs', fun hmem hsub => ?_⟩
      have := hmem l
      rw [ha] at this
      rw [hval V (fun _ => 0) (hV.mono hsub), this htg]
  obtain ⟨hsub23, hcopy⟩ := copySpec_val (Dfin := s.dag) (E := E) (V := V) (m0 := m0)
    (mfV := fun _ => 0) hFs hcp
  have hspec : s.specDag.Sub s.dag := hsub2.trans (hsub23.trans hs3)
  have hswf := wfB_sub hspec hwf
  -- the goal, and the spec's `require`s under `V`
  have hreqV : ∀ x ∈ s.reqs.toList, holds V x := by
    intro x hx
    have := hreq x (by simpa using hx)
    cases x with
    | imm v => exact this
    | node i =>
      by_cases hi : i < s.specDag.nodes.size
      · simp only [holds, Arg.val] at this ⊢
        rw [show V i = s.specDag.evalV m0 (fun _ => 0) i from evalV_sub hspec hwf hi]
        exact this
      · simp only [holds, Arg.val] at this
        rw [evalV_past (Nat.le_of_not_lt hi)] at this
        simp at this
  obtain ⟨hobl, hens⟩ := (hgoal V m0 (fun _ => 0) hV).mp (goal_holds hok hV) hreqV
  obtain ⟨ms', h0', hmem, hgr⟩ := hruns V (fun _ => 0) (hV.mono (hsub23.trans hs3))
    (fun o ho => hobl o (by simpa using ho))
  -- every complete execution of a threadgroup ends where its sequential run ends
  have hms : ∀ g ≤ G, ms g = ms' g := by
    intro g
    induction g with
    | zero => intro _; rw [h0, h0']
    | succ g ih =>
      intro hg
      obtain ⟨fin, hf2, hsr, hdone⟩ := hgr g (by omega)
      obtain ⟨d, hd, hh, hd2⟩ := hrun g (by omega)
      rw [ih (by omega)] at hd
      rw [← hd2, (group_end hsr hdone hd hh).2, hf2]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨fin, hf2, hsr, hdone⟩ := hgr g hg
    rw [hms g (by omega)]
    refine ⟨⟨fin, hsr⟩, fun d hd hh => ?_⟩
    obtain ⟨h1, h2⟩ := group_end hsr hdone hd hh
    exact ⟨h1, by rw [h2, hf2, hms (g + 1) hg]⟩
  · -- the `ensure`s: their copies hold under `V`, and each copy has its node's value
    have hP : MemOK V m0 c.isTg s.res.mem.get? (ms G) := by rw [hms G (Nat.le_refl _)]; exact hmem
    have hvar : ∀ k (hk : k < s.specDag.nodes.size), s.specDag.nodes[k].op = .var →
        s.specDag.outputs.get? k = none → s.specDag.opq.get? k = none → V k = E k := by
      intro k hk hv ho hq
      show s.dag.evalV m0 (fun _ => 0) k = s.specDag.evalV m0 (ms G) k
      rw [evalV_sub hspec hwf hk]
      exact evalV_var _ _ hk hv ho hq
    obtain ⟨-, hgood⟩ := hcopy ⟨evalV_cons hswf, hswf, htyD, hV, hvar⟩ hP hs3
    intro e he
    have hv := hens e (by simpa using he)
    have ht := htyE e he
    cases e with
    | imm v => exact hv
    | node k =>
      simp only [Dag.rdOK] at ht
      split at ht
      · rename_i n hn
        obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
        have := hgood k hk hk 1 (by simpa using ht)
        unfold holds at hv ⊢
        rw [← this]
        exact hv
      · cases ht

end AIRLean.Prove
