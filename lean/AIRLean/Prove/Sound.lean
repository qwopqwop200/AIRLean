import AIRLean.Prove.CrossRace
import AIRLean.Prove.SweepDisjoint

/-!
# Prove mode is sound

* `prove_sound`: if `proveCheck` answers `proved` (`symGoal c = .ok s` and `proveOKSym s proof`),
  then for every content `m0` of memory before the launch that has the launch's fixed bytes and
  satisfies the spec's `require`s, and every sequence of complete executions of the threadgroups
  in order (any schedule each: `Phases.PStep` of `Group.kernel` with the interpreter's evaluator
  threads `GroupEval.next`, run until every thread halts), every thread of every threadgroup
  returns, each threadgroup ends at the end of its phased run (whose accesses are in bounds), and
  the memory after the last one satisfies the spec's `ensure`s.
* `prove_sound_sliced`: the same guarantee when `proveCheck` certifies each obligation and each
  `ensure` independently (`proveOKSliced s proofs`) via parallel per-goal CaDiCaL slicing.
* `prove_sound_order_indep`: **inter-threadgroup order independence** — for ANY permutation `order`
  of the threadgroups (`OrderExec`), every thread returns, the final device memory is identical to
  the canonical index-order run, and `Ensures s m0 mf` holds.
* `prove_sound_grid`: **grid-level concurrent schedule independence** — for ANY concurrent
  interleaved execution of all threadgroups sharing device memory (`Grid.GStep (c.gridOf M)`,
  proved via `Grid.grid_seq_det`, `Grid.tg_det`, and `crossRaceCheck_disjoint`), every thread
  returns, the final device memory equals the canonical run, and `Ensures s m0 mf` holds.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases AIRLean.Grid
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

/-- `Ensures` depends only on device bytes when every output node of `s.specDag` is non-tg. -/
theorem ensures_of_dev_eq {c : Ctx} {s : Sym} {m0 mf1 mf2 : Loc → UInt8}
    (hout : ∀ k l, s.specDag.outputs.get? k = some l → c.isTg l = false)
    (hdev : ∀ l, c.isTg l = false → mf2 l = mf1 l)
    (h : Ensures s m0 mf1) : Ensures s m0 mf2 := by
  have harr : s.specDag.evalArr m0 mf2 = s.specDag.evalArr m0 mf1 := by
    unfold Dag.evalArr Dag.valAt Dag.valN
    refine ProofUtil.list_foldl_range_congr _ #[] fun k _ vals => ?_
    congr 1
    cases (s.specDag.nodes[k]!).op <;> try rfl
    cases s.specDag.inputs.get? k with
    | some _ => rfl
    | none =>
      cases ho : s.specDag.outputs.get? k with
      | none => cases s.specDag.opq.get? k <;> rfl
      | some l => dsimp only; rw [hdev l (hout k l ho)]
  intro a ha
  have h1 := h a ha
  cases a with
  | imm v => exact h1
  | node k => simp only [holds, Arg.val, Dag.evalV] at h1 ⊢; rw [harr]; exact h1

/-- The spec's DAG is the spec elaborated on its own. -/
theorem symGoal_spec {c : Ctx} {s : Sym} (hs : symGoal c = .ok s) :
    (specPart c).run default = .ok ((s.reqs, s.nReq, s.ens), s.specDag) := (symGoal_parts hs).1

/-- **Threadgroups one after another** (`Ctx.groupsFromFlags`, enforcing barrier `mem_flags`). -/
theorem groupsFromFlags_runs_fp (M : Type) [Inhabited M] {c : Ctx} (hcap : 0 < c.cap)
    (hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) {m0 : Loc → UInt8}
    (hinit : InitOK c.initByte c.isTg m0) :
    ∀ (n g : Nat) (r : GRes) (fps : Array Fp) (d : Dag) (res : GRes) (fps' : Array Fp) (d' : Dag),
    (c.groupsFromFlags { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } n g r fps).run d = .ok ((res, fps'), d') →
    d.Sub d' ∧ (∀ o ∈ r.obls, o ∈ res.obls) ∧ fps'.size = fps.size + n ∧
    (∀ i, i < fps.size → fps'[i]! = fps[i]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ Mm, MemOK V m0 c.isTg r.mem.get? Mm →
    ∃ ms : Nat → Loc → UInt8, ms g = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms (g + n)) ∧
      (∀ k, g ≤ k → k < g + n → ∃ fin, fin.2 = ms (k + 1) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap })
          (FpR V fps'[fps.size + (k - g)]!) (FpW V fps'[fps.size + (k - g)]!)
          (c.kernelOf M k) (c.start M k) (ms k) fin ∧
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
      (∀ k, g ≤ k → k < g + n → ∀ tm : Loc → UInt8,
        ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (k + 1) a) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap })
          (FpR V fps'[fps.size + (k - g)]!) (FpW V fps'[fps.size + (k - g)]!)
          (c.kernelOf M k) (c.start M k) (fun l => if c.isTg l then tm l else ms k l) fin ∧
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) :=
  let L : Launch := { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll }
  groupsFromGen_runs_fp M (step := fun ths shared obls => runFromFlags c.code L c.initByte L.maxIntervals 0 ths shared obls {} false #[])
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun ths shared obls d res d' h => by
    obtain ⟨hsub, hob, hsem⟩ := runFromFlags_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit
      _ _ ths shared obls {} false #[] d res d' h
    exact ⟨hsub, hob, fun V mf hV => (hsem V mf hV).2⟩

/-- **Soundness of `Ctx.crossRaceCheckSweep`**: either the O(N log N) `SweepDisjoint.allDisjointSweep`
fast-path proves all per-TG concrete device byte spans pairwise disjoint (via
`SweepDisjoint.allDisjointSweep_sound`), or the fallback `c.crossRaceCheck fps` proves pairwise
device-footprint disjointness (`crossRaceCheck_disjoint`). -/
theorem crossRaceCheckSweep_disjoint {m0 : Loc → UInt8} {c : Ctx} {fps : Array Fp} {d d' : Dag}
    {robs : Array (Arg × String)} (h : (c.crossRaceCheckSweep fps).run d = .ok (robs, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ robs, holds V o.1) →
      ∀ g h', g < fps.size → h' < fps.size → g ≠ h' → ∀ l, c.isTg l = false →
        FpW V fps[g]! l → ¬ FpR V fps[h']! l ∧ ¬ FpW V fps[h']! l := by
  unfold Ctx.crossRaceCheckSweep at h
  split at h
  · rename_i hfast
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp only [Bool.and_eq_true] at hfast; obtain ⟨hnoReg, hsweep⟩ := hfast
    refine ⟨Dag.Sub.refl _, fun V mf _ _ g h' hg hh hne l hntg ⟨hw_g, _⟩ => ?_⟩
    have mem_span : ∀ (owner : Nat) (ho : owner < fps.size) (isW : Bool),
        (l ∈ if isW then fps[owner]!.writes else fps[owner]!.reads) →
        ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner, isWrite := isW } :
          SweepDisjoint.SpanItem) ∈ crossRaceSpans c fps := by
      intro owner ho isW hmem
      unfold crossRaceSpans fpDevSpans
      rw [List.mem_flatMap]; refine ⟨owner, List.mem_range.mpr ho, ?_⟩
      cases isW
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr hmem, by simp [hntg]⟩, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr hmem, by simp [hntg]⟩, rfl⟩)
    have hmemW := mem_span g hg true hw_g
    have contra : ∀ (isW : Bool), (l ∈ if isW then fps[h']!.writes else fps[h']!.reads) → False := fun isW hm => by
      have hdisj := SweepDisjoint.allDisjointSweep_sound hsweep _ hmemW _ (mem_span h' hh isW hm) rfl hne (Or.inl rfl)
      dsimp only at hdisj; omega
    refine ⟨fun hr_h => ?_, fun ⟨hw_h, _⟩ => contra true hw_h⟩
    rcases hr_h with ⟨hrd, _⟩ | hreg
    · exact contra false hrd
    · have hall := Array.all_eq_true.mp hnoReg h' hh
      rw [getElem!_pos fps h' hh] at hreg; simp only [Fp.hasDevRegions, Bool.not_eq_true'] at hall
      obtain ⟨idx, hidx, hget⟩ := Array.mem_iff_getElem.mp hreg
      have : (fps[h'].regions.any fun (_, al) => !c.setup.tgAllocs.contains al) = true :=
        Array.any_eq_true.mpr ⟨idx, hidx, by rw [hget]; simpa [Ctx.isTg] using hntg⟩
      rw [hall] at this; cases this
  · exact crossRaceCheck_disjoint (m0 := m0) h

/-- Shared single-TG relabeling helper for `launch_runs_fp` (`Sound`) and `launchWith_runs_fp`
(`EquivSound`). -/
theorem launchSingle_relabel_fp (M : Type) [Inhabited M] {c : Ctx} {th0 : Array STh} {res : GRes}
    {V : Nat → PBV} {m0 : Loc → UInt8}
    (hG : c.groups.size = 1) (hth : c.symThreads = .ok th0)
    (hrun : ∀ (cths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V th0[j] (cths j)) →
      MemOK V m0 c.isTg (fun _ => none) Mm →
      ∃ fin, RunFp (InB { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll })
          (FpR V res.fp) (FpW V res.fp) (kernel (nxOf M c.code c.prog c.cap) th0.size)
          (fun j => ⟨nxOf M c.code c.prog c.cap (cths j), 0, #[]⟩) Mm fin ∧
        (∀ j < th0.size, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
        MemOK V m0 c.isTg res.mem.get? fin.2)
    (m : Loc → UInt8) (hm : ∀ l, c.isTg l = false → m l = m0 l) :
    ∃ fin', MemOK V m0 c.isTg res.mem.get? fin'.2 ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (FpR V res.fp) (FpW V res.fp)
        (c.kernelOf M 0) (c.start M 0) m fin' ∧
      ∀ j < groupSize c.groups[0]!, ∃ th', fin'.1 j = ⟨.done th', 0, #[]⟩ := by
  obtain ⟨hsz, hthok⟩ := symThreads_ok hth; rw [pairs_length] at hsz
  have hn : th0.size = groupSize c.groups[0]! := by
    rw [hsz, sum_one groupSize (by simpa using hG), getElem!_pos c.groups 0 (by omega)]; rfl
  have hInB : InB { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } =
      InB { sizes := c.sizes, cap := c.cap } := funext fun _ => rfl
  obtain ⟨fin, hr, hdone, hmem⟩ := hrun c.thAt m (fun j hj => hthok V j hj) (fun l => hm l)
  rw [hn, hInB] at hr; rw [hn] at hdone
  obtain ⟨fin', h2', hr', hdone'⟩ := thAt_relabel_fp M (g := 0) (by omega) (by simpa using hr) hdone
  exact ⟨fin', h2' ▸ hmem, hr', hdone'⟩

/-- Shared multi-TG barrier-free block relabeling helper for `launch_runs_fp` (`Sound`) and
`launchWith_runs_fp` (`EquivSound`). -/
theorem launchBlocks_relabel_fp (M : Type) [Inhabited M] {c : Ctx} {th0 : Array STh} {res : GRes}
    {V : Nat → PBV} {m0 : Loc → UInt8}
    (hth : c.symThreads = .ok th0)
    (hsim : ∀ (ths : Nat → CTh) (Mm : Loc → UInt8), (∀ j (hj : j < th0.size), GThOK V th0[j] (ths j)) →
      MemOK V m0 c.isTg (fun _ => none) Mm →
      ∀ sizes : List Nat, sizes.sum = th0.size →
      ∃ (ms : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
        ms 0 = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms sizes.length) ∧
        (∀ g h, g < sizes.length → h < sizes.length → g ≠ h → ∀ a, Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
        ∀ g (hg : g < sizes.length), ∃ fin, fin.2 = ms (g + 1) ∧
          RunFp (InB { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll }) (Rg g) (Wg g)
            (kernel (nxOf M c.code c.prog c.cap) sizes[g])
            (fun j => ⟨nxOf M c.code c.prog c.cap (ths ((sizes.take g).sum + j)), 0, #[]⟩) (ms g) fin ∧
          (∀ j < sizes[g], ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)) :
    ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
      ms' 0 = m0 ∧ MemOK V m0 c.isTg res.mem.get? (ms' c.groups.size) ∧
      (∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a, Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
      ∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
          (c.kernelOf M g) (c.start M g) (ms' g) fin ∧
        ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  obtain ⟨hsz, hthok⟩ := symThreads_ok hth; rw [pairs_length] at hsz
  obtain ⟨ms', Rg, Wg, h0, hmem, hdisj, hblk⟩ := hsim c.thAt m0
    (fun j hj => hthok V j hj) (memOK_init V m0 c.isTg) (c.groups.toList.map groupSize) hsz.symm
  simp only [List.length_map, Array.length_toList] at hmem hdisj
  refine ⟨ms', Rg, Wg, h0, hmem, hdisj, fun g hg => ?_⟩
  obtain ⟨fin, h2, hr, hdone⟩ := hblk g (by simpa using hg)
  have hn : (c.groups.toList.map groupSize)[g]'(by simpa using hg) = groupSize c.groups[g]! := by
    simp [getElem!_pos c.groups g hg]
  rw [hn] at hr hdone
  obtain ⟨fin', h2', hr', hdone'⟩ := thAt_relabel_fp M hg hr hdone
  exact ⟨fin', h2'.trans h2, hr', hdone'⟩

/-- Framing `RunFp` over a location predicate `P` containing `B` (exact preservation outside `P`). -/
theorem runFp_pred_frame_exact {σ T C R' : Type} {B R W P : Loc → Prop}
    {K : Kernel σ Loc UInt8 Nat T C R' Nat} {S0 : Nat → σ} {m1 m2 : Loc → UInt8}
    {fin1 : Epoch.Config σ Loc UInt8 Nat} (h : RunFp B R W K S0 m1 fin1)
    (hBP : ∀ a, B a → P a) (hag : ∀ a, P a → m2 a = m1 a) :
    ∃ m2', RunFp B R W K S0 m2 (fin1.1, m2') ∧
      (∀ a, P a → m2' a = fin1.2 a) ∧ (∀ a, ¬ P a → m2' a = m2 a) := by
  obtain ⟨m2', hr, hp, hnp⟩ := runFp_frame_gen h (fun a hb _ => hBP a hb) (fun a hb _ => hBP a hb) hag
  exact ⟨m2', hr, hp, fun a hn => (hnp a hn).1⟩

/-- Sequential threadgroup framing and determinacy induction over a predicate `P` containing `InB`,
shared by `prove_sound_of_core` (`P := fun _ => True`) and `EquivSound` (`P := (·.alloc < base)`). -/
theorem launch_frame_det {c : Ctx} {M : Type} [Inhabited M] {P : Loc → Prop}
    {ms ms' : Nat → Loc → UInt8} {Rg Wg : Nat → Loc → Prop}
    (hBP : ∀ a, InB { sizes := c.sizes, cap := c.cap } a → P a)
    (h0eq : ∀ a, P a → ms 0 a = ms' 0 a)
    (hgr : ∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g) (ms' g) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    ∀ g ≤ c.groups.size,
      (∀ a, P a → ms g a = ms' g a) ∧
      (g < c.groups.size →
        (∃ fin, RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g) (ms g) fin) ∧
        ∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
          (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
          (∀ j < groupSize c.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms (g + 1)) := by
  have hstep : ∀ g ≤ c.groups.size, ∀ a, P a → ms g a = ms' g a := by
    intro g; induction g with
    | zero => intro _; exact h0eq
    | succ g ih =>
      intro _ a ha
      obtain ⟨fin, hf2, hsr, hdone⟩ := hgr g (by omega)
      obtain ⟨m2', hsr', hm2', _⟩ := runFp_pred_frame_exact hsr hBP (ih (by omega))
      obtain ⟨d, hd, hh, hd2⟩ := hrun g (by omega)
      rw [← hd2, (group_end hsr'.toRunIn hdone hd hh).2]
      exact (hm2' a ha).trans (congrFun hf2 a)
  intro g hg
  refine ⟨hstep g hg, fun hglt => ?_⟩
  obtain ⟨fin, _, hsr, hdone⟩ := hgr g hglt
  obtain ⟨m2', hsr', _, _⟩ := runFp_pred_frame_exact hsr hBP (hstep g hg)
  obtain ⟨d0, hd0, hh0, hd02⟩ := hrun g hglt
  have hend0 := group_end hsr'.toRunIn hdone hd0 hh0
  refine ⟨⟨(fin.1, m2'), hsr'.toRunIn⟩, fun d hd hh => ?_⟩
  obtain ⟨ha, hb⟩ := group_end hsr'.toRunIn hdone hd hh
  exact ⟨ha, by rw [hb, ← hend0.2, hd02]⟩

/-- The threadgroups' phased runs with pairwise disjoint device footprints and arbitrary initial
threadgroup memory, from the symbolic launch. -/
theorem launch_runs_fp {c : Ctx} {res : GRes} {d d' : Dag} (M : Type) [Inhabited M]
    (h : (symLaunch c).run d = .ok (res, d')) {m0 : Loc → UInt8} (hfix : c.Fixed m0) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
      ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
        ms' 0 = m0 ∧ MemOK V m0 c.isTg res.mem.get? (ms' c.groups.size) ∧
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
  obtain ⟨hcap, hS, hcase⟩ := symLaunch_parts h
  have hinit := initByte_ok hfix
  rcases hcase with ⟨th0, hth, hrg, hint, hnotg⟩ | ⟨r1, d1, fps, robs, hgs, hcr, rfl⟩
  rotate_left
  · obtain ⟨hsub, -, hfsz, -, hsem⟩ := groupsFromFlags_runs_fp M hcap hS hinit _ _ _ _ _ _ _ _ hgs
    obtain ⟨hsubCr, hdisjCr⟩ := crossRaceCheckSweep_disjoint (m0 := m0) hcr
    simp only [Array.size_empty, Nat.zero_add] at hfsz
    refine ⟨hsub.trans hsubCr, fun V mf hV hobl => ?_⟩
    obtain ⟨ms, hms, hmem, hgr, hgrTm⟩ := hsem V mf (hV.mono hsubCr)
      (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) m0 (fun _ => by simp [Std.HashMap.get?_eq_getElem?])
    have hdisj := hdisjCr V mf hV (fun o ho => hobl o (Array.mem_append.mpr (.inr ho)))
    refine ⟨ms, fun g => FpR V fps[g]!, fun g => FpW V fps[g]!, hms, by simpa using hmem,
      fun g h hg hh hne a hnt hw => hdisj g h (by omega) (by omega) hne a hnt hw,
      fun g hg => by simpa using hgr g (Nat.zero_le _) (by omega),
      fun g hg tm => by simpa using hgrTm g (Nat.zero_le _) (by omega) tm⟩
  · by_cases hG : c.groups.size = 1
    · obtain ⟨hsub, -, hsem⟩ := runFromFlags_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit
        _ _ _ _ _ _ _ _ _ _ _ hrg
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      have hrun_m := launchSingle_relabel_fp M hG hth (fun cths Mm h1 h2 =>
        (hsem V mf hV).2 hobl cths Mm h1 (fun l => by simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]; exact h2 l))
      obtain ⟨fin0', hmem0, hr0', hdone0'⟩ := hrun_m m0 (fun _ _ => rfl)
      refine ⟨fun g => if g = 0 then m0 else fin0'.2, fun _ => FpR V res.fp, fun _ => FpW V res.fp,
        rfl, by simpa [hG] using hmem0, fun g h hg hh hne => by omega,
        fun g hg => by
          have hg0 : g = 0 := by omega
          subst hg0
          exact ⟨fin0', by simp, hr0', hdone0'⟩,
        fun g hg tm => by
          have hg0 : g = 0 := by omega
          subst hg0
          obtain ⟨fin', hmem', hr', hdone'⟩ := hrun_m (fun l => if c.isTg l then tm l else m0 l) (fun l hnt => by simp [hnt])
          exact ⟨fin', fun a hnt => by simp; exact memOK_dev_eq hmem' hmem0 hnt, hr', hdone'⟩⟩
    · obtain ⟨hsub, hsim⟩ := runGroupFlags_blocks (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit hrg
        (hint hG).1 (hint hG).2
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      obtain ⟨ms', Rg, Wg, h0, hmem, hdisj, hgr_all⟩ := launchBlocks_relabel_fp M hth (hsim V mf hV hobl)
      refine ⟨ms', Rg, Wg, h0, hmem, fun g h hg hh hne a _ hw => hdisj g h hg hh hne a hw, hgr_all,
        fun g hg tm => ?_⟩
      have hemp : c.setup.tgAllocs = #[] :=
        Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp (hnotg (by omega)))
      have hmeq : (fun l => if c.isTg l then tm l else ms' g l) = ms' g :=
        funext fun l => by simp [Ctx.isTg, hemp]
      obtain ⟨fin', h2', hr', hdone'⟩ := hgr_all g hg
      exact ⟨fin', fun a _ => congrFun h2' a, hmeq.symm ▸ hr', hdone'⟩

/-- Shared soundness core: given `symGoal`, `wfB`, `specTyped`, and validity of obligations +
copied `ensure`s under `Requires`, constructs the canonical runs `ms'` with pairwise disjoint
device footprints and proves `Ensures s m0 (ms' c.groups.size)`. -/
theorem prove_sound_core {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s) (hwf : s.dag.wfB = true) (hty : specTyped s = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e))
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
  obtain ⟨-, hout, d2, map, d3, hl, hcp, hs3, -, -⟩ := symGoal_parts hs
  simp only [specTyped, Bool.and_eq_true, Array.all_eq_true'] at hty
  obtain ⟨htyD, htyE⟩ := hty
  let V := s.dag.evalV m0 (fun _ => 0)
  have hV : s.dag.Cons V m0 (fun _ => 0) := evalV_cons hwf
  let G := c.groups.size
  obtain ⟨hsub2, hruns⟩ := launch_runs_fp M hl hfix
  have hinit := initByte_ok hfix
  have hFs : ∀ (mFin : Loc → UInt8) l d r d', (finalByte c s.res l).run d = .ok (r, d') → d.Sub d' ∧
      (MemOK V m0 c.isTg s.res.mem.get? mFin → d'.Sub s.dag →
        (r.val V 8).toNat = (mFin l).toNat) := fun mFin l d r d' h =>
    let ⟨hs, hv⟩ := finalByte_val_of_get? hinit h
    ⟨hs, fun hmem hsub => (hv V (fun _ => 0) (hV.mono hsub) mFin hmem).2⟩
  have hsub23 : d2.Sub d3 :=
    (copySpec_val (Dfin := s.dag) (E := s.specDag.evalV m0 (fun _ => 0)) (V := V) (m0 := m0)
      (mfV := fun _ => 0) (hFs (fun _ => 0)) hcp).1
  have hspec : s.specDag.Sub s.dag := hsub2.trans (hsub23.trans hs3)
  have hswf := wfB_sub hspec hwf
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
  obtain ⟨hobl, hens⟩ := hvalid V m0 (fun _ => 0) hV hreqV d2 map d3 hl hcp hs3
  obtain ⟨ms', Rg, Wg, h0', hmem, hdisj, hgr, hgrTm⟩ := hruns V (fun _ => 0)
    (hV.mono (hsub23.trans hs3)) (fun o ho => hobl o (by simpa using ho))
  let E := s.specDag.evalV m0 (ms' G)
  obtain ⟨-, hcopy⟩ := copySpec_val (Dfin := s.dag) (E := E) (V := V) (m0 := m0)
    (mfV := fun _ => 0) (hFs (ms' G)) hcp
  have hvar : ∀ k (hk : k < s.specDag.nodes.size), s.specDag.nodes[k].op = .var →
      s.specDag.outputs.get? k = none → s.specDag.opq.get? k = none → V k = E k := by
    intro k hk hv ho hq
    show s.dag.evalV m0 (fun _ => 0) k = s.specDag.evalV m0 (ms' G) k
    rw [evalV_sub hspec hwf hk]
    exact evalV_var _ _ hk hv ho hq
  obtain ⟨-, hgood⟩ := hcopy ⟨evalV_cons hswf, hswf, htyD, hV, hvar⟩ hmem hs3
  have hens_ms : Ensures s m0 (ms' G) := by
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
  exact ⟨ms', Rg, Wg, h0', hens_ms, hout, hdisj, hgr, hgrTm⟩

private abbrev ValidObls (c : Ctx) (s : Sym) : Prop :=
  ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
    ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
      (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
      (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e)

private theorem valid_of_symGoal {c : Ctx} {s : Sym} (hs : symGoal c = .ok s)
    (h : ∀ V m0 mf, s.dag.Cons V m0 mf →
      holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!) : ValidObls c s := by
  intro V m0 mf hV hreq d2 map d3 hl hcp _
  obtain ⟨-, -, d2', map', d3', hl', hcp', _, hgoal, hslices⟩ := symGoal_parts hs
  rw [hl] at hl'; cases hl'; rw [hcp] at hcp'; cases hcp'
  rcases h V m0 mf hV with hg | hsl
  · exact (hgoal V m0 mf hV).mp hg hreq
  · exact (hslices V m0 mf hV).mp hsl hreq

theorem proveOKSym_valid {c : Ctx} {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symGoal c = .ok s) (hok : proveOKSym s proof = true) :
    s.dag.wfB = true ∧ specTyped s = true ∧
    ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e) := by
  simp only [proveOKSym, Bool.and_eq_true] at hok
  exact ⟨proveOKSym_wfB hok.1, hok.2, valid_of_symGoal hs fun _ _ _ hV => .inl (goal_holds hok.1 hV)⟩

theorem proveOKSliced_valid {c : Ctx} {s : Sym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symGoal c = .ok s) (hok : proveOKSliced s proofs = true) :
    s.dag.wfB = true ∧ specTyped s = true ∧
    ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e) := by
  simp only [proveOKSliced, Bool.and_eq_true] at hok
  exact ⟨proveOKSliced_wfB hok.1, hok.2, valid_of_symGoal hs fun _ _ _ hV => .inr (sliced_goals_hold hok.1 hV)⟩

/-- Dispatch either a monolithic or sliced proof certificate into `prove_sound_core`. -/
theorem prove_sound_core_any {c : Ctx} {s : Sym}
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

private theorem prove_sound_of_core {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s) (hwf : s.dag.wfB = true) (hty : specTyped s = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (ms : Nat → Loc → UInt8) (h0 : ms 0 = m0)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    (∀ g < c.groups.size,
      (∃ fin, RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g)
        (ms g) fin) ∧
      ∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
        (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms (g + 1)) ∧
    Ensures s m0 (ms c.groups.size) := by
  obtain ⟨ms', _, _, h0', hens', -, -, hgr, -⟩ :=
    prove_sound_core hs hwf hty hvalid M m0 hfix hreq
  have hdet := launch_frame_det (P := fun _ => True) (fun _ _ => trivial)
    (fun a _ => by rw [h0, h0']) hgr hrun
  exact ⟨fun g hg => (hdet g (Nat.le_of_lt hg)).2 hg,
    by rw [funext fun a => (hdet c.groups.size (Nat.le_refl _)).1 a trivial]; exact hens'⟩

/-- **Prove mode is sound (monolithic LRAT certificate).** -/
theorem prove_sound {c : Ctx} {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symGoal c = .ok s) (hok : proveOKSym s proof = true)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (ms : Nat → Loc → UInt8) (h0 : ms 0 = m0)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    (∀ g < c.groups.size,
      (∃ fin, RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g)
        (ms g) fin) ∧
      ∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
        (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms (g + 1)) ∧
    Ensures s m0 (ms c.groups.size) := by
  obtain ⟨hwf, hty, hv⟩ := proveOKSym_valid hs hok
  exact prove_sound_of_core hs hwf hty hv M m0 hfix hreq ms h0 hrun

/-- **Prove mode is sound (parallel per-goal sliced LRAT certificates).** -/
theorem prove_sound_sliced {c : Ctx} {s : Sym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symGoal c = .ok s) (hok : proveOKSliced s proofs = true)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (ms : Nat → Loc → UInt8) (h0 : ms 0 = m0)
    (hrun : ∀ g < c.groups.size, ∃ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d ∧
      (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms (g + 1)) :
    (∀ g < c.groups.size,
      (∃ fin, RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g)
        (ms g) fin) ∧
      ∀ d, Star (PStep (c.kernelOf M g)) (c.start M g, ms g) d →
        (∀ j ∈ (c.kernelOf M g).ids, (c.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms (g + 1)) ∧
    Ensures s m0 (ms c.groups.size) := by
  obtain ⟨hwf, hty, hv⟩ := proveOKSliced_valid hs hok
  exact prove_sound_of_core hs hwf hty hv M m0 hfix hreq ms h0 hrun

/-- **Inter-threadgroup order independence**: for any permutation `order` of `0 ..< c.groups.size`,
any sequential execution of the threadgroups in `order` (each under any per-threadgroup
`Phases.PStep` schedule and any initial threadgroup memory) satisfies `Ensures s m0 mf` and
produces the exact same final device memory as any other order. -/
theorem prove_sound_order_indep {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    {order1 order2 : List Nat}
    (hnd1 : order1.Nodup) (hmem1 : ∀ g, g ∈ order1 ↔ g < c.groups.size)
    (hnd2 : order2.Nodup) (hmem2 : ∀ g, g ∈ order2 ↔ g < c.groups.size)
    {mf1 mf2 : Loc → UInt8}
    (hex1 : OrderExec c M order1 m0 mf1) (hex2 : OrderExec c M order2 m0 mf2) :
    (∀ a, c.isTg a = false → mf1 a = mf2 a) ∧ Ensures s m0 mf1 ∧ Ensures s m0 mf2 := by
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
    prove_sound_core_any hs hok M m0 hfix hreq
  have hdev1 := order_exec_det M h0' hdisj hgrTm hnd1 hmem1 hex1
  have hdev2 := order_exec_det M h0' hdisj hgrTm hnd2 hmem2 hex2
  exact ⟨fun a ht => (hdev1 a ht).trans (hdev2 a ht).symm,
    ensures_of_dev_eq hout hdev1 hens', ensures_of_dev_eq hout hdev2 hens'⟩

/-- **Grid-level concurrent schedule independence**: for any complete concurrent interleaved
execution `Star (Grid.GStep (c.gridOf M))` of all non-empty threadgroups sharing device memory
(with arbitrary per-threadgroup initial threadgroup memories `tm0`), every thread returns and the
final device memory satisfies `Ensures s m0`. -/
theorem prove_sound_grid {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!)
    (tm0 : Nat → TgLoc c.isTg → UInt8)
    {d : (Nat → (Nat → MTh CTh M) × (TgLoc c.isTg → UInt8)) × (DevLoc c.isTg → UInt8)}
    (hd : Star (Grid.GStep (c.gridOf M))
      (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d)
    (hdd : ∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) :
    (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!, ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
    ∀ tmF : TgLoc c.isTg → UInt8, Ensures s m0 (remerge c.isTg tmF d.2) := by
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
    prove_sound_core_any hs hok M m0 hfix hreq
  obtain ⟨hdn, hdev⟩ := grid_det_of_runFp M hpos h0' hdisj tm0 (remerge_runFp M tm0 hgrTm) hd hdd
  refine ⟨hdn, fun tmF => ensures_of_dev_eq hout (fun l hnt => ?_) hens'⟩
  have h1 : remerge c.isTg tmF d.2 l = d.2 ⟨l, hnt⟩ := by
    unfold remerge splitLoc Sem.GroupModelBridge.splitLoc; simp [hnt, Grid.merge]
  rw [h1, hdev ⟨l, hnt⟩]

end AIRLean.Prove
