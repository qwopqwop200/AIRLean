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
  have heval : ∀ k, s.specDag.evalV m0 mf2 k = s.specDag.evalV m0 mf1 k := by
    have harr : s.specDag.evalArr m0 mf2 = s.specDag.evalArr m0 mf1 := by
      unfold Dag.evalArr
      have hfold : ∀ n,
          (List.range n).foldl (fun vals k => vals.push (
            let nd := s.specDag.nodes[k]!
            let get := getA vals
            match nd.op with
            | .var =>
              match s.specDag.inputs.get? k, s.specDag.outputs.get? k, s.specDag.opq.get? k with
              | some l, _, _ => ⟨BitVec.ofNat nd.w (m0 l).toNat⟩
              | none, some l, _ => ⟨BitVec.ofNat nd.w (mf2 l).toNat⟩
              | none, none, some o =>
                let x := (nd.a.val get (o.argWidth 0)).toNat
                let y := (nd.b.val get (o.argWidth 1)).toNat
                let z := (nd.c.val get (o.argWidth 2)).toNat
                ⟨BitVec.ofNat nd.w (o.eval (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat z)).toNat⟩
              | none, none, none => ⟨BitVec.ofNat nd.w 0⟩
            | _ => ⟨nd.sem k (fun _ => 0) get⟩)) #[] =
          (List.range n).foldl (fun vals k => vals.push (
            let nd := s.specDag.nodes[k]!
            let get := getA vals
            match nd.op with
            | .var =>
              match s.specDag.inputs.get? k, s.specDag.outputs.get? k, s.specDag.opq.get? k with
              | some l, _, _ => ⟨BitVec.ofNat nd.w (m0 l).toNat⟩
              | none, some l, _ => ⟨BitVec.ofNat nd.w (mf1 l).toNat⟩
              | none, none, some o =>
                let x := (nd.a.val get (o.argWidth 0)).toNat
                let y := (nd.b.val get (o.argWidth 1)).toNat
                let z := (nd.c.val get (o.argWidth 2)).toNat
                ⟨BitVec.ofNat nd.w (o.eval (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat z)).toNat⟩
              | none, none, none => ⟨BitVec.ofNat nd.w 0⟩
            | _ => ⟨nd.sem k (fun _ => 0) get⟩)) #[] := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          congr 1
          cases (s.specDag.nodes[n]!).op <;> try rfl
          cases s.specDag.inputs.get? n with
          | some _ => rfl
          | none =>
            cases ho : s.specDag.outputs.get? n with
            | none => cases s.specDag.opq.get? n <;> simp
            | some l =>
              dsimp only
              rw [hdev l (hout n l ho)]
      exact hfold s.specDag.nodes.size
    intro k; simp only [Dag.evalV, harr]
  intro a ha
  have h1 := h a ha
  cases a with
  | imm v => exact h1
  | node k => simp only [holds, Arg.val] at h1 ⊢; rwa [heval k]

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
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
  | 0, g, r, fps, d, res, fps', d', h => by
    simp only [Ctx.groupsFromFlags] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl,
      fun V mf _ _ Mm hm => ⟨fun _ => Mm, rfl, hm, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩⟩
  | n + 1, g, r, fps, d, res, fps', d', h => by
    rw [Ctx.groupsFromFlags] at h
    split at h
    rotate_left
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
    rename_i ths hg
    obtain ⟨_, _, h0, h⟩ := dm_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h0
    obtain ⟨r', d2, h2, h3⟩ := dm_bind_ok h
    obtain ⟨hsz, hthok⟩ := groupThreads_ok hg
    obtain ⟨hsub2, hob2, hsem2⟩ := runFromFlags_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS
      hinit _ _ _ _ _ _ _ _ _ _ _ h2
    obtain ⟨hsub3, hob3, hfsz3, hfpre3, hsem3⟩ :=
      groupsFromFlags_runs_fp M hcap hS hinit n _ _ _ _ _ _ _ h3
    have hfsz : fps'.size = fps.size + (n + 1) := by
      simp only [Array.size_push] at hfsz3; omega
    have hfpre : ∀ i, i < fps.size → fps'[i]! = fps[i]! := by
      intro i hi
      have h1 := hfpre3 i (by simp; omega)
      rw [h1, getElem!_pos (fps.push r'.fp) i (by simp; omega), Array.getElem_push_lt hi,
        getElem!_pos fps i hi]
    have hfg : fps'[fps.size]! = r'.fp := by
      have h1 := hfpre3 fps.size (by simp)
      rw [h1, getElem!_pos (fps.push r'.fp) fps.size (by simp), Array.getElem_push_eq]
    refine ⟨hsub2.trans hsub3, fun o ho => hob3 o (hob2 o ho), hfsz, hfpre,
      fun V mf hV hobl Mm hm => ?_⟩
    obtain ⟨fin, hfin, hdone, hmem⟩ := (hsem2 V mf (hV.mono hsub3)).2 (fun o ho => hobl o (hob3 o ho))
      (c.cthread g) Mm (fun j hj => hthok V j hj) (memOK_dropTg hm)
    obtain ⟨ms, hms, hmsl, hgr, hgrTm⟩ := hsem3 V mf hV hobl fin.2 hmem
    refine ⟨fun k => if k = g then Mm else ms k, by simp, ?_, fun k hk1 hk2 => ?_, fun k hk1 hk2 tm => ?_⟩
    · have : ¬ g + (n + 1) = g := by omega
      simp only [this, ite_false]
      rw [show g + (n + 1) = g + 1 + n by omega]
      exact hmsl
    · by_cases hkg : k = g
      · subst hkg
        refine ⟨fin, by simp [hms], ?_, ?_⟩
        · simp only [ite_true, Nat.sub_self, Nat.add_zero, hfg]
          rw [hsz] at hfin
          exact hfin
        · intro j hj
          exact hdone j (by omega)
      · obtain ⟨fin', h1', h2', h3'⟩ := hgr k (by omega) (by omega)
        have : ¬ k + 1 = g := by omega
        have hidx : (fps.push r'.fp).size + (k - (g + 1)) = fps.size + (k - g) := by
          simp only [Array.size_push]; omega
        rw [hidx] at h2'
        simp only [hkg, this, ite_false]
        exact ⟨fin', h1', h2', h3'⟩
    · by_cases hkg : k = g
      · subst hkg
        obtain ⟨fin_tm, hfin_tm, hdone_tm, hmem_tm⟩ :=
          (hsem2 V mf (hV.mono hsub3)).2 (fun o ho => hobl o (hob3 o ho))
            (c.cthread k) (fun l => if c.isTg l then tm l else Mm l)
            (fun j hj => hthok V j hj) (memOK_dropTg_any hm (fun l hnt => by simp [hnt]))
        refine ⟨fin_tm, fun a hnt => ?_, ?_, fun j hj => hdone_tm j (by omega)⟩
        · have : ¬ k + 1 = k := by omega
          simp only [this, ite_false, hms]
          exact memOK_dev_eq hmem_tm hmem hnt
        · simp only [ite_true, Nat.sub_self, Nat.add_zero, hfg]
          rw [hsz] at hfin_tm
          exact hfin_tm
      · obtain ⟨fin', h1', h2', h3'⟩ := hgrTm k (by omega) (by omega) tm
        have : ¬ k + 1 = g := by omega
        have hidx : (fps.push r'.fp).size + (k - (g + 1)) = fps.size + (k - g) := by
          simp only [Array.size_push]; omega
        rw [hidx] at h2'
        simp only [hkg, this, ite_false]
        exact ⟨fin', h1', h2', h3'⟩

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
    simp only [Bool.and_eq_true] at hfast
    obtain ⟨hnoReg, hsweep⟩ := hfast
    refine ⟨Dag.Sub.refl _, fun V mf _ _ g h' hg hh hne l hntg ⟨hw_g, _⟩ => ?_⟩
    have hmemW : ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner := g, isWrite := true } :
        SweepDisjoint.SpanItem) ∈ crossRaceSpans c fps := by
      unfold crossRaceSpans fpDevSpans
      rw [List.mem_flatMap]
      refine ⟨g, List.mem_range.mpr hg, List.mem_append_left _ ?_⟩
      rw [List.mem_map]
      refine ⟨l, List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr hw_g, by simp [hntg]⟩, rfl⟩
    refine ⟨fun hr_h => ?_, fun ⟨hw_h, _⟩ => ?_⟩
    · rcases hr_h with ⟨hrd, _⟩ | hreg
      · have hmemR : ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner := h', isWrite := false } :
            SweepDisjoint.SpanItem) ∈ crossRaceSpans c fps := by
          unfold crossRaceSpans fpDevSpans
          rw [List.mem_flatMap]
          refine ⟨h', List.mem_range.mpr hh, List.mem_append_right _ ?_⟩
          rw [List.mem_map]
          refine ⟨l, List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr hrd, by simp [hntg]⟩, rfl⟩
        have hdisj := SweepDisjoint.allDisjointSweep_sound hsweep _ hmemW _ hmemR rfl hne (Or.inl rfl)
        dsimp only at hdisj; omega
      · have hall := Array.all_eq_true.mp hnoReg h' hh
        rw [getElem!_pos fps h' hh] at hreg
        simp only [Fp.hasDevRegions, Bool.not_eq_true'] at hall
        obtain ⟨idx, hidx, hget⟩ := Array.mem_iff_getElem.mp hreg
        have hfalse : ¬ (fps[h'].regions.any fun (_, al) => !c.setup.tgAllocs.contains al) = true := by
          rw [hall]; decide
        apply hfalse
        rw [Array.any_eq_true]
        refine ⟨idx, hidx, ?_⟩
        rw [hget]
        simpa [Ctx.isTg] using hntg
    · have hmemW2 : ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner := h', isWrite := true } :
          SweepDisjoint.SpanItem) ∈ crossRaceSpans c fps := by
        unfold crossRaceSpans fpDevSpans
        rw [List.mem_flatMap]
        refine ⟨h', List.mem_range.mpr hh, List.mem_append_left _ ?_⟩
        rw [List.mem_map]
        refine ⟨l, List.mem_filter.mpr ⟨Std.HashSet.mem_toList.mpr hw_h, by simp [hntg]⟩, rfl⟩
      have hdisj := SweepDisjoint.allDisjointSweep_sound hsweep _ hmemW _ hmemW2 rfl hne (Or.inl rfl)
      dsimp only at hdisj; omega
  · exact crossRaceCheck_disjoint (m0 := m0) h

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
  · obtain ⟨hsub, -, hfsz, -, hsem⟩ :=
      groupsFromFlags_runs_fp M hcap hS hinit _ _ _ _ _ _ _ _ hgs
    obtain ⟨hsubCr, hdisjCr⟩ := crossRaceCheckSweep_disjoint (m0 := m0) hcr
    simp only [Array.size_empty, Nat.zero_add] at hfsz
    refine ⟨hsub.trans hsubCr, fun V mf hV hobl => ?_⟩
    obtain ⟨ms, hms, hmem, hgr, hgrTm⟩ := hsem V mf (hV.mono hsubCr)
      (fun o ho => hobl o (Array.mem_append.mpr (.inl ho))) m0 (fun l => by
        simp [Std.HashMap.get?_eq_getElem?])
    have hdisj := hdisjCr V mf hV (fun o ho => hobl o (Array.mem_append.mpr (.inr ho)))
    refine ⟨ms, fun g => FpR V fps[g]!, fun g => FpW V fps[g]!, hms, by simpa using hmem,
      fun g h hg hh hne a hnt hw => hdisj g h (by omega) (by omega) hne a hnt hw,
      fun g hg => ?_, fun g hg tm => ?_⟩
    · obtain ⟨fin, hf1, hf2, hf3⟩ := hgr g (Nat.zero_le _) (by omega)
      simp only [Array.size_empty, Nat.sub_zero, Nat.zero_add] at hf2
      exact ⟨fin, hf1, hf2, hf3⟩
    · obtain ⟨fin, hf1, hf2, hf3⟩ := hgrTm g (Nat.zero_le _) (by omega) tm
      simp only [Array.size_empty, Nat.sub_zero, Nat.zero_add] at hf2
      exact ⟨fin, hf1, hf2, hf3⟩
  · obtain ⟨hsz, hthok⟩ := symThreads_ok hth
    rw [pairs_length] at hsz
    by_cases hG : c.groups.size = 1
    · obtain ⟨hsub, -, hsem⟩ := runFromFlags_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit
        _ _ _ _ _ _ _ _ _ _ _ hrg
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      obtain ⟨fin0, hr0, hdone0, hmem0⟩ := (hsem V mf hV).2 hobl c.thAt m0
        (fun j hj => hthok V j hj) (fun l => by
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
          intro _; trivial)
      have hn : th0.size = groupSize c.groups[0]! := by
        rw [hsz, sum_one groupSize (by simpa using hG), getElem!_pos c.groups 0 (by omega)]; rfl
      rw [hn] at hr0 hdone0
      obtain ⟨fin0', hr0', h20, h10⟩ := runFp_congr hr0 (c.start M 0) (fun i hi => by
        have hi : i < groupSize c.groups[0]! := by simpa [kernel] using hi
        have := thAt_eq c (g := 0) (j := i) (by omega)
          (by rwa [getElem!_pos c.groups 0 (by omega)] at hi)
        simp only [List.take_zero, List.sum_nil, Nat.zero_add] at this
        rw [this]; rfl)
      have hInB : InB { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } =
          InB { sizes := c.sizes, cap := c.cap } := funext fun _ => rfl
      refine ⟨fun g => if g = 0 then m0 else fin0.2, fun _ => FpR V res.fp, fun _ => FpW V res.fp,
        rfl, by simpa [hG] using hmem0, fun g h hg hh hne => by omega, fun g hg => ?_,
        fun g hg tm => ?_⟩
      · have hg0 : g = 0 := by omega
        subst hg0
        refine ⟨fin0', by simp [h20], by simpa [Ctx.kernelOf, hInB] using hr0', fun j hj => ?_⟩
        rw [h10 j (by simpa [kernel] using hj)]
        exact hdone0 j hj
      · have hg0 : g = 0 := by omega
        subst hg0
        obtain ⟨fin, hr, hdone, hmem⟩ := (hsem V mf hV).2 hobl c.thAt
          (fun l => if c.isTg l then tm l else m0 l) (fun j hj => hthok V j hj)
          (by
            intro l
            simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
            intro hnt; simp [hnt])
        rw [hn] at hr hdone
        obtain ⟨fin', hr', h2, h1⟩ := runFp_congr hr (c.start M 0) (fun i hi => by
          have hi : i < groupSize c.groups[0]! := by simpa [kernel] using hi
          have := thAt_eq c (g := 0) (j := i) (by omega)
            (by rwa [getElem!_pos c.groups 0 (by omega)] at hi)
          simp only [List.take_zero, List.sum_nil, Nat.zero_add] at this
          rw [this]; rfl)
        refine ⟨fin', fun a hnt => ?_, by simpa [Ctx.kernelOf, hInB] using hr', fun j hj => ?_⟩
        · simp; rw [h2]; exact memOK_dev_eq hmem hmem0 hnt
        · rw [h1 j (by simpa [kernel] using hj)]
          exact hdone j hj
    · obtain ⟨hsub, hsim⟩ := runGroupFlags_blocks (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS hinit hrg
        (hint hG).1 (hint hG).2
      refine ⟨hsub, fun V mf hV hobl => ?_⟩
      obtain ⟨ms', Rg, Wg, h0, hmem, hdisj, hblk⟩ := hsim V mf hV hobl c.thAt m0
        (fun j hj => hthok V j hj) (memOK_init V m0 c.isTg) (c.groups.toList.map groupSize) hsz.symm
      simp only [List.length_map, Array.length_toList] at hmem hdisj
      refine ⟨ms', Rg, Wg, h0, hmem, fun g h hg hh hne a _ hw => hdisj g h hg hh hne a hw,
        fun g hg => ?_, fun g hg tm => ?_⟩
      · obtain ⟨fin, h2, hr, hdone⟩ := hblk g (by simpa using hg)
        have hn : (c.groups.toList.map groupSize)[g]'(by simpa using hg) = groupSize c.groups[g]! := by
          simp [getElem!_pos c.groups g hg]
        rw [hn] at hr hdone
        obtain ⟨fin', hr', h2', h1⟩ := runFp_congr hr (c.start M g) (fun i hi => by
          have hi : i < groupSize c.groups[g]! := by simpa [kernel] using hi
          have := thAt_eq c (g := g) (j := i) hg (by rwa [getElem!_pos c.groups g hg] at hi)
          rw [this]; rfl)
        refine ⟨fin', by rw [h2', h2], hr', fun j hj => ?_⟩
        rw [h1 j (by simpa [kernel] using hj)]
        exact hdone j hj
      · have hgt : c.groups.size > 1 := by omega
        have hno : c.setup.tgAllocs.isEmpty = true := hnotg hgt
        have hnt_all : ∀ l, c.isTg l = false := by
          intro l; unfold Ctx.isTg
          have hemp : c.setup.tgAllocs = #[] :=
            Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hno)
          simp [hemp]
        obtain ⟨fin, h2, hr, hdone⟩ := hblk g (by simpa using hg)
        have hn : (c.groups.toList.map groupSize)[g]'(by simpa using hg) = groupSize c.groups[g]! := by
          simp [getElem!_pos c.groups g hg]
        rw [hn] at hr hdone
        obtain ⟨fin', hr', h2', h1⟩ := runFp_congr hr (c.start M g) (fun i hi => by
          have hi : i < groupSize c.groups[g]! := by simpa [kernel] using hi
          have := thAt_eq c (g := g) (j := i) hg (by rwa [getElem!_pos c.groups g hg] at hi)
          rw [this]; rfl)
        have hmeq : (fun l => if c.isTg l then tm l else ms' g l) = ms' g :=
          funext fun l => by simp [hnt_all l]
        rw [hmeq]
        refine ⟨fin', fun a _ => by rw [h2', h2], hr', fun j hj => ?_⟩
        rw [h1 j (by simpa [kernel] using hj)]
        exact hdone j hj

/-- The threadgroups' phased runs, from the symbolic launch. -/
theorem launch_runs {c : Ctx} {res : GRes} {d d' : Dag} (M : Type) [Inhabited M]
    (h : (symLaunch c).run d = .ok (res, d')) {m0 : Loc → UInt8} (hfix : c.Fixed m0) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
      ∃ ms' : Nat → Loc → UInt8, ms' 0 = m0 ∧ MemOK V m0 c.isTg res.mem.get? (ms' c.groups.size) ∧
        ∀ g < c.groups.size, ∃ fin, fin.2 = ms' (g + 1) ∧
          RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M g) (c.start M g) (ms' g)
            fin ∧ ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  obtain ⟨hsub, hsem⟩ := launch_runs_fp M h hfix
  refine ⟨hsub, fun V mf hV hobl => ?_⟩
  obtain ⟨ms', _, _, h0, hmem, _, hgr, _⟩ := hsem V mf hV hobl
  exact ⟨ms', h0, hmem, fun g hg =>
    let ⟨fin, hf1, hf2, hf3⟩ := hgr g hg
    ⟨fin, hf1, hf2.toRunIn, hf3⟩⟩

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
        (r.val V 8).toNat = (mFin l).toNat) := by
    intro mFin l d r d' h
    unfold finalByte at h
    split at h
    · rename_i a ha
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨Dag.Sub.refl _, fun hmem _ => ?_⟩
      have := hmem l; rw [ha] at this; exact this.symm
    · rename_i ha
      obtain ⟨hs', htg, hval⟩ := hinit l d r d' h
      refine ⟨hs', fun hmem hsub => ?_⟩
      have := hmem l; rw [ha] at this
      rw [hval V (fun _ => 0) (hV.mono hsub), this htg]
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

theorem proveOKSym_valid {c : Ctx} {s : Sym} {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symGoal c = .ok s) (hok : proveOKSym s proof = true) :
    s.dag.wfB = true ∧ specTyped s = true ∧
    ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e) := by
  simp only [proveOKSym, Bool.and_eq_true] at hok
  obtain ⟨hc, hty⟩ := hok
  refine ⟨proveOKSym_wfB hc, hty, fun V m0 mf hV hreq d2 map d3 hl hcp _ => ?_⟩
  obtain ⟨-, -, d2', map', d3', hl', hcp', _, hgoal, _⟩ := symGoal_parts hs
  rw [hl] at hl'; cases hl'
  rw [hcp] at hcp'; cases hcp'
  exact (hgoal V m0 mf hV).mp (goal_holds hc hV) hreq

theorem proveOKSliced_valid {c : Ctx} {s : Sym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symGoal c = .ok s) (hok : proveOKSliced s proofs = true) :
    s.dag.wfB = true ∧ specTyped s = true ∧
    ∀ V m0 mf, s.dag.Cons V m0 mf → (∀ x ∈ s.reqs.toList, holds V x) →
      ∀ d2 map d3, (symLaunch c).run s.specDag = .ok (s.res, d2) →
        (copySpec s.specDag (finalByte c s.res)).run d2 = .ok (map, d3) → d3.Sub s.dag →
        (∀ o ∈ s.res.obls.toList, holds V o.1) ∧ ∀ e ∈ s.ens.toList, holds V (mapArg map e) := by
  simp only [proveOKSliced, Bool.and_eq_true] at hok
  obtain ⟨hc, hty⟩ := hok
  refine ⟨proveOKSliced_wfB hc, hty, fun V m0 mf hV hreq d2 map d3 hl hcp _ => ?_⟩
  obtain ⟨-, -, d2', map', d3', hl', hcp', _, _, hslices⟩ := symGoal_parts hs
  rw [hl] at hl'; cases hl'
  rw [hcp] at hcp'; cases hcp'
  exact (hslices V m0 mf hV).mp (sliced_goals_hold hc hV) hreq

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
  have hms : ∀ g ≤ c.groups.size, ms g = ms' g := by
    intro g
    induction g with
    | zero => intro _; rw [h0, h0']
    | succ g ih =>
      intro hg
      obtain ⟨fin, hf2, hsr, hdone⟩ := hgr g (by omega)
      obtain ⟨d, hd, hh, hd2⟩ := hrun g (by omega)
      rw [ih (by omega)] at hd
      rw [← hd2, (group_end hsr.toRunIn hdone hd hh).2, hf2]
  refine ⟨fun g hg => ?_, by rw [hms c.groups.size (Nat.le_refl _)]; exact hens'⟩
  obtain ⟨fin, hf2, hsr, hdone⟩ := hgr g hg
  rw [hms g (by omega)]
  refine ⟨⟨fin, hsr.toRunIn⟩, fun d hd hh => ?_⟩
  obtain ⟨h1, h2⟩ := group_end hsr.toRunIn hdone hd hh
  exact ⟨h1, by rw [h2, hf2, hms (g + 1) hg]⟩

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
  have hcore : ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
      ms' 0 = m0 ∧ Ensures s m0 (ms' c.groups.size) ∧
      (∀ k l, s.specDag.outputs.get? k = some l → c.isTg l = false) ∧
      (∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a,
        c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
      (∀ g < c.groups.size, ∀ tm : Loc → UInt8,
        ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
          (c.kernelOf M g) (c.start M g)
          (fun l => if c.isTg l then tm l else ms' g l) fin ∧
        ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
    rcases hok with ⟨proof, hp⟩ | ⟨proofs, hp⟩
    · obtain ⟨hwf, hty, hv⟩ := proveOKSym_valid hs hp
      obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
        prove_sound_core hs hwf hty hv M m0 hfix hreq
      exact ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩
    · obtain ⟨hwf, hty, hv⟩ := proveOKSliced_valid hs hp
      obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
        prove_sound_core hs hwf hty hv M m0 hfix hreq
      exact ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩ := hcore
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
  have hcore : ∃ (ms' : Nat → Loc → UInt8) (Rg Wg : Nat → Loc → Prop),
      ms' 0 = m0 ∧ Ensures s m0 (ms' c.groups.size) ∧
      (∀ k l, s.specDag.outputs.get? k = some l → c.isTg l = false) ∧
      (∀ g h, g < c.groups.size → h < c.groups.size → g ≠ h → ∀ a,
        c.isTg a = false → Wg g a → ¬ Rg h a ∧ ¬ Wg h a) ∧
      (∀ g < c.groups.size, ∀ tm : Loc → UInt8,
        ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
          (c.kernelOf M g) (c.start M g)
          (fun l => if c.isTg l then tm l else ms' g l) fin ∧
        ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) := by
    rcases hok with ⟨proof, hp⟩ | ⟨proofs, hp⟩
    · obtain ⟨hwf, hty, hv⟩ := proveOKSym_valid hs hp
      obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
        prove_sound_core hs hwf hty hv M m0 hfix hreq
      exact ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩
    · obtain ⟨hwf, hty, hv⟩ := proveOKSliced_valid hs hp
      obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, -, hgrTm⟩ :=
        prove_sound_core hs hwf hty hv M m0 hfix hreq
      exact ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩
  obtain ⟨ms', Rg, Wg, h0', hens', hout, hdisj, hgrTm⟩ := hcore
  have hgr_remerge : ∀ g < c.groups.size,
      ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms' (g + 1) a) ∧
      RunFp (InB { sizes := c.sizes, cap := c.cap }) (Rg g) (Wg g)
        (c.kernelOf M g) (c.start M g)
        (remerge c.isTg (tm0 g) (fun a => ms' g a.1)) fin ∧
      ∀ j < groupSize c.groups[g]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
    intro g hg
    let tmExt : Loc → UInt8 := fun l => if h : c.isTg l = true then tm0 g ⟨l, h⟩ else 0
    obtain ⟨fin, hf2, hrf, hdn⟩ := hgrTm g hg tmExt
    have hmeq : (fun l => if c.isTg l then tmExt l else ms' g l) =
        remerge c.isTg (tm0 g) (fun a => ms' g a.1) := by
      funext l; unfold remerge splitLoc tmExt
      by_cases ht : c.isTg l = true <;> simp [ht, Grid.merge]
    rw [hmeq] at hrf
    exact ⟨fin, hf2, hrf, hdn⟩
  obtain ⟨hdn, hdev⟩ := grid_det_of_runFp M hpos h0' hdisj tm0 hgr_remerge hd hdd
  refine ⟨hdn, fun tmF => ensures_of_dev_eq hout (fun l hnt => ?_) hens'⟩
  have h1 : remerge c.isTg tmF d.2 l = d.2 ⟨l, hnt⟩ := by
    unfold remerge splitLoc; simp [hnt, Grid.merge]
  rw [h1, hdev ⟨l, hnt⟩]

end AIRLean.Prove
