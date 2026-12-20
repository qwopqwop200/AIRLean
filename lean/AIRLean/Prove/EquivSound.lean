import AIRLean.Prove.Equiv
import AIRLean.Prove.Sound

/-!
# Soundness of bit-exact kernel equivalence checking (`proveEquiv`, V40b)

* `proveEquiv_sound`: if `proveEquivOKSym s proof = true` (monolithic LRAT certificate), then for
  every initial memory `m0` satisfying the launch's fixed bytes (`c1.Fixed m0`, `c2.Fixed m0`) and
  the spec's `require`s (`EquivRequires s m0`), every complete execution of `c1` and every complete
  execution of `c2` terminate cleanly with all accesses in bounds, and produce **bit-for-bit
  identical** device memory (`ms1 c1.groups.size l = ms2 c2.groups.size l` for every `l` with
  `c1.isTg l = false`).
* `proveEquiv_sound_sliced`: the same guarantee for parallel per-goal sliced LRAT certificates
  (`proveEquivOKSliced s proofs = true`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases
open AIRLean.Sem.Group (Loc MTh kstep kernel)

/-- The spec's `require`s hold on initial memory `m0`. -/
def EquivRequires (s : EquivSym) (m0 : Loc → UInt8) : Prop :=
  ∀ a ∈ s.reqs, holds (s.specDag.evalV m0 (fun _ => 0)) a

private theorem equivLocs_step_mem (isTg : Loc → Bool) :
    ∀ (xs : List (Loc × Arg)) (arr : Array Loc) (seen : Std.HashSet Loc),
    (∀ l, l ∈ arr ↔ l ∈ seen) →
    let step (acc : Array Loc × Std.HashSet Loc) (l : Loc) : Array Loc × Std.HashSet Loc :=
      if isTg l || acc.2.contains l then acc else (acc.1.push l, acc.2.insert l)
    let res := xs.foldl (fun acc (l, _) => step acc l) (arr, seen)
    (∀ l, l ∈ res.1 ↔ l ∈ res.2) ∧
    (∀ l ∈ arr, l ∈ res.1) ∧
    (∀ kv ∈ xs, isTg kv.1 = false → kv.1 ∈ res.1)
  | [], arr, seen, hinv =>
    ⟨hinv, fun _ h => h, fun _ h => by simp at h⟩
  | (l0, v0) :: rest, arr, seen, hinv => by
    dsimp only [List.foldl_cons]
    by_cases hcond : (isTg l0 || seen.contains l0) = true
    · simp only [hcond, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := equivLocs_step_mem isTg rest arr seen hinv
      refine ⟨h1, h2, fun kv hkv hnt => ?_⟩
      rcases List.mem_cons.mp hkv with rfl | hrest
      · simp only [hnt, Bool.false_or] at hcond
        exact h2 l0 ((hinv l0).mpr (Std.HashSet.mem_iff_contains.mpr hcond))
      · exact h3 kv hrest hnt
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hinv' : ∀ l, l ∈ arr.push l0 ↔ l ∈ seen.insert l0 := by
        intro l
        rw [Array.mem_push, Std.HashSet.mem_insert, hinv l]
        simp only [beq_iff_eq]
        exact ⟨fun h => h.elim Or.inr (fun e => Or.inl e.symm),
               fun h => h.elim (fun e => Or.inr e.symm) Or.inl⟩
      obtain ⟨h1, h2, h3⟩ := equivLocs_step_mem isTg rest (arr.push l0) (seen.insert l0) hinv'
      refine ⟨h1, fun l hl => h2 l (Array.mem_push.mpr (.inl hl)), fun kv hkv hnt => ?_⟩
      rcases List.mem_cons.mp hkv with rfl | hrest
      · exact h2 l0 (Array.mem_push.mpr (.inr rfl))
      · exact h3 kv hrest hnt

theorem equivLocs_mem {isTg : Loc → Bool} {res1 res2 : GRes} {l : Loc} (hnt : isTg l = false) :
    (res1.mem.get? l ≠ none ∨ res2.mem.get? l ≠ none) → l ∈ equivLocs isTg res1 res2 := by
  intro hmem
  unfold equivLocs
  have hinv0 : ∀ x, x ∈ (#[] : Array Loc) ↔ x ∈ ({} : Std.HashSet Loc) := fun x => by simp
  obtain ⟨h1a, _, h3a⟩ := equivLocs_step_mem isTg res1.mem.toList #[] {} hinv0
  obtain ⟨_, h2b, h3b⟩ := equivLocs_step_mem isTg res2.mem.toList _ _ h1a
  rcases hmem with h1 | h2
  · cases hg : res1.mem.get? l with
    | none => exact (h1 hg).elim
    | some v =>
      have hin : (l, v) ∈ res1.mem.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hg
      exact h2b l (h3a (l, v) hin hnt)
  · cases hg : res2.mem.get? l with
    | none => exact (h2 hg).elim
    | some v =>
      have hin : (l, v) ∈ res2.mem.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hg
      exact h3b (l, v) hin hnt

private theorem finalByte_val {c : Ctx} {res : GRes} {m0 : Loc → UInt8}
    (hfix : c.Fixed m0) {l : Loc} {d d' : Dag} {a : Arg}
    (h : (finalByte c res l).run d = .ok (a, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ M, MemOK V m0 c.isTg res.mem.get? M →
      c.isTg l = false → (a.val V 8).toNat = (M l).toNat := by
  unfold finalByte at h
  cases hg : res.mem.get? l with
  | some b =>
    rw [hg] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Dag.Sub.refl _, fun V mf _ M hM _ => ?_⟩
    have := hM l; rw [hg] at this; exact this.symm
  | none =>
    rw [hg] at h
    obtain ⟨hs, _, hv⟩ := initByte_ok hfix l d a d' h
    refine ⟨hs, fun V mf hV M hM hnt => ?_⟩
    have := hM l; rw [hg] at this
    rw [hv V mf hV, this hnt]

private theorem mapM_equiv_eq {c1 c2 : Ctx} {res1 res2 : GRes} {m0 : Loc → UInt8}
    (hfix1 : c1.Fixed m0) (hfix2 : c2.Fixed m0)
    (htg : ∀ l, c1.isTg l = false → c2.isTg l = false) :
    ∀ (ls : List Loc) (d d' : Dag) (eqs : List Arg),
    (ls.mapM fun l => do
      let b1 ← finalByte c1 res1 l
      let b2 ← finalByte c2 res2 l
      dm (·.eq 8 b1 b2)).run d = .ok (eqs, d') →
    d.Sub d' ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ e ∈ eqs, holds V e) →
      ∀ M1 M2, MemOK V m0 c1.isTg res1.mem.get? M1 → MemOK V m0 c2.isTg res2.mem.get? M2 →
      ∀ l ∈ ls, c1.isTg l = false → M1 l = M2 l
  | [], d, d', eqs, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ _ hl => by simp at hl⟩
  | l0 :: rest, d, d', eqs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨e0, d1, h1, h2⟩ := dm_bind_ok h
    obtain ⟨b1, d0a, hb1, h1⟩ := dm_bind_ok h1
    obtain ⟨b2, d0b, hb2, heq0⟩ := dm_bind_ok h1
    obtain ⟨restEqs, d2, hrest, hpure⟩ := dm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok hpure
    obtain ⟨sb1, vb1⟩ := finalByte_val hfix1 hb1
    obtain ⟨sb2, vb2⟩ := finalByte_val hfix2 hb2
    obtain ⟨seq, veq⟩ := eq_val (dm_ok heq0)
    obtain ⟨sr, vr⟩ := mapM_equiv_eq hfix1 hfix2 htg rest d1 d2 restEqs hrest
    refine ⟨sb1.trans (sb2.trans (seq.trans sr)), fun V mf hV hall M1 M2 hM1 hM2 l hl hnt => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have he0 : holds V e0 := hall e0 List.mem_cons_self
      have hbv := (veq V m0 mf (hV.mono sr)).mp he0
      have hv1 := vb1 V mf (hV.mono (sb2.trans (seq.trans sr))) M1 hM1 hnt
      have hv2 := vb2 V mf (hV.mono (seq.trans sr)) M2 hM2 (htg l hnt)
      have hnat : (M1 l).toNat = (M2 l).toNat := by
        rw [← hv1, ← hv2, hbv]
      exact UInt8.toNat_inj.mp hnat
    · exact vr V mf hV (fun e he => hall e (List.mem_cons_of_mem _ he)) M1 M2 hM1 hM2 l hl' hnt

private theorem mapM_imp_val_eq (pre : Arg) :
    ∀ (gs : List Arg) (d d' : Dag) (sgs : List Arg),
    (gs.mapM (fun g => dm (·.imp pre g))).run d = .ok (sgs, d') →
    d.Sub d' ∧ sgs.length = gs.length ∧
    ∀ V m0 mf, d'.Cons V m0 mf → ∀ k (h1 : k < gs.length) (h2 : k < sgs.length),
      (holds V sgs[k] ↔ (holds V pre → holds V gs[k]))
  | [], d, d', sgs, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨Dag.Sub.refl _, rfl, fun _ _ _ _ _ h1 => by simp at h1⟩
  | g :: gs, d, d', sgs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨sg, d1, h1, h2⟩ := dm_bind_ok h
    obtain ⟨sgs', d2, h3, h4⟩ := dm_bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨s1, v1⟩ := imp_val (dm_ok h1)
    obtain ⟨s2, hl2, v2⟩ := mapM_imp_val_eq pre gs d1 d2 sgs' h3
    refine ⟨s1.trans s2, by simp [hl2], fun V m0 mf hV k h1' h2' => ?_⟩
    cases k with
    | zero => exact v1 V m0 mf (hV.mono s2)
    | succ k' => exact v2 V m0 mf hV k' (by simpa using h1') (by simpa using h2')

private theorem symEquiv_parts {c1 c2 : Ctx} {s : EquivSym} (hs : symEquiv c1 c2 = .ok s)
    {m0 : Loc → UInt8} (hfix1 : c1.Fixed m0) (hfix2 : c2.Fixed m0)
    (htg : ∀ l, c1.isTg l = false → c2.isTg l = false) :
    ∃ ens_unused d1 d2 d3,
      (specPart c1).run default = .ok ((s.reqs, s.nReq, ens_unused), s.specDag) ∧
      (symLaunch c1).run s.specDag = .ok (s.res1, d1) ∧
      (symLaunch c2).run d1 = .ok (s.res2, d2) ∧
      d2.Sub d3 ∧ d3.Sub s.dag ∧
      s.outLocs = equivLocs c1.isTg s.res1 s.res2 ∧
      ∀ V mf, s.dag.Cons V m0 mf →
        ((holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!) →
          (∀ x ∈ s.reqs.toList, holds V x) →
          (∀ o ∈ s.res1.obls.toList, holds V o.1) ∧
          (∀ o ∈ s.res2.obls.toList, holds V o.1) ∧
          ∀ M1 M2, MemOK V m0 c1.isTg s.res1.mem.get? M1 → MemOK V m0 c2.isTg s.res2.mem.get? M2 →
            ∀ l ∈ s.outLocs, c1.isTg l = false → M1 l = M2 l) := by
  unfold symEquiv at hs
  split at hs
  · rename_i s0 d h
    cases hs
    unfold symEquivM at h
    split at h
    rotate_left
    · obtain ⟨_, _, hthrow, -⟩ := dm_bind_ok h; exact (throw_ok hthrow).elim
    obtain ⟨⟨reqs, nReq, ens0⟩, d0, h0, k1⟩ := dm_bind_ok h
    dsimp only at k1
    obtain ⟨sd, d0', hg, k2⟩ := dm_bind_ok k1
    obtain ⟨rfl, rfl⟩ := get_ok hg
    obtain ⟨res1, d1, h1, k3⟩ := dm_bind_ok k2
    obtain ⟨res2, d2, h2, k4⟩ := dm_bind_ok k3
    obtain ⟨eqs, d3, h3, k5⟩ := dm_bind_ok k4
    obtain ⟨pre, d4, h4, k6⟩ := dm_bind_ok k5
    obtain ⟨obl, d5, h5, k7⟩ := dm_bind_ok k6
    obtain ⟨post, d6, h6, k8⟩ := dm_bind_ok k7
    obtain ⟨concl, d7, h7, k9⟩ := dm_bind_ok k8
    obtain ⟨goal, d8, h8, k10⟩ := dm_bind_ok k9
    obtain ⟨sgs, d9, h9, k11⟩ := dm_bind_ok k10
    obtain ⟨hx, rfl⟩ := pure_ok k11
    subst hx
    obtain ⟨s3, veqs⟩ := mapM_equiv_eq hfix1 hfix2 htg (equivLocs c1.isTg res1 res2).toList d2 d3 eqs h3
    obtain ⟨s4, v4⟩ := all_val (dm_ok h4)
    obtain ⟨s5, v5⟩ := all_val (dm_ok h5)
    obtain ⟨s6, v6⟩ := all_val (dm_ok h6)
    obtain ⟨s7, v7⟩ := and1_val (dm_ok h7)
    obtain ⟨s8, v8⟩ := imp_val (dm_ok h8)
    obtain ⟨s9, hlen9, v9⟩ := mapM_imp_val_eq pre _ d8 d9 sgs h9
    have sTail : d3.Sub d9 := s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))
    refine ⟨ens0, d1, d2, d3, h0, h1, h2, s3, sTail, rfl, fun V mf hV hvalid hreq => ?_⟩
    have c8 := hV.mono s9
    have c7 := c8.mono s8
    have c6 := c7.mono s7
    have c5 := c6.mono s6
    have c4 := c5.mono s5
    have hpre : holds V pre := (v4 V m0 mf c4).mpr hreq
    have hall : (∀ o ∈ res1.obls.toList, holds V o.1) ∧
        (∀ o ∈ res2.obls.toList, holds V o.1) ∧
        (∀ e ∈ eqs, holds V e) := by
      rcases hvalid with hgoal | hslices
      · have hc := (v7 V m0 mf c7).mp ((v8 V m0 mf c8).mp hgoal hpre)
        have hob := (v5 V m0 mf c5).mp hc.1
        have hpo := (v6 V m0 mf c6).mp hc.2
        refine ⟨fun o ho => hob o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)),
          fun o ho => hob o.1 (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)), hpo⟩
      · let gs := (res1.obls.toList.map (·.1) ++ res2.obls.toList.map (·.1)) ++ eqs
        have hmem_all : ∀ g ∈ gs, holds V g := by
          intro g hg
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
          have hk' : k < sgs.toArray.size := by simpa [gs, hlen9] using hk
          have hsg := hslices k hk'
          rw [getElem!_pos sgs.toArray k hk'] at hsg
          have hiff := v9 V m0 mf hV k hk (by simpa using hk')
          exact (hiff.mp (by simpa using hsg)) hpre
        refine ⟨fun o ho => hmem_all o.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))),
          fun o ho => hmem_all o.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))),
          fun e he => hmem_all e (List.mem_append_right _ he)⟩
    refine ⟨hall.1, hall.2.1, fun M1 M2 hM1 hM2 l hl hnt => ?_⟩
    exact veqs V mf (hV.mono sTail) hall.2.2 M1 M2 hM1 hM2 l (Array.mem_toList_iff.mpr hl) hnt
  · cases hs

private theorem proveEquiv_sound_of_core {c1 c2 : Ctx} {s : EquivSym}
    (hs : symEquiv c1 c2 = .ok s)
    (hwf : s.dag.wfB = true)
    (hvalid : ∀ V m0 mf, s.dag.Cons V m0 mf →
      holds V s.goal ∨ ∀ k < s.sliceGoals.size, holds V s.sliceGoals[k]!)
    (htg : ∀ l, c1.isTg l = false → c2.isTg l = false)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8)
    (hfix1 : c1.Fixed m0) (hfix2 : c2.Fixed m0) (hreq : EquivRequires s m0)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0) (h02 : ms2 0 = m0)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    ∀ l, c1.isTg l = false → ms1 c1.groups.size l = ms2 c2.groups.size l := by
  obtain ⟨_, d1, d2, d3, _, hl1, hl2, sd23, sd3, houtEq, hsem⟩ :=
    symEquiv_parts hs hfix1 hfix2 htg
  obtain ⟨s1, hrunL1⟩ := launch_runs M hl1 hfix1
  obtain ⟨s2, hrunL2⟩ := launch_runs M hl2 hfix2
  have hsubSpec : s.specDag.Sub s.dag := s1.trans (s2.trans (sd23.trans sd3))
  have hsubD1 : d1.Sub s.dag := s2.trans (sd23.trans sd3)
  have hsubD2 : d2.Sub s.dag := sd23.trans sd3
  let V := s.dag.evalV m0 (fun _ => 0)
  have hV : s.dag.Cons V m0 (fun _ => 0) := evalV_cons hwf
  have hreqV : ∀ x ∈ s.reqs.toList, holds V x := by
    intro x hx
    have hx' : x ∈ s.reqs := by simpa using hx
    have := hreq x hx'
    cases x with
    | imm v => exact this
    | node j =>
      by_cases hj : j < s.specDag.nodes.size
      · have heq : V j = s.specDag.evalV m0 (fun _ => 0) j := evalV_sub hsubSpec hwf hj
        simp only [holds, Arg.val] at this ⊢
        rw [heq]; exact this
      · rw [holds, Arg.val, evalV_past (Nat.le_of_not_lt hj)] at this
        simp [BitVec.ofNat] at this
  obtain ⟨hob1, hob2, heqOut⟩ := hsem V (fun _ => 0) hV (hvalid V m0 (fun _ => 0) hV) hreqV
  obtain ⟨ms1', h01', hM1, hgr1⟩ := hrunL1 V (fun _ => 0) (hV.mono hsubD1) (fun o ho => hob1 o (by simpa using ho))
  obtain ⟨ms2', h02', hM2, hgr2⟩ := hrunL2 V (fun _ => 0) (hV.mono hsubD2) (fun o ho => hob2 o (by simpa using ho))
  have hms1 : ∀ g ≤ c1.groups.size, ms1 g = ms1' g := by
    intro g; induction g with
    | zero => intro _; rw [h01, h01']
    | succ g ih =>
      intro hg
      obtain ⟨fin, hf2, hsr, hdone⟩ := hgr1 g (by omega)
      obtain ⟨d, hd, hh, hd2⟩ := hrun1 g (by omega)
      rw [ih (by omega)] at hd
      rw [← hd2, (group_end hsr hdone hd hh).2, hf2]
  have hms2 : ∀ g ≤ c2.groups.size, ms2 g = ms2' g := by
    intro g; induction g with
    | zero => intro _; rw [h02, h02']
    | succ g ih =>
      intro hg
      obtain ⟨fin, hf2, hsr, hdone⟩ := hgr2 g (by omega)
      obtain ⟨d, hd, hh, hd2⟩ := hrun2 g (by omega)
      rw [ih (by omega)] at hd
      rw [← hd2, (group_end hsr hdone hd hh).2, hf2]
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun l hnt => ?_⟩
  · obtain ⟨fin, hf2, hsr, hdone⟩ := hgr1 g hg
    rw [hms1 g (by omega)]
    refine ⟨⟨fin, hsr⟩, fun d hd hh => ?_⟩
    obtain ⟨ha, hb⟩ := group_end hsr hdone hd hh
    exact ⟨ha, by rw [hb, hf2, hms1 (g + 1) hg]⟩
  · obtain ⟨fin, hf2, hsr, hdone⟩ := hgr2 g hg
    rw [hms2 g (by omega)]
    refine ⟨⟨fin, hsr⟩, fun d hd hh => ?_⟩
    obtain ⟨ha, hb⟩ := group_end hsr hdone hd hh
    exact ⟨ha, by rw [hb, hf2, hms2 (g + 1) hg]⟩
  · rw [hms1 c1.groups.size (Nat.le_refl _), hms2 c2.groups.size (Nat.le_refl _)]
    by_cases hwr : s.res1.mem.get? l ≠ none ∨ s.res2.mem.get? l ≠ none
    · exact heqOut (ms1' c1.groups.size) (ms2' c2.groups.size) hM1 hM2 l
        (houtEq ▸ equivLocs_mem hnt hwr) hnt
    · have h1n : s.res1.mem.get? l = none := Classical.byContradiction fun h => hwr (.inl h)
      have h2n : s.res2.mem.get? l = none := Classical.byContradiction fun h => hwr (.inr h)
      have hm1 := hM1 l; rw [h1n] at hm1
      have hm2 := hM2 l; rw [h2n] at hm2
      rw [hm1 hnt, hm2 (htg l hnt)]

/-- **Kernel equivalence checking is sound (monolithic LRAT certificate).** -/
theorem proveEquiv_sound {c1 c2 : Ctx} {s : EquivSym}
    {proof : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (hs : symEquiv c1 c2 = .ok s) (hok : proveEquivOKSym s proof = true)
    (htg : ∀ l, c1.isTg l = false → c2.isTg l = false)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8)
    (hfix1 : c1.Fixed m0) (hfix2 : c2.Fixed m0) (hreq : EquivRequires s m0)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0) (h02 : ms2 0 = m0)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    ∀ l, c1.isTg l = false → ms1 c1.groups.size l = ms2 c2.groups.size l := by
  simp only [proveEquivOKSym, proveEquivHeaderOK, Bool.and_eq_true] at hok
  exact proveEquiv_sound_of_core hs hok.1
    (fun V m0 mf hV => .inl (checkGoalArg_holds hok.1 hok.2 hV))
    htg M m0 hfix1 hfix2 hreq ms1 ms2 h01 h02 hrun1 hrun2

/-- **Kernel equivalence checking is sound (sliced per-goal LRAT certificates).** -/
theorem proveEquiv_sound_sliced {c1 c2 : Ctx} {s : EquivSym}
    {proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)}
    (hs : symEquiv c1 c2 = .ok s) (hok : proveEquivOKSliced s proofs = true)
    (htg : ∀ l, c1.isTg l = false → c2.isTg l = false)
    (M : Type) [Inhabited M] (m0 : Loc → UInt8)
    (hfix1 : c1.Fixed m0) (hfix2 : c2.Fixed m0) (hreq : EquivRequires s m0)
    (ms1 ms2 : Nat → Loc → UInt8) (h01 : ms1 0 = m0) (h02 : ms2 0 = m0)
    (hrun1 : ∀ g < c1.groups.size, ∃ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d ∧
      (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms1 (g + 1))
    (hrun2 : ∀ g < c2.groups.size, ∃ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d ∧
      (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) ∧ d.2 = ms2 (g + 1)) :
    (∀ g < c1.groups.size,
      (∃ fin, RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
        (ms1 g) fin) ∧
      ∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
        (∀ j ∈ (c1.kernelOf M g).ids, (c1.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c1.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms1 (g + 1)) ∧
    (∀ g < c2.groups.size,
      (∃ fin, RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
        (ms2 g) fin) ∧
      ∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
        (∀ j ∈ (c2.kernelOf M g).ids, (c2.kernelOf M g).step (d.1 j) = .halt) →
        (∀ j < groupSize c2.groups[g]!, ∃ th, d.1 j = ⟨.done th, 0, #[]⟩) ∧ d.2 = ms2 (g + 1)) ∧
    ∀ l, c1.isTg l = false → ms1 c1.groups.size l = ms2 c2.groups.size l := by
  simp only [proveEquivOKSliced, proveEquivHeaderOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hwf, hsz⟩, hall⟩ := hok
  exact proveEquiv_sound_of_core hs hwf
    (fun V m0 mf hV => .inr fun k hk => by
      have hck := hall k (List.mem_range.mpr hk)
      exact checkGoalArg_holds hwf hck hV)
    htg M m0 hfix1 hfix2 hreq ms1 ms2 h01 h02 hrun1 hrun2

end AIRLean.Prove
