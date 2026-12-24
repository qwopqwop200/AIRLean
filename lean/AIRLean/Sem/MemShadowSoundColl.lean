import AIRLean.Sem.MemShadowSoundCore

namespace AIRLean.Sem.MemShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.ShadowSound AIRLean.Sem.CollSh

/-! ## SIMD-group collective shadows (`CollSh`) -/

theorem comb_bitsExact {a b : Sh} (h : (CollSh.comb a b).bitsExact = true) :
    a.bitsExact = true ∧ b.bitsExact = true := by
  unfold CollSh.comb at h
  split at h
  · next ha =>
    simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at ha
    exact ⟨by simp [Sh.bitsExact, ha.1, ha.2], h⟩
  · split at h
    · next hb =>
      simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at hb
      exact ⟨h, by simp [Sh.bitsExact, hb.1, hb.2]⟩
    · exact join_bitsExact h

private theorem foldl_comb_bitsExact {α : Type} (f : α → Sh) (l : List α) (init : Sh)
    (h : (l.foldl (fun a x => CollSh.comb a (f x)) init).bitsExact = true) :
    init.bitsExact = true ∧ ∀ x ∈ l, (f x).bitsExact = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons x l ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨h3, h4⟩ := comb_bitsExact h1
    refine ⟨h3, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h4
    · exact h2 y hy

/-- Active-lane predicate matching `CollSh.collShs`. -/
def laneOn (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some _) => true | _ => false

/-- Operand shadow lookup matching `CollSh.collShs`. -/
def laneOpnd (act : Array (Option (Array Shd × Bool))) (l i : Nat) : Shd :=
  match act[l]? with | some (some (s, _)) => s.getD i .exact | _ => .exact

/-- Path-taint lookup matching `CollSh.collShs`. -/
def lanePt (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some (_, p)) => p | _ => false

private theorem foldl_set!_const_size (l : List Nat) (v : Shd) (a : Array Shd) :
    (l.foldl (fun o x => o.set! x v) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, Array.size_set!]

private theorem foldl_set!_const_get (l : List Nat) (v : Shd) (a : Array Shd) {j : Nat} (hj : j < a.size) :
    (l.foldl (fun o x => o.set! x v) a)[j]'(by rw [foldl_set!_const_size]; exact hj) =
      if j ∈ l then v else a[j] := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (a.set! x v) (by simp [hj])]
    by_cases hl : j ∈ l
    · simp [hl]
    · simp only [hl, or_false]
      by_cases e : x = j
      · subst e; simp [Array.set!_eq_setIfInBounds]
      · have e' : ¬ j = x := Ne.symm e
        simp only [e', ite_false]
        have h1 : (a.set! x v)[j]'(by simp [hj]) = (a.setIfInBounds x v)[j]'(by simp [hj]) := by
          simp only [Array.set!_eq_setIfInBounds]
        rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, e]

/-- Soundness of `CollSh.collShs` for reductions, `any`, `all` and `ballot`: if active lane `l`
receives exact bits, then every active lane `k` in the same group (`k / W = l / W`) had an exact
operand summary. -/
theorem collShs_reduce_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    (hkind : (match c.kind with | .reduce .. | .any | .all | .ballot _ => True | _ => False))
    {l : Nat} (hl : l < Group.SIMD) (hon : laneOn act l = true)
    (hex : ((collShs c line vlen act ids).getD l .exact).allBitsExact = true) :
    let W := if c.quad then 4 else Group.SIMD
    ∀ k, k < Group.SIMD → k / W = l / W → laneOn act k = true →
      (laneOpnd act k 0).summary.bitsExact = true := by
  intro W k hk hgrp hkon
  have hW : W = 4 ∨ W = 32 := by dsimp only [W]; cases c.quad <;> simp [Group.SIMD]
  have hdiv_lt : l / W < Group.SIMD / W := by
    rcases hW with hW | hW <;> rw [hW] <;> simp [Group.SIMD] at hl ⊢ <;> omega
  let redSh (lanes : List Nat) : Sh :=
    let s0 := lanes.foldl (fun a m => CollSh.comb a (laneOpnd act m 0).summary) {}
    if lanes.any (lanePt act) then s0.raise else s0
  have hstep_red : ∀ (out0 : Array Shd), out0.size = Group.SIMD →
      let out := (List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) out0
      ∃ hsz : out.size = Group.SIMD,
        out[l]'(by omega) = .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act))) := by
    intro out0 hout0
    suffices ∀ (gs : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
        (∀ gi ∈ gs, gi < Group.SIMD / W) →
        let res := gs.foldl (fun out gi =>
          let lanes := (List.range' (gi * W) W).filter (laneOn act)
          let s : Shd := .one (redSh lanes)
          lanes.foldl (fun o j => o.set! j s) out) o
        ∃ hsz : res.size = Group.SIMD,
          res[l]'(by omega) =
            if l / W ∈ gs then .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act)))
            else o[l]'(by omega) by
      obtain ⟨hsz, hget⟩ := this (List.range' 0 (Group.SIMD / W)) out0 hout0
        (fun gi hgi => by rw [List.mem_range'] at hgi; omega)
      have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := by rw [List.mem_range']; exact ⟨l / W, hdiv_lt, by omega⟩
      exact ⟨hsz, by simpa [hmem] using hget⟩
    intro gs
    induction gs with
    | nil => intro o ho _; exact ⟨ho, by simp⟩
    | cons g gs ih =>
      intro o ho hbd
      simp only [List.foldl_cons, List.mem_cons]
      let lanes := (List.range' (g * W) W).filter (laneOn act)
      let s : Shd := .one (redSh lanes)
      have ho1 : (lanes.foldl (fun o j => o.set! j s) o).size = Group.SIMD := by
        rw [foldl_set!_const_size, ho]
      obtain ⟨hsz, hget⟩ := ih _ ho1 (fun gi hgi => hbd gi (List.mem_cons_of_mem _ hgi))
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hgs : l / W ∈ gs
      · simp [hgs]
      · simp only [hgs, or_false]
        rw [foldl_set!_const_get lanes s o (by omega)]
        by_cases eg : l / W = g
        · subst eg
          have hmem_l : l ∈ lanes := by
            simp only [lanes, List.mem_filter, List.mem_range', hon, and_true]
            refine ⟨l % W, ?_, ?_⟩
            · rcases hW with hW | hW <;> rw [hW] <;> omega
            · have := Nat.div_add_mod l W; rw [Nat.mul_comm] at this; omega
          simp [hmem_l, s, lanes]
        · have hnmem_l : l ∉ lanes := by
            intro hm
            simp only [lanes, List.mem_filter, List.mem_range'] at hm
            obtain ⟨⟨r, hr, he⟩, _⟩ := hm
            simp only [Nat.one_mul] at he
            have hdiv_eq : l / W = g := by
              rw [he, Nat.mul_comm g W, Nat.mul_add_div (by rcases hW with hW | hW <;> omega),
                Nat.div_eq_of_lt hr]; omega
            exact eg hdiv_eq
          simp [eg, hnmem_l]
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) (Array.replicate Group.SIMD .exact) := by
    unfold collShs
    cases hk' : c.kind <;> simp only [hk'] at hkind
    all_goals
      dsimp only [Id.run, Bind.bind, Pure.pure]
      rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _
        (fun gi out => ForInStep.yield (
          let lanes := (List.range' (gi * W) W).filter (laneOn act)
          let s : Shd := .one (redSh lanes)
          lanes.foldl (fun o j => o.set! j s) out))
        (fun gi out => by
          dsimp only [W, redSh, laneOn, laneOpnd, lanePt]
          rw [list_forIn_yield_eq_foldl]; rfl)]
      exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) _
  rw [hcoll_eq] at hex
  obtain ⟨hsz, hget⟩ := hstep_red (Array.replicate Group.SIMD .exact) (by simp)
  have hgd : ((List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) (Array.replicate Group.SIMD .exact)).getD l .exact =
      .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act))) := by
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hget
  rw [hgd, Shd.allBitsExact_one] at hex
  dsimp only [redSh] at hex
  split at hex
  · simp [Sh.raise, Sh.bitsExact] at hex
  · have hall := (foldl_comb_bitsExact (fun m => (laneOpnd act m 0).summary) _ {} hex).2
    apply hall k
    simp only [List.mem_filter, List.mem_range', hkon, and_true]
    refine ⟨k % W, ?_, ?_⟩
    · rcases hW with hW | hW <;> rw [hW] <;> omega
    · have := Nat.div_add_mod k W; rw [Nat.mul_comm, hgrp] at this; omega

/-- Soundness of `CollSh.collShs` for inclusive and exclusive scans: if active lane `l` receives
exact bits, then every active lane `k` in the same group with `k ≤ l` (inclusive) or `k < l`
(exclusive) had an exact operand summary. -/
theorem collShs_scan_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    {op : Group.RedOp} {signed incl : Bool} (hkind : c.kind = .scan op signed incl)
    {l : Nat} (hl : l < Group.SIMD) (hon : laneOn act l = true)
    (hex : ((collShs c line vlen act ids).getD l .exact).allBitsExact = true) :
    let W := if c.quad then 4 else Group.SIMD
    ∀ k, k < Group.SIMD → k / W = l / W → laneOn act k = true →
      (if incl then k ≤ l else k < l) →
      (laneOpnd act k 0).summary.bitsExact = true := by
  intro W k hk hgrp hkon hord
  have hW : W = 4 ∨ W = 32 := by dsimp only [W]; cases c.quad <;> simp [Group.SIMD]
  have hdiv_lt : l / W < Group.SIMD / W := by
    rcases hW with hW | hW <;> rw [hW] <;> simp [Group.SIMD] at hl ⊢ <;> omega
  let laneSh (m : Nat) : Sh :=
    let op := (laneOpnd act m 0).summary
    if lanePt act m then op.raise else op
  let scanGroup (o : Array Shd) (gi : Nat) : Array Shd :=
    (((List.range' (gi * W) W).filter (laneOn act)).foldl (fun (st : Array Shd × Sh) j =>
      let excl := st.2
      let acc := CollSh.comb st.2 (laneSh j)
      (st.1.set! j (.one (if incl then acc else excl)), acc)) (o, {})).1
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl scanGroup (Array.replicate Group.SIMD .exact) := by
    unfold collShs
    rw [hkind]
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _
      (fun gi out => ForInStep.yield (scanGroup out gi))
      (fun gi out => by
        dsimp only [scanGroup, W, laneOn, laneOpnd, lanePt, laneSh]
        rw [list_forIn_yield_eq_foldl]; rfl)]
    exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) scanGroup
  have hscan_list : ∀ (lanes : List Nat) (o : Array Shd) (acc : Sh) (ho : o.size = Group.SIMD),
      lanes.Pairwise (· < ·) →
      let res := lanes.foldl (fun (st : Array Shd × Sh) j =>
        let excl := st.2
        let acc := CollSh.comb st.2 (laneSh j)
        (st.1.set! j (.one (if incl then acc else excl)), acc)) (o, acc)
      ∃ hsz : res.1.size = Group.SIMD,
        (∀ j (hj : j < Group.SIMD), j ∉ lanes → res.1[j]'(by omega) = o[j]'(by omega)) ∧
        (∀ j (hj : j < Group.SIMD), j ∈ lanes →
          res.1[j]'(by omega) = .one ((lanes.filter fun m => if incl then m ≤ j else m < j).foldl
            (fun a m => CollSh.comb a (laneSh m)) acc)) := by
    intro lanes
    induction lanes with
    | nil =>
      intro o acc ho _
      exact ⟨ho, fun j _ _ => rfl, fun _ _ hm => nomatch hm⟩
    | cons x xs ih =>
      intro o acc ho hpw
      simp only [List.pairwise_cons] at hpw
      obtain ⟨hgt, hpw'⟩ := hpw
      let acc1 := CollSh.comb acc (laneSh x)
      let o1 := o.set! x (.one (if incl then acc1 else acc))
      have ho1 : o1.size = Group.SIMD := by simp [o1, ho]
      obtain ⟨hsz, hnot, hmem⟩ := ih o1 acc1 ho1 hpw'
      simp only [List.foldl_cons]
      refine ⟨hsz, fun j hj hnm => ?_, fun j hj hm => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        rw [hnot j hj hnm.2]
        have e : x ≠ j := Ne.symm hnm.1
        have h1 : o1[j]'(by omega) = (o.setIfInBounds x (.one (if incl then acc1 else acc)))[j]'(by simp [ho, hj]) := by
          simp only [o1, Array.set!_eq_setIfInBounds]
        rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, e]
      · rcases List.mem_cons.1 hm with rfl | hmx
        · have hx_nmem : j ∉ xs := fun hm => Nat.lt_irrefl _ (hgt j hm)
          rw [hnot j hj hx_nmem]
          have hset : o1[j]'(by omega) = .one (if incl then acc1 else acc) := by
            simp [o1, Array.set!_eq_setIfInBounds]
          rw [hset]
          have hfilt_nil : (xs.filter fun m => if incl then m ≤ j else m < j) = [] := by
            rw [List.filter_eq_nil_iff]
            intro m hm; have := hgt m hm; cases incl <;> simp <;> omega
          have hltj : ¬ j < j := Nat.lt_irrefl j
          cases incl
          · simp only [Bool.false_eq_true, ite_false] at hfilt_nil ⊢
            simp [hfilt_nil, hltj]
          · simp only [ite_true] at hfilt_nil ⊢
            simp [hfilt_nil, acc1]
        · have hxlt : x < j := hgt j hmx
          rw [hmem j hj hmx]
          have hxcond : (if incl then decide (x ≤ j) else decide (x < j)) = true := by
            cases incl <;> simp <;> omega
          simp [hxcond, acc1]
  have hpw_range' : ∀ a m, (List.range' a m).Pairwise (· < ·) := by
    intro a m
    induction m generalizing a with
    | zero => exact List.Pairwise.nil
    | succ m ih =>
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih (a + 1)⟩
      rw [List.mem_range'] at hb; omega
  have hstep_scan : ∀ (gs : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
      let res := gs.foldl scanGroup o
      ∃ hsz : res.size = Group.SIMD,
        res[l]'(by omega) =
          if l / W ∈ gs then
            .one ((((List.range' ((l / W) * W) W).filter (laneOn act)).filter fun m =>
              if incl then m ≤ l else m < l).foldl (fun a m => CollSh.comb a (laneSh m)) {})
          else o[l]'(by omega) := by
    intro gs
    induction gs with
    | nil => intro o ho; exact ⟨ho, by simp⟩
    | cons g gs ih =>
      intro o ho
      simp only [List.foldl_cons, List.mem_cons]
      let lanes := (List.range' (g * W) W).filter (laneOn act)
      have hpw : lanes.Pairwise (· < ·) := List.Pairwise.filter _ (hpw_range' (g * W) W)
      obtain ⟨hsz1, hnot1, hmem1⟩ := hscan_list lanes o {} ho hpw
      obtain ⟨hsz, hget⟩ := ih (scanGroup o g) hsz1
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hgs : l / W ∈ gs
      · simp [hgs]
      · simp only [hgs, or_false]
        by_cases eg : l / W = g
        · subst eg
          have hmem_l : l ∈ lanes := by
            simp only [lanes, List.mem_filter, List.mem_range', hon, and_true]
            refine ⟨l % W, ?_, ?_⟩
            · rcases hW with hW | hW <;> rw [hW] <;> omega
            · have := Nat.div_add_mod l W; rw [Nat.mul_comm] at this; omega
          simpa [scanGroup, lanes] using hmem1 l hl hmem_l
        · have hnmem_l : l ∉ lanes := by
            intro hm
            simp only [lanes, List.mem_filter, List.mem_range'] at hm
            obtain ⟨⟨r, hr, he⟩, _⟩ := hm
            simp only [Nat.one_mul] at he
            have hdiv_eq : l / W = g := by
              rw [he, Nat.mul_comm g W, Nat.mul_add_div (by rcases hW with hW | hW <;> omega),
                Nat.div_eq_of_lt hr]; omega
            exact eg hdiv_eq
          simp only [eg, ite_false]
          exact hnot1 l hl hnmem_l
  rw [hcoll_eq] at hex
  obtain ⟨hsz, hget⟩ := hstep_scan (List.range' 0 (Group.SIMD / W)) (Array.replicate Group.SIMD .exact) (by simp)
  have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := by rw [List.mem_range']; exact ⟨l / W, hdiv_lt, by omega⟩
  simp only [hmem, ite_true] at hget
  have hgd : ((List.range' 0 (Group.SIMD / W)).foldl scanGroup (Array.replicate Group.SIMD .exact)).getD l .exact =
      .one ((((List.range' ((l / W) * W) W).filter (laneOn act)).filter fun m =>
        if incl then m ≤ l else m < l).foldl (fun a m => CollSh.comb a (laneSh m)) {}) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hget
  rw [hgd, Shd.allBitsExact_one] at hex
  have hall := (foldl_comb_bitsExact laneSh _ {} hex).2
  have hks : (laneSh k).bitsExact = true := by
    apply hall k
    simp only [List.mem_filter, List.mem_range', hkon, and_true]
    refine ⟨⟨k % W, ?_, ?_⟩, ?_⟩
    · rcases hW with hW | hW <;> rw [hW] <;> omega
    · have := Nat.div_add_mod k W; rw [Nat.mul_comm, hgrp] at this; omega
    · cases incl <;> simp_all
  dsimp only [laneSh] at hks
  split at hks
  · simp [Sh.raise, Sh.bitsExact] at hks
  · exact hks

/-- Soundness of `CollSh.collShs` for `simdgroup_matrix_8x8_multiply_accumulate`:
* with any inactive lane, every active lane's elements are `.inactive` (`allBitsExact = false`);
* with all 32 lanes active, lanes `j ≥ 2` are `.undef` (`allBitsExact = false`), and lane `0` or
  `1` has exact bits only when every lane `k < 32` and operand `i < 3` has exact bits in elements
  `0` and `1`. -/
theorem collShs_mma_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    {ty : FKind} (hkind : c.kind = .mma ty) :
    let out := collShs c line vlen act ids
    ((∃ k, k < Group.SIMD ∧ laneOn act k = false) →
      ∀ l, l < Group.SIMD → laneOn act l = true →
        ∀ j, j < vlen.getD 2 → ((out.getD l .exact).get j).allBitsExact = false) ∧
    ((∀ k, k < Group.SIMD → laneOn act k = true) →
      ∀ l, l < Group.SIMD →
        (∀ j, 2 ≤ j → j < vlen.getD 2 → ((out.getD l .exact).get j).allBitsExact = false) ∧
        ((((out.getD l .exact).get 0).allBitsExact = true ∨ ((out.getD l .exact).get 1).allBitsExact = true) →
          ∀ k, k < Group.SIMD → ∀ i, i < 3 →
            ((laneOpnd act k i).get 0).summary.bitsExact = true ∧
            ((laneOpnd act k i).get 1).summary.bitsExact = true)) := by
  intro out
  have hdef : out =
      let n := vlen.getD 2
      let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
      let mark (k : Kind) (t : Bool := false) : Shd := .one { bad := some { kind := k, line, taint := t } }
      if (List.range Group.SIMD).any (!laneOn act ·) then
        let s : Shd := .many (Array.replicate n (mark .inactive anyPt))
        (List.range Group.SIMD).foldl (fun o l => if laneOn act l then o.set! l s else o)
          (Array.replicate Group.SIMD .exact)
      else
        let x0 := (List.range Group.SIMD).foldl (fun a l =>
          (List.range 3).foldl (fun a i =>
            let s := laneOpnd act l i
            CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) {}
        let x := if anyPt then x0.raise else x0
        Array.replicate Group.SIMD (.many (#[Shd.one x, .one x] ++ Array.replicate (n - 2) (mark .undef))) := by
    dsimp only [out]; unfold collShs; rw [hkind]; rfl
  constructor
  · rintro ⟨k0, hk0, hoff0⟩ l hl hon j hj
    have hany : (List.range Group.SIMD).any (!laneOn act ·) = true := by
      rw [List.any_eq_true]
      exact ⟨k0, List.mem_range.2 hk0, by simp [hoff0]⟩
    rw [hdef]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hany)]
    let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
    let s : Shd := .many (Array.replicate (vlen.getD 2) (.one { bad := some { kind := .inactive, line, taint := anyPt } }))
    suffices ∀ (ls : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
        ∃ hsz : (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o).size = Group.SIMD,
          (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o)[l]'(by omega) =
            if l ∈ ls ∧ laneOn act l = true then s else o[l]'(by omega) by
      obtain ⟨hsz, hget⟩ := this (List.range Group.SIMD) (Array.replicate Group.SIMD Shd.exact) (by simp)
      have hmem : l ∈ List.range Group.SIMD := List.mem_range.2 hl
      change (((List.range Group.SIMD).foldl (fun (o : Array Shd) m => if laneOn act m then o.set! m s else o)
        (Array.replicate Group.SIMD Shd.exact)).getD l Shd.exact |>.get j).allBitsExact = false
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hget]
      simp only [hmem, hon, and_self, ite_true]
      simp [s, Shd.get, Array.getElem?_eq_getElem (by simp [hj] : j < (Array.replicate (vlen.getD 2) _).size),
        Sh.bitsExact, Kind.varies]
    intro ls
    induction ls with
    | nil => intro o ho; exact ⟨ho, by simp⟩
    | cons m ms ih =>
      intro o ho
      simp only [List.foldl_cons, List.mem_cons]
      have ho1 : (if laneOn act m then o.set! m s else o).size = Group.SIMD := by split <;> simp [ho]
      obtain ⟨hsz, hget⟩ := ih _ ho1
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hms : l ∈ ms ∧ laneOn act l = true
      · simp [hms.1, hms.2]
      · have hn1 : ¬ (l ∈ ms ∧ laneOn act l = true) := hms
        rw [ite_eq_right_of_eq_false _ _ (eq_false hn1)]
        by_cases e : l = m
        · subst e
          by_cases hm : laneOn act l = true
          · simp [hm, Array.set!_eq_setIfInBounds]
          · simp [hm]
        · have hne : m ≠ l := Ne.symm e
          have hn2 : ¬ ((l = m ∨ l ∈ ms) ∧ laneOn act l = true) := by
            rintro ⟨rfl | h1, h2⟩
            · exact e rfl
            · exact hms ⟨h1, h2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hn2)]
          split
          · have h1 : (o.set! m s)[l]'(by simp [ho, hl]) = (o.setIfInBounds m s)[l]'(by simp [ho, hl]) := by
              simp only [Array.set!_eq_setIfInBounds]
            rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, hne]
          · rfl
  · intro hall_on l hl
    have hnany : (List.range Group.SIMD).any (!laneOn act ·) = false := by
      rw [List.any_eq_false]
      intro m hm; simp [hall_on m (List.mem_range.1 hm)]
    rw [hdef]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hnany]))]
    let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
    let x0 := (List.range Group.SIMD).foldl (fun a l =>
      (List.range 3).foldl (fun a i =>
        let s := laneOpnd act l i
        CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) {}
    let x := if anyPt then x0.raise else x0
    have hgd : (Array.replicate Group.SIMD
        (Shd.many (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })))).getD l Shd.exact =
        Shd.many (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })) := by
      rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by simp [hl]))]; simp
    rw [hgd]
    constructor
    · intro j hj1 hj2
      have hlt : j < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by
        simp; omega
      simp only [Shd.get, Array.getElem?_eq_getElem hlt, Option.getD_some]
      rw [Array.getElem_append_right (by simp; omega)]
      simp [Sh.bitsExact, Kind.varies]
    · intro h01 k hk i hi
      have h0lt : 0 < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by simp; omega
      have h1lt : 1 < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by simp; omega
      have hx_ex : x.bitsExact = true := by
        rcases h01 with h0 | h1
        · simp only [Shd.get, Array.getElem?_eq_getElem h0lt, Option.getD_some,
            Array.getElem_append_left (by simp : 0 < #[Shd.one x, Shd.one x].size),
            List.getElem_toArray, List.getElem_cons_zero, Shd.allBitsExact_one] at h0
          exact h0
        · simp only [Shd.get, Array.getElem?_eq_getElem h1lt, Option.getD_some,
            Array.getElem_append_left (by simp : 1 < #[Shd.one x, Shd.one x].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
            Shd.allBitsExact_one] at h1
          exact h1
      have hx0_ex : x0.bitsExact = true := by
        dsimp only [x] at hx_ex
        split at hx_ex
        · simp [Sh.raise, Sh.bitsExact] at hx_ex
        · exact hx_ex
      have hfold_outer : ∀ (ls : List Nat) (init : Sh),
          (ls.foldl (fun a m =>
            (List.range 3).foldl (fun a i =>
              let s := laneOpnd act m i
              CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) init).bitsExact = true →
          init.bitsExact = true ∧ ∀ m ∈ ls, ∀ i ∈ List.range 3,
            ((laneOpnd act m i).get 0).summary.bitsExact = true ∧
            ((laneOpnd act m i).get 1).summary.bitsExact = true := by
        intro ls
        induction ls with
        | nil => intro init h; exact ⟨h, fun _ hm => nomatch hm⟩
        | cons m ms ih =>
          intro init h
          simp only [List.foldl_cons] at h
          obtain ⟨h1, h2⟩ := ih _ h
          have hinner : ∀ (is : List Nat) (a0 : Sh),
              (is.foldl (fun a i =>
                let s := laneOpnd act m i
                CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a0).bitsExact = true →
              a0.bitsExact = true ∧ ∀ i ∈ is,
                ((laneOpnd act m i).get 0).summary.bitsExact = true ∧
                ((laneOpnd act m i).get 1).summary.bitsExact = true := by
            intro is
            induction is with
            | nil => intro a0 h'; exact ⟨h', fun _ hi' => nomatch hi'⟩
            | cons i0 is' ihi =>
              intro a0 h'
              simp only [List.foldl_cons] at h'
              obtain ⟨ha, hb⟩ := ihi _ h'
              obtain ⟨hc, hd⟩ := comb_bitsExact ha
              obtain ⟨he, hf'⟩ := comb_bitsExact hc
              refine ⟨he, fun i' hi' => ?_⟩
              rcases List.mem_cons.1 hi' with rfl | hi'
              · exact ⟨hf', hd⟩
              · exact hb i' hi'
          obtain ⟨h3, h4⟩ := hinner (List.range 3) init h1
          refine ⟨h3, fun m' hm' => ?_⟩
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact h4
          · exact h2 m' hm'
      exact (hfold_outer (List.range Group.SIMD) {} hx0_ex).2 k (List.mem_range.2 hk) i (List.mem_range.2 hi)


end AIRLean.Sem.MemShadowSound
