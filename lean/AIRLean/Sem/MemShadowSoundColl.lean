import AIRLean.Sem.MemShadowSoundCore

namespace AIRLean.Sem.MemShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.ShadowSound AIRLean.Sem.CollSh

/-! ## SIMD-group collective shadows (`CollSh`) -/

theorem comb_bitsExact {a b : Sh} (h : (CollSh.comb a b).bitsExact = true) :
    a.bitsExact = true ∧ b.bitsExact = true := by
  unfold CollSh.comb at h
  split at h
  · next ha => simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at ha; exact ⟨by simp [Sh.bitsExact, ha.1, ha.2], h⟩
  · split at h
    · next hb => simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at hb; exact ⟨h, by simp [Sh.bitsExact, hb.1, hb.2]⟩
    · exact join_bitsExact h

private theorem foldl_comb_bitsExact {α : Type} (f : α → Sh) (l : List α) (init : Sh)
    (h : (l.foldl (fun a x => CollSh.comb a (f x)) init).bitsExact = true) :
    init.bitsExact = true ∧ ∀ x ∈ l, (f x).bitsExact = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih _ h; obtain ⟨h3, h4⟩ := comb_bitsExact h1
    exact ⟨h3, fun y hy => (List.mem_cons.1 hy).elim (· ▸ h4) (h2 y)⟩

/-- Active-lane predicate matching `CollSh.collShs`. -/
def laneOn (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some _) => true | _ => false

/-- Operand shadow lookup matching `CollSh.collShs`. -/
def laneOpnd (act : Array (Option (Array Shd × Bool))) (l i : Nat) : Shd :=
  match act[l]? with | some (some (s, _)) => s.getD i .exact | _ => .exact

/-- Path-taint lookup matching `CollSh.collShs`. -/
def lanePt (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some (_, p)) => p | _ => false

private theorem getElem_setBang {a : Array Shd} {x j : Nat} {v : Shd} (hj : j < a.size) :
    (a.set! x v)[j]'(by simp [hj]) = if x = j then v else a[j] := by
  simp only [Array.set!_eq_setIfInBounds]; unfold Array.setIfInBounds; split
  · simp [Array.getElem_set]
  · simp [show x ≠ j by omega]

private theorem foldl_set!_const_size (l : List Nat) (v : Shd) (a : Array Shd) :
    (l.foldl (fun o x => o.set! x v) a).size = a.size := by
  induction l generalizing a with | nil => rfl | cons x _ ih => simp only [List.foldl_cons, ih, Array.size_set!]

private theorem foldl_set!_const_get (l : List Nat) (v : Shd) (a : Array Shd) {j : Nat} (hj : j < a.size) :
    (l.foldl (fun o x => o.set! x v) a)[j]'(by rw [foldl_set!_const_size]; exact hj) =
      if j ∈ l then v else a[j] := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]; rw [ih _ (by simp [hj])]
    by_cases hl : j ∈ l; simp [hl]
    rw [getElem_setBang hj]; by_cases e : x = j
    · subst e; simp [hl]
    · simp [hl, e, Ne.symm e]

private theorem mem_group_filter_iff {act : Array (Option (Array Shd × Bool))} {W g k : Nat}
    (hW : W = 4 ∨ W = 32) (hk : k < Group.SIMD) :
    k ∈ (List.range' (g * W) W).filter (laneOn act) ↔ k / W = g ∧ laneOn act k = true := by
  simp only [List.mem_filter, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨⟨r, hr, he⟩, hon⟩
    exact ⟨by rw [he, Nat.mul_comm g W, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; omega, hon⟩
  · rintro ⟨hg, hon⟩
    refine ⟨⟨k % W, ?_, ?_⟩, hon⟩
    · rcases hW with rfl | rfl <;> omega
    · have := Nat.div_add_mod k W; rw [Nat.mul_comm, hg] at this; omega

private theorem foldl_groups_get {act : Array (Option (Array Shd × Bool))} {W l : Nat}
    (hW : W = 4 ∨ W = 32) (hl : l < Group.SIMD) (hon : laneOn act l = true)
    (step : Array Shd → Nat → Array Shd) (resAt : Nat → Shd)
    (hsz_step : ∀ o g, o.size = Group.SIMD → (step o g).size = Group.SIMD)
    (hget_in : ∀ o g (ho : o.size = Group.SIMD), l / W = g →
      (step o g)[l]'(by rw [hsz_step o g ho]; exact hl) = resAt g)
    (hget_out : ∀ o g (ho : o.size = Group.SIMD), l / W ≠ g →
      (step o g)[l]'(by rw [hsz_step o g ho]; exact hl) = o[l]'(by omega))
    (gs : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD) :
    ∃ hsz : (gs.foldl step o).size = Group.SIMD,
      (gs.foldl step o)[l]'(by omega) = if l / W ∈ gs then resAt (l / W) else o[l]'(by omega) := by
  induction gs generalizing o with
  | nil => exact ⟨ho, by simp⟩
  | cons g gs ih =>
    obtain ⟨hsz, hget⟩ := ih (step o g) (hsz_step o g ho)
    refine ⟨hsz, ?_⟩; simp only [List.foldl_cons, List.mem_cons] at hget ⊢; rw [hget]
    by_cases hgs : l / W ∈ gs; simp [hgs]
    by_cases eg : l / W = g
    · subst eg; simpa [hgs] using hget_in o (l / W) ho rfl
    · simpa [hgs, eg] using hget_out o g ho eg

private theorem group_div_lt {W l : Nat} (hW : W = 4 ∨ W = 32) (hl : l < Group.SIMD) :
    l / W < Group.SIMD / W := by rcases hW with rfl | rfl <;> simp [Group.SIMD] at hl ⊢ <;> omega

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
  let redSh (lanes : List Nat) : Sh :=
    let s0 := lanes.foldl (fun a m => CollSh.comb a (laneOpnd act m 0).summary) {}
    if lanes.any (lanePt act) then s0.raise else s0
  let step (out : Array Shd) (gi : Nat) : Array Shd :=
    let lanes := (List.range' (gi * W) W).filter (laneOn act)
    lanes.foldl (fun o j => o.set! j (.one (redSh lanes))) out
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl step (Array.replicate Group.SIMD .exact) := by
    unfold collShs; cases hk' : c.kind <;> simp only [hk'] at hkind
    all_goals
      dsimp only [Id.run, Bind.bind, Pure.pure]
      rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _ (fun gi out => .yield (step out gi))
        (fun gi out => by dsimp only [step, W, redSh, laneOn, laneOpnd, lanePt]; rw [list_forIn_yield_eq_foldl]; rfl)]
      exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) step
  obtain ⟨hsz, hget⟩ := foldl_groups_get hW hl hon step (fun g => .one (redSh ((List.range' (g * W) W).filter (laneOn act))))
    (fun o g ho => by dsimp only [step]; rw [foldl_set!_const_size, ho])
    (fun o g ho eg => by
      dsimp only [step]; rw [foldl_set!_const_get _ _ o (by omega)]
      simp [(mem_group_filter_iff hW hl).2 ⟨eg, hon⟩])
    (fun o g ho hne => by
      dsimp only [step]; rw [foldl_set!_const_get _ _ o (by omega)]
      simp [show l ∉ (List.range' (g * W) W).filter (laneOn act) from fun hm => hne ((mem_group_filter_iff hW hl).1 hm).1])
    (List.range' 0 (Group.SIMD / W)) (Array.replicate Group.SIMD .exact) (by simp)
  have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := List.mem_range'.2 ⟨l / W, group_div_lt hW hl, by omega⟩
  rw [hcoll_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hget,
    ite_eq_left hmem, Shd.allBitsExact_one] at hex
  dsimp only [redSh] at hex; split at hex
  · simp [Sh.raise, Sh.bitsExact] at hex
  · exact (foldl_comb_bitsExact _ _ {} hex).2 k ((mem_group_filter_iff hW hk).2 ⟨hgrp, hkon⟩)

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
  let laneSh (m : Nat) : Sh := let op := (laneOpnd act m 0).summary; if lanePt act m then op.raise else op
  let scanGroup (o : Array Shd) (gi : Nat) : Array Shd :=
    (((List.range' (gi * W) W).filter (laneOn act)).foldl (fun (st : Array Shd × Sh) j =>
      let acc := CollSh.comb st.2 (laneSh j); (st.1.set! j (.one (if incl then acc else st.2)), acc)) (o, {})).1
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl scanGroup (Array.replicate Group.SIMD .exact) := by
    unfold collShs; rw [hkind]; dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _ (fun gi out => .yield (scanGroup out gi))
      (fun gi out => by dsimp only [scanGroup, W, laneOn, laneOpnd, lanePt, laneSh]; rw [list_forIn_yield_eq_foldl]; rfl)]
    exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) scanGroup
  have hscan_list : ∀ (lanes : List Nat) (o : Array Shd) (acc : Sh) (ho : o.size = Group.SIMD),
      lanes.Pairwise (· < ·) →
      let res := lanes.foldl (fun (st : Array Shd × Sh) j =>
        let acc := CollSh.comb st.2 (laneSh j); (st.1.set! j (.one (if incl then acc else st.2)), acc)) (o, acc)
      ∃ hsz : res.1.size = Group.SIMD,
        (∀ j (hj : j < Group.SIMD), j ∉ lanes → res.1[j]'(by omega) = o[j]'(by omega)) ∧
        (∀ j (hj : j < Group.SIMD), j ∈ lanes →
          res.1[j]'(by omega) = .one ((lanes.filter fun m => if incl then m ≤ j else m < j).foldl
            (fun a m => CollSh.comb a (laneSh m)) acc)) := by
    intro lanes; induction lanes with
    | nil => exact fun _ _ ho _ => ⟨ho, fun _ _ _ => rfl, fun _ _ hm => nomatch hm⟩
    | cons x xs ih =>
      intro o acc ho hpw; obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.1 hpw
      let acc1 := CollSh.comb acc (laneSh x)
      let o1 := o.set! x (.one (if incl then acc1 else acc))
      obtain ⟨hsz, hnot, hmem⟩ := ih o1 acc1 (by simp [o1, ho]) hpw'
      refine ⟨hsz, fun j hj hnm => ?_, fun j hj hm => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        change (xs.foldl _ (o1, acc1)).1[j]'(by omega) = o[j]'(by omega)
        rw [hnot j hj hnm.2, getElem_setBang (by omega)]; simp [Ne.symm hnm.1]
      · rcases List.mem_cons.1 hm with rfl | hmx
        · change (xs.foldl _ (o1, acc1)).1[j]'(by omega) = _
          rw [hnot j hj (fun hm => Nat.lt_irrefl _ (hgt j hm)), getElem_setBang (by omega)]
          cases incl
          · have hnil : xs.filter (fun m => decide (m < j)) = [] :=
              List.filter_eq_nil_iff.2 fun m hm => by have := hgt m hm; simp; omega
            simp [hnil, List.filter_cons, Nat.lt_irrefl]
          · have hnil : xs.filter (fun m => decide (m ≤ j)) = [] :=
              List.filter_eq_nil_iff.2 fun m hm => by have := hgt m hm; simp; omega
            simp [hnil, acc1, List.filter_cons, Nat.le_refl]
        · have hxlt := hgt j hmx
          change (xs.foldl _ (o1, acc1)).1[j]'(by omega) = _
          rw [hmem j hj hmx]; have hxcond : (if incl then decide (x ≤ j) else decide (x < j)) = true := by cases incl <;> simp <;> omega
          simp [hxcond, acc1]
  have hpw_range' : ∀ a m, (List.range' a m).Pairwise (· < ·) := fun a m => by
    induction m generalizing a with
    | zero => exact .nil
    | succ m ih => rw [List.range'_succ, List.pairwise_cons]; exact ⟨fun b hb => by rw [List.mem_range'] at hb; omega, ih (a + 1)⟩
  have hsz_sg : ∀ o g, o.size = Group.SIMD → (scanGroup o g).size = Group.SIMD := fun o g ho =>
    (hscan_list _ o {} ho ((hpw_range' _ _).filter _)).1
  obtain ⟨hsz, hget⟩ := foldl_groups_get hW hl hon scanGroup
    (fun g => .one ((((List.range' (g * W) W).filter (laneOn act)).filter fun m =>
      if incl then m ≤ l else m < l).foldl (fun a m => CollSh.comb a (laneSh m)) {}))
    hsz_sg
    (fun o g ho eg => (hscan_list _ o {} ho ((hpw_range' _ _).filter _)).2.2 l hl ((mem_group_filter_iff hW hl).2 ⟨eg, hon⟩))
    (fun o g ho hne => (hscan_list _ o {} ho ((hpw_range' _ _).filter _)).2.1 l hl
      fun hm => hne ((mem_group_filter_iff hW hl).1 hm).1)
    (List.range' 0 (Group.SIMD / W)) (Array.replicate Group.SIMD .exact) (by simp)
  have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := List.mem_range'.2 ⟨l / W, group_div_lt hW hl, by omega⟩
  rw [hcoll_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hget,
    ite_eq_left hmem, Shd.allBitsExact_one] at hex
  have hks := (foldl_comb_bitsExact laneSh _ {} hex).2 k (List.mem_filter.2 ⟨(mem_group_filter_iff hW hk).2 ⟨hgrp, hkon⟩, by cases incl <;> simp_all⟩)
  dsimp only [laneSh] at hks; split at hks; simp [Sh.raise, Sh.bitsExact] at hks; exact hks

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
    have hany : (List.range Group.SIMD).any (!laneOn act ·) = true := List.any_eq_true.2 ⟨k0, List.mem_range.2 hk0, by simp [hoff0]⟩
    rw [hdef]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hany)]
    let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
    let s : Shd := .many (Array.replicate (vlen.getD 2) (.one { bad := some { kind := .inactive, line, taint := anyPt } }))
    have hfold : ∀ (ls : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
        ∃ hsz : (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o).size = Group.SIMD,
          (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o)[l]'(by omega) =
            if l ∈ ls ∧ laneOn act l = true then s else o[l]'(by omega) := fun ls => by
      induction ls with
      | nil => exact fun _ ho => ⟨ho, by simp⟩
      | cons m ms ih =>
        intro o ho; have ho1 : (if laneOn act m then o.set! m s else o).size = Group.SIMD := by split <;> simp [ho]
        obtain ⟨hsz, hget⟩ := ih _ ho1; refine ⟨hsz, ?_⟩; simp only [List.foldl_cons, List.mem_cons] at hget ⊢; rw [hget]
        by_cases hms : l ∈ ms ∧ laneOn act l = true
        · simp [hms]
        · by_cases e : l = m
          · subst e
            by_cases hm : laneOn act l = true
            · simp [hm, hms, Array.set!_eq_setIfInBounds]
            · simp [hm, hms]
          · simp only [hms, ite_false, show ¬ ((l = m ∨ l ∈ ms) ∧ laneOn act l = true) by rintro ⟨rfl | h1, h2⟩; exact e rfl; exact hms ⟨h1, h2⟩]
            by_cases hm : laneOn act m = true
            · simp only [hm, ite_true]; rw [getElem_setBang (by omega : l < o.size)]; simp [Ne.symm e]
            · simp only [hm, Bool.false_eq_true, ite_false]
    obtain ⟨hsz, hget⟩ := hfold (List.range Group.SIMD) (Array.replicate Group.SIMD Shd.exact) (by simp)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hl), Option.getD_some, hget]
    simp [List.mem_range.2 hl, hon, s, Shd.get, Array.getElem?_eq_getElem (by simp [hj] : j < (Array.replicate (vlen.getD 2) _).size), Sh.bitsExact, Kind.varies]
  · intro hall_on l hl
    have hnany : (List.range Group.SIMD).any (!laneOn act ·) = false := List.any_eq_false.2 fun m hm => by simp [hall_on m (List.mem_range.1 hm)]
    rw [hdef]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hnany]))]
    let x0 := (List.range Group.SIMD).foldl (fun a l =>
      (List.range 3).foldl (fun a i => let s := laneOpnd act l i; CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) {}
    let x := if (List.range Group.SIMD).any (fun l => laneOn act l && lanePt act l) then x0.raise else x0
    let arr := #[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })
    have hgd : (Array.replicate Group.SIMD (Shd.many arr)).getD l Shd.exact = Shd.many arr := by
      rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by simp [hl]))]; simp
    rw [hgd]
    constructor
    · intro j hj1 hj2
      simp only [Shd.get, Array.getElem?_eq_getElem (show j < arr.size by simp [arr]; omega), Option.getD_some, arr]
      rw [Array.getElem_append_right (by simp; omega)]; simp [Sh.bitsExact, Kind.varies]
    · intro h01 k hk i hi
      have hx_ex : x.bitsExact = true := by
        rcases h01 with h0 | h1
        · simpa [Shd.get, arr, Array.getElem?_eq_getElem (show 0 < arr.size by simp [arr]; omega)] using h0
        · simpa [Shd.get, arr, Array.getElem?_eq_getElem (show 1 < arr.size by simp [arr]; omega)] using h1
      have hx0_ex : x0.bitsExact = true := by dsimp only [x] at hx_ex; split at hx_ex; simp [Sh.raise, Sh.bitsExact] at hx_ex; exact hx_ex
      have hinner : ∀ (m : Nat) (is : List Nat) (a0 : Sh),
          (is.foldl (fun a i => let s := laneOpnd act m i; CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a0).bitsExact = true →
          a0.bitsExact = true ∧ ∀ i ∈ is, ((laneOpnd act m i).get 0).summary.bitsExact = true ∧ ((laneOpnd act m i).get 1).summary.bitsExact = true := fun m is => by
        induction is with
        | nil => exact fun _ h => ⟨h, fun _ hi' => nomatch hi'⟩
        | cons i0 is' ihi =>
          intro a0 h; obtain ⟨ha, hb⟩ := ihi _ h; obtain ⟨hc, hd⟩ := comb_bitsExact ha; obtain ⟨he, hf'⟩ := comb_bitsExact hc
          exact ⟨he, fun i' hi' => (List.mem_cons.1 hi').elim (· ▸ ⟨hf', hd⟩) (hb i')⟩
      have houter : ∀ (ls : List Nat) (init : Sh),
          (ls.foldl (fun a m => (List.range 3).foldl (fun a i =>
            let s := laneOpnd act m i; CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) init).bitsExact = true →
          init.bitsExact = true ∧ ∀ m ∈ ls, ∀ i ∈ List.range 3,
            ((laneOpnd act m i).get 0).summary.bitsExact = true ∧ ((laneOpnd act m i).get 1).summary.bitsExact = true := fun ls => by
        induction ls with
        | nil => exact fun _ h => ⟨h, fun _ hm => nomatch hm⟩
        | cons m ms ih =>
          intro init h; obtain ⟨h1, h2⟩ := ih _ h; obtain ⟨h3, h4⟩ := hinner m (List.range 3) init h1
          exact ⟨h3, fun m' hm' => (List.mem_cons.1 hm').elim (· ▸ h4) (h2 m')⟩
      exact (houter (List.range Group.SIMD) {} hx0_ex).2 k (List.mem_range.2 hk) i (List.mem_range.2 hi)

end AIRLean.Sem.MemShadowSound
