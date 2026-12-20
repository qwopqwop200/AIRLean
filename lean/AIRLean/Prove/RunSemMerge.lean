import AIRLean.Prove.RunSemCore

/-!
# Prove mode path merging and local diamond join lemmas
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc MTh kstep writeN)

section Merge
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

/-! ## `merge` -/

theorem hs_fold_insert {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : Std.HashSet α)
    (s : Std.HashSet α) (a : α) : a ∈ xs.fold (·.insert ·) s ↔ a ∈ xs ∨ a ∈ s := by
  rw [Std.HashSet.fold_eq_foldl_toList]
  have := hs_foldl_insert xs.toList.toArray s a
  simp only [List.foldl_toArray] at this
  rw [this, List.mem_toArray, Std.HashSet.mem_toList]

theorem sameStop_cases {e1 e2 : PEnd} (h : e1.sameStop e2 = true) :
    (e1 = .done → e2 = .done) ∧
    (∀ p l pc, e1 = .barrier p l pc → e2 = .barrier p l pc) ∧
    (∀ s p c a d pc, e1 = .coll s p c a d pc → ∃ a', e2 = .coll s p c a' d pc ∧ a'.size = a.size) ∧
    (∀ why, e1 ≠ .fault why) ∧
    (∀ fn pc dp, e1 ≠ .join fn pc dp) := by
  cases e1 <;> cases e2 <;> simp [PEnd.sameStop] at h
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  · rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, hc⟩, hsz⟩, hd⟩, rfl⟩
    exact ⟨by simp, by simp, fun _ _ _ _ _ _ he => by cases he; exact ⟨_, by simp [hc, hd], hsz.symm⟩, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem PEnd.sameStop_refl {e : PEnd} (hnf : ∀ why, e ≠ .fault why)
    (hnj : ∀ fn pc dp, e ≠ .join fn pc dp) : e.sameStop e = true := by
  cases e with
  | barrier _ _ _ => simp [PEnd.sameStop]
  | coll _ _ _ _ _ _ => simp [PEnd.sameStop]
  | done => rfl
  | fault why => exact (hnf why rfl).elim
  | join fn pc dp => exact (hnj fn pc dp rfl).elim

/-- One path folded into `merge`'s accumulator. -/
theorem mergeOne_ok {acc acc' : MAcc} {pe : Path × PEnd} {d d' : Dag}
    (hnj : ∀ fn pc dp, pe.2 ≠ .join fn pc dp)
    (h : (mergeOne acc pe).run d = .ok (acc', d')) :
    d.Sub d' ∧
    (∀ l, l ∈ acc'.reads ↔ l ∈ pe.1.reads ∨ l ∈ acc.reads) ∧
    (∀ l ∈ acc.wset, l ∈ acc'.wset) ∧ (∀ l ∈ pe.1.worder, l ∈ acc'.wset) ∧
    (∀ r ∈ acc.regions, r ∈ acc'.regions) ∧ (∀ r ∈ pe.1.regions, r ∈ acc'.regions) ∧
    (∀ V mf, d'.Cons V m0 mf → (∀ o ∈ acc'.obls, holds V o.1) → (∀ o ∈ acc.obls, holds V o.1) ∧
      (PC V pe.1 → (∀ o ∈ pe.1.obls, holds V o.1) ∧ ∀ why, pe.2 ≠ .fault why)) ∧
    ((∃ why, pe.2 = .fault why) → acc'.live = acc.live ∧ acc'.collArgs = acc.collArgs ∧ acc'.stop = acc.stop) ∧
    ((∀ why, pe.2 ≠ .fault why) → ∃ pc, acc'.live = acc.live.push (pe.1, pc) ∧
      acc'.collArgs = acc.collArgs.push (match pe.2 with | .coll _ _ _ args _ _ => args | _ => #[]) ∧
      (∀ V m0 mf, d'.Cons V m0 mf → (holds V pc ↔ PC V pe.1)) ∧
      ∃ e0, acc'.stop = some e0 ∧ e0.sameStop pe.2 = true ∧
        (∀ e1, acc.stop = some e1 → e0 = e1)) := by
  obtain ⟨q, e⟩ := pe
  unfold mergeOne at h
  obtain ⟨pc, d2, h1, hA⟩ := DM.bind_ok h
  clear h
  obtain ⟨s1, v1⟩ := all_val (DM.dm_ok h1)
  obtain ⟨obls, d3, h2, hB⟩ := DM.bind_ok hA
  clear hA
  -- the obligations under the path condition
  obtain ⟨s2, v2⟩ := DM.foldlM_ok (q.obls.toList) (fun xs (obls : Array (Arg × String)) d =>
      ∀ V mf, d.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
        (∀ o ∈ acc.obls, holds V o.1) ∧ (holds V pc → ∀ o ∈ xs, holds V o.1))
    (fun xs x rest b d b' d' _ hp e => by
      obtain ⟨a, d4, e1, e2⟩ := DM.bind_ok e
      obtain ⟨he, rfl⟩ := DM.pure_ok e2
      obtain ⟨s, v⟩ := imp_val (DM.dm_ok e1)
      subst he
      refine ⟨s, fun V mf hc ho => ?_⟩
      have := hp V mf (hc.mono s) fun o h => ho o (Array.mem_push.mpr (.inl h))
      refine ⟨this.1, fun hpc o ho' => ?_⟩
      rcases List.mem_append.mp ho' with h' | h'
      · exact this.2 hpc o h'
      · simp only [List.mem_singleton] at h'
        subst h'
        exact (v V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl))) hpc)
    q.obls.toList [] acc.obls d2 obls d3 rfl
    (fun V mf _ ho => ⟨ho, fun _ o h => by simp at h⟩) h2
  have hobl : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      (∀ o ∈ acc.obls, holds V o.1) ∧ (PC V q → ∀ o ∈ q.obls, holds V o.1) := by
    intro V mf hc ho
    have := v2 V mf hc ho
    refine ⟨this.1, fun hpc o h => this.2 ((v1 V m0 mf (hc.mono s2)).mpr ?_) o (by simpa using h)⟩
    intro x hx; exact hpc x (by simpa using hx)
  have hrd : ∀ l, l ∈ q.reads.fold (·.insert ·) acc.reads ↔ l ∈ q.reads ∨ l ∈ acc.reads :=
    hs_fold_insert _ _
  have hpcv : ∀ V m0 mf, d3.Cons V m0 mf → (holds V pc ↔ PC V q) := fun V m0 mf hc => by
    rw [v1 V m0 mf (hc.mono s2)]; simp [PC]
  by_cases hf : ∃ why, e = .fault why
  · obtain ⟨why, rfl⟩ := hf
    dsimp only at hB
    obtain ⟨n1, d4, h3, hC⟩ := DM.bind_ok hB
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hC
    obtain ⟨s3, v3⟩ := not1_val (DM.dm_ok h3)
    refine ⟨s1.trans (s2.trans s3), hrd, fun l h => (hs_foldl_insert _ _ l).mpr (.inr h),
      fun l h => (hs_foldl_insert _ _ l).mpr (.inl h),
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun hn => (hn why rfl).elim⟩
    have := hobl V mf (hc.mono s3) fun o h => ho o (Array.mem_push.mpr (.inl h))
    have hn := (v3 V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl)))
    exact ⟨this.1, fun hpc => (hn ((hpcv V m0 mf (hc.mono s3)).mpr hpc)).elim⟩
  · have hnf : ∀ why, e ≠ .fault why := fun why h => hf ⟨why, h⟩
    split at hB
    · exact (hnf _ rfl).elim
    have key : ∃ e0, d3 = d' ∧ acc' = MAcc.mk obls (q.reads.fold (fun x y => x.insert y) acc.reads)
        (q.worder.foldl (fun x y => x.insert y) acc.wset) (acc.regions ++ q.regions)
        (acc.live.push (q, pc))
        (acc.collArgs.push (match e with | .coll _ _ _ args _ _ => args | _ => #[]))
        (some e0) ∧ e0.sameStop e = true ∧ ∀ e1, acc.stop = some e1 → e0 = e1 := by
      cases hs : acc.stop with
      | none =>
        simp only [hs, bind, pure_bind] at hB
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
        exact ⟨e, rfl, rfl, PEnd.sameStop_refl hnf hnj, fun e1 h => by simp [hs] at h⟩
      | some e0 =>
        simp only [hs] at hB
        cases hb : e0.sameStop e with
        | true =>
          simp only [hb, ↓reduceIte, bind, pure_bind] at hB
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
          exact ⟨e0, rfl, rfl, hb, fun e1 h => by simp [hs] at h; exact h⟩
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hB
          obtain ⟨_, _, h3, _⟩ := DM.bind_ok hB
          exact (DM.throw_ok h3).elim
    obtain ⟨e0, rfl, rfl, hss, hst⟩ := key
    refine ⟨s1.trans s2, hrd, fun l h => (hs_foldl_insert _ _ l).mpr (.inr h),
      fun l h => (hs_foldl_insert _ _ l).mpr (.inl h),
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun ⟨why, hw⟩ => (hnf why hw).elim,
      fun _ => ⟨pc, rfl, rfl, hpcv, e0, rfl, hss, hst⟩⟩
    have := hobl V mf hc ho
    exact ⟨this.1, fun hpc => ⟨this.2 hpc, hnf⟩⟩

/-- What `merge`'s fold over the paths gathers. -/
def MInv (m0 : Loc → UInt8) (xs : List (Path × PEnd)) (acc : MAcc) (d : Dag) : Prop :=
  (∀ q ∈ xs, ∀ l ∈ q.1.reads, l ∈ acc.reads) ∧ (∀ q ∈ xs, ∀ l ∈ q.1.worder, l ∈ acc.wset) ∧
  (∀ q ∈ xs, ∀ r ∈ q.1.regions, r ∈ acc.regions) ∧
  (∀ V mf, d.Cons V m0 mf → (∀ o ∈ acc.obls, holds V o.1) → ∀ q ∈ xs, PC V q.1 →
    (∀ o ∈ q.1.obls, holds V o.1) ∧ ∀ why, q.2 ≠ .fault why) ∧
  (∃ ys : List (Path × PEnd), ys.Sublist xs ∧ acc.live.toList.map (·.1) = ys.map (·.1) ∧
    acc.collArgs.size = acc.live.size ∧
    (∀ q ∈ xs, (∀ why, q.2 ≠ .fault why) → q ∈ ys) ∧
    (∀ y ∈ ys, ∃ e0, acc.stop = some e0 ∧ e0.sameStop y.2 = true) ∧
    (∀ i (h1 : i < acc.collArgs.size) (h2 : i < ys.length),
      match ys[i].2 with | .coll _ _ _ args _ _ => acc.collArgs[i] = args | _ => True)) ∧
  (∀ i (h : i < acc.live.size), ∀ V mf, d.Cons V m0 mf →
    (holds V acc.live[i].2 ↔ PC V acc.live[i].1))

theorem merge_fold {ps : List (Path × PEnd)} {d d' : Dag} {a : MAcc}
    (hnj : ∀ q ∈ ps, ∀ fn pc dp, q.2 ≠ .join fn pc dp)
    (h : (ps.foldlM mergeOne ({} : MAcc)).run d = .ok (a, d')) : d.Sub d' ∧ MInv m0 ps a d' := by
  refine DM.foldlM_ok ps (MInv m0) ?_ ps [] {} d a d' rfl ?_ h
  · intro xs x rest acc d acc' d' heq hp e
    obtain ⟨hr1, hw1, hg1, hob1, hl1⟩ := hp
    have hnjx : ∀ fn pc dp, x.2 ≠ .join fn pc dp := hnj x (by rw [← heq]; simp)
    obtain ⟨hs, hrd, hw0, hw, hg0, hg, hob, hf, hnf⟩ := mergeOne_ok (m0 := m0) hnjx e
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact (hrd l).mpr (.inr (hr1 q hq l hl))
      · simp only [List.mem_singleton] at hq; subst hq; exact (hrd l).mpr (.inl hl)
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact hw0 l (hw1 q hq l hl)
      · simp only [List.mem_singleton] at hq; subst hq; exact hw l hl
    · intro q hq r hr
      rcases List.mem_append.mp hq with hq | hq
      · exact hg0 r (hg1 q hq r hr)
      · simp only [List.mem_singleton] at hq; subst hq; exact hg r hr
    · intro V mf hc ho q hq hpc
      have := hob V mf hc ho
      rcases List.mem_append.mp hq with hq | hq
      · exact hob1 V mf (hc.mono hs) this.1 q hq hpc
      · simp only [List.mem_singleton] at hq; subst hq; exact this.2 hpc
    · obtain ⟨ys, hsub, hmap, hcasz, hin, hstop, hca⟩ := hl1.1
      by_cases hfx : ∃ why, x.2 = .fault why
      · obtain ⟨hlv, hca', hst⟩ := hf hfx
        refine ⟨ys, hsub.trans (List.sublist_append_left _ _), by rw [hlv]; exact hmap,
          by rw [hca', hlv]; exact hcasz,
          fun q hq hq' => ?_, fun y hy => by rw [hst]; exact hstop y hy,
          fun i h1 h2 => by simp only [hca'] at h1 ⊢; exact hca i h1 h2⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hin q hq hq'
        · simp only [List.mem_singleton] at hq; subst hq
          obtain ⟨why, hw⟩ := hfx; exact (hq' why hw).elim
      · have hn : ∀ why, x.2 ≠ .fault why := fun why h => hfx ⟨why, h⟩
        obtain ⟨pc, hlv, hca', _, e0, hst, hss, hst0⟩ := hnf hn
        have hlen_y : acc.live.size = ys.length := by
          have := congrArg List.length hmap; simpa using this
        refine ⟨ys ++ [x], hsub.append (List.Sublist.refl _), ?_,
          by rw [hca', hlv]; simp [hcasz], fun q hq hq' => ?_, fun y hy => ?_, fun i h1 h2 => ?_⟩
        · rw [hlv]; simp [hmap]
        · rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (hin q hq hq')
          · exact List.mem_append_right _ hq
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨e1, he1, hss1⟩ := hstop y hy
            exact ⟨e0, hst, by rw [hst0 e1 he1]; exact hss1⟩
          · simp only [List.mem_singleton] at hy; subst hy; exact ⟨e0, hst, hss⟩
        · simp only [hca', Array.size_push] at h1 ⊢
          by_cases hilt : i < acc.collArgs.size
          · rw [Array.getElem_push_lt hilt, List.getElem_append_left (by omega)]
            exact hca i hilt (by omega)
          · have hi_eq : i = acc.collArgs.size := by omega
            subst hi_eq
            rw [Array.getElem_push_eq, List.getElem_append_right (by omega)]
            have hidx0 : acc.collArgs.size - ys.length = 0 := by omega
            simp only [hidx0, List.getElem_cons_zero]
            cases x.2 <;> simp
    · intro i hi V mf hc
      by_cases hfx : ∃ why, x.2 = .fault why
      · obtain ⟨hlv, -, -⟩ := hf hfx
        have hi' : i < acc.live.size := by rw [← hlv]; exact hi
        have := hl1.2 i hi' V mf (hc.mono hs)
        simp only [hlv]
        exact this
      · obtain ⟨pc, hlv, -, hpc, -, -, -, -⟩ := hnf fun why h => hfx ⟨why, h⟩
        simp only [hlv, Array.size_push] at hi ⊢
        rw [Array.getElem_push]
        split
        · exact hl1.2 i (by assumption) V mf (hc.mono hs)
        · exact hpc V m0 mf hc
  · refine ⟨fun q hq => by simp at hq, fun q hq => by simp at hq, fun q hq => by simp at hq,
      fun _ _ _ _ q hq => by simp at hq, ⟨[], List.Sublist.slnil, by simp, by simp, fun q hq => by simp at hq,
      fun y hy => by simp at hy, fun i h1 => by simp at h1⟩, fun i hi => by simp at hi⟩

theorem filterMap_full {α β : Type} {f : α → Option β} : ∀ (l : List α)
    (hl : (l.filterMap f).length = l.length) i (h : i < l.length),
      f l[i] = some ((l.filterMap f)[i]'(by rw [hl]; exact h))
  | [], _, i, h => by simp at h
  | x :: l, hl, i, h => by
    have hlen := List.length_filterMap_le f l
    cases hx : f x with
    | none =>
      rw [List.filterMap_cons_none hx] at hl; simp at hl; omega
    | some b =>
      have hl' : (l.filterMap f).length = l.length := by
        rw [List.filterMap_cons_some hx] at hl; simpa using hl
      cases i with
      | zero => simp [hx]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [filterMap_full l hl' i (by simp at h; omega)]
        simp [List.filterMap_cons_some hx]

theorem afilterMap_full {α β : Type} [Inhabited α] [Inhabited β] {f : α → Option β}
    {vs : Array α} (hs : (vs.filterMap f).size = vs.size) {i : Nat} (hi : i < vs.size) :
    f vs[i]! = some (vs.filterMap f)[i]! := by
  have hs' : (vs.toList.filterMap f).length = vs.toList.length := by
    rw [← Array.toList_filterMap, Array.length_toList, Array.length_toList]; exact hs
  have := filterMap_full vs.toList hs' i (by simpa using hi)
  rw [getElem!_pos vs i hi, getElem!_pos (vs.filterMap f) i (by omega)]
  rw [← Array.getElem_toList (h := hi), this]
  congr 1
  rw [← Array.getElem_toList]
  congr 1
  exact (Array.toList_filterMap).symm

/-- The conditions under which `chain` picks entry `i0`. -/
def Pick (V : Nat → PBV) (cs : Array Arg) (n i0 : Nat) : Prop :=
  i0 < n ∧ (i0 + 1 < n → holds V cs[i0]!) ∧ ∀ i < i0, ¬ holds V cs[i]!

theorem chain_case {cs : Array Arg} {vs : Array SV} {g : SV → Option Arg} {mk : Arg → SV}
    {w : Nat} {d d' : Dag} {c : Arg} (hg : ∀ v x, g v = some x → v = mk x)
    (hmk : ∀ V x y v, x.val V w = y.val V w → SVOK V (mk x) v → SVOK V (mk y) v)
    (hs : (vs.filterMap g).size = vs.size) (h : (chain w cs (vs.filterMap g)).run d = .ok (c, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V (mk c) v := by
  by_cases h0 : vs.size = 0
  · have h0' : (vs.filterMap g).size - 1 = 0 := by omega
    unfold chain at h
    dsimp only at h
    rw [h0'] at h
    simp only [List.range_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ i0 hp => by have := hp.1; omega⟩
  obtain ⟨s1, v1⟩ := chain_val (by omega) h
  refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
  have hf := hg _ _ (afilterMap_full hs hp.1)
  rw [hf] at hv
  exact hmk V _ _ v (v1 V m0 mf hc i0 (by rw [hs]; exact hp.1)
    (fun h => hp.2.1 (by rw [← hs]; exact h)) hp.2.2).symm hv

mutual
theorem mergeSVAux_ok {cs : Array Arg} : ∀ (v0 : SV) {vs : Array SV} {d d' : Dag} {r : SV},
    (mergeSVAux cs v0 vs).run d = .ok (r, d') →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V r v
  | .int w _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.int w) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [intOf] at e
        obtain ⟨rfl, rfl⟩ := e; rfl
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .flt k _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.flt k) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [fltOf] at e
        obtain ⟨h1, rfl⟩ := e
        rename_i k' _
        have : k' = k := by
          cases k' <;> cases k <;> first | rfl | exact absurd h1 (by decide)
        rw [this]
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .ptr as al _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.ptr as al) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [ptrOf] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; rfl
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .vec es0, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨res, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      have hs' : (vs.filterMap (vecOf es0.length)).size = vs.size := by simpa using hs
      obtain ⟨s1, v1⟩ := mergeSVList_ok es0 h1
      refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
      have hf := afilterMap_full hs' hp.1
      cases hvi : vs[i0]! with
      | vec es =>
        rw [hvi] at hf hv
        simp only [vecOf] at hf
        split at hf
        · rename_i hlen
          simp only [Option.some.injEq] at hf
          have hlen' : es.length = es0.length := by simpa using hlen
          cases v with
          | vec vsC =>
            simp only [SVOK] at hv ⊢
            have hvlen : vsC.toList.length = es0.length := by rw [← SVsOK.length hv, hlen']
            refine v1 V m0 mf hc i0 ⟨by rw [hs']; exact hp.1,
              fun hlt => hp.2.1 (by rw [← hs']; exact hlt), hp.2.2⟩ vsC.toList hvlen ?_
            intro k h1' h2'
            rw [← hf, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact SVsOK.getElem hv k (by omega) h2'
          | _ => simp [SVOK] at hv
        · cases hf
      | _ => rw [hvi] at hf; simp [vecOf] at hf
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .agg fs0, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨res, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      have hs' : (vs.filterMap (aggOf fs0.length)).size = vs.size := by simpa using hs
      obtain ⟨s1, v1⟩ := mergeSVList_ok fs0 h1
      refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
      have hf := afilterMap_full hs' hp.1
      cases hvi : vs[i0]! with
      | agg fs =>
        rw [hvi] at hf hv
        simp only [aggOf] at hf
        split at hf
        · rename_i hlen
          simp only [Option.some.injEq] at hf
          have hlen' : fs.length = fs0.length := by simpa using hlen
          cases v with
          | agg vsC =>
            simp only [SVOK] at hv ⊢
            have hvlen : vsC.toList.length = fs0.length := by rw [← SVsOK.length hv, hlen']
            refine v1 V m0 mf hc i0 ⟨by rw [hs']; exact hp.1,
              fun hlt => hp.2.1 (by rw [← hs']; exact hlt), hp.2.2⟩ vsC.toList hvlen ?_
            intro k h1' h2'
            rw [← hf, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact SVsOK.getElem hv k (by omega) h2'
          | _ => simp [SVOK] at hv
        · cases hf
      | _ => rw [hvi] at hf; simp [aggOf] at hf
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .unset, _, _, _, _, h => by
    unfold mergeSVAux at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩

theorem mergeSVList_ok {cs : Array Arg} : ∀ (es0 : List SV) {idx : Nat} {ess : Array (List SV)}
    {d d' : Dag} {res : List SV},
    (mergeSVList cs es0 idx ess).run d = .ok (res, d') →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs ess.size i0 →
      ∀ vsC : List Val, vsC.length = es0.length →
        (∀ k (h1 : k < es0.length) (h2 : k < vsC.length), SVOK V (ess[i0]!.getD (idx + k) .unset) vsC[k]) →
        SVsOK V res vsC
  | [], _, _, d, d', res, h => by
    unfold mergeSVList at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ vsC hlen _ => ?_⟩
    cases vsC with
    | nil => trivial
    | cons _ _ => simp at hlen
  | e :: rest, idx, ess, d, d', res, h => by
    unfold mergeSVList at h
    dsimp only at h
    have hsplit : ∃ v d1,
        (d.Sub d1 ∧ ∀ V m0 mf, d1.Cons V m0 mf → ∀ i0, Pick V cs ess.size i0 →
          ∀ vC, SVOK V (ess[i0]!.getD idx .unset) vC → SVOK V v vC) ∧
        (do let vs ← mergeSVList cs rest (idx + 1) ess; pure (v :: vs) : DM (List SV)).run d1 = .ok (res, d') := by
      cases hall : ((ess.map fun es => es.getD idx .unset).all (· == e)) with
      | true =>
        simp only [hall, ↓reduceIte, bind, pure_bind] at h
        refine ⟨e, d, ⟨Dag.Sub.refl _, fun V m0 mf _ i0 hp vC hvC => ?_⟩, h⟩
        rw [Array.all_eq_true] at hall
        have hi0 : i0 < (ess.map fun es => es.getD idx .unset).size := by simpa using hp.1
        have heq := SV.eq_of_beq (hall i0 hi0)
        simp only [Array.getElem_map] at heq
        rw [getElem!_pos ess i0 hp.1] at hvC
        rwa [heq] at hvC
      | false =>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v, d1, h1, h2⟩ := DM.bind_ok h
        obtain ⟨s0, v0⟩ := mergeSVAux_ok e h1
        refine ⟨v, d1, ⟨s0, fun V m0 mf hc i0 hp vC hvC => ?_⟩, h2⟩
        refine v0 V m0 mf hc i0 ⟨by simpa using hp.1, fun h => hp.2.1 (by simpa using h), hp.2.2⟩ vC ?_
        rw [getElem!_pos _ i0 (by simpa using hp.1), Array.getElem_map, ← getElem!_pos ess i0 hp.1]
        exact hvC
    obtain ⟨v, d1, hv, h2⟩ := hsplit
    obtain ⟨vs, d2, h3, h4⟩ := DM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
    obtain ⟨s2, v2⟩ := mergeSVList_ok rest h3
    refine ⟨hv.1.trans s2, fun V m0 mf hc i0 hp vsC hlen hall => ?_⟩
    cases vsC with
    | nil => simp at hlen
    | cons vC restC =>
      refine ⟨hv.2 V m0 mf (hc.mono s2) i0 hp vC ?_,
        v2 V m0 mf hc i0 hp restC (by simpa using hlen) fun k h1' h2' => ?_⟩
      · have := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simpa using this
      · have := hall (k + 1) (Nat.succ_lt_succ h1') (Nat.succ_lt_succ h2')
        rwa [show idx + (k + 1) = idx + 1 + k by omega] at this
end

/-- A merged register stands for what the picked path's does. -/
theorem mergeSV_ok {cs : Array Arg} {vs : Array SV} {d d' : Dag} {r : SV}
    (h : (mergeSV cs vs).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V r v := by
  unfold mergeSV at h
  dsimp only at h
  split at h
  · rename_i hall
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun V m0 mf _ i0 hp v hv => ?_⟩
    rw [Array.all_eq_true] at hall
    have := SV.eq_of_beq (hall i0 hp.1)
    rw [← this, ← getElem!_pos vs i0 hp.1]; exact hv
  · exact mergeSVAux_ok vs[0]! h

theorem wo_inner : ∀ (ls : List Loc) (order : Array Loc) (seen : Std.HashSet Loc),
    (∀ l ∈ seen, l ∈ order) →
    let r := ls.foldl (fun (os : Array Loc × Std.HashSet Loc) l =>
      if os.2.contains l then os else (os.1.push l, os.2.insert l)) (order, seen)
    (∀ l ∈ r.2, l ∈ r.1) ∧ (∀ l ∈ ls, l ∈ r.2) ∧ (∀ l ∈ order, l ∈ r.1) ∧ (∀ l ∈ seen, l ∈ r.2)
  | [], order, seen, h => ⟨h, by simp, fun _ h => h, fun _ h => h⟩
  | x :: ls, order, seen, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨a1, a2, a3, a4⟩ := wo_inner ls order seen h
      refine ⟨a1, fun l hl => ?_, a3, a4⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact a4 _ (Std.HashSet.mem_iff_contains.mpr hx)
      · exact a2 l hl
    · obtain ⟨a1, a2, a3, a4⟩ := wo_inner ls (order.push x) (seen.insert x) (fun l hl => by
        rcases Std.HashSet.mem_insert.mp hl with h' | h'
        · simp only [beq_iff_eq] at h'; subst h'; exact Array.mem_push_self
        · exact Array.mem_push.mpr (.inl (h l h')))
      refine ⟨a1, fun l hl => ?_, fun l hl => a3 l (Array.mem_push.mpr (.inl hl)),
        fun l hl => a4 l (Std.HashSet.mem_insert.mpr (.inr hl))⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact a4 _ (Std.HashSet.mem_insert.mpr (.inl (by simp)))
      · exact a2 l hl

theorem wo_outer : ∀ (ps : List (Path × Arg)) (order : Array Loc) (seen : Std.HashSet Loc),
    (∀ l ∈ seen, l ∈ order) →
    let r := ps.foldl (fun (os : Array Loc × Std.HashSet Loc) (pe : Path × Arg) =>
      pe.1.worder.toList.foldl (fun (os : Array Loc × Std.HashSet Loc) l =>
        if os.2.contains l then os else (os.1.push l, os.2.insert l)) os) (order, seen)
    (∀ l ∈ r.2, l ∈ r.1) ∧ (∀ pe ∈ ps, ∀ l ∈ pe.1.worder, l ∈ r.2) ∧ (∀ l ∈ seen, l ∈ r.2)
  | [], order, seen, h => ⟨h, by simp, fun _ h => h⟩
  | x :: ps, order, seen, h => by
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, -, b4⟩ := wo_inner x.1.worder.toList order seen h
    obtain ⟨a1, a2, a3⟩ := wo_outer ps _ _ b1
    refine ⟨a1, fun pe hpe l hl => ?_, fun l hl => a3 l (b4 l hl)⟩
    rcases List.mem_cons.mp hpe with rfl | hpe
    · exact a3 l (b2 l (by simpa using hl))
    · exact a2 pe hpe l hl

theorem writeOrder_mem {live : Array (Path × Arg)} {pe : Path × Arg} (hpe : pe ∈ live) {l : Loc}
    (hl : l ∈ pe.1.worder) : l ∈ writeOrder live := by
  obtain ⟨a1, a2, -⟩ := wo_outer live.toList #[] {} (fun l h => by simp at h)
  exact a1 l (a2 pe (by simpa using hpe) l hl)

theorem aw_list {l : Loc} {Q : Arg → Prop} : ∀ (ws : List (Loc × Arg)) (sh : Std.HashMap Loc Arg),
    (∀ e ∈ ws, e.1 = l → Q e.2) →
    ((∃ e ∈ ws, e.1 = l) → ∃ a, (ws.foldl (fun sh (e : Loc × Arg) => sh.insert e.1 e.2) sh).get? l =
      some a ∧ Q a) ∧
    ((∀ e ∈ ws, e.1 ≠ l) → (ws.foldl (fun sh (e : Loc × Arg) => sh.insert e.1 e.2) sh).get? l =
      sh.get? l)
  | [], sh, _ => ⟨fun ⟨e, he, _⟩ => by simp at he, fun _ => rfl⟩
  | x :: ws, sh, hq => by
    simp only [List.foldl_cons]
    have ih := aw_list ws (sh.insert x.1 x.2) fun e he => hq e (.tail _ he)
    refine ⟨fun ⟨e, he, hel⟩ => ?_, fun hn => ?_⟩
    · by_cases hw : ∃ e ∈ ws, e.1 = l
      · exact ih.1 hw
      · have hx : x.1 = l := by
          rcases List.mem_cons.mp he with rfl | he
          · exact hel
          · exact (hw ⟨e, he, hel⟩).elim
        refine ⟨x.2, ?_, hq x (.head _) hx⟩
        rw [ih.2 fun e he h => hw ⟨e, he, h⟩, Std.HashMap.get?_insert]
        simp [hx]
    · rw [ih.2 fun e he => hn e (.tail _ he), Std.HashMap.get?_insert]
      have : ¬ x.1 = l := hn x (.head _)
      simp [this]

theorem applyWrites_get (shared : Std.HashMap Loc Arg) (ws : Array (Loc × Arg)) (l : Loc)
    (Q : Arg → Prop) (hQ : ∀ e ∈ ws, e.1 = l → Q e.2) :
    (ws.any (·.1 == l) = true → ∃ a, (applyWrites shared ws).get? l = some a ∧ Q a) ∧
    (ws.any (·.1 == l) = false → (applyWrites shared ws).get? l = shared.get? l) := by
  have := aw_list ws.toList shared fun e he => hQ e (by simpa using he)
  unfold applyWrites
  rw [← Array.foldl_toList]
  refine ⟨fun h => this.1 ?_, fun h => this.2 ?_⟩
  · obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp h
    exact ⟨ws[i], by simp, by simpa using he⟩
  · intro e he hel
    have : ws.any (·.1 == l) = true := Array.any_eq_true.mpr (by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨i, by simpa using hi, by simpa using hel⟩)
    rw [h] at this; cases this

/-- One merged write: the picked path's byte. -/
theorem write_entry (hinit : InitOK init tg m0) {live : Array (Path × Arg)} {l : Loc}
    {e : Loc × Arg} {d d' : Dag}
    (h : (do
      let vs ← live.toList.mapM fun (p, _) => p.byte shared init l
      pure (l, ← chain 8 (live.map (·.2)) vs.toArray) : DM (Loc × Arg)).run d = .ok (e, d')) :
    d.Sub d' ∧ e.1 = l ∧ (∀ i (hi : i < live.size), PView live[i].1 shared l = none → tg l = false) ∧
    ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (e.2.val V 8).toNat = cb V m0 (PView live[i0]!.1 shared) l := by
  obtain ⟨vs, d2, h1, h2⟩ := DM.bind_ok h
  obtain ⟨c, d3, h3, h4⟩ := DM.bind_ok h2
  obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
  obtain ⟨s1, hl, v1⟩ := DM.mapM_ok
    (fun (pe : Path × Arg) (a : Arg) (d : Dag) => (PView pe.1 shared l = none → tg l = false) ∧
      ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      (a.val V 8).toNat = cb V m0 (PView pe.1 shared) l)
    (fun pe d a d' e => let r := byte_val' hinit e; ⟨r.1, r.2.1, r.2.2⟩)
    (fun _ _ _ _ hp hs => ⟨hp.1, fun V mf hc => hp.2 V mf (Dag.Cons.mono hs hc)⟩) _ _ _ _ h1
  simp only [Array.length_toList] at hl
  refine ⟨s1.trans (Dag.Sub.trans (by
      by_cases h0 : vs.toArray.size = 0
      · unfold chain at h3; dsimp only at h3
        rw [show vs.toArray.size - 1 = 0 by omega] at h3
        simp only [List.range_zero, List.foldlM_nil] at h3
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h3; exact Dag.Sub.refl _
      · exact (chain_val (by omega) h3).1) (Dag.Sub.refl _)), rfl,
    fun i hi => by
      have := (v1 i (by omega) (by simpa using hi)).1
      rwa [Array.getElem_toList] at this, fun V mf hc i0 hp => ?_⟩
  have hsz : vs.toArray.size = live.size := by simp [hl]
  obtain ⟨s2, v2⟩ := chain_val (by rw [hsz]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.1) h3
  rw [v2 V m0 mf hc i0 (by rw [hsz]; exact hp.1) (fun h => hp.2.1 (by rw [← hsz]; exact h))
    (by simpa using hp.2.2)]
  have := (v1 i0 (by rw [hl]; exact hp.1) (by simpa using hp.1)).2 V mf (hc.mono s2)
  rw [getElem!_pos vs.toArray i0 (by rw [hsz]; exact hp.1), getElem!_pos live i0 hp.1]
  rw [Array.getElem_toList] at this
  simpa using this

theorem amap_get! {α β : Type} [Inhabited α] [Inhabited β] {f : α → β} {xs : Array α} {i : Nat}
    (hi : i < xs.size) : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using hi), getElem!_pos xs i hi, Array.getElem_map]

theorem foldl_max_ge {live : List (Path × Arg)} : ∀ (m : Nat),
    (m ≤ live.foldl (fun m (pe : Path × Arg) => max m pe.1.th.steps) m) ∧
    ∀ e ∈ live, e.1.th.steps ≤ live.foldl (fun m (pe : Path × Arg) => max m pe.1.th.steps) m := by
  induction live with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max m x.1.th.steps)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e he

theorem pempty_view (shared : Std.HashMap Loc Arg) (s : STh) :
    PView ({ th := s } : Path) shared = shared.get? := by
  funext l; simp [PView]

theorem view_notin {q : Path} {shared : Std.HashMap Loc Arg} {l : Loc} (hw : WInv q)
    (hl : l ∉ q.worder) : PView q shared l = shared.get? l := by
  have : q.writes.contains l = false := by
    cases h : q.writes.contains l
    · rfl
    · exact (hl ((hw l).mpr h)).elim
  simp only [PView, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_eq_none_of_contains_eq_false this]
  rfl

theorem pempty_winv (s : STh) : WInv ({ th := s } : Path) := by
  intro l; simp

/-- What a merged register is (`mapM` in `merge`). -/
def RegP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (r : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (live[i0]!.1.th.regs.getD r .unset) v → SVOK V sv v

theorem regP_mono {live : Array (Path × Arg)} {r : Nat} {sv : SV} {d d' : Dag}
    (hp : RegP m0 live r sv d) (hs : d.Sub d') : RegP m0 live r sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

theorem regP_step {live : Array (Path × Arg)} {r : Nat} {sv : SV} {d d' : Dag}
    (e : (mergeSV (live.map fun x => x.snd) (live.map fun x => x.fst.th.regs.getD r SV.unset)).run d
      = .ok (sv, d')) : d.Sub d' ∧ RegP m0 live r sv d' := by
  obtain ⟨s, v⟩ := mergeSV_ok e
  refine ⟨s, fun V mf hc i0 hp w hw => v V m0 mf hc i0 (by simpa using hp) w ?_⟩
  rw [amap_get! hp.1]; exact hw

/-- What a merged write is (`mapM` in `merge`). -/
def WrP (m0 : Loc → UInt8) (tg : Loc → Bool) (shared : Std.HashMap Loc Arg)
    (live : Array (Path × Arg)) (l : Loc) (e : Loc × Arg) (d : Dag) : Prop :=
  e.1 = l ∧ (∀ i (hi : i < live.size), PView live[i].1 shared l = none → tg l = false) ∧
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    (e.2.val V 8).toNat = cb V m0 (PView live[i0]!.1 shared) l

theorem wrP_mono {live : Array (Path × Arg)} {l : Loc} {e : Loc × Arg} {d d' : Dag}
    (hp : WrP m0 tg shared live l e d) (hs : d.Sub d') : WrP m0 tg shared live l e d' :=
  ⟨hp.1, hp.2.1, fun V mf hc => hp.2.2 V mf (hc.mono hs)⟩

/-- The merged per-byte guards (`wcond` or `rcond`) match the picked path's guards on every byte in `ls`. -/
theorem cond_fold_ok {live : Array (Path × Arg)} (getC : Path → Std.HashMap Loc Arg) :
    ∀ (ls : List Loc) (wc0 wc : Std.HashMap Loc Arg) (d d' : Dag),
    (ls.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
        let wcs := live.map fun (pe : Path × Arg) => (getC pe.1).getD l (Arg.imm 0)
        let g ← if wcs.all (· == Arg.imm 1) then pure (Arg.imm 1)
                else chain 1 (live.map fun (pe : Path × Arg) => pe.2) wcs
        pure (wc.insert l g)) wc0).run d = .ok (wc, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (∀ l ∈ ls, holds V (wc.getD l (.imm 0)) ↔ holds V ((getC live[i0]!.1).getD l (.imm 0))) ∧
      (∀ l, l ∉ ls → wc.get? l = wc0.get? l)
  | [], wc0, wc, d, d', h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => ⟨fun _ hl => by simp at hl, fun _ _ => rfl⟩⟩
  | l :: ls, wc0, wc, d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨wc1, d1, h1, h2⟩ := DM.bind_ok h
    have hgv : ∃ g, wc1 = wc0.insert l g ∧ d.Sub d1 ∧
        ∀ V mf, d1.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
          (holds V g ↔ holds V ((getC live[i0]!.1).getD l (.imm 0))) := by
      split at h1
      · rename_i hall
        obtain ⟨g, d2, hg, hpure⟩ := DM.bind_ok h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hg
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        refine ⟨Arg.imm 1, rfl, Dag.Sub.refl _, fun V mf _ i0 hpick => ?_⟩
        rw [Array.all_eq_true] at hall
        have h1' := hall i0 (by simpa using hpick.1)
        simp only [Array.getElem_map, beq_iff_eq] at h1'
        rw [getElem!_pos live i0 hpick.1, h1']
      · obtain ⟨g, d2, hg, hpure⟩ := DM.bind_ok h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        by_cases h0 : live.size = 0
        · have h0' : (live.map fun (pe : Path × Arg) => (getC pe.1).getD l (Arg.imm 0)).size - 1 = 0 := by
            simp [h0]
          unfold chain at hg; dsimp only at hg; rw [h0'] at hg
          simp only [List.range_zero, List.foldlM_nil] at hg
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hg
          exact ⟨_, rfl, Dag.Sub.refl _, fun _ _ _ i0 hp => by have := hp.1; omega⟩
        · obtain ⟨sc, vc⟩ := chain_val (by simp; omega) hg
          refine ⟨g, rfl, sc, fun V mf hc i0 hpick => ?_⟩
          have := vc V m0 mf hc i0 (by simp; exact hpick.1) (by simpa using hpick.2.1)
            (by simpa using hpick.2.2)
          rw [amap_get! hpick.1] at this
          simp only [holds, this]
    obtain ⟨g, rfl, s1, v1⟩ := hgv
    obtain ⟨s2, v2⟩ := cond_fold_ok getC ls (wc0.insert l g) wc d1 d' h2
    refine ⟨s1.trans s2, fun V mf hc i0 hpick => ?_⟩
    obtain ⟨hin, hout⟩ := v2 V mf hc i0 hpick
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩
    · by_cases hmem : l' ∈ ls
      · exact hin l' hmem
      · have el : l' = l := by
          rcases List.mem_cons.mp hl' with rfl | h'
          · rfl
          · exact (hmem h').elim
        subst el
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hout l' hmem]
        simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true, Option.getD_some]
        exact v1 V mf (hc.mono s2) i0 hpick
    · have hne : l' ≠ l := fun e => hl' (e ▸ List.mem_cons_self)
      have hnin : l' ∉ ls := fun h' => hl' (List.mem_cons_of_mem _ h')
      rw [hout l' hnin, Std.HashMap.get?_insert, show (l == l') = false by
        simp only [beq_eq_false_iff_ne]; exact fun e => hne e.symm]
      rfl

private theorem pk_inner : ∀ (ls : List (Nat × Arg)) (ks : Array Nat) (seen : Std.HashSet Nat),
    (∀ k ∈ seen, k ∈ ks) →
    let r := ls.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
      if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) (ks, seen)
    (∀ k ∈ r.2, k ∈ r.1) ∧ (∀ kv ∈ ls, kv.1 ∈ r.2) ∧ (∀ k ∈ ks, k ∈ r.1) ∧ (∀ k ∈ seen, k ∈ r.2)
  | [], ks, seen, h => ⟨h, by simp, fun _ h => h, fun _ h => h⟩
  | kv :: ls, ks, seen, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨a1, a2, a3, a4⟩ := pk_inner ls ks seen h
      refine ⟨a1, fun kv' hkv => ?_, a3, a4⟩
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact a4 _ (Std.HashSet.mem_iff_contains.mpr hx)
      · exact a2 kv' hkv
    · obtain ⟨a1, a2, a3, a4⟩ := pk_inner ls (ks.push kv.1) (seen.insert kv.1) (fun k hk => by
        rcases Std.HashSet.mem_insert.mp hk with h' | h'
        · simp only [beq_iff_eq] at h'; subst h'; exact Array.mem_push_self
        · exact Array.mem_push.mpr (.inl (h k h')))
      refine ⟨a1, fun kv' hkv => ?_, fun k hk => a3 k (Array.mem_push.mpr (.inl hk)),
        fun k hk => a4 k (Std.HashSet.mem_insert.mpr (.inr hk))⟩
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact a4 _ (Std.HashSet.mem_insert.mpr (.inl (by simp)))
      · exact a2 kv' hkv

private theorem pk_outer (i : Nat) : ∀ (ps : List (Path × Arg)) (ks : Array Nat) (seen : Std.HashSet Nat),
    (∀ k ∈ seen, k ∈ ks) →
    let r := ps.foldl (fun (os : Array Nat × Std.HashSet Nat) (pe : Path × Arg) =>
      pe.1.th.priv.allocs[i]!.bytes.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
        if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) os) (ks, seen)
    (∀ k ∈ r.2, k ∈ r.1) ∧ (∀ pe ∈ ps, ∀ kv ∈ pe.1.th.priv.allocs[i]!.bytes.toList, kv.1 ∈ r.2) ∧
    (∀ k ∈ seen, k ∈ r.2)
  | [], ks, seen, h => ⟨h, by simp, fun _ h => h⟩
  | x :: ps, ks, seen, h => by
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, -, b4⟩ := pk_inner x.1.th.priv.allocs[i]!.bytes.toList ks seen h
    obtain ⟨a1, a2, a3⟩ := pk_outer i ps _ _ b1
    refine ⟨a1, fun pe hpe kv hkv => ?_, fun k hk => a3 k (b4 k hk)⟩
    rcases List.mem_cons.mp hpe with rfl | hpe
    · exact a3 _ (b2 kv hkv)
    · exact a2 pe hpe kv hkv

private theorem privBytes_fold_ok {live : Array (Path × Arg)} {i : Nat} :
    ∀ (ks : List Nat) (m0m m : Std.HashMap Nat Arg) (d d' : Dag),
    (ks.foldlM (fun (m : Std.HashMap Nat Arg) k => do
        let vs := live.map fun (pe : Path × Arg) => pe.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)
        let v ← chain 8 (live.map fun (pe : Path × Arg) => pe.2) vs
        pure (m.insert k v)) m0m).run d = .ok (m, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (∀ k ∈ ks, (m.getD k (.imm 0)).val V 8 = (live[i0]!.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)).val V 8) ∧
      (∀ k, k ∉ ks → m.get? k = m0m.get? k)
  | [], m0m, m, d, d', h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => ⟨fun _ hk => by simp at hk, fun _ _ => rfl⟩⟩
  | k :: ks, m0m, m, d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨m1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨v, d2, hv, hpure⟩ := DM.bind_ok h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    have hcv : d.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
        v.val V 8 = (live[i0]!.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)).val V 8 := by
      by_cases h0 : live.size = 0
      · have h0' : (live.map fun (p, _) => p.th.priv.allocs[i]!.bytes.getD k (.imm 0)).size - 1 = 0 := by simp [h0]
        unfold chain at hv; dsimp only at hv; rw [h0'] at hv
        simp only [List.range_zero, List.foldlM_nil] at hv
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hv
        exact ⟨Dag.Sub.refl _, fun _ _ _ i0 hp => by have := hp.1; omega⟩
      · obtain ⟨sc, vc⟩ := chain_val (by simp; omega) hv
        refine ⟨sc, fun V mf hc i0 hpick => ?_⟩
        have := vc V m0 mf hc i0 (by simp; exact hpick.1) (by simpa using hpick.2.1) (by simpa using hpick.2.2)
        rw [amap_get! hpick.1] at this
        exact this
    obtain ⟨s2, v2⟩ := privBytes_fold_ok ks (m0m.insert k v) m d1 d' h2
    refine ⟨hcv.1.trans s2, fun V mf hc i0 hpick => ?_⟩
    obtain ⟨hin, hout⟩ := v2 V mf hc i0 hpick
    refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
    · by_cases hmem : k' ∈ ks
      · exact hin k' hmem
      · have ek : k' = k := by
          rcases List.mem_cons.mp hk' with rfl | h'
          · rfl
          · exact (hmem h').elim
        subst ek
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hout k' hmem]
        simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true, Option.getD_some]
        exact hcv.2 V mf (hc.mono s2) i0 hpick
    · have hne : k' ≠ k := fun e => hk' (e ▸ List.mem_cons_self)
      have hnin : k' ∉ ks := fun h' => hk' (List.mem_cons_of_mem _ h')
      rw [hout k' hnin, Std.HashMap.get?_insert, beq_false_of_ne (fun e => hne e.symm)]
      rfl

private def AllocP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (i : Nat) (sa : SAlloc) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ a : Sem.Alloc, AllocOK V live[i0]!.1.th.priv.allocs[i]! a → AllocOK V sa a

private theorem allocP_mono {live : Array (Path × Arg)} {i : Nat} {sa : SAlloc} {d d' : Dag}
    (hp : AllocP m0 live i sa d) (hs : d.Sub d') : AllocP m0 live i sa d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private theorem allocP_step {live : Array (Path × Arg)} {i : Nat} {d d' : Dag} {sa : SAlloc}
    (e : (mergeAlloc (live.map (·.2)) live i).run d = .ok (sa, d')) :
    d.Sub d' ∧ AllocP m0 live i sa d' := by
  unfold mergeAlloc at e
  dsimp only at e
  split at e
  rotate_left; · exact (DM.throw_ok (DM.bind_ok e).choose_spec.choose_spec.1).elim
  rename_i hasz
  obtain ⟨bytes, d1', hbytes, hpure'⟩ := DM.bind_ok e
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure'
  have hasz' : ∀ j (hj : j < live.size),
      live[j].1.th.priv.allocs[i]!.size = live[0]!.1.th.priv.allocs[i]!.size ∧
      live[j].1.th.priv.allocs[i]!.live = live[0]!.1.th.priv.allocs[i]!.live := by
    rw [Array.all_eq_true] at hasz
    intro j hj
    have h' := hasz j hj
    simpa [Bool.and_eq_true, beq_iff_eq] using h'
  obtain ⟨sb, vb⟩ := privBytes_fold_ok (m0 := m0) (live := live) (i := i) _ {} _ _ _ hbytes
  refine ⟨sb, fun V mf hc i0 hpick a ha => ?_⟩
  obtain ⟨hin, hout⟩ := vb V mf hc i0 hpick
  obtain ⟨hszeq, hlveq⟩ := hasz' i0 hpick.1
  rw [← getElem!_pos live i0 hpick.1] at hszeq hlveq
  refine ⟨ha.1, ha.2.1, hszeq ▸ ha.2.2.1, hlveq ▸ ha.2.2.2.1, fun j hj => ?_⟩
  have hj' : j < live[i0]!.1.th.priv.allocs[i]!.size := by dsimp only at hj; omega
  obtain ⟨hdat, hst1, hst2⟩ := ha.2.2.2.2 j hj'
  refine ⟨?_, hst1, hst2⟩
  rw [hdat]
  by_cases hk : j ∈ (live.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (p : Path × Arg) =>
      p.1.th.priv.allocs[i]!.bytes.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
        if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) os) (#[], {})).1.toList
  · rw [hin j hk]
  · have hnone_m : bytes.get? j = none := by
      rw [hout j hk]; simp
    have hnone_p : live[i0]!.1.th.priv.allocs[i]!.bytes.get? j = none := by
      cases hgp : live[i0]!.1.th.priv.allocs[i]!.bytes.get? j with
      | none => rfl
      | some v =>
        exfalso; apply hk
        obtain ⟨o1, o2, -⟩ := pk_outer i live.toList #[] {} (fun _ h => by simp at h)
        have hmem_l : live[i0]! ∈ live.toList := by
          rw [getElem!_pos live i0 hpick.1]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpick.1)
        have hmem_kv : (j, v) ∈ live[i0]!.1.th.priv.allocs[i]!.bytes.toList := by
          rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]; exact hgp
        exact Array.mem_toList_iff.mpr (o1 j (o2 _ hmem_l (j, v) hmem_kv))
    simp [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hnone_m, hnone_p]

/-- Merging `SPriv` across live paths at a barrier preserves `PrivOK`. -/
theorem mergePriv_ok {live : Array (Path × Arg)} {sp : SPriv} {d d' : Dag}
    (h : (mergePriv (live.map (·.2)) live).run d = .ok (sp, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ pm, PrivOK V live[i0]!.1.th.priv pm → PrivOK V sp pm := by
  unfold mergePriv at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hs1 : live.size = 1 := by simpa using h1
    refine ⟨Dag.Sub.refl _, fun V mf _ i0 hpick pm hpm => ?_⟩
    have hi0 : i0 = 0 := by have := hpick.1; omega
    subst hi0; exact hpm
  · split at h
    rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    rename_i hshape
    obtain ⟨allocs, d1, hallocs, hpure⟩ := DM.bind_ok h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    have hshape' : ∀ i (hi : i < live.size),
        live[i].1.th.priv.base = live[0]!.1.th.priv.base ∧
        live[i].1.th.priv.allocs.size = live[0]!.1.th.priv.allocs.size := by
      rw [Array.all_eq_true] at hshape
      intro i hi
      have h' := hshape i hi
      simpa [Bool.and_eq_true, beq_iff_eq] using h'
    obtain ⟨s1, hlen, valloc⟩ := DM.mapM_ok (AllocP m0 live)
      (fun _ _ _ _ e => allocP_step e) (fun _ _ _ _ hp hs => allocP_mono hp hs) _ _ _ _ hallocs
    refine ⟨s1, fun V mf hc i0 hpick pm hpm => ?_⟩
    obtain ⟨hbase, hsz⟩ := hshape' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hbase hsz
    refine ⟨hbase ▸ hpm.1, hbase ▸ hpm.2.1, by simp [hlen, ← hsz, hpm.2.2.1], fun i h1 h2 => ?_⟩
    have hi1 : i < allocs.length := by simpa using h1
    have hi2 : i < (List.range live[0]!.1.th.priv.allocs.size).length := by rw [← hlen]; exact hi1
    have hi_p : i < live[i0]!.1.th.priv.allocs.size := by rw [hsz]; simpa using hi2
    have hvi := valloc i hi1 hi2 V mf hc i0 hpick pm.mem.allocs[i]
      (by simp only [List.getElem_range]; rw [getElem!_pos _ i hi_p]; exact hpm.2.2.2 i hi_p h2)
    simpa [List.getElem_range] using hvi

private theorem stackOK_length {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    StackOK V sfs fs → sfs.length = fs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (stackOK_length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem stackOK_getElem {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    StackOK V sfs fs → ∀ i (h1 : i < sfs.length) (h2 : i < fs.length), FrameOK V sfs[i] fs[i]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => h.1
  | _ :: _, _ :: _, h, i + 1, h1, h2 => stackOK_getElem h.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

private theorem stackOK_of_getElem {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    sfs.length = fs.length → (∀ i (h1 : i < sfs.length) (h2 : i < fs.length), FrameOK V sfs[i] fs[i]) →
    StackOK V sfs fs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, hall =>
    ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
      stackOK_of_getElem (Nat.succ.inj hl) fun i h1 h2 =>
        hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

private def FrameRegP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (fi r : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (live[i0]!.1.th.stack[fi]!.regs.getD r .unset) v → SVOK V sv v

private theorem frameRegP_mono {live : Array (Path × Arg)} {fi r : Nat} {sv : SV} {d d' : Dag}
    (hp : FrameRegP m0 live fi r sv d) (hs : d.Sub d') : FrameRegP m0 live fi r sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private def FrameP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (fi : Nat) (sf : SFrame) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ f : Frame, FrameOK V live[i0]!.1.th.stack[fi]! f → FrameOK V sf f

private theorem frameP_mono {live : Array (Path × Arg)} {fi : Nat} {sf : SFrame} {d d' : Dag}
    (hp : FrameP m0 live fi sf d) (hs : d.Sub d') : FrameP m0 live fi sf d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private theorem frameP_step {live : Array (Path × Arg)} {fi : Nat} {d d' : Dag} {sf : SFrame}
    (e : (mergeFrame (live.map (·.2)) live fi).run d = .ok (sf, d')) :
    d.Sub d' ∧ FrameP m0 live fi sf d' := by
  unfold mergeFrame at e
  dsimp only at e
  split at e
  rotate_left; · exact (DM.throw_ok (DM.bind_ok e).choose_spec.choose_spec.1).elim
  rename_i hfsh
  obtain ⟨regs, d1', hregs, hpure'⟩ := DM.bind_ok e
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure'
  have hfsh' : ∀ j (hj : j < live.size),
      live[j].1.th.stack[fi]!.fn = live[0]!.1.th.stack[fi]!.fn ∧
      live[j].1.th.stack[fi]!.pc = live[0]!.1.th.stack[fi]!.pc ∧
      live[j].1.th.stack[fi]!.rdst = live[0]!.1.th.stack[fi]!.rdst ∧
      live[j].1.th.stack[fi]!.allocs = live[0]!.1.th.stack[fi]!.allocs ∧
      live[j].1.th.stack[fi]!.regs.size = live[0]!.1.th.stack[fi]!.regs.size := by
    rw [Array.all_eq_true] at hfsh
    intro j hj
    have h' := hfsh j hj
    simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using h'
  obtain ⟨sr, hrl, vr⟩ := DM.mapM_ok (FrameRegP m0 live fi)
    (fun r d sv d' e' => by
      obtain ⟨s', v'⟩ := mergeSV_ok e'
      refine ⟨s', fun V mf hc i0 hpick v hv => v' V m0 mf hc i0 (by simpa using hpick) v ?_⟩
      rw [amap_get! hpick.1]; exact hv)
    (fun _ _ _ _ hp hs => frameRegP_mono hp hs) _ _ _ _ hregs
  refine ⟨sr, fun V mf hc i0 hpick f hf => ?_⟩
  obtain ⟨hfn, hpc, hrd, hall, hrsz⟩ := hfsh' i0 hpick.1
  rw [← getElem!_pos live i0 hpick.1] at hfn hpc hrd hall hrsz
  refine ⟨hfn ▸ hf.fn, hpc ▸ hf.pc, ⟨by rw [List.size_toArray, hrl, List.length_range, ← hrsz, hf.regs.1], fun j h1 h2 => ?_⟩,
    hall ▸ hf.allocs, hrd ▸ hf.rdst⟩
  have hj1 : j < regs.length := by simpa using h1
  have hj2 : j < (List.range live[0]!.1.th.stack[fi]!.regs.size).length := by rw [← hrl]; exact hj1
  have hvr := vr j hj1 hj2 V mf hc i0 hpick f.regs[j]
  simp only [List.getElem_range] at hvr
  simp only [List.getElem_toArray]
  apply hvr
  have hjp : j < live[i0]!.1.th.stack[fi]!.regs.size := by rw [hf.regs.1]; exact h2
  simp only [Array.getD, hjp, dite_true]
  exact hf.regs.2 j hjp h2

/-- Merging call stacks across live paths at a barrier preserves `StackOK`. -/
theorem mergeStack_ok {live : Array (Path × Arg)} {stk : List SFrame} {d d' : Dag}
    (h : (mergeStack (live.map (·.2)) live).run d = .ok (stk, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ fs, StackOK V live[i0]!.1.th.stack fs → StackOK V stk fs := by
  unfold mergeStack at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hs1 : live.size = 1 := by simpa using h1
    refine ⟨Dag.Sub.refl _, fun V mf _ i0 hpick fs hfs => ?_⟩
    have hi0 : i0 = 0 := by have := hpick.1; omega
    subst hi0; exact hfs
  · split at h
    rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    rename_i hslen
    have hslen' : ∀ j (hj : j < live.size), live[j].1.th.stack.length = live[0]!.1.th.stack.length := by
      rw [Array.all_eq_true] at hslen
      intro j hj; simpa [beq_iff_eq] using hslen j hj
    obtain ⟨s1, hlen, vfr⟩ := DM.mapM_ok (FrameP m0 live)
      (fun _ _ _ _ e => frameP_step e) (fun _ _ _ _ hp hs => frameP_mono hp hs) _ _ _ _ h
    refine ⟨s1, fun V mf hc i0 hpick fs hfs => ?_⟩
    have hli0 := hslen' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hli0
    have hfslen : stk.length = fs.length := by
      rw [hlen, List.length_range, ← hli0, stackOK_length hfs]
    refine stackOK_of_getElem hfslen fun fi h1 h2 => ?_
    have hfi2 : fi < (List.range live[0]!.1.th.stack.length).length := by rw [← hlen]; exact h1
    have hfip : fi < live[i0]!.1.th.stack.length := by rw [hli0]; simpa using hfi2
    have hv := vfr fi h1 hfi2 V mf hc i0 hpick fs[fi]
      (by simp only [List.getElem_range]; rw [getElem!_pos _ fi hfip]; exact stackOK_getElem hfs fi hfip h2)
    simpa [List.getElem_range] using hv

private def CollArgP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (collArgs : Array (Array SV))
    (k : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (collArgs[i0]!.getD k .unset) v → SVOK V sv v

private theorem collArgP_mono {live : Array (Path × Arg)} {collArgs : Array (Array SV)}
    {k : Nat} {sv : SV} {d d' : Dag}
    (hp : CollArgP m0 live collArgs k sv d) (hs : d.Sub d') : CollArgP m0 live collArgs k sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

theorem mergeCollArgs_ok {live : Array (Path × Arg)} {collArgs : Array (Array SV)}
    (hcasz : collArgs.size = live.size) {n : Nat} {margs : List SV} {d d' : Dag}
    (h : ((List.range n).mapM fun k =>
        mergeSV (live.map (·.2)) (collArgs.map fun xs => xs.getD k .unset)).run d = .ok (margs, d')) :
    d.Sub d' ∧ margs.length = n ∧
    ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ (a3 : Array SV) (argsC : Array Val), collArgs[i0]! = a3 → a3.size = n →
        SVsOK V a3.toList argsC.toList → SVsOK V margs.toArray.toList argsC.toList := by
  obtain ⟨s, hlen, vm⟩ := DM.mapM_ok (CollArgP m0 live collArgs)
    (fun k dd sv dd' e => by
      obtain ⟨sm, v⟩ := mergeSV_ok e
      refine ⟨sm, fun V mf hc i0 hp w hw => ?_⟩
      refine v V m0 mf hc i0 ⟨by rw [Array.size_map, hcasz]; exact hp.1,
        fun hlt => hp.2.1 (by rw [Array.size_map, hcasz] at hlt; exact hlt), hp.2.2⟩ w ?_
      rw [amap_get! (by rw [hcasz]; exact hp.1)]; exact hw)
    (fun _ _ _ _ hp hs => collArgP_mono hp hs) _ _ _ _ h
  simp only [List.length_range] at hlen
  refine ⟨s, hlen, fun V mf hc i0 hp a3 argsC hca3 ha3sz hargsC => ?_⟩
  have hlenC : margs.toArray.toList.length = argsC.toList.length := by
    have htl : margs.toArray.toList = margs := rfl
    rw [htl, hlen, ← ha3sz, ← Array.length_toList, SVsOK.length hargsC]
  refine svsOK_of_getElem hlenC fun k hk1 hk2 => ?_
  have hk1' : k < margs.length := by simpa using hk1
  have hk2' : k < (List.range n).length := by simp; omega
  have hk_a3 : k < a3.size := by omega
  have hvk := vm k hk1' hk2' V mf hc i0 hp argsC.toList[k]
  simp only [List.getElem_range] at hvk
  simp only [List.getElem_toArray]
  apply hvk
  rw [hca3, Array.getD, dite_eq_left hk_a3]
  exact SVsOK.getElem hargsC k (by simpa using hk_a3) hk2

/-- Every non-empty condition array has an index selected by `chain`. -/
theorem exists_pick (V : Nat → PBV) (cs : Array Arg) :
    ∀ {n : Nat}, 0 < n → ∃ i0, Pick V cs n i0 := by
  suffices ∀ m k, 0 < m → (∀ i < k, ¬ holds V cs[i]!) → ∃ i0, k ≤ i0 ∧ Pick V cs (k + m) i0 by
    intro n hn
    obtain ⟨i0, _, hp⟩ := this n 0 hn (fun _ h => by omega)
    rw [Nat.zero_add] at hp
    exact ⟨i0, hp⟩
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k _ hprev
    cases m with
    | zero => exact ⟨k, Nat.le_refl _, ⟨by omega, fun h => by omega, hprev⟩⟩
    | succ m' =>
      by_cases hk : holds V cs[k]!
      · exact ⟨k, Nat.le_refl _, ⟨by omega, fun _ => hk, hprev⟩⟩
      · obtain ⟨i0, hge, hi1, hi2, hi3⟩ := ih (k + 1) (by omega) fun i hi => by
          by_cases hlt : i < k
          · exact hprev i hlt
          · have : i = k := by omega
            subst this; exact hk
        exact ⟨i0, by omega, by omega, fun h => hi2 (by omega), hi3⟩

/-- Lookup specification for building a `Std.HashMap` from an association list `ws`. -/
theorem wmap_fold_spec : ∀ (ws : List (Loc × Arg)) (m : Std.HashMap Loc Arg) (l : Loc) (Q : Arg → Prop),
    (∀ e ∈ ws, e.1 = l → Q e.2) →
    ((∃ e ∈ ws, e.1 = l) → ∃ b, (ws.foldl (fun m (k, v) => m.insert k v) m).get? l = some b ∧ Q b) ∧
    ((∀ e ∈ ws, e.1 ≠ l) → (ws.foldl (fun m (k, v) => m.insert k v) m).get? l = m.get? l)
  | [], m, l, _, _ => ⟨fun ⟨_, h, _⟩ => by simp at h, fun _ => rfl⟩
  | (k, v) :: ws, m, l, Q, hQ => by
    have hQ' : ∀ e ∈ ws, e.1 = l → Q e.2 := fun e he => hQ e (List.mem_cons_of_mem _ he)
    obtain ⟨h1, h2⟩ := wmap_fold_spec ws (m.insert k v) l Q hQ'
    refine ⟨fun ⟨e, he, hel⟩ => ?_, fun hne => ?_⟩
    · by_cases hrest : ∃ e' ∈ ws, e'.1 = l
      · exact h1 hrest
      · have hne' : ∀ e' ∈ ws, e'.1 ≠ l := fun e' he' h => hrest ⟨e', he', h⟩
        rcases List.mem_cons.mp he with rfl | he'
        · have hkl : k = l := hel
          subst hkl
          refine ⟨v, ?_, hQ (k, v) List.mem_cons_self rfl⟩
          simp only [List.foldl_cons, h2 hne', Std.HashMap.get?_insert, beq_self_eq_true, ↓reduceIte]
        · exact (hne' e he' hel).elim
    · rw [List.foldl_cons, h2 (fun e he => hne e (List.mem_cons_of_mem _ he)),
          Std.HashMap.get?_insert, show (k == l) = false by
            simp only [beq_eq_false_iff_ne]; exact hne (k, v) List.mem_cons_self]
      rfl

/-- Merging thread states across live paths (at a barrier, collective, or diamond join). -/
theorem mergeTh_ok {endAt0 : PEnd} {live : Array (Path × Arg)} {d3 d4 : Dag} {thM : STh}
    (hthM : (mergeTh endAt0 (live.map (·.2)) live).run d3 = .ok (thM, d4)) :
    d3.Sub d4 ∧
    (endAt0 ≠ .done → (∀ why, endAt0 ≠ .fault why) →
      ∀ V mf, d4.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
        ∀ th', GThOK V live[i0]!.1.th th' → GThOK V thM th') := by
  unfold mergeTh at hthM
  cases endAt0 with
  | done =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hthM
    exact ⟨Dag.Sub.refl _, fun h => (h rfl).elim⟩
  | fault why =>
    dsimp only at hthM
    split at hthM
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hthM).choose_spec.choose_spec.1).elim
    obtain ⟨regs, d4a, hregs, hthM⟩ := DM.bind_ok hthM
    obtain ⟨stk, d4b, hstk, hthM⟩ := DM.bind_ok hthM
    obtain ⟨priv, d4c, hpriv, hpure⟩ := DM.bind_ok hthM
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨s4a, _, _⟩ := DM.mapM_ok (RegP m0 live) (fun r d sv d' e => regP_step e)
      (fun _ _ _ _ hp hs => regP_mono hp hs) _ _ _ _ hregs
    obtain ⟨s4b, _⟩ := mergeStack_ok (m0 := m0) hstk
    obtain ⟨s4c, _⟩ := mergePriv_ok (m0 := m0) hpriv
    exact ⟨s4a.trans (s4b.trans s4c), fun _ h => (h why rfl).elim⟩
  | barrier prio line pc | coll site prio coll args0 dst pc | join fn jpc depth =>
    dsimp only at hthM
    split at hthM
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hthM).choose_spec.choose_spec.1).elim
    rename_i hstAll
    obtain ⟨regs, d4a, hregs, hthM⟩ := DM.bind_ok hthM
    obtain ⟨stk, d4b, hstk, hthM⟩ := DM.bind_ok hthM
    obtain ⟨priv, d4c, hpriv, hpure⟩ := DM.bind_ok hthM
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨s4a, hrl, vr⟩ := DM.mapM_ok (RegP m0 live) (fun r d sv d' e => regP_step e)
      (fun _ _ _ _ hp hs => regP_mono hp hs) _ _ _ _ hregs
    obtain ⟨s4b, vstk⟩ := mergeStack_ok (m0 := m0) hstk
    obtain ⟨s4c, vpriv⟩ := mergePriv_ok (m0 := m0) hpriv
    have hstAll' : ∀ j (hj : j < live.size),
        live[j].1.th.fn = live[0]!.1.th.fn ∧
        live[j].1.th.pc = live[0]!.1.th.pc ∧
        live[j].1.th.rdst = live[0]!.1.th.rdst ∧
        live[j].1.th.allocs = live[0]!.1.th.allocs ∧
        live[j].1.th.depth = live[0]!.1.th.depth ∧
        live[j].1.th.regs.size = live[0]!.1.th.regs.size ∧
        live[j].1.th.lane = live[0]!.1.th.lane := by
      rw [Array.all_eq_true] at hstAll
      intro j hj
      have h' := hstAll j hj
      simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using h'
    refine ⟨s4a.trans (s4b.trans s4c), fun _ _ V mf hc4 i0 hpick th' hg' => ?_⟩
    obtain ⟨hfn, hpc, hrd, hall, hdp, hrsz, hlane⟩ := hstAll' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hfn hpc hrd hall hdp hrsz hlane
    refine ⟨⟨hfn ▸ hg'.t.fn, hpc ▸ hg'.t.pc, ⟨by simp [hrl, ← hrsz, hg'.t.regs.1], fun j h1 h2 => ?_⟩,
      hall ▸ hg'.t.allocs, hrd ▸ hg'.t.rdst,
      vstk V mf (hc4.mono s4c) i0 hpick th'.t.stack hg'.t.stack,
      hdp ▸ hg'.t.depth, ?_, vpriv V mf hc4 i0 hpick th'.pm hg'.t.priv⟩,
      hg'.stage, hg'.spin, hg'.cap, hlane ▸ hg'.lane⟩
    · have hj : j < regs.length := by simpa using h1
      have hj' : j < (List.range live[0]!.1.th.regs.size).length := by rw [← hrl]; exact hj
      have := vr j hj hj' V mf (hc4.mono (s4b.trans s4c)) i0 hpick th'.t.regs[j]
      simp only [List.getElem_range] at this
      simp only [List.getElem_toArray]
      apply this
      have hjq : j < live[i0]!.1.th.regs.size := by rw [hg'.t.regs.1]; exact h2
      simp only [Array.getD, hjq, dite_true]
      exact hg'.t.regs.2 j hjq h2
    · refine Nat.le_trans hg'.t.steps ?_
      show live[i0]!.1.th.steps ≤ Array.foldl (fun m (x : Path × Arg) => max m x.1.th.steps) 0 live
      rw [← Array.foldl_toList, getElem!_pos live i0 hpick.1]
      exact (foldl_max_ge 0).2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hpick.1))

/-! ## Local diamond join merge (`tryMergeJoin`) -/

/-- Relative path condition: all conditions added to `q` after prefix length `nCond`. -/
def RelPC (V : Nat → PBV) (nCond : Nat) (q : Path) : Prop :=
  ∀ x ∈ q.conds.extract nCond q.conds.size, holds V x

theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_right (by omega)]
    congr 1; omega

theorem relPC_iff_pc {V : Nat → PBV} {base q : Path}
    (hex : ∃ cs, q.conds = base.conds ++ cs) (hpb : PC V base) :
    RelPC V base.conds.size q ↔ PC V q := by
  obtain ⟨cs, hcs⟩ := hex
  simp only [RelPC, PC, hcs, array_extract_append_right]
  constructor
  · intro hr x hx
    rcases Array.mem_append.mp hx with h1 | h2
    · exact hpb x h1
    · exact hr x h2
  · intro hq x hx
    exact hq x (Array.mem_append_right _ hx)

theorem mergeJoinOne_ok {nCond : Nat} {acc acc' : JAcc} {pe : Path × PEnd} {d d' : Dag}
    (h : (mergeJoinOne nCond acc pe).run d = .ok (acc', d')) :
    d.Sub d' ∧
    (∀ o ∈ acc.obls, o ∈ acc'.obls) ∧
    (∀ l, l ∈ acc'.reads ↔ l ∈ pe.1.reads ∨ l ∈ acc.reads) ∧
    (∀ r ∈ acc.regions, r ∈ acc'.regions) ∧ (∀ r ∈ pe.1.regions, r ∈ acc'.regions) ∧
    (∀ V mf, d'.Cons V m0 mf → (∀ o ∈ acc'.obls, holds V o.1) → (∀ o ∈ acc.obls, holds V o.1) ∧
      (RelPC V nCond pe.1 → (∀ o ∈ pe.1.obls, holds V o.1) ∧ ∀ why, pe.2 ≠ .fault why)) ∧
    ((∃ why, pe.2 = .fault why) → acc'.live = acc.live) ∧
    ((∀ why, pe.2 ≠ .fault why) → ∃ pc, acc'.live = acc.live.push (pe.1, pc) ∧
      (∀ V m0 mf, d'.Cons V m0 mf → (holds V pc ↔ RelPC V nCond pe.1))) := by
  obtain ⟨q, e⟩ := pe
  unfold mergeJoinOne at h
  obtain ⟨pc, d2, h1, hA⟩ := DM.bind_ok h
  clear h
  obtain ⟨s1, v1⟩ := all_val (DM.dm_ok h1)
  obtain ⟨obls, d3, h2, hB⟩ := DM.bind_ok hA
  clear hA
  obtain ⟨s2, v2⟩ := DM.foldlM_ok (q.obls.toList) (fun xs (obls : Array (Arg × String)) d =>
      (∀ o ∈ acc.obls, o ∈ obls) ∧
      ∀ V mf, d.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
        (∀ o ∈ acc.obls, holds V o.1) ∧ (holds V pc → ∀ o ∈ xs, holds V o.1))
    (fun xs x rest b d b' d' _ hp e => by
      obtain ⟨a, d4, e1, e2⟩ := DM.bind_ok e
      obtain ⟨he, rfl⟩ := DM.pure_ok e2
      obtain ⟨s, v⟩ := imp_val (DM.dm_ok e1)
      subst he
      refine ⟨s, fun o ho => Array.mem_push.mpr (.inl (hp.1 o ho)), fun V mf hc ho => ?_⟩
      have := hp.2 V mf (hc.mono s) fun o h => ho o (Array.mem_push.mpr (.inl h))
      refine ⟨this.1, fun hpc o ho' => ?_⟩
      rcases List.mem_append.mp ho' with h' | h'
      · exact this.2 hpc o h'
      · simp only [List.mem_singleton] at h'
        subst h'
        exact (v V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl))) hpc)
    q.obls.toList [] acc.obls d2 obls d3 rfl
    ⟨fun _ h => h, fun V mf _ ho => ⟨ho, fun _ o h => by simp at h⟩⟩ h2
  have hobl_sub : ∀ o ∈ acc.obls, o ∈ obls := v2.1
  have hpcv : ∀ V m0 mf, d3.Cons V m0 mf → (holds V pc ↔ RelPC V nCond q) := fun V m0 mf hc => by
    rw [v1 V m0 mf (hc.mono s2)]
    simp only [RelPC, Array.mem_toList_iff]
  have hobl : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      (∀ o ∈ acc.obls, holds V o.1) ∧ (RelPC V nCond q → ∀ o ∈ q.obls, holds V o.1) := by
    intro V mf hc ho
    have := v2.2 V mf hc ho
    refine ⟨this.1, fun hpc o h => this.2 ((hpcv V m0 mf hc).mpr hpc) o (by simpa using h)⟩
  have hrd : ∀ l, l ∈ q.reads.fold (·.insert ·) acc.reads ↔ l ∈ q.reads ∨ l ∈ acc.reads :=
    hs_fold_insert _ _
  by_cases hf : ∃ why, e = .fault why
  · obtain ⟨why, rfl⟩ := hf
    dsimp only at hB
    obtain ⟨n1, d4, h3, hC⟩ := DM.bind_ok hB
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hC
    obtain ⟨s3, v3⟩ := not1_val (DM.dm_ok h3)
    refine ⟨s1.trans (s2.trans s3), fun o ho => Array.mem_push.mpr (.inl (hobl_sub o ho)),
      hrd, fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun _ => rfl, fun hn => (hn why rfl).elim⟩
    have := hobl V mf (hc.mono s3) fun o h => ho o (Array.mem_push.mpr (.inl h))
    have hn := (v3 V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl)))
    exact ⟨this.1, fun hpc => (hn ((hpcv V m0 mf (hc.mono s3)).mpr hpc)).elim⟩
  · have hnf : ∀ why, e ≠ .fault why := fun why h => hf ⟨why, h⟩
    split at hB
    · exact (hnf _ rfl).elim
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
    refine ⟨s1.trans s2, hobl_sub, hrd,
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun ⟨why, hw⟩ => (hnf why hw).elim,
      fun _ => ⟨pc, rfl, hpcv⟩⟩
    have := hobl V mf hc ho
    exact ⟨this.1, fun hpc => ⟨this.2 hpc, hnf⟩⟩

/-- Invariant gathered while folding `mergeJoinOne` over diamond arm paths. -/
def JInv (m0 : Loc → UInt8) (nCond : Nat) (acc0 : JAcc) (xs : List (Path × PEnd)) (acc : JAcc) (d : Dag) : Prop :=
  (∀ o ∈ acc0.obls, o ∈ acc.obls) ∧
  (∀ l ∈ acc0.reads, l ∈ acc.reads) ∧ (∀ q ∈ xs, ∀ l ∈ q.1.reads, l ∈ acc.reads) ∧
  (∀ r ∈ acc0.regions, r ∈ acc.regions) ∧ (∀ q ∈ xs, ∀ r ∈ q.1.regions, r ∈ acc.regions) ∧
  (∀ V mf, d.Cons V m0 mf → (∀ o ∈ acc.obls, holds V o.1) →
    (∀ o ∈ acc0.obls, holds V o.1) ∧
    ∀ q ∈ xs, RelPC V nCond q.1 → (∀ o ∈ q.1.obls, holds V o.1) ∧ ∀ why, q.2 ≠ .fault why) ∧
  (∃ ys : List (Path × PEnd), ys.Sublist xs ∧ acc.live.toList.map (·.1) = ys.map (·.1) ∧
    (∀ q ∈ xs, (∀ why, q.2 ≠ .fault why) → q ∈ ys)) ∧
  (∀ i (h : i < acc.live.size), ∀ V mf, d.Cons V m0 mf →
    (holds V acc.live[i].2 ↔ RelPC V nCond acc.live[i].1))

theorem mergeJoin_fold {nCond : Nat} {acc0 a : JAcc} (hinitL : acc0.live = #[])
    {ps : List (Path × PEnd)} {d d' : Dag}
    (h : (ps.foldlM (mergeJoinOne nCond) acc0).run d = .ok (a, d')) :
    d.Sub d' ∧ JInv m0 nCond acc0 ps a d' := by
  refine DM.foldlM_ok ps (JInv m0 nCond acc0) ?_ ps [] acc0 d a d' rfl ?_ h
  · intro xs x rest acc d acc' d' _ hp e
    obtain ⟨ho0, hr0, hr1, hg0, hg1, hob1, ⟨ys, hsub, hmap, hin⟩, hlv1⟩ := hp
    obtain ⟨hs, hsubO, hrd, hrg0, hrg, hob, hf, hnf⟩ := mergeJoinOne_ok (m0 := m0) e
    refine ⟨hs, fun o ho => hsubO o (ho0 o ho), fun l hl => (hrd l).mpr (.inr (hr0 l hl)),
      ?_, fun r hr => hrg0 r (hg0 r hr), ?_, ?_, ?_, ?_⟩
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact (hrd l).mpr (.inr (hr1 q hq l hl))
      · simp only [List.mem_singleton] at hq; subst hq; exact (hrd l).mpr (.inl hl)
    · intro q hq r hr
      rcases List.mem_append.mp hq with hq | hq
      · exact hrg0 r (hg1 q hq r hr)
      · simp only [List.mem_singleton] at hq; subst hq; exact hrg r hr
    · intro V mf hc ho
      have h1 := hob V mf hc ho
      have h0 := hob1 V mf (hc.mono hs) h1.1
      refine ⟨h0.1, fun q hq hpc => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h0.2 q hq hpc
      · simp only [List.mem_singleton] at hq; subst hq; exact h1.2 hpc
    · by_cases hfx : ∃ why, x.2 = .fault why
      · have hlv := hf hfx
        refine ⟨ys, hsub.trans (List.sublist_append_left _ _), by rw [hlv]; exact hmap, fun q hq hq' => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hin q hq hq'
        · simp only [List.mem_singleton] at hq; subst hq
          obtain ⟨why, hw⟩ := hfx; exact (hq' why hw).elim
      · have hn : ∀ why, x.2 ≠ .fault why := fun why h => hfx ⟨why, h⟩
        obtain ⟨pc, hlv, _⟩ := hnf hn
        refine ⟨ys ++ [x], hsub.append (List.Sublist.refl _), by rw [hlv]; simp [hmap], fun q hq hq' => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact List.mem_append_left _ (hin q hq hq')
        · exact List.mem_append_right _ hq
    · intro i hi V mf hc
      by_cases hfx : ∃ why, x.2 = .fault why
      · have hlv := hf hfx
        have hi' : i < acc.live.size := by rw [← hlv]; exact hi
        have := hlv1 i hi' V mf (hc.mono hs)
        simp only [hlv]; exact this
      · obtain ⟨pc, hlv, hpc⟩ := hnf fun why h => hfx ⟨why, h⟩
        simp only [hlv, Array.size_push] at hi ⊢
        rw [Array.getElem_push]
        split
        · exact hlv1 i (by assumption) V mf (hc.mono hs)
        · exact hpc V m0 mf hc
  · refine ⟨fun _ h => h, fun _ h => h, fun _ h => by simp at h,
      fun _ h => h, fun _ h => by simp at h,
      fun _ _ _ ho => ⟨ho, fun _ h => by simp at h⟩,
      ⟨[], List.Sublist.slnil, by simp [hinitL], fun _ h => by simp at h⟩,
      fun i hi => by simp [hinitL] at hi⟩

end Merge

end AIRLean.Prove
