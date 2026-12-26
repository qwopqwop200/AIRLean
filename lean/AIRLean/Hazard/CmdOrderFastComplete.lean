import AIRLean.Hazard.CmdOrderKeys
import AIRLean.Hazard.CmdOrderFast

/-!
# The fast inter-dispatch verdict equals the specification

Proves the converse of `CmdOrderFast.verdictFast_sound`: under `KeysUnique` and `trackedOk`,
every verdict returned by `verdictFast` equals `CmdOrder.verdict` (`verdictFast_eq`).
-/

namespace AIRLean.CmdOrder
open Std

theorem ascB_pairwise : ∀ l : List Nat, ascB l = true → l.Pairwise (· < ·)
  | [], _ | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ascB_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem nodup_of_nodupB {l : List Nat} (h : nodupB l = true) : l.Nodup :=
  (List.mergeSort_perm l _).nodup_iff.mp ((ascB_pairwise _ h).imp Nat.ne_of_lt)

theorem keysUnique_of {t : Trace} (h : keysUniqueB t = true) : KeysUnique t := by
  simp only [keysUniqueB, Bool.and_eq_true] at h
  exact ⟨nodup_of_nodupB h.1, nodup_of_nodupB h.2⟩

theorem lookup_of_nodup {β : Type} : ∀ {l : List (Nat × β)} {p : Nat × β},
    (l.map Prod.fst).Nodup → p ∈ l → l.lookup p.1 = some p.2
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, _) :: l, p, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn; rw [List.lookup_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hk : (p.1 == k) = false := beq_eq_false_iff_ne.mpr fun he => hn.1 (he ▸ List.mem_map.mpr ⟨p, h, rfl⟩)
      rw [hk]; exact lookup_of_nodup hn.2 h

section Tables
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

theorem getD_of_toList {m : HashMap α (List β)} {k : α} {L : List β} (h : (k, L) ∈ m.toList) :
    m.getD k [] = L := by
  rw [HashMap.getD_eq_getD_getElem?, HashMap.mem_toList_iff_getElem?_eq_some.mp h]; rfl

end Tables

section Edges
variable (t : Trace) (mw : Op → Nat → Bool)

theorem cb_of (hk : KeysUnique t) {p : Nat × CBInfo} (h : p ∈ t.cbs) : t.cb p.1 = some p.2 :=
  lookup_of_nodup hk.1 h

theorem enc_of (hk : KeysUnique t) {p : Nat × EncInfo} (h : p ∈ t.encs) : t.enc p.1 = some p.2 :=
  lookup_of_nodup hk.2 h

theorem mem_encsOf {c : Nat} {p : Nat × EncInfo} :
    p ∈ (index t).encsOf.getD c [] ↔ p ∈ t.encs ∧ p.2.cb = c :=
  mem_group_map

theorem fence_ge {bv : Bool} {x y : Node} (h : (x, y) ∈ fenceEdges t (index t)) :
    GE t mw bv x y := by
  unfold fenceEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, index_fenceOrd,
    index_sameQEnc, mem_group_map, Prod.mk.injEq] at h
  obtain ⟨u, ⟨hu, hus⟩, w, ⟨⟨⟨hw, hws⟩, hf⟩, hne, hsq, hc⟩, rfl, rfl⟩ := h
  exact Or.inl ⟨hne, hsq, u, hu, w, hw, Option.isNone_iff_eq_none.mp hus,
    Option.isNone_iff_eq_none.mp hws, rfl, rfl, hf.symm, hc⟩

theorem uv_mem {f : Option Nat} {x : Nat} :
    x ∈ (group ((t.mlx.filter (·.upd)).filterMap fun m => m.v.map (m.fence, ·))).getD f [] ↔
      x ∈ updVals t f :=
  mem_uv_group t

theorem mlx_ge {bv : Bool} {x y : Node} (h : (x, y) ∈ mlxEdges t bv) : GE t mw bv x y := by
  unfold mlxEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_group_map, Prod.mk.injEq] at h
  obtain ⟨m2, ⟨hm2, hu2⟩, m1, ⟨⟨⟨hm1, hu1⟩, hf⟩, hne, hrel⟩, rfl, rfl⟩ := h
  refine Or.inr (Or.inr ⟨hne, m1, hm1, m2, hm2, hu1, by simpa using hu2, hf, rfl, rfl,
    fun v hv w hw => ?_⟩)
  rcases hrel v hv w hw with hr | ⟨hb, hr⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hb, by rw [← hr]; exact least_congr (fun _ => (uv_mem t).symm) w⟩

theorem signal_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ signalEdges t (index t)) : GE t mw bv x y := by
  unfold signalEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at h
  obtain ⟨g, hg, p, ⟨hp, hn⟩, rfl, rfl⟩ := h
  obtain ⟨hp, hcb⟩ := (mem_encsOf t).mp hp
  exact Or.inl ⟨g, hg, rfl, rfl, p.2, by simp [enc_of t hk hp], hcb, hn⟩

private theorem qCB_enc_of (hk : KeysUnique t) {q : Nat} {P : Nat → Bool}
    {f : Nat × EncInfo → Node × Node} {e : Node × Node}
    (h : e ∈ (((index t).cbsOfQ.getD q []).filter fun cb => cb.2.commit.any P).flatMap fun cb =>
        ((index t).encsOf.getD cb.1 []).map f) :
    ∃ p ∈ t.cbs, ∃ enc ∈ t.encs, e = f enc ∧ enc.2.cb = p.1 ∧
      t.enc enc.1 = some enc.2 ∧ t.cb p.1 = some p.2 ∧ p.2.q = q ∧
      ∃ k, p.2.commit = some k ∧ P k = true := by
  obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
  obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
  obtain ⟨hpc, _, hqq⟩ := (mem_cbsOfQ t).mp hp
  obtain ⟨enc, henc, he⟩ := List.mem_map.mp hql
  obtain ⟨heE, hecb⟩ := (mem_encsOf t).mp henc
  cases hk1 : p.2.commit with
  | none => simp [hk1] at hcm
  | some k =>
    simp only [hk1, Option.any_some] at hcm
    exact ⟨p, hpc, enc, heE, he.symm, hecb, enc_of t hk heE, cb_of t hk hpc, hqq, k, hk1, hcm⟩

theorem qSignal_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ qSignalEdges t (index t)) : GE t mw bv x y := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  by_cases hq0 : g.q = 0
  · simp [hq0] at h
  · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ite_false] at h
    obtain ⟨p, _, enc, _, he, hcb, henc, hpc, hqq, k, hk1, hcm⟩ := qCB_enc_of t hk h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Or.inr ⟨g, hg, rfl, rfl, hq0, enc.2, by simp [henc], p.2, by simp [hcb, hpc], hqq, k,
      by simp [hk1], decide_eq_true_eq.mp hcm⟩

theorem chain_mem : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.1 ∈ l ∧ q.2 ∈ l
  | [], _, h | [_], _, h => by simp [chain] at h
  | a :: b :: l, q, h => by
    unfold chain at h
    rcases List.mem_append.mp h with h | h
    · by_cases hab : a < b <;> simp [hab] at h; subst h; simp
    · obtain ⟨h1, h2⟩ := chain_mem (b :: l) q h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem value_ge {x y : Node} (h : (x, y) ∈ valueEdges (index t)) : GE t mw true x y := by
  unfold valueEdges at h; simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨p, hp, q, hq, rfl, rfl⟩ := h
  have hL := getD_of_toList hp
  obtain ⟨hq1, hq2⟩ := chain_mem _ q hq
  rw [List.mem_mergeSort, ← hL, mem_index_vals] at hq1 hq2
  exact ⟨rfl, rfl, chain_lt _ q hq, hq1, hq2⟩

theorem wait_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ waitEdges t (index t)) : GE t mw bv x y := by
  unfold waitEdges at h; obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  rw [least_congr (fun _ => mem_index_vals t) w.v] at h
  split at h
  · rename_i v hv
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨p, ⟨hp, hn⟩, rfl, rfl⟩ := h
    obtain ⟨hp, hcb⟩ := (mem_encsOf t).mp hp
    exact Or.inl ⟨w, hw, rfl, hv, p.2, by simp [enc_of t hk hp], hcb, hn⟩
  · exact absurd h List.not_mem_nil

theorem qWait_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ qWaitEdges t (index t)) : GE t mw bv x y := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  by_cases hq0 : w.q = 0
  · simp [hq0] at h
  · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ite_false] at h
    rw [least_congr (fun _ => mem_index_vals t) w.v] at h
    split at h
    · rename_i v hv
      obtain ⟨p, _, enc, _, he, hcb, henc, hpc, hqq, k, hk1, hcm⟩ := qCB_enc_of t hk h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨w, hw, rfl, hv, hq0, enc.2, by simp [henc], p.2, by simp [hcb, hpc], hqq, k,
        by simp [hk1], decide_eq_true_eq.mp hcm⟩
    · exact absurd h List.not_mem_nil

theorem step_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ stepEdges t (index t)) : GE t mw bv x y := by
  unfold stepEdges at h; simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i s hs
      obtain ⟨q, hq, he⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hq, hcb⟩ := (mem_encsOf t).mp hq
      exact ⟨q.2, by simp [enc_of t hk hq], p.2, by simp [hcb, cb_of t hk hp], hs⟩
    · exact absurd h List.not_mem_nil
  · obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp h
    rw [index_cb] at he
    obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨c, hc, hcs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Or.inl ⟨g, hg, rfl, rfl, c, by simp [hc], hcs⟩
  · obtain ⟨g, hg, he⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Or.inr (Or.inl ⟨g, hg, rfl, rfl, rfl⟩)
  · obtain ⟨g, hg, he⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Or.inr (Or.inr ⟨g, hg, rfl, rfl, rfl⟩)

end Edges

/-! ## The sweep only builds tracked edges -/

section Sweep
variable (W : Op → Bool) (k : Op → Nat)

/-- What `sweep` carries after the prefix `P`: the last writer of `P`, and readers of `P` after
all of `P`'s writers. -/
def SSound (P : List Op) (lw : Option Op) (rs : List Op) : Prop :=
  (match lw with
   | none => ∀ w ∈ P, W w = false
   | some w0 => w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) ∧
  ∀ r ∈ rs, r ∈ P ∧ W r = false ∧ ∀ w ∈ P, W w = true → k w < k r

/-- Core sweep soundness (without unused `none` arm, concluding `o ∈ S`), shared by
`CmdOrder.sweep_sound` and `CmdOrder.Exact.sweep_sound`. -/
theorem sweep_sound_exact : ∀ (S P : List Op) (lw : Option Op) (rs : List Op),
    (∀ w0 ∈ lw.toList, w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) →
    (∀ r ∈ rs, r ∈ P ∧ W r = false ∧ ∀ w ∈ P, W w = true → k w < k r) →
    (P ++ S).Pairwise (fun x y => k x < k y) → ∀ e ∈ sweep W S lw rs, ∃ o ∈ S, e.2 = .enc o.enc ∧
    ((∃ w ∈ P ++ S, W w = true ∧ k w < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' ≤ k w) ∧ e.1 = .enc w.enc) ∨
     (W o = true ∧ ∃ r ∈ P ++ S, W r = false ∧ k r < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' < k r) ∧ e.1 = .enc r.enc))
  | [], _, _, _, _, _, _, _, he => by simp [sweep] at he
  | x :: S, P, lw, rs, hlw, hrs, hp, e, he => by
    obtain ⟨_, hpS, hPS⟩ := List.pairwise_append.mp hp
    have hxS := List.pairwise_cons.mp hpS
    have hxP : ∀ w ∈ P, k w < k x := fun w hw => hPS w hw x List.mem_cons_self
    have inP : ∀ z ∈ P ++ x :: S, k z < k x → z ∈ P := fun z hz hlt => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have := hxS.1 z hz; omega
    have heq : P ++ [x] ++ S = P ++ x :: S := by simp
    unfold sweep at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      refine ⟨x, List.mem_cons_self, rfl, ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hyP, hyW, hymax⟩ := hlw y hy
        exact Or.inl ⟨y, List.mem_append_left _ hyP, hyW, hxP y hyP,
          fun w' hw' hW' hlt => hymax w' (inP w' hw' hlt) hW', rfl⟩
      · split at hy
        · obtain ⟨hyP, hyW, hyaft⟩ := hrs y hy
          exact Or.inr ⟨‹_›, y, List.mem_append_left _ hyP, hyW, hxP y hyP,
            fun w' hw' hW' hlt => hyaft w' (inP w' hw' hlt) hW', rfl⟩
        · simp at hy
    · have hlw' : ∀ w0 ∈ (if W x then some x else lw).toList,
          w0 ∈ P ++ [x] ∧ W w0 = true ∧ ∀ w ∈ P ++ [x], W w = true → k w ≤ k w0 := by
        cases hWx : W x
        · simp only [Bool.false_eq_true, ite_false]; intro w0 hw0
          obtain ⟨h0P, h0W, h0max⟩ := hlw w0 hw0
          refine ⟨List.mem_append_left _ h0P, h0W, fun w hw hW => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact h0max w hw hW
          · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
        · simp only [ite_true, Option.toList_some, List.mem_singleton]; rintro _ rfl
          refine ⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw _ => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact Nat.le_of_lt (hxP w hw)
          · rw [List.mem_singleton.mp hw]; exact Nat.le_refl _
      have hrs' : ∀ r ∈ (if W x then [] else x :: rs),
          r ∈ P ++ [x] ∧ W r = false ∧ ∀ w ∈ P ++ [x], W w = true → k w < k r := by
        cases hWx : W x
        · simp only [Bool.false_eq_true, ite_false]; intro r hr
          have wP : ∀ w ∈ P ++ [x], W w = true → w ∈ P := fun w hw hW =>
            (List.mem_append.mp hw).elim id fun h => by rw [List.mem_singleton.mp h, hWx] at hW; cases hW
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw hW => hxP w (wP w hw hW)⟩
          · obtain ⟨hrP, hrW, hraft⟩ := hrs r hr
            exact ⟨List.mem_append_left _ hrP, hrW, fun w hw hW => hraft w (wP w hw hW) hW⟩
        · simp
      have he' : e ∈ sweep W S (if W x then some x else lw) (if W x then [] else x :: rs) := by
        cases hWx : W x <;> simp only [hWx] at he ⊢ <;> exact he
      obtain ⟨o, ho, h2, hc⟩ := sweep_sound_exact S (P ++ [x]) _ _ hlw' hrs' (heq ▸ hp) e he'
      exact ⟨o, List.mem_cons_of_mem _ ho, h2, heq ▸ hc⟩

/-- **Every edge of the sweep is a tracked edge** of the whole list `L` (sorted strictly by `k`). -/
theorem sweep_sound (L : List Op) (hp : L.Pairwise (fun x y => k x < k y)) :
    ∀ (S P : List Op) (lw : Option Op) (rs : List Op), L = P ++ S → SSound W k P lw rs →
    ∀ e ∈ sweep W S lw rs, ∃ o ∈ L, e.2 = Node.enc o.enc ∧
      ((∃ w ∈ L, W w = true ∧ k w < k o ∧
          (∀ w' ∈ L, W w' = true → k w' < k o → k w' ≤ k w) ∧ e.1 = Node.enc w.enc) ∨
        (W o = true ∧ ∃ r ∈ L, W r = false ∧ k r < k o ∧
          (∀ w' ∈ L, W w' = true → k w' < k o → k w' < k r) ∧ e.1 = Node.enc r.enc)) := by
  rintro S P lw rs rfl hinv e he
  have hlw : ∀ w0 ∈ lw.toList, w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0 := by
    cases lw with
    | none => intro _ h; simp at h
    | some _ => intro w0 hw0; simp at hw0; subst hw0; exact hinv.1
  obtain ⟨o, ho, h2, hc⟩ := sweep_sound_exact W k S P lw rs hlw hinv.2 hp e he
  exact ⟨o, List.mem_append_right _ ho, h2, hc⟩

end Sweep

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem trackedE_of_trackedEdges (hok : trackedOk t (index t) = true) {e1 e2 : Nat}
    (h : (Node.enc e1, Node.enc e2) ∈ trackedEdges t mw (index t)) (hne : e1 ≠ e2) :
    TrackedE t mw e1 e2 := by
  unfold trackedEdges at h; obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
  have hpw : p.2.Pairwise (fun x y => tkey t x < tkey t y) := by
    simpa [index_tkey] using strictB_pairwise _ _ (List.all_eq_true.mp hok _ hp)
  unfold tgroups at hp; obtain ⟨⟨⟨q, u⟩, L0⟩, hL0, rfl⟩ := List.mem_map.mp hp
  have hL := getD_of_toList hL0
  have hS : ∀ o, o ∈ L0.mergeSort (fun a b => decide ((index t).tkey a ≤ (index t).tkey b)) ↔
      TUse t o u q := fun o => by rw [List.mem_mergeSort, ← hL]; exact mem_tgroup t
  obtain ⟨o, ho, hy, hcase⟩ := sweep_sound (fun o => mw o u) (tkey t) _ hpw _ [] none []
    (by simp) ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ _ he
  simp only [Node.enc.injEq] at hy; subst hy
  have hoT := (hS o).mp ho
  have hT : ∀ o', o' ∈ t.ops → TUse t o' u q → o' ∈ L0.mergeSort _ := fun o' _ h => (hS o').mpr h
  rcases hcase with ⟨w, hw, hW, hlt, hmax, he1⟩ | ⟨hWo, r, hr, hrW, hlt, haft, he1⟩
  · simp only [Node.enc.injEq] at he1; subst he1
    exact trackedE_of t mw hne hoT rfl (Or.inl ⟨w, ((hS w).mp hw).1,
      ⟨(hS w).mp hw, hW, hlt, fun o' ho' hU hW' hl => hmax o' (hT o' ho' hU) hW' hl⟩, rfl⟩)
  · simp only [Node.enc.injEq] at he1; subst he1
    exact trackedE_of t mw hne hoT rfl (Or.inr ⟨hWo, r, ((hS r).mp hr).1, (hS r).mp hr, hrW, hlt, rfl,
      fun o' ho' hU hW' hl => haft o' (hT o' ho' hU) hW' hl⟩)

theorem tracked_ge (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node} (hne : x ≠ y)
    (h : (x, y) ∈ trackedEdges t mw (index t)) : GE t mw bv x y := by
  unfold trackedEdges at h; obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
  have hpw : p.2.Pairwise (fun x y => tkey t x < tkey t y) := by
    simpa [index_tkey] using strictB_pairwise _ _ (List.all_eq_true.mp hok _ hp)
  obtain ⟨o, _, hy, hcase⟩ := sweep_sound _ (tkey t) _ hpw _ [] none []
    (by simp) ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ _ he
  have ⟨e1, e2, hx, hy'⟩ : ∃ e1 e2, x = .enc e1 ∧ y = .enc e2 := by
    rcases hcase with ⟨w, _, _, _, _, hx⟩ | ⟨_, r, _, _, _, _, hx⟩
    · exact ⟨w.enc, o.enc, hx, hy⟩
    · exact ⟨r.enc, o.enc, hx, hy⟩
  subst hx hy'
  exact Or.inr (Or.inl (trackedE_of_trackedEdges t mw hok (List.mem_flatMap.mpr ⟨p, hp, he⟩) (fun heq => hne (by rw [heq]))))

/-- **Every built edge is a `GE` edge** (the converse of `ge_plus`). -/
theorem edge_ge (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {bv : Bool}
    {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) : GE t mw bv x y := by
  unfold edgeList at h; obtain ⟨h, hne⟩ := List.mem_filter.mp h
  have hne : x ≠ y := by simpa using hne
  simp only [List.mem_append] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact fence_ge t mw h
  · exact tracked_ge t mw hok hne h
  · exact mlx_ge t mw h
  · exact signal_ge t mw hk h
  · exact qSignal_ge t mw hk h
  · cases bv
    · simp at h
    · simp only [ite_true] at h; exact value_ge t mw h
  · exact wait_ge t mw hk h
  · exact qWait_ge t mw hk h
  · exact step_ge t mw hk h

end Tracked

/-! ## Searches hold only reachable nodes -/

section Search

theorem foldl_insert_contains : ∀ (l : List Node) (s : HashSet Node) (y : Node),
    (l.foldl (fun s y => s.insert y) s).contains y = true → y ∈ l ∨ s.contains y = true
  | [], _, _, h => Or.inr h
  | x :: l, s, y, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_contains l _ y h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rw [HashSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl (by rw [eq_of_beq h]; exact List.mem_cons_self)
      · exact Or.inr h

/-- An invariant closed under the edges holds of every node the search inserts. -/
theorem search_inv {adj : HashMap Node (List Node)} (P : Node → Prop)
    (hP : ∀ x y, P x → y ∈ adj.getD x [] → P y) :
    ∀ (n : Nat) (q : List Node) (s : HashSet Node), (∀ y ∈ q, P y) →
      (∀ y, s.contains y = true → P y) → ∀ y, (search adj n q s).contains y = true → P y
  | 0, _, _, _, hs => hs
  | _ + 1, [], _, _, hs => hs
  | n + 1, x :: rest, s, hq, hs => by
    unfold search
    have hys : ∀ y ∈ (adj.getD x []).filter fun y => !s.contains y, P y :=
      fun y hy => hP x y (hq x List.mem_cons_self) (List.mem_filter.mp hy).1
    exact search_inv P hP n _ _
      (fun y hy => (List.mem_append.mp hy).elim (hys y) fun hy => hq y (List.mem_cons_of_mem _ hy))
      (fun y hy => (foldl_insert_contains _ s y hy).elim (hys y) (hs y))

theorem reach_inv {adj : HashMap Node (List Node)} {fuel : Nat} {start : List Node}
    {s : HashSet Node} (h : reach adj fuel start = .ok s) (P : Node → Prop)
    (hP : ∀ x y, P x → y ∈ adj.getD x [] → P y) (hst : ∀ y ∈ start, P y) :
    ∀ y, s.contains y = true → P y := by
  unfold reach at h; dsimp only at h; split at h
  · cases h
    exact search_inv P hP _ _ _ hst fun y hy => (foldl_insert_contains _ _ y hy).elim (hst y) (by simp)
  · cases h

end Search

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool)

theorem succ_edge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).succ.getD x []) :
    (x, y) ∈ edgeList t mw (index t) bv := mem_group.mp h

theorem pred_edge {bv : Bool} {x y : Node} (h : x ∈ (graph t mw (index t) bv).pred.getD y []) :
    (x, y) ∈ edgeList t mw (index t) bv := by
  obtain ⟨e, he, hxy⟩ := List.mem_map.mp (mem_group.mp h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact he

/-- A checked forward search from the successors of `x` holds exactly the nodes a path from `x`
reaches. -/
theorem fwd_iff (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node}
    {F : HashSet Node}
    (h : reach (graph t mw (index t) bv).succ (graph t mw (index t) bv).fuel
      ((graph t mw (index t) bv).succ.getD x []) = .ok F) (y : Node) :
    F.contains y = true ↔ Plus (GE t mw bv) x y :=
  ⟨reach_inv h (fun y => Plus (GE t mw bv) x y)
      (fun _ _ hx hy => Plus.tail hx (edge_ge t mw hk hok (succ_edge t mw hy)))
      (fun _ hy => Plus.single (edge_ge t mw hk hok (succ_edge t mw hy))) y,
    reach_fwd t mw hok h y⟩

/-- A checked backward search from `x` holds exactly the nodes that reach `x`. -/
theorem bwd_iff (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node}
    {B : HashSet Node}
    (h : reach (graph t mw (index t) bv).pred (graph t mw (index t) bv).fuel [x] = .ok B)
    (y : Node) : B.contains y = true ↔ Star (GE t mw bv) y x :=
  ⟨reach_inv h (fun y => Star (GE t mw bv) y x)
      (fun _ _ hx hy => Star.head (edge_ge t mw hk hok (pred_edge t mw hy)) hx)
      (fun _ hy => by rw [List.mem_singleton.mp hy]; exact Star.refl _) y,
    reach_bwd t mw hok h y⟩

theorem step_of_nodes {s : Nat} (h : Node.step s ∈ nodes t) : s ∈ stepTimes t := by
  simp [nodes] at h; exact h

/-- A host step that reaches an encoder is a step of `stepTimes`. -/
theorem step_of_star {bv : Bool} {s e : Nat} (h : Star (GE t mw bv) (.step s) (.enc e)) :
    s ∈ stepTimes t := by
  rcases Star.head_cases h with h | ⟨_, hz, _⟩
  · cases h
  · exact step_of_nodes t (source_mem t mw hz)

theorem stepMax_spec : ∀ (l : List Node) (m : Nat),
    l.foldl (fun m x => match x with | .step k => max m k | _ => m) m = m ∨
    ∃ k, Node.step k ∈ l ∧ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m = k
  | [], _ => Or.inl rfl
  | x :: l, m => by
    rw [List.foldl_cons]
    rcases stepMax_spec l _ with h | ⟨k, hk, h⟩
    · rw [h]; cases x with
      | step k =>
        rcases Nat.le_total m k with hmk | hmk
        · exact Or.inr ⟨k, List.mem_cons_self, by simp [Nat.max_eq_right hmk]⟩
        · exact Or.inl (by simp [Nat.max_eq_left hmk])
      | _ => exact Or.inl rfl
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem lt_stepMax {h : Nat} {l : List Node} (hl : h < stepMax l) :
    ∃ s, Node.step s ∈ l ∧ h < s := by
  have hs : stepMax l = 0 ∨ ∃ k, Node.step k ∈ l ∧ stepMax l = k := stepMax_spec l 0
  rcases hs with he | ⟨k, hk, he⟩
  · omega
  · exact ⟨k, hk, he ▸ hl⟩

private theorem hopR_of_hopF {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm'.getD c [] → x ∈ tm c) {B : HashSet Node} {x : Nat} {b : Op}
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (hop : hopF (index t) tm' (stepMax B.toList) x b = true) :
    HopR t (Star (GE t mw bv)) tm x b := by
  unfold hopF at hop; rw [index_enc] at hop; split at hop
  · rename_i i hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hop
    obtain ⟨hcb, hh, hhm, hcase⟩ := hop
    refine ⟨i, by simp [hi], hcb, hh, htm _ _ hhm, ?_⟩
    rcases hcase with hc | hc
    · left; rw [index_cb] at hc; split at hc
      · rename_i k hk; obtain ⟨c, hc', hck⟩ := Option.bind_eq_some_iff.mp hk
        exact ⟨c, by simp [hc'], k, by simp [hck], by simpa using hc⟩
      · cases hc
    · right; obtain ⟨s, hs, hlt⟩ := lt_stepMax hc
      have hsb := hB _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hs))
      exact ⟨s, step_of_star t mw hsb, hlt, hsb⟩
  · cases hop

/-- **`reachF` decides `ReachR`** (the converse of `reachF_of`). -/
theorem reachR_of_reachF {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm'.getD c [] → x ∈ tm c) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : reachF (index t) tm' F B a b = true) : ReachR t mw (Star (GE t mw bv)) bv tm a b := by
  unfold reachF at h; simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨x, hx, hop⟩
  · obtain ⟨z, hz, hzb⟩ := (hF _ h).head_star
    exact Or.inl ⟨z, target_mem t mw hz, hz, hzb⟩
  · have hax : Star (GE t mw bv) (.enc a.enc) (.enc x) := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Star.refl _
      · obtain ⟨n, hn, hnx⟩ := List.mem_filterMap.mp hx
        cases n <;> cases hnx
        exact (hF _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hn))).star
    have hhop := hopR_of_hopF t mw htm hB hop
    exact Or.inr ⟨x, enc_mem_keys t hhop.choose_spec.1, hax, hhop⟩

theorem m4Ord_of_m4OrdF {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm'.getD c [] → x ∈ tm c) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : m4OrdF t (index t) tm' F B a b = true) : M4Ord t mw (Star (GE t mw bv)) bv tm a b := by
  unfold m4OrdF at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hc, hne⟩, hbody⟩ := h
  refine ⟨hc, hne, ?_⟩
  rcases hbody with (hd | ⟨em, hem, hneb, ⟨hout, hr⟩ | ⟨hout, hop⟩⟩) | ⟨em, hem, ⟨hnea, hfe⟩, hin⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl ⟨em, hem, hneb, Or.inl ⟨hout, hB _ hr⟩⟩)
  · exact Or.inr (Or.inl ⟨em, hem, hneb, Or.inr ⟨hout, hopR_of_hopF t mw htm hB hop⟩⟩)
  · obtain ⟨z, hz, hze⟩ := (hF _ hfe).head_star
    exact Or.inr (Or.inr ⟨em, hem, hnea, ⟨z, target_mem t mw hz, hz, hze⟩, hin⟩)

/-- **`mayF` decides `MayReachR`** (the converse of `mayF_of`). -/
theorem mayReachR_of_mayF {B : HashSet Node} {a b : Op}
    (hB : ∀ y, B.contains y = true → Star (GE t mw false) y (.enc a.enc))
    (h : mayF (index t) B b = true) : MayReachR t (Star (GE t mw false)) b a := by
  unfold mayF at h; obtain ⟨x, hx, hm⟩ := List.any_eq_true.mp h
  have hxB := hB x (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hx))
  cases x with
  | enc e =>
    simp only [index_enc] at hm; split at hm
    · rename_i ib hib; obtain ⟨i, hi, hle⟩ := List.any_eq_true.mp hm
      exact Or.inl ⟨ib, by simp [hib], (e, i), mem_group.mp hi, by simpa using hle, hxB⟩
    · cases hm
  | ev => cases hm
  | step s => exact Or.inr ⟨s, step_of_star t mw hxB, by simpa using hm, hxB⟩

theorem hostTimes_of_hostList (hk : KeysUnique t) {c x : Nat} (h : (c, x) ∈ hostList t) :
    x ∈ hostTimes t c := by
  unfold hostList at h; unfold hostTimes
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · apply List.mem_append_left
      obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [cb_of t hk hp, hy]
    · apply List.mem_append_right
      obtain ⟨hv, hm, h⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hg, hc⟩ := List.mem_filter.mp hg
      obtain ⟨hg', hev⟩ := mem_group_map.mp hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, hostEvSafeF_eq, encsBeforeF_eq, table_get] at hc
      simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      exact ⟨hv, ⟨hm, Or.inl ⟨g, hg', ⟨⟨⟨⟨⟨⟨rfl, hc.1.1.1.1⟩, hc.1.1.1.2⟩, hc.1.1.2⟩, hev⟩, hc.1.2⟩, hc.2⟩⟩⟩, rfl⟩
  · apply List.mem_append_right
    obtain ⟨hv, hm, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨hg1, hc⟩ := List.mem_filter.mp hg
    obtain ⟨hg', hev⟩ := mem_group_map.mp hg1
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hp1, hcm⟩ := List.mem_filter.mp hp
    obtain ⟨hp', hq0, hqq⟩ := (mem_cbsOfQ t).mp hp1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Bool.and_eq_true, hostEvSafeF_eq] at hcm
    simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true]
    refine ⟨hv, ⟨hm, Or.inr ⟨g, hg', ?_⟩⟩, rfl⟩
    rw [cb_of t hk hp']
    have hgq0 : g.q ≠ 0 := hqq ▸ hq0
    rw [hev] at hcm
    simp [hqq, hgq0, hcm.1, hcm.2, hev, hc.1.1, hc.1.2, hc.2]

theorem index_host (hk : KeysUnique t) {c x : Nat} (h : x ∈ (index t).host.getD c []) :
    x ∈ hostTimes t c := hostTimes_of_hostList t hk (mem_group.mp h)

theorem index_lax (hk : KeysUnique t) {c x : Nat} (h : x ∈ (index t).lax.getD c []) :
    x ∈ laxTimes t c := by
  rcases List.mem_append.mp (mem_group.mp h) with h | h
  · exact List.mem_append_left _ (hostTimes_of_hostList t hk h)
  · apply List.mem_append_right
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [doneTimes, cb_of t hk hp, hy]

/-- `pick` is `verdictR`'s choice. -/
theorem pick_eq {o w : Bool} {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (ho : o = true ↔ P)
    (hw : w = true ↔ Q) :
    pick o w = if P then .ordered else if Q then .serialized else .unordered := by
  unfold pick; by_cases hP : P
  · simp [hP, ho.mpr hP]
  · have ho' : o = false := by cases h : o <;> simp_all
    by_cases hQ : Q
    · simp [hP, ho', hQ, hw.mpr hQ]
    · have hw' : w = false := by cases h : w <;> simp_all
      simp [hP, ho', hQ, hw']

/-- **The fast verdict is the specification.** -/
theorem verdictFast_eq (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {a b : Op}
    {u : Nat} {v : Verdict}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok v) :
    v = verdict t mw a b u := by
  unfold verdictFast at h; dsimp only at h; unfold verdict verdictR
  split at h
  · rename_i hc; cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    split
    · rfl
    · refine absurd (Or.inl ?_) ‹_›
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr ⟨hc.1, Or.inl hc.2⟩
  rename_i hsc; split at h
  · rename_i ft bt ff bf hft hbt hff hbf; cases h
    have hFt := fwd_iff t mw hk hok hft; have hBt := bwd_iff t mw hk hok hbt
    have hFf := fwd_iff t mw hk hok hff; have hBf := bwd_iff t mw hk hok hbf
    have mkR : ∀ {bv} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)} {F B : HashSet Node} {x y : Op},
        (∀ c z, z ∈ tm'.getD c [] → z ∈ tm c) → (∀ c z, z ∈ tm c → z ∈ tm'.getD c []) →
        (∀ z, F.contains z = true ↔ Plus (GE t mw bv) (.enc x.enc) z) →
        (∀ z, B.contains z = true ↔ Star (GE t mw bv) z (.enc y.enc)) →
        (reachF (index t) tm' F B x y = true ↔ ReachR t mw (Star (GE t mw bv)) bv tm x y) :=
      fun h1 h2 hF hB => ⟨reachR_of_reachF t mw h1 (fun z => (hF z).mp) (fun z => (hB z).mp),
                          reachF_of t mw h2 (fun z => (hF z).mpr) (fun z => (hB z).mpr)⟩
    have mkM : ∀ {bv} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)} {F B : HashSet Node} {x y : Op},
        (∀ c z, z ∈ tm'.getD c [] → z ∈ tm c) → (∀ c z, z ∈ tm c → z ∈ tm'.getD c []) →
        (∀ z, F.contains z = true ↔ Plus (GE t mw bv) (.enc x.enc) z) →
        (∀ z, B.contains z = true ↔ Star (GE t mw bv) z (.enc y.enc)) →
        (m4OrdF t (index t) tm' F B x y = true ↔ M4Ord t mw (Star (GE t mw bv)) bv tm x y) :=
      fun h1 h2 hF hB => ⟨m4Ord_of_m4OrdF t mw h1 (fun z => (hF z).mp) (fun z => (hB z).mp),
                          m4OrdF_of t mw h2 (fun z => (hF z).mpr) (fun z => (hB z).mpr)⟩
    have ih : ∀ c z, z ∈ (index t).host.getD c [] → z ∈ hostTimes t c := fun _ _ => index_host t hk
    have hi : ∀ c z, z ∈ hostTimes t c → z ∈ (index t).host.getD c [] := fun _ _ => host_index t
    have il : ∀ c z, z ∈ (index t).lax.getD c [] → z ∈ laxTimes t c := fun _ _ => index_lax t hk
    have li : ∀ c z, z ∈ laxTimes t c → z ∈ (index t).lax.getD c [] := fun _ _ => lax_index t
    have r1 := mkR ih hi hFt hBt; have r2 := mkR il li hFt hBt
    have r3 := mkR ih hi hFf hBf; have r4 := mkR il li hFf hBf
    have m1 := mkM ih hi hFt hBt; have m2 := mkM il li hFt hBt
    have m3 := mkM ih hi hFf hBf; have m4 := mkM il li hFf hBf
    have r5 : mayF (index t) bf b = true ↔ MayReachR t (Star (GE t mw false)) b a :=
      ⟨mayReachR_of_mayF t mw (fun y => (hBf y).mp), mayF_of t mw (fun y => (hBf y).mpr)⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq, not_or, not_and] at hsc
    refine pick_eq ?_ ?_
    · unfold FwdOrd RevOrd
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, r1, r3, r5, m1, m3, or_assoc]
      by_cases hab : a.enc = b.enc <;> simp [hab, hsc.1, hsc.2]
    · unfold FwdWeak RevWeak
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, r2, r4, r5, m2, m4, and_assoc, or_assoc]
  all_goals cases h

end Verdict

end AIRLean.CmdOrder
