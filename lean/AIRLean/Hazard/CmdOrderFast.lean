import AIRLean.Hazard.CmdOrderFastDefs
import AIRLean.Hazard.CmdOrder

/-!
# Deciding `CmdOrder.verdict` on whole recordings

Soundness of the linear-time hash-table / BFS implementation `verdictFast` and cached variant
`verdictFastCached` against `CmdOrder.verdict`, plus certified DAG acyclicity (`acyclic_of_acyclicB`)
and O(1) dual-rank non-reachability (`dualRank_not_ge_plus`).
-/

namespace AIRLean.CmdOrder
open Std

/-! ## Proofs: hash-table helpers -/

section Tables
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

theorem mem_foldl_group (k : α) (v : β) : ∀ (l : List (α × β)) (m : HashMap α (List β)),
    v ∈ (l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m).getD k [] ↔
      v ∈ m.getD k [] ∨ (k, v) ∈ l
  | [], m => by simp
  | (k', v') :: l, m => by
    rw [List.foldl_cons, mem_foldl_group k v l, HashMap.getD_insert]
    by_cases h : k' = k
    · subst h; simp only [beq_self_eq_true, ite_true, List.mem_cons, Prod.mk.injEq, true_and]; grind
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq]; grind

theorem mem_group {l : List (α × β)} {k : α} {v : β} : v ∈ (group l).getD k [] ↔ (k, v) ∈ l := by
  unfold group; rw [mem_foldl_group]; simp

theorem mem_group_map {l : List β} {f : β → α} {k : α} {x : β} :
    x ∈ (group (l.map fun y => (f y, y))).getD k [] ↔ x ∈ l ∧ f x = k := by
  rw [mem_group, List.mem_map]
  exact ⟨fun ⟨y, hy, he⟩ => by obtain ⟨hf, rfl⟩ := Prod.mk.inj he; exact ⟨hy, hf⟩,
         fun ⟨hx, hf⟩ => ⟨x, hx, by simp [hf]⟩⟩

theorem all_group_map {l : List β} {f : β → α} {k : α} {p : β → Bool} :
    ((group (l.map fun y => (f y, y))).getD k []).all p = l.all (fun y => f y != k || p y) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, mem_group_map, Bool.or_eq_true, bne_iff_ne]; grind

theorem group_toList {l : List (α × β)} {k : α} {v : β} (h : (k, v) ∈ l) :
    (k, (group l).getD k []) ∈ (group l).toList := by
  rw [HashMap.mem_toList_iff_getElem?_eq_some]
  have hv : v ∈ (group l).getD k [] := mem_group.mpr h
  rw [HashMap.getD_eq_getD_getElem?] at hv ⊢
  cases hx : (group l)[k]? with
  | none => rw [hx] at hv; simp at hv
  | some _ => rfl

theorem table_get : ∀ (l : List (α × β)) (k : α), (table l)[k]? = l.lookup k
  | [], _ => by simp [table]
  | (k', v') :: l, k => by
    have ih := table_get l k
    unfold table at ih ⊢
    rw [List.foldr_cons, HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases h : k = k'
    · subst h; simp
    · simp [beq_eq_false_iff_ne.mpr (Ne.symm h), beq_eq_false_iff_ne.mpr h]

end Tables

/-! ## Proofs: the tables -/

section IndexLemmas
variable (t : Trace)

theorem index_cb (c : Nat) : (index t).cb[c]? = t.cb c := table_get t.cbs c
theorem index_enc (e : Nat) : (index t).enc[e]? = t.enc e := table_get t.encs e
theorem index_encQ (e : Nat) : (index t).encQ e = encQueued t e := by
  simp only [Index.encQ, index_cb, index_enc, encQueued, queuedOf]
theorem index_sameQEnc (e1 e2 : Nat) : (index t).sameQEnc e1 e2 = sameQueueEnc t e1 e2 := by
  simp only [Index.sameQEnc, sameQueueEnc, index_enc, index_cb]; rfl
theorem index_fenceOrd (u w : FenceEv) : (index t).fenceOrd u w = fenceOrder t u w := by
  simp only [Index.fenceOrd, fenceOrder, index_enc, index_cb, queuedOf]; rfl
theorem index_useQ (o : Op) (u : Nat) : (index t).useQ t o u = useQ t o u := by
  unfold Index.useQ useQ; rw [index_cb, index_enc]; rfl
theorem index_tkey (o : Op) : (index t).tkey o = tkey t o := by
  simp only [Index.tkey, index_cb, tkey, qpos, queuedOf]; rfl
theorem index_eventsMonotonic : (index t).eventsMonotonic = eventsMonotonicB t := rfl

theorem mem_index_vals {ev v : Nat} : v ∈ (index t).vals.getD ev [] ↔ v ∈ vals t ev := by
  show v ∈ (group _).getD ev [] ↔ _
  rw [mem_group]
  simp only [vals, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, beq_iff_eq]; grind

theorem encsOf_index {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) :
    (e, i) ∈ (index t).encsOf.getD i.cb [] :=
  mem_group_map.mpr ⟨h, rfl⟩

theorem encsAll_index {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) :
    i ∈ (index t).encsAll.getD e [] := mem_group.mpr h

theorem cbsOfQ_index {c : Nat} {ci : CBInfo} (h : (c, ci) ∈ t.cbs) (hq : ci.q ≠ 0) :
    (c, ci) ∈ (index t).cbsOfQ.getD ci.q [] :=
  mem_group.mpr (List.mem_filterMap.mpr ⟨(c, ci), h, by simp [hq]⟩)

theorem mem_cbsOfQ {q : Nat} {p : Nat × CBInfo} :
    p ∈ (index t).cbsOfQ.getD q [] ↔ p ∈ t.cbs ∧ p.2.q ≠ 0 ∧ p.2.q = q := by
  show _ ∈ (group _).getD _ [] ↔ _
  rw [mem_group, List.mem_filterMap]
  constructor
  · rintro ⟨p', hp', h⟩
    by_cases hq : p'.2.q = 0
    · simp [hq] at h
    · simp only [show (p'.2.q == 0) = false by simp [hq], Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hp', hq, rfl⟩
  · rintro ⟨hp, hq, rfl⟩; exact ⟨p, hp, by simp [hq]⟩

theorem enc_mem {e : Nat} {i : EncInfo} (h : i ∈ (t.enc e).toList) : (e, i) ∈ t.encs :=
  lookup_mem _ _ _ (by simpa [Trace.enc] using h)

theorem cb_mem {c : Nat} {ci : CBInfo} (h : ci ∈ (t.cb c).toList) : (c, ci) ∈ t.cbs :=
  lookup_mem _ _ _ (by simpa [Trace.cb] using h)

theorem hostEvSafeF_eq (c : Nat) (ci : CBInfo) (ev v hn : Nat) :
    hostEvSafeF (table t.cbs) (group (t.signals.map fun g => (g.ev, g)))
      (group (t.qSignals.map fun g => (g.ev, g)))
      (group (t.hostSig.map fun hs => (hs.ev, hs))) c ci ev v hn =
    hostEvSafe t c ci ev v hn := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [hostEvSafeF, hostEvSafe, all_group_map, table_get, Trace.cb, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨fun hs hm => ?_, fun qs hm => ?_⟩, fun g' hm => ?_⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨fun hs hm => ?_, fun qs hm => ?_⟩, fun g' hm => ?_⟩⟩
  · have := h1 hs hm; grind
  · have := h2 qs hm; grind
  · have := h3 g' hm; cases hlu : List.lookup g'.cb t.cbs <;> grind
  · have := h1 hs hm; grind
  · have := h2 qs hm; grind
  · have := h3 g' hm; cases hlu : List.lookup g'.cb t.cbs <;> grind

theorem encsBeforeF_eq (c n : Nat) :
    ((group (t.encs.map fun p => (p.2.cb, p))).getD c []).all (fun p => decide (p.2.n < n)) =
    t.encs.all (fun p => p.2.cb != c || decide (p.2.n < n)) :=
  all_group_map

private theorem mem_cb_filterMap (f : CBInfo → Option Nat) {c x : Nat}
    (h : x ∈ ((t.cb c).bind f).toList) : (c, x) ∈ t.cbs.filterMap fun p => (f p.2).map (p.1, ·) := by
  cases hc : t.cb c with
  | none => simp [hc] at h
  | some ci =>
    rw [hc] at h; cases hh : f ci with
    | none => simp [hh] at h
    | some y =>
      simp [hh] at h; subst h
      exact List.mem_filterMap.mpr ⟨(c, ci), cb_mem t (by simp [hc]), by simp [hh]⟩

theorem hostList_mem {c x : Nat} (h : x ∈ hostTimes t c) : (c, x) ∈ hostList t := by
  unfold hostTimes at h; unfold hostList
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_cb_filterMap t CBInfo.host h))
  · simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hv, ⟨hm, ⟨g, hg, ⟨⟨⟨⟨⟨⟨hgc, hgv0⟩, hencs⟩, hcm⟩, hge⟩, hgv⟩, hgn⟩⟩ | ⟨g, hg, hq⟩⟩, rfl⟩ := h
    · apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨hv, hm, List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨?_, ?_⟩, hgc.symm ▸ rfl⟩⟩
      · exact mem_group_map.mpr ⟨hg, hge⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hostEvSafeF_eq, encsBeforeF_eq, table_get, hgc]
        exact ⟨⟨⟨⟨hgv0, hencs⟩, hcm⟩, hgv⟩, hgn⟩
    · apply List.mem_append_right
      cases hc : t.cb c with
      | none => rw [hc] at hq; cases hq
      | some ci =>
        rw [hc] at hq
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hq
        obtain ⟨⟨⟨⟨⟨⟨⟨hq0, hqg⟩, hcm⟩, hsafe⟩, hge⟩, hgv0⟩, hgv⟩, hgn⟩ := hq
        refine List.mem_flatMap.mpr ⟨hv, hm, List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr
          ⟨mem_group_map.mpr ⟨hg, hge⟩, by simp [hgv0, hgv, hgn]⟩,
          List.mem_map.mpr ⟨(c, ci), List.mem_filter.mpr
            ⟨hqg ▸ cbsOfQ_index t (cb_mem t (by simp [hc])) hq0,
             by simp only [Bool.and_eq_true, hostEvSafeF_eq]; exact ⟨hcm, hsafe⟩⟩, rfl⟩⟩⟩

theorem host_index {c x : Nat} (h : x ∈ hostTimes t c) : x ∈ (index t).host.getD c [] :=
  mem_group.mpr (hostList_mem t h)

theorem lax_index {c x : Nat} (h : x ∈ laxTimes t c) : x ∈ (index t).lax.getD c [] := by
  show _ ∈ (group _).getD _ []; rw [mem_group]
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (hostList_mem t h)
  · exact List.mem_append_right _ (mem_cb_filterMap t CBInfo.complete h)

theorem mem_uv_group {f : Option Nat} {x : Nat} :
    x ∈ (group ((t.mlx.filter (·.upd)).filterMap fun m => m.v.map (m.fence, ·))).getD f [] ↔
      x ∈ updVals t f := by
  rw [mem_group]
  simp only [updVals, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
    Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨m, ⟨hm, hu⟩, y, hy, hmf, hyx⟩ => ⟨m, ⟨hm, hu, hmf⟩, hyx ▸ hy⟩,
         fun ⟨m, ⟨hm, hu, hmf⟩, hy⟩ => ⟨m, ⟨hm, hu⟩, x, hy, hmf, rfl⟩⟩

end IndexLemmas

/-! ## Proofs: every `GE` edge is a path of `edgeList` -/

theorem least_congr {l l' : List Nat} (h : ∀ x, x ∈ l ↔ x ∈ l') (w : Nat) :
    least l w = least l' w := by
  cases h1 : least l w with
  | none =>
    cases h2 : least l' w with
    | none => rfl
    | some v' =>
      obtain ⟨hv, hwv, _⟩ := least_spec l' w v' h2
      obtain ⟨_, hm⟩ := least_exists l w v' ((h v').mpr hv) hwv; rw [h1] at hm; cases hm
  | some v =>
    obtain ⟨hv, hwv, hmin⟩ := least_spec l w v h1
    obtain ⟨v', h2⟩ := least_exists l' w v ((h v).mp hv) hwv
    obtain ⟨hv', hwv', hmin'⟩ := least_spec l' w v' h2
    rw [h2, Nat.le_antisymm (hmin v' ((h v').mpr hv') hwv') (hmin' v ((h v).mp hv) hwv)]

theorem Star.head {β : Type} {r : β → β → Prop} {a b c : β} (h1 : r a b) (h2 : Star r b c) :
    Star r a c := by
  induction h2 with | refl => exact Star.single h1 | tail _ hs ih => exact Star.tail ih hs

theorem Star.flip {β : Type} {r : β → β → Prop} {a b : β} (h : Star r a b) :
    Star (fun x y => r y x) b a := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => exact Star.head hs ih

theorem Star.map {β γ : Type} {r : β → β → Prop} {s : γ → γ → Prop} (f : β → γ)
    (hf : ∀ x y, r x y → s (f x) (f y)) {a b : β} (h : Star r a b) : Star s (f a) (f b) := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => exact Star.tail ih (hf _ _ hs)

theorem Star.plus {β : Type} {r : β → β → Prop} {a b : β} (h : Star r a b) (hne : a ≠ b) :
    Plus r a b := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail x _ _ hs ih =>
    by_cases hx : a = x
    · subst hx; exact Plus.single hs
    · exact Plus.tail (ih hx) hs

theorem Plus.star {β : Type} {r : β → β → Prop} {a b : β} (h : Plus r a b) : Star r a b := by
  induction h with | single hs => exact Star.single hs | tail _ hs ih => exact Star.tail ih hs

theorem Plus.head_star {β : Type} {r : β → β → Prop} {a c : β} (h : Plus r a c) :
    ∃ b, r a b ∧ Star r b c := by
  induction h with
  | single hs => exact ⟨_, hs, Star.refl _⟩
  | tail _ hs ih => obtain ⟨z, h1, h2⟩ := ih; exact ⟨z, h1, Star.tail h2 hs⟩

theorem Plus.of_head {β : Type} {r : β → β → Prop} {a b c : β} (h1 : r a b) (h2 : Star r b c) :
    Plus r a c := by
  induction h2 with | refl => exact Plus.single h1 | tail _ hs ih => exact Plus.tail ih hs

/-- A path of a relation is a path of any relation that has a path for each of its steps. -/
theorem Plus.bind {β : Type} {r s : β → β → Prop} (hrs : ∀ x y, r x y → Plus s x y) {a b : β}
    (h : Plus r a b) : Plus s a b := by
  induction h with | single hs => exact hrs _ _ hs | tail _ hs ih => exact Plus.trans ih (hrs _ _ hs)

theorem Star.bind {β : Type} {r s : β → β → Prop} (hrs : ∀ x y, r x y → Plus s x y) {a b : β}
    (h : Star r a b) : Star s a b := by
  induction h with | refl => exact Star.refl _ | tail _ hs ih => exact Star.trans ih (hrs _ _ hs).star

theorem chain_sub (a : Nat) : ∀ (l : List Nat) (p : Nat × Nat), p ∈ chain l → p ∈ chain (a :: l)
  | [], _, h => by simp [chain] at h
  | _ :: _, _, h => by unfold chain; exact List.mem_append_right _ h

theorem chain_lt : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.2 < q.1
  | [], _, h | [_], _, h => by simp [chain] at h
  | a :: b :: l, q, h => by
    unfold chain at h
    rcases List.mem_append.mp h with h | h
    · by_cases hab : a < b <;> simp [hab] at h; subst h; exact hab
    · exact chain_lt (b :: l) q h

theorem chain_star : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → ∀ x ∈ l, ∀ y ∈ l, y ≤ x →
    Star (fun a b => (a, b) ∈ chain l) x y
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: l, hp, x, hx, y, hy, hyx => by
    have hp' := List.pairwise_cons.mp hp
    have mono : ∀ {p q : Nat}, Star (fun a b => (a, b) ∈ chain l) p q →
        Star (fun a' b => (a', b) ∈ chain (a :: l)) p q :=
      Star.mono fun _ _ h => chain_sub a l _ h
    by_cases hxa : x = a
    · have : y = x := by
        rcases List.mem_cons.mp hy with h | h
        · omega
        · have := hp'.1 y h; omega
      exact this ▸ Star.refl _
    have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left hxa
    by_cases hya : y = a
    · cases l with
      | nil => exact absurd hx' List.not_mem_nil
      | cons b l =>
        have hbx : b ≤ x := (List.mem_cons.mp hx').elim (by omega) fun h => (List.pairwise_cons.mp hp'.2).1 x h
        have h1 := mono (chain_star (b :: l) hp'.2 x hx' b List.mem_cons_self hbx)
        have hab := hp'.1 b List.mem_cons_self
        rw [hya]; by_cases hlt : a < b
        · exact Star.tail h1 (by unfold chain; simp [hlt])
        · exact (show b = a by omega) ▸ h1
    · exact mono (chain_star l hp'.2 x hx' y ((List.mem_cons.mp hy).resolve_left hya) hyx)

section EdgeLemmas
variable (t : Trace) (mw : Op → Nat → Bool)

theorem fence_mem {e1 e2 : Nat} (h : FenceE t e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ fenceEdges t (index t) := by
  obtain ⟨hne, hsq, u, hu, w, hw, hus, hws, rfl, rfl, hf, hc⟩ := h
  unfold fenceEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, index_fenceOrd,
    index_sameQEnc, mem_group_map]
  exact ⟨u, ⟨hu, by simp [hus]⟩, w, ⟨⟨⟨hw, by simp [hws]⟩, hf.symm⟩, hne, hsq, hc⟩, rfl⟩

theorem signal_mem {e ev v : Nat} (h : ∃ g ∈ t.signals, g.ev = ev ∧ g.v = v ∧ EncBefore t e g.cb g.n) :
    (Node.enc e, Node.ev ev v) ∈ signalEdges t (index t) := by
  obtain ⟨g, hg, rfl, rfl, i, hi, hcb, hn⟩ := h
  unfold signalEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨g, hg, (e, i), ⟨hcb ▸ encsOf_index t (enc_mem t hi), hn⟩, rfl⟩

theorem wait_mem {ev v e : Nat}
    (h : ∃ w ∈ t.waits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfter t e w.cb w.n) :
    (Node.ev ev v, Node.enc e) ∈ waitEdges t (index t) := by
  obtain ⟨w, hw, rfl, hl, i, hi, hcb, hn⟩ := h
  unfold waitEdges; refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  rw [least_congr (fun _ => mem_index_vals t) w.v, hl]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨(e, i), ⟨hcb ▸ encsOf_index t (enc_mem t hi), hn⟩, rfl⟩

theorem mlx_mem {bv : Bool} {e1 e2 : Nat} (h : MlxE t bv e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ mlxEdges t bv := by
  obtain ⟨hne, m1, hm1, m2, hm2, hu1, hu2, hf, rfl, rfl, hrel⟩ := h
  unfold mlxEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_group_map]
  refine ⟨m2, ⟨hm2, by simp [hu2]⟩, m1, ⟨⟨⟨hm1, hu1⟩, hf⟩, hne, fun v hv w hw => ?_⟩, rfl⟩
  rcases hrel v hv w hw with hr | ⟨hb, hr⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hb, by rw [← hr]; exact least_congr (fun _ => mem_uv_group t) w⟩

private theorem mem_qCB_enc {q e : Nat} {p : Nat → Bool} {i : EncInfo} {c : CBInfo} {k : Nat}
    (hq0 : q ≠ 0) (hi : i ∈ (t.enc e).toList) (hc : c ∈ (t.cb i.cb).toList) (hcq : c.q = q)
    (hk : k ∈ c.commit.toList) (hp : p k = true) {f : Nat × EncInfo → Node × Node} :
    f (e, i) ∈ (((index t).cbsOfQ.getD q []).filter fun cb => cb.2.commit.any p).flatMap fun cb =>
      ((index t).encsOf.getD cb.1 []).map f :=
  List.mem_flatMap.mpr ⟨(i.cb, c),
    List.mem_filter.mpr ⟨hcq ▸ cbsOfQ_index t (cb_mem t hc) (hcq ▸ hq0),
      by simp [Option.mem_toList.mp hk, hp]⟩,
    List.mem_map.mpr ⟨(e, i), encsOf_index t (enc_mem t hi), rfl⟩⟩

theorem qSignal_mem {e ev v : Nat} (h : ∃ g ∈ t.qSignals, g.ev = ev ∧ g.v = v ∧ EncBeforeQ t e g.q g.n) :
    (Node.enc e, Node.ev ev v) ∈ qSignalEdges t (index t) := by
  obtain ⟨g, hg, rfl, rfl, hq0, i, hi, c, hc, hcq, k, hk, hlt⟩ := h
  unfold qSignalEdges; refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
  simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ite_false]
  exact mem_qCB_enc t hq0 hi hc hcq hk (by simp [hlt])

theorem qWait_mem {ev v e : Nat}
    (h : ∃ w ∈ t.qWaits, w.ev = ev ∧ least (vals t ev) w.v = some v ∧ EncAfterQ t e w.q w.n) :
    (Node.ev ev v, Node.enc e) ∈ qWaitEdges t (index t) := by
  obtain ⟨w, hw, rfl, hl, hq0, i, hi, c, hc, hcq, k, hk, hlt⟩ := h
  unfold qWaitEdges; refine List.mem_flatMap.mpr ⟨w, hw, ?_⟩
  simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ite_false]
  rw [least_congr (fun _ => mem_index_vals t) w.v, hl]
  exact mem_qCB_enc t hq0 hi hc hcq hk (by simp [hlt])

theorem step_enc_mem {s e : Nat} (h : CommittedAt t e s) :
    (Node.step s, Node.enc e) ∈ stepEdges t (index t) := by
  obtain ⟨i, hi, c, hc, hs⟩ := h
  unfold stepEdges; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨(i.cb, c), cb_mem t hc,
    by simp only [hs]; exact List.mem_map.mpr ⟨(e, i), encsOf_index t (enc_mem t hi), rfl⟩⟩)))

theorem step_ev_mem {s ev v : Nat} (h : StepEv t s ev v) :
    (Node.step s, Node.ev ev v) ∈ stepEdges t (index t) := by
  unfold stepEdges; simp only [List.mem_append]
  rcases h with ⟨g, hg, rfl, rfl, c, hc, hs⟩ | ⟨h, hh, rfl, rfl, rfl⟩ | ⟨g, hg, rfl, rfl, rfl⟩
  · exact Or.inl (Or.inl (Or.inr (List.mem_filterMap.mpr
      ⟨g, hg, by simp [index_cb, Option.mem_toList.mp hc, hs]⟩)))
  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨h, hh, rfl⟩))
  · exact Or.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)

theorem value_star {ev v v' : Nat} (hv : v ∈ vals t ev) (hv' : v' ∈ vals t ev) (hlt : v' < v) :
    Plus (fun x y => (x, y) ∈ valueEdges (index t)) (Node.ev ev v) (Node.ev ev v') := by
  have hg := group_toList (mem_group.mp ((mem_index_vals t).mpr hv))
  let srt := ((index t).vals.getD ev []).mergeSort fun a b => decide (a ≤ b)
  have hp : srt.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) ((index t).vals.getD ev [])
    simpa using this
  have hs := chain_star srt hp v (List.mem_mergeSort.mpr ((mem_index_vals t).mpr hv))
    v' (List.mem_mergeSort.mpr ((mem_index_vals t).mpr hv')) (Nat.le_of_lt hlt)
  exact (Star.map (s := fun x y => (x, y) ∈ valueEdges (index t)) (Node.ev ev) (fun x y hxy =>
    List.mem_flatMap.mpr ⟨_, hg, List.mem_map.mpr ⟨(x, y), hxy, rfl⟩⟩) hs).plus (by intro h; cases h; omega)

end EdgeLemmas

/-! ## Proofs: the tracked-resource sweep -/

section Sweep
variable (W : Op → Bool) (k : Op → Nat)

/-- What `sweep` carries after the prefix `P`: the last writer of `P` (`lw`), and among `rs`
every reader of `P` after all of `P`'s writers. -/
def SInv (P : List Op) (lw : Option Op) (rs : List Op) : Prop :=
  (match lw with
   | none => ∀ w ∈ P, W w = false
   | some w0 => w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) ∧
  ∀ r ∈ P, W r = false → (∀ w ∈ P, W w = true → k w < k r) → r ∈ rs

theorem pairwise_inj : ∀ {L : List Op}, L.Pairwise (fun x y => k x < k y) →
    ∀ {x y : Op}, x ∈ L → y ∈ L → k x = k y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | _ :: L, hp, x, y, hx, hy, hk => by
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · have := hp'.1 y hy'; omega
    · have := hp'.1 x hx'; omega
    · exact pairwise_inj hp'.2 hx' hy' hk

theorem strictB_pairwise : ∀ l : List Op, strictB k l = true → l.Pairwise (fun x y => k x < k y)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [strictB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictB_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

/-- **The sweep finds every tracked edge** of a list sorted by `k`. -/
theorem sweep_complete : ∀ (S P : List Op) (lw : Option Op) (rs : List Op), SInv W k P lw rs →
    (P ++ S).Pairwise (fun x y => k x < k y) → ∀ o ∈ S,
    (∀ w ∈ P ++ S, W w = true → k w < k o →
      (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' ≤ k w) →
      (Node.enc w.enc, Node.enc o.enc) ∈ sweep W S lw rs) ∧
    (W o = true → ∀ r ∈ P ++ S, W r = false → k r < k o →
      (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' < k r) →
      (Node.enc r.enc, Node.enc o.enc) ∈ sweep W S lw rs)
  | [], _, _, _, _, _, _, ho => absurd ho List.not_mem_nil
  | x :: S, P, lw, rs, hinv, hp, o, ho => by
    obtain ⟨hpP, hpS, hPS⟩ := List.pairwise_append.mp hp
    have hxS := List.pairwise_cons.mp hpS
    have hxP : ∀ w ∈ P, k w < k x := fun w hw => hPS w hw x List.mem_cons_self
    have inP : ∀ z ∈ P ++ x :: S, k z < k x → z ∈ P := fun z hz hlt => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have := hxS.1 z hz; omega
    by_cases hox : o = x
    · subst hox; constructor
      · intro w hw hW hlt hmax
        have hwP := inP w hw hlt
        refine List.mem_append_left _ (List.mem_map.mpr ⟨w, List.mem_append_left _ ?_, rfl⟩)
        cases lw with
        | none => exact absurd (hinv.1 w hwP) (by simp [hW])
        | some w0 =>
          obtain ⟨h0P, h0W, h0max⟩ := hinv.1
          have h1 := h0max w hwP hW
          have h2 := hmax w0 (List.mem_append_left _ h0P) h0W (hxP w0 h0P)
          rw [pairwise_inj k hpP hwP h0P (Nat.le_antisymm h1 h2)]; simp
      · intro hWo r hr hWr hlt hafter
        have hrs := hinv.2 r (inP r hr hlt) hWr fun w hw hW =>
          hafter w (List.mem_append_left _ hw) hW (hxP w hw)
        exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_append_right _ (by simp [hWo, hrs]), rfl⟩)
    have ho' : o ∈ S := (List.mem_cons.mp ho).resolve_left hox
    have heq : P ++ [x] ++ S = P ++ x :: S := by simp
    have hp' : (P ++ [x] ++ S).Pairwise (fun x y => k x < k y) := heq ▸ hp
    have hstep : SInv W k (P ++ [x]) (if W x then some x else lw) (if W x then [] else x :: rs) := by
      cases hWx : W x
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨?_, fun r hr hWr hafter => ?_⟩
        · cases lw with
          | none =>
            intro w hw; rcases List.mem_append.mp hw with hw | hw
            · exact hinv.1 w hw
            · rw [List.mem_singleton.mp hw]; exact hWx
          | some w0 =>
            obtain ⟨h0P, h0W, h0max⟩ := hinv.1
            refine ⟨List.mem_append_left _ h0P, h0W, fun w hw hW => ?_⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact h0max w hw hW
            · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
        · rcases List.mem_append.mp hr with hr | hr
          · exact List.mem_cons_of_mem _ (hinv.2 r hr hWr fun w hw hW => hafter w (List.mem_append_left _ hw) hW)
          · rw [List.mem_singleton.mp hr]; exact List.mem_cons_self
      · simp only [ite_true]
        refine ⟨⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw _ => ?_⟩, fun r hr hWr hafter => ?_⟩
        · rcases List.mem_append.mp hw with hw | hw
          · exact Nat.le_of_lt (hxP w hw)
          · rw [List.mem_singleton.mp hw]; exact Nat.le_refl _
        · have := hafter x (List.mem_append_right _ List.mem_cons_self) hWx
          rcases List.mem_append.mp hr with hr | hr
          · have := hxP r hr; omega
          · rw [List.mem_singleton.mp hr, hWx] at hWr; cases hWr
    have ih := sweep_complete S (P ++ [x]) _ _ hstep hp' o ho'
    rw [heq] at ih
    have hsub : ∀ e, e ∈ sweep W S (if W x then some x else lw) (if W x then [] else x :: rs) →
        e ∈ sweep W (x :: S) lw rs := fun e he => by
      unfold sweep; cases hWx : W x <;> simp only [hWx, Bool.false_eq_true, ite_false, ite_true] at he ⊢ <;>
        exact List.mem_append_right _ he
    exact ⟨fun w hw hW hlt hmax => hsub _ (ih.1 w hw hW hlt hmax),
      fun hWo r hr hWr hlt h => hsub _ (ih.2 hWo r hr hWr hlt h)⟩

end Sweep

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem mem_tgroup {q u : Nat} {o : Op} :
    o ∈ (group (t.ops.flatMap fun o => o.bufs.flatMap fun u =>
      ((index t).useQ t o u).map fun q => ((q, u), o))).getD (q, u) [] ↔ TUse t o u q := by
  rw [mem_group]
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, index_useQ]
  exact ⟨fun ⟨_, ho', _, _, _, hq', ⟨hq, hu⟩, ho⟩ => by subst hq hu ho; exact ⟨ho', hq'⟩,
         fun ⟨ho, hq⟩ => ⟨o, ho, u, mem_bufs_of_useQ t hq, q, hq, ⟨rfl, rfl⟩, rfl⟩⟩

theorem tracked_mem (hok : trackedOk t (index t) = true) {e1 e2 : Nat} (h : TrackedE t mw e1 e2) :
    (Node.enc e1, Node.enc e2) ∈ trackedEdges t mw (index t) := by
  obtain ⟨_, o, ho, rfl, u, _, q, hq, hcase⟩ := h
  have hoT : TUse t o u q := ⟨ho, hq⟩
  let S := ((group (t.ops.flatMap fun o => o.bufs.flatMap fun u =>
      ((index t).useQ t o u).map fun q => ((q, u), o))).getD (q, u) []).mergeSort
      fun a b => decide ((index t).tkey a ≤ (index t).tkey b)
  have hS : ∀ o', o' ∈ S ↔ TUse t o' u q := fun o' => List.mem_mergeSort.trans (mem_tgroup t)
  have hmem : ((q, u), S) ∈ tgroups t (index t) :=
    List.mem_map.mpr ⟨_, group_toList (mem_group.mp ((mem_tgroup t).mpr hoT)), rfl⟩
  have hpw := strictB_pairwise _ _ (List.all_eq_true.mp hok _ hmem)
  have hsw := sweep_complete (fun o => mw o u) (index t).tkey S [] none []
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    (by simpa using hpw) o ((hS o).mpr hoT)
  simp only [List.nil_append, index_tkey] at hsw
  refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
  rcases hcase with ⟨w, _, ⟨hwT, hwW, hlt, hmax⟩, rfl⟩ | ⟨hoW, r, _, hrT, hrW, hlt, rfl, hafter⟩
  · exact hsw.1 w ((hS w).mpr hwT) hwW hlt fun w' hw' hW' hlt' =>
      hmax w' ((hS w').mp hw').1 ((hS w').mp hw') hW' hlt'
  · exact hsw.2 hoW r ((hS r).mpr hrT) hrW hlt fun w' hw' hW' hlt' =>
      hafter w' ((hS w').mp hw').1 ((hS w').mp hw') hW' hlt'

/-- **Every `GE` edge is a path of `edgeList`.** -/
theorem ge_plus (hok : trackedOk t (index t) = true) {bv : Bool} :
    ∀ {x y : Node}, GE t mw bv x y → Plus (fun a b => (a, b) ∈ edgeList t mw (index t) bv) x y := by
  have one : ∀ {x y : Node}, x ≠ y → (x, y) ∈ fenceEdges t (index t) ++ trackedEdges t mw (index t) ++
      mlxEdges t bv ++ signalEdges t (index t) ++ qSignalEdges t (index t) ++
      (if bv then valueEdges (index t) else []) ++ waitEdges t (index t) ++ qWaitEdges t (index t) ++
      stepEdges t (index t) → (x, y) ∈ edgeList t mw (index t) bv := fun hne h =>
    List.mem_filter.mpr ⟨h, by simpa using hne⟩
  intro x y h
  cases x <;> cases y <;> simp only [GE] at h
  case enc.enc e1 e2 =>
    rcases h with h | h | h
    · exact Plus.single (one (by intro he; cases he; exact h.1 rfl) (by simp [fence_mem t h]))
    · exact Plus.single (one (by intro he; cases he; exact h.1 rfl) (by simp [tracked_mem t mw hok h]))
    · exact Plus.single (one (by intro he; cases he; exact h.1 rfl) (by simp [mlx_mem t h]))
  case enc.ev =>
    rcases h with h | h <;> exact Plus.single (one (by simp) (by simp [signal_mem, qSignal_mem, h]))
  case ev.ev ev v ev' v' =>
    obtain ⟨rfl, rfl, hlt, hv, hv'⟩ := h
    refine Plus.bind (fun a b hab => Plus.single (one ?_ (by simp [hab]))) (value_star t hv hv' hlt)
    rintro rfl
    simp only [valueEdges, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hab
    obtain ⟨_, _, q, hq, h1, h2⟩ := hab
    have := chain_lt _ q hq; have : q.1 = q.2 := (by injection h1.trans h2.symm); omega
  case ev.enc =>
    rcases h with h | h <;> exact Plus.single (one (by simp) (by simp [wait_mem, qWait_mem, h]))
  case step.enc => exact Plus.single (one (by simp) (by simp [step_enc_mem t h]))
  case step.ev => exact Plus.single (one (by simp) (by simp [step_ev_mem t h]))

end Tracked

/-! ## Proofs: the searches and the verdict -/

section Search

theorem closed_star {adj : HashMap Node (List Node)} {s : HashSet Node} (hc : closedB adj s = true)
    {x y : Node} (hx : s.contains x = true) (h : Star (fun a b => b ∈ adj.getD a []) x y) :
    s.contains y = true := by
  induction h with
  | refl => exact hx
  | tail _ hab ih =>
    exact List.all_eq_true.mp (List.all_eq_true.mp hc _ (HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp ih))) _ hab

theorem reach_ok {adj : HashMap Node (List Node)} {fuel : Nat} {start : List Node} {s : HashSet Node}
    (h : reach adj fuel start = .ok s) : closedB adj s = true ∧ ∀ y ∈ start, s.contains y = true := by
  unfold reach at h; dsimp only at h; split at h
  · rename_i hc; cases h; simpa only [Bool.and_eq_true, List.all_eq_true] using hc
  · cases h

theorem le_stepMax (k : Nat) : ∀ (l : List Node) (m : Nat),
    m ≤ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m ∧
    (Node.step k ∈ l → k ≤ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m)
  | [], m => ⟨Nat.le_refl _, fun h => absurd h List.not_mem_nil⟩
  | x :: l, m => by
    rw [List.foldl_cons]; have ih := le_stepMax k l
    refine ⟨Nat.le_trans (by cases x <;> simp [Nat.le_max_left]) (ih _).1, fun h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (ih _).1
    · exact (ih _).2 h

end Search

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool)

theorem graph_succ {bv : Bool} {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) :
    y ∈ (graph t mw (index t) bv).succ.getD x [] := mem_group.mpr h

theorem graph_pred {bv : Bool} {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) :
    x ∈ (graph t mw (index t) bv).pred.getD y [] := mem_group.mpr (List.mem_map.mpr ⟨(x, y), h, rfl⟩)

theorem ge_succ (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : GE t mw bv x y) : Plus (fun a b => b ∈ (graph t mw (index t) bv).succ.getD a []) x y :=
  Plus.bind (fun _ _ hab => Plus.single (graph_succ t mw hab)) (ge_plus t mw hok h)

theorem ge_pred (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : GE t mw bv x y) : Plus (fun a b => a ∈ (graph t mw (index t) bv).pred.getD b []) x y :=
  Plus.bind (fun _ _ hab => Plus.single (graph_pred t mw hab)) (ge_plus t mw hok h)

/-- A checked forward search from the successors of `x` holds everything a path from `x` reaches. -/
theorem reach_fwd (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node} {F : HashSet Node}
    (h : reach (graph t mw (index t) bv).succ (graph t mw (index t) bv).fuel
      ((graph t mw (index t) bv).succ.getD x []) = .ok F) :
    ∀ y, Plus (GE t mw bv) x y → F.contains y = true := fun y hy => by
  obtain ⟨hc, hs⟩ := reach_ok h
  obtain ⟨z, hz, hzy⟩ := (Plus.bind (fun _ _ h => ge_succ t mw hok h) hy).head_star
  exact closed_star hc (hs z hz) hzy

/-- A checked backward search from `x` holds everything that reaches `x`. -/
theorem reach_bwd (hok : trackedOk t (index t) = true) {bv : Bool} {x : Node} {B : HashSet Node}
    (h : reach (graph t mw (index t) bv).pred (graph t mw (index t) bv).fuel [x] = .ok B) :
    ∀ y, Star (GE t mw bv) y x → B.contains y = true := fun y hy => by
  obtain ⟨hc, hs⟩ := reach_ok h
  exact closed_star hc (hs x List.mem_cons_self) (Star.bind (fun _ _ h => ge_pred t mw hok h) hy).flip

private theorem hopF_of {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm c → x ∈ tm'.getD c []) {B : HashSet Node} {x : Nat} {b : Op}
    (hB : ∀ y, Star (GE t mw bv) y (.enc b.enc) → B.contains y = true)
    (h : HopR t (Star (GE t mw bv)) tm x b) : hopF (index t) tm' (stepMax B.toList) x b = true := by
  obtain ⟨i, hi, hcb, hh, hhm, hcase⟩ := h
  unfold hopF; rw [index_enc, show t.enc x = some i by simpa using hi]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hcb, hh, htm _ _ hhm, ?_⟩
  rcases hcase with ⟨c, hc, k, hk, hlt⟩ | ⟨s, _, hlt, hs⟩
  · left; rw [index_cb, show t.cb b.cb = some c by simpa using hc]
    simp [show c.commit = some k by simpa using hk, hlt]
  · right
    exact Nat.lt_of_lt_of_le hlt ((le_stepMax s B.toList 0).2 (HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hB _ hs))))

theorem reachF_of {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm c → x ∈ tm'.getD c []) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, Plus (GE t mw bv) (.enc a.enc) y → F.contains y = true)
    (hB : ∀ x, Star (GE t mw bv) x (.enc b.enc) → B.contains x = true)
    (h : ReachR t mw (Star (GE t mw bv)) bv tm a b) : reachF (index t) tm' F B a b = true := by
  unfold reachF
  rcases h with ⟨_, _, hz, hzb⟩ | ⟨x, _, hax, hhop⟩
  · simp [hF _ (Plus.of_head hz hzb)]
  · apply Bool.or_eq_true_iff.mpr; right; rw [List.any_eq_true]
    refine ⟨x, ?_, hopF_of t mw htm hB hhop⟩
    rcases Star.head_cases hax with he | ⟨w, hw, hwx⟩
    · cases he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr
        ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hF _ (Plus.of_head hw hwx))), rfl⟩)

theorem mayF_of {B : HashSet Node} {a b : Op}
    (hB : ∀ x, Star (GE t mw false) x (.enc a.enc) → B.contains x = true)
    (h : MayReachR t (Star (GE t mw false)) b a) : mayF (index t) B b = true := by
  unfold mayF; rw [List.any_eq_true]
  rcases h with ⟨ib, hib, p, hp, hle, hpa⟩ | ⟨s, _, hlt, hs⟩
  · refine ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hB _ hpa)), ?_⟩
    simp only [index_enc, show t.enc b.enc = some ib by simpa using hib, List.any_eq_true, decide_eq_true_eq]
    exact ⟨p.2, encsAll_index t hp, hle⟩
  · exact ⟨_, HashSet.mem_toList.mpr (HashSet.contains_iff_mem.mp (hB _ hs)), by simp [hlt]⟩

theorem m4OrdF_of {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm c → x ∈ tm'.getD c []) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, Plus (GE t mw bv) (.enc a.enc) y → F.contains y = true)
    (hB : ∀ x, Star (GE t mw bv) x (.enc b.enc) → B.contains x = true)
    (h : M4Ord t mw (Star (GE t mw bv)) bv tm a b) : m4OrdF t (index t) tm' F B a b = true := by
  obtain ⟨hc, hne, hbody⟩ := h
  unfold m4OrdF
  simp only [hc, Bool.and_eq_true, bne_iff_ne, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  refine ⟨hne, ?_⟩
  rcases hbody with hd | ⟨em, hem, hneb, ⟨hout, hr⟩ | ⟨hout, hhop⟩⟩ | ⟨em, hem, hnea, ⟨_, _, hz, hze⟩, hin⟩
  · exact Or.inl (Or.inl hd)
  · exact Or.inl (Or.inr ⟨em, hem, hneb, Or.inl ⟨hout, hB _ hr⟩⟩)
  · exact Or.inl (Or.inr ⟨em, hem, hneb, Or.inr ⟨hout, hopF_of t mw htm hB hhop⟩⟩)
  · exact Or.inr ⟨em, hem, ⟨hnea, hF _ (Plus.of_head hz hze)⟩, hin⟩

/-- **Zero false positives for the fast verdict.** -/
theorem verdictFast_sound (hok : trackedOk t (index t) = true) {a b : Op} {u : Nat}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok .unordered) :
    verdict t mw a b u = .unordered := by
  unfold verdictFast at h; dsimp only at h
  split at h; · cases h
  rename_i hsc; split at h
  · rename_i ft bt ff bf hft hbt hff hbf
    have hpick := Except.ok.inj h; unfold pick at hpick
    split at hpick; · cases hpick
    rename_i ho; split at hpick; · cases hpick
    rename_i hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, not_and,
      Bool.not_eq_true', decide_eq_false_iff_not] at hsc ho hw
    have hFt := reach_fwd t mw hok hft; have hBt := reach_bwd t mw hok hbt
    have hFf := reach_fwd t mw hok hff; have hBf := reach_bwd t mw hok hbf
    have hmay := @mayF_of t mw bf a b hBf
    have host := fun c x (hx : x ∈ hostTimes t c) => host_index t hx
    have lax := fun c x (hx : x ∈ laxTimes t c) => lax_index t hx
    unfold verdict verdictR
    split
    · exfalso; rcases ‹_› with ((⟨he, hi⟩ | ⟨hne, hs | hr | hm4⟩) | (⟨hm, hr⟩ | hm4))
      · exact hsc.1 (by simpa using he) (decide_eq_true hi)
      · exact hsc.2 hne (decide_eq_true hs)
      · exact (ho.1.1 hne).1 (reachF_of t mw host hFt hBt hr)
      · exact (ho.1.1 hne).2 (m4OrdF_of t mw host hFt hBt hm4)
      · exact ho.1.2 (hmay hm) (reachF_of t mw host hFf hBf hr)
      · exact ho.2 (m4OrdF_of t mw host hFf hBf hm4)
    split
    · exfalso; rcases ‹_› with ⟨hne, hs, hr | hm4⟩ | (⟨hm, hr⟩ | hm4)
      · exact (hw.1.1 ⟨hne, hs⟩).1 (reachF_of t mw lax hFt hBt hr)
      · exact (hw.1.1 ⟨hne, hs⟩).2 (m4OrdF_of t mw lax hFt hBt hm4)
      · exact hw.1.2 (hmay hm) (reachF_of t mw lax hFf hBf hr)
      · exact hw.2 (m4OrdF_of t mw lax hFf hBf hm4)
    · rfl
  all_goals cases h

end Verdict

/-! ## Certified acyclicity and BFS cache proofs -/

section AcyclicAndCache

theorem rank_lt_of_plus {es : List (Node × Node)} {rank : HashMap Node Nat}
    (hc : checkAcyclicRank es rank = true) {x y : Node}
    (h : Plus (fun a b => (a, b) ∈ es) x y) :
    ∃ rx ry, rank[x]? = some rx ∧ rank[y]? = some ry ∧ rx < ry := by
  have hedge : ∀ a b, (a, b) ∈ es → ∃ ra rb, rank[a]? = some ra ∧ rank[b]? = some rb ∧ ra < rb := fun a b hab => by
    have hall := List.all_eq_true.mp hc (a, b) hab; dsimp only at hall
    cases ha : rank[a]? with | none => simp [ha] at hall | some ra =>
    cases hb : rank[b]? with | none => simp [ha, hb] at hall | some rb =>
      rw [ha, hb] at hall; exact ⟨ra, rb, rfl, rfl, decide_eq_true_eq.mp hall⟩
  induction h with
  | single hab => exact hedge _ _ hab
  | tail _ hbc ih =>
    obtain ⟨ra, rb, hra, hrb, h1⟩ := ih
    obtain ⟨rb', rc, hrb', hrc, h2⟩ := hedge _ _ hbc
    rw [hrb] at hrb'; cases hrb'; exact ⟨ra, rc, hra, hrc, Nat.lt_trans h1 h2⟩

/-- **Certified DAG acyclicity for `GE t mw false`.** -/
theorem acyclic_of_acyclicB (t : Trace) (mw : Op → Nat → Bool)
    (hok : trackedOk t (index t) = true) (h : acyclicB t mw (index t) = true) :
    ∀ x, ¬ Plus (GE t mw false) x x := fun x hloop => by
  obtain ⟨rx, rx', h1, h2, hlt⟩ := rank_lt_of_plus h (Plus.bind (fun _ _ he => ge_plus t mw hok he) hloop)
  rw [h1] at h2; cases h2; exact Nat.lt_irrefl rx hlt

theorem graph_acyclic_eq (t : Trace) (mw : Op → Nat → Bool) (ix : Index) :
    (graph t mw ix false).acyclic = acyclicB t mw ix := rfl

/-- **O(1) dual-rank non-reachability on `es`.** -/
theorem dualRank_not_plus {es : List (Node × Node)} {dr : DualRank} {u v : Node}
    (hc : checkDualRank es dr = true) (hu : dualRankUnreachable dr u v = true) :
    ¬ Plus (fun a b => (a, b) ∈ es) u v := fun hpath => by
  simp only [checkDualRank, Bool.and_eq_true] at hc
  rcases Bool.or_eq_true_iff.mp hu with h1 | h2
  · obtain ⟨ru, rv, hru, hrv, hlt⟩ := rank_lt_of_plus hc.1 hpath
    rw [hru, hrv] at h1; have := decide_eq_true_eq.mp h1; omega
  · obtain ⟨ru, rv, hru, hrv, hlt⟩ := rank_lt_of_plus hc.2 hpath
    rw [hru, hrv] at h2; have := decide_eq_true_eq.mp h2; omega

/-- **O(1) dual-rank non-reachability on `GE t mw bv`.** -/
theorem dualRank_not_ge_plus {t : Trace} {mw : Op → Nat → Bool} {bv : Bool}
    {dr : DualRank} {u v : Node}
    (hok : trackedOk t (index t) = true)
    (hc : checkDualRank (edgeList t mw (index t) bv) dr = true)
    (hu : dualRankUnreachable dr u v = true) :
    ¬ Plus (GE t mw bv) u v := fun hpath =>
  dualRank_not_plus hc hu (Plus.bind (fun _ _ he => ge_plus t mw hok he) hpath)

/-- Every `dualRank` stored by `graph` passes `checkDualRank`. -/
theorem graph_dualRank_ok {t : Trace} {mw : Op → Nat → Bool} {ix : Index} {bv : Bool}
    {dr : DualRank} (h : (graph t mw ix bv).dualRank = some dr) :
    checkDualRank (edgeList t mw ix bv) dr = true := by
  unfold graph at h; dsimp only at h
  split at h
  · rename_i hac1; split at h
    · rename_i hac2; cases h; simp [checkDualRank, hac1, hac2]
    · cases h
  · cases h

theorem ReachCache.empty_ok (gt gf : Graph) : ReachCache.empty.Ok gt gf :=
  ⟨fun _ _ h => by simp [ReachCache.empty] at h, fun _ _ h => by simp [ReachCache.empty] at h,
   fun _ _ h => by simp [ReachCache.empty] at h, fun _ _ h => by simp [ReachCache.empty] at h⟩

private theorem cachedMapReach_spec {adj : HashMap Node (List Node)} {fuel : Nat}
    {startOf : Nat → List Node} {e : Nat} {m : HashMap Nat (HashSet Node)}
    (hm : ∀ e' s, m[e']? = some s → reach adj fuel (startOf e') = .ok s) :
    match cachedMapReach adj fuel (startOf e) e m with
    | .ok (s, m') => reach adj fuel (startOf e) = .ok s ∧
        ∀ e' s', m'[e']? = some s' → reach adj fuel (startOf e') = .ok s'
    | .error err => reach adj fuel (startOf e) = .error err := by
  unfold cachedMapReach
  cases hme : m[e]? with
  | some s0 => exact ⟨hm e s0 hme, hm⟩
  | none =>
    cases hr : reach adj fuel (startOf e) with
    | error _ => rfl
    | ok s0 =>
      refine ⟨rfl, fun e' s' he' => ?_⟩
      rw [HashMap.getElem?_insert] at he'
      by_cases heq : e = e'
      · subst heq; simp at he'; subst he'; exact hr
      · rw [beq_eq_false_iff_ne.mpr heq] at he'; exact hm e' s' he'

theorem cachedMapReach_ok {adj : HashMap Node (List Node)} {fuel : Nat}
    {startOf : Nat → List Node} {e : Nat} {m : HashMap Nat (HashSet Node)}
    (hm : ∀ e' s, m[e']? = some s → reach adj fuel (startOf e') = .ok s) :
    (∀ s m', cachedMapReach adj fuel (startOf e) e m = .ok (s, m') →
      reach adj fuel (startOf e) = .ok s ∧
      ∀ e' s', m'[e']? = some s' → reach adj fuel (startOf e') = .ok s') ∧
    (∀ err, cachedMapReach adj fuel (startOf e) e m = .error err →
      reach adj fuel (startOf e) = .error err) := by
  have hs := cachedMapReach_spec (adj := adj) (fuel := fuel) (startOf := startOf) (e := e) hm
  cases h : cachedMapReach adj fuel (startOf e) e m <;> rw [h] at hs <;> simp_all

/-- **Per-encoder BFS caching preserves `verdictFast` exactly and maintains `ReachCache.Ok`.** -/
theorem verdictFastCached_eq (t : Trace) (ix : Index) (gt gf : Graph)
    {c : ReachCache} (hc : c.Ok gt gf) (a b : Op) (u : Nat) :
    (verdictFastCached t ix gt gf c a b u).1 = verdictFast t ix gt gf a b u ∧
    (verdictFastCached t ix gt gf c a b u).2.Ok gt gf := by
  unfold verdictFastCached verdictFast; dsimp only; split
  · exact ⟨rfl, hc⟩
  · have h1 := cachedMapReach_spec (adj := gt.succ) (fuel := gt.fuel) (startOf := fun e => gt.succ.getD (.enc e) []) (e := a.enc) hc.1
    cases hf1 : cachedMapReach gt.succ gt.fuel (gt.succ.getD (.enc a.enc) []) a.enc c.fwdT <;> rw [hf1] at h1
    · rw [h1]; exact ⟨rfl, hc⟩
    · rename_i p1; obtain ⟨ft, fwdT'⟩ := p1; obtain ⟨hr1, hm1⟩ := h1; rw [hr1]
      have h2 := cachedMapReach_spec (adj := gt.pred) (fuel := gt.fuel) (startOf := fun e => [.enc e]) (e := b.enc) hc.2.1
      cases hf2 : cachedMapReach gt.pred gt.fuel [.enc b.enc] b.enc c.bwdT <;> rw [hf2] at h2
      · rw [h2]; exact ⟨rfl, ⟨hm1, hc.2.1, hc.2.2.1, hc.2.2.2⟩⟩
      · rename_i p2; obtain ⟨bt, bwdT'⟩ := p2; obtain ⟨hr2, hm2⟩ := h2; rw [hr2]
        have h3 := cachedMapReach_spec (adj := gf.succ) (fuel := gf.fuel) (startOf := fun e => gf.succ.getD (.enc e) []) (e := b.enc) hc.2.2.1
        cases hf3 : cachedMapReach gf.succ gf.fuel (gf.succ.getD (.enc b.enc) []) b.enc c.fwdF <;> rw [hf3] at h3
        · rw [h3]; exact ⟨rfl, ⟨hm1, hm2, hc.2.2.1, hc.2.2.2⟩⟩
        · rename_i p3; obtain ⟨ff, fwdF'⟩ := p3; obtain ⟨hr3, hm3⟩ := h3; rw [hr3]
          have h4 := cachedMapReach_spec (adj := gf.pred) (fuel := gf.fuel) (startOf := fun e => [.enc e]) (e := a.enc) hc.2.2.2
          cases hf4 : cachedMapReach gf.pred gf.fuel [.enc a.enc] a.enc c.bwdF <;> rw [hf4] at h4
          · rw [h4]; exact ⟨rfl, ⟨hm1, hm2, hm3, hc.2.2.2⟩⟩
          · rename_i p4; obtain ⟨bf, bwdF'⟩ := p4; obtain ⟨hr4, hm4⟩ := h4; rw [hr4]
            exact ⟨rfl, ⟨hm1, hm2, hm3, hm4⟩⟩

end AcyclicAndCache

end AIRLean.CmdOrder
