import AIRLean.CmdOrderFast

/-!
# The fast inter-dispatch verdict equals the specification

`CmdOrderFast.verdictFast_sound` proves one direction: a fast "unordered" is a `verdict`
"unordered". Here the converse, so that a verdict that `verdictFast` returns is exactly `verdict`:

* every built edge (`edgeList`) is one `GE` edge (`edge_ge`; the converse of `ge_plus`);
* `search` only inserts nodes reachable from its start (`search_inv`), so a checked forward search
  from the successors of `x` holds exactly the nodes a path from `x` reaches, and a checked backward
  search from `x` exactly the nodes that reach `x` (`fwd_iff`, `bwd_iff`);
* `reachF` and `mayF` on those sets are `ReachR` and `MayReachR` (`reachR_of_reachF`,
  `mayReachR_of_mayF`);
* **`verdictFast_eq`**: if `verdictFast` returns a verdict, it is `verdict`.

Hypothesis beyond `trackedOk` (which `hazardcheck` checks before asking): `KeysUnique`, no
command buffer or encoder id is listed twice. The fast tables keep every entry of an id (`encsOf`,
the commit, host and completion times by command buffer), `CmdOrder.Trace.cb` / `CmdOrder.Trace.enc` only the first;
with a repeated id the fast graph has edges `GE` lacks (e.g. encoder 1 listed in command buffers 10
and 20: a signal in 20 gets an edge from encoder 1, which `EncBefore` denies), so the fast verdict
could say "ordered" where `verdict` says "unordered". Traces from `hazard.Trace` meet it: both lists
come from Python dicts, and `hazardcheck` checks it (`keysUniqueB`, `keysUnique_of`) before asking.

Not proved: that `verdictFast` never returns an error, i.e. that `reach`'s fuel suffices and that
`trackedOk` holds (it does when operation positions are distinct and each operation is listed once
and binds each buffer once). An error is never a verdict: it fails closed.
-/

namespace AIRLean.CmdOrder
open Std

/-- Command buffer and encoder ids are not repeated (true of `hazard.Trace`'s dicts). -/
def KeysUnique (t : Trace) : Prop :=
  (t.cbs.map Prod.fst).Nodup ∧ (t.encs.map Prod.fst).Nodup

/-- Strictly increasing. -/
def ascB : List Nat → Bool
  | a :: b :: l => decide (a < b) && ascB (b :: l)
  | _ => true

theorem ascB_pairwise : ∀ l : List Nat, ascB l = true → l.Pairwise (· < ·)
  | [], _ | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ascB_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- No id twice (sorting, so linear-logarithmic). -/
def nodupB (l : List Nat) : Bool := ascB (l.mergeSort fun a b => decide (a ≤ b))

theorem nodup_of_nodupB {l : List Nat} (h : nodupB l = true) : l.Nodup :=
  (List.mergeSort_perm l _).nodup_iff.mp ((ascB_pairwise _ h).imp Nat.ne_of_lt)

/-- The check of `KeysUnique` `hazardcheck` makes. -/
def keysUniqueB (t : Trace) : Bool := nodupB (t.cbs.map Prod.fst) && nodupB (t.encs.map Prod.fst)

theorem keysUnique_of {t : Trace} (h : keysUniqueB t = true) : KeysUnique t := by
  simp only [keysUniqueB, Bool.and_eq_true] at h
  exact ⟨nodup_of_nodupB h.1, nodup_of_nodupB h.2⟩

theorem lookup_of_nodup {β : Type} : ∀ {l : List (Nat × β)} {p : Nat × β},
    (l.map Prod.fst).Nodup → p ∈ l → l.lookup p.1 = some p.2
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, v) :: l, p, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hk : (p.1 == k) = false := by
        simp only [beq_eq_false_iff_ne]
        intro he; exact hn.1 (he ▸ List.mem_map.mpr ⟨p, h, rfl⟩)
      rw [hk]; exact lookup_of_nodup hn.2 h

section Tables
variable {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]

theorem getD_of_toList {m : HashMap α (List β)} {k : α} {L : List β} (h : (k, L) ∈ m.toList) :
    m.getD k [] = L := by
  rw [HashMap.mem_toList_iff_getElem?_eq_some] at h
  rw [HashMap.getD_eq_getD_getElem?, h]; rfl

end Tables

section Edges
variable (t : Trace) (mw : Op → Nat → Bool)

theorem cb_of (hk : KeysUnique t) {p : Nat × CBInfo} (h : p ∈ t.cbs) : t.cb p.1 = some p.2 :=
  lookup_of_nodup hk.1 h

theorem enc_of (hk : KeysUnique t) {p : Nat × EncInfo} (h : p ∈ t.encs) : t.enc p.1 = some p.2 :=
  lookup_of_nodup hk.2 h

theorem mem_encsOf {c : Nat} {p : Nat × EncInfo} :
    p ∈ (index t).encsOf.getD c [] ↔ p ∈ t.encs ∧ p.2.cb = c := by
  show _ ∈ (group _).getD _ [] ↔ _
  rw [mem_group]
  constructor
  · intro h
    obtain ⟨p', hp', he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    exact ⟨hp', h1⟩
  · rintro ⟨hp, rfl⟩; exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem fence_ge {bv : Bool} {x y : Node} (h : (x, y) ∈ fenceEdges t (index t)) :
    GE t mw bv x y := by
  unfold fenceEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, index_encQ,
    Prod.mk.injEq] at h
  obtain ⟨u, hu, w, ⟨hw, hne, hc⟩, rfl, rfl⟩ := h
  rw [mem_group] at hw
  obtain ⟨w', hw', hww⟩ := List.mem_map.mp hw
  simp only [Prod.mk.injEq] at hww
  obtain ⟨hf, rfl⟩ := hww
  exact Or.inl ⟨hne, u, hu, w', hw', rfl, rfl, hf.symm, hc⟩

theorem uv_mem {f : Option Nat} {x : Nat} :
    x ∈ (group ((t.mlx.filter (·.upd)).filterMap fun m => m.v.map (m.fence, ·))).getD f [] ↔
      x ∈ updVals t f := by
  rw [mem_group]
  simp only [updVals, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
    Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    obtain ⟨m, ⟨hm, hu⟩, y, hy, hmf, hyx⟩ := h
    exact ⟨m, ⟨hm, hu, hmf⟩, hyx ▸ hy⟩
  · intro h
    obtain ⟨m, ⟨hm, hu, hmf⟩, hy⟩ := h
    exact ⟨m, ⟨hm, hu⟩, x, hy, hmf, rfl⟩

theorem mlx_ge {bv : Bool} {x y : Node} (h : (x, y) ∈ mlxEdges t bv) : GE t mw bv x y := by
  unfold mlxEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq] at h
  obtain ⟨m2, ⟨hm2, hu2⟩, m1, ⟨hm1, hne, hrel⟩, rfl, rfl⟩ := h
  rw [mem_group] at hm1
  obtain ⟨m1', hm1', he⟩ := List.mem_map.mp hm1
  simp only [Prod.mk.injEq] at he
  obtain ⟨hf, rfl⟩ := he
  obtain ⟨hm1', hu1⟩ := List.mem_filter.mp hm1'
  refine Or.inr (Or.inr (Or.inl ⟨hne, m1', hm1', m2, hm2, hu1, by simpa using hu2, hf, rfl, rfl,
    fun v hv w hw => ?_⟩))
  have hr := hrel v hv w hw
  rcases hr with hr | ⟨hb, hr⟩
  · exact Or.inl hr
  · refine Or.inr ⟨hb, ?_⟩
    rw [← hr]
    exact least_congr (fun x => (uv_mem t).symm) w

theorem qBarrier_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ qBarrierEdges t (index t)) : GE t mw bv x y := by
  unfold qBarrierEdges at h
  obtain ⟨qb, hqb, h⟩ := List.mem_flatMap.mp h
  obtain ⟨hqb, heff⟩ := List.mem_filter.mp hqb
  rw [index_enc] at h
  cases hiq : t.enc qb.enc with
  | none => rw [hiq] at h; cases h
  | some iq =>
    rw [hiq] at h; dsimp only at h
    cases hprod : qb.isProducer
    · rw [hprod] at h; simp only [Bool.not_false, ite_true] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hp, hcond⟩ := List.mem_filter.mp hp
        obtain ⟨hpe, hcb⟩ := (mem_encsOf t).mp hp
        simp only [decide_eq_true_eq] at hcond
        exact Or.inr (Or.inr (Or.inr ⟨⟨hcond.1, p.2, by simp [enc_of t hk hpe], iq, by simp [hiq],
          Or.inl ⟨hcb, hcond.2⟩⟩, qb, hqb, heff, Or.inl ⟨hprod, rfl⟩⟩))
      · rw [index_cb] at h
        cases hc2 : t.cb iq.cb with
        | none => rw [hc2] at h; cases h
        | some c2 =>
          rw [hc2] at h; dsimp only at h
          by_cases hq2 : c2.q = 0
          · simp [hq2] at h
          · rw [show (c2.q == 0) = false by simp [hq2]] at h
            simp only [Bool.false_eq_true, ite_false] at h
            cases hk2 : c2.commit with
            | none => rw [hk2] at h; cases h
            | some k2 =>
              rw [hk2] at h; dsimp only at h
              obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
              obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
              obtain ⟨hpc, hq1, hqq⟩ := (mem_cbsOfQ t).mp hp
              obtain ⟨q, hq', he⟩ := List.mem_map.mp hql
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨hq', hne⟩ := List.mem_filter.mp hq'
              obtain ⟨hqe, hqcb⟩ := (mem_encsOf t).mp hq'
              cases hk1 : p.2.commit with
              | none => simp [hk1] at hcm
              | some k1 =>
                simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
                exact Or.inr (Or.inr (Or.inr ⟨⟨by simpa using hne, q.2, by simp [enc_of t hk hqe], iq,
                  by simp [hiq], Or.inr ⟨p.2, by simp [hqcb, cb_of t hk hpc], c2, by simp [hc2],
                  hq1, hqq, k1, by simp [hk1], k2, by simp [hk2], hcm⟩⟩,
                  qb, hqb, heff, Or.inl ⟨hprod, rfl⟩⟩))
    · rw [hprod] at h; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hp, hcond⟩ := List.mem_filter.mp hp
        obtain ⟨hpe, hcb⟩ := (mem_encsOf t).mp hp
        simp only [decide_eq_true_eq] at hcond
        exact Or.inr (Or.inr (Or.inr ⟨⟨hcond.1, iq, by simp [hiq], p.2, by simp [enc_of t hk hpe],
          Or.inl ⟨hcb.symm, hcond.2⟩⟩, qb, hqb, heff, Or.inr ⟨hprod, rfl⟩⟩))
      · rw [index_cb] at h
        cases hc1 : t.cb iq.cb with
        | none => rw [hc1] at h; cases h
        | some c1 =>
          rw [hc1] at h; dsimp only at h
          by_cases hq1 : c1.q = 0
          · simp [hq1] at h
          · rw [show (c1.q == 0) = false by simp [hq1]] at h
            simp only [Bool.false_eq_true, ite_false] at h
            cases hk1 : c1.commit with
            | none => rw [hk1] at h; cases h
            | some k1 =>
              rw [hk1] at h; dsimp only at h
              obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
              obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
              obtain ⟨hpc, _, hqq⟩ := (mem_cbsOfQ t).mp hp
              obtain ⟨q, hq', he⟩ := List.mem_map.mp hql
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨hq', hne⟩ := List.mem_filter.mp hq'
              obtain ⟨hqe, hqcb⟩ := (mem_encsOf t).mp hq'
              cases hk2 : p.2.commit with
              | none => simp [hk2] at hcm
              | some k2 =>
                simp only [hk2, Option.any_some, decide_eq_true_eq] at hcm
                exact Or.inr (Or.inr (Or.inr ⟨⟨by simpa using hne, iq, by simp [hiq], q.2,
                  by simp [enc_of t hk hqe], Or.inr ⟨c1, by simp [hc1], p.2,
                  by simp [hqcb, cb_of t hk hpc], hq1, hqq.symm, k1, by simp [hk1], k2,
                  by simp [hk2], hcm⟩⟩,
                  qb, hqb, heff, Or.inr ⟨hprod, rfl⟩⟩))

theorem signal_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ signalEdges t (index t)) : GE t mw bv x y := by
  unfold signalEdges at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq] at h
  obtain ⟨g, hg, p, ⟨hp, hn⟩, rfl, rfl⟩ := h
  obtain ⟨hp, hcb⟩ := (mem_encsOf t).mp hp
  exact Or.inl ⟨g, hg, rfl, rfl, p.2, by simp [enc_of t hk hp], hcb, hn⟩

theorem qSignal_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ qSignalEdges t (index t)) : GE t mw bv x y := by
  unfold qSignalEdges at h
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  by_cases hq0 : g.q = 0
  · simp [hq0] at h
  · rw [show (g.q == 0) = false by simp [hq0]] at h
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
    obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
    obtain ⟨hpc, _, hqq⟩ := (mem_cbsOfQ t).mp hp
    obtain ⟨q, hq', he⟩ := List.mem_map.mp hql
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hqe, hqcb⟩ := (mem_encsOf t).mp hq'
    cases hk1 : p.2.commit with
    | none => simp [hk1] at hcm
    | some k =>
      simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
      exact Or.inr ⟨g, hg, rfl, rfl, hq0, q.2, by simp [enc_of t hk hqe], p.2,
        by simp [hqcb, cb_of t hk hpc], hqq, k, by simp [hk1], hcm⟩

theorem chain_mem : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.1 ∈ l ∧ q.2 ∈ l
  | [], _, h => by simp [chain] at h
  | [_], _, h => by simp [chain] at h
  | a :: b :: l, q, h => by
    unfold chain at h
    rcases List.mem_append.mp h with h | h
    · by_cases hab : a < b
      · simp [hab] at h; subst h; simp
      · simp [hab] at h
    · obtain ⟨h1, h2⟩ := chain_mem (b :: l) q h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem value_ge {x y : Node} (h : (x, y) ∈ valueEdges (index t)) : GE t mw true x y := by
  unfold valueEdges at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨p, hp, q, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hL := getD_of_toList hp
  have h1 := chain_lt _ q hq
  obtain ⟨hq1, hq2⟩ := chain_mem _ q hq
  rw [List.mem_mergeSort, ← hL, mem_index_vals] at hq1 hq2
  exact ⟨rfl, rfl, h1, hq1, hq2⟩

theorem wait_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ waitEdges t (index t)) : GE t mw bv x y := by
  unfold waitEdges at h
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  rw [least_congr (fun x => mem_index_vals t) w.v] at h
  split at h
  · rename_i v hv
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨p, ⟨hp, hn⟩, rfl, rfl⟩ := h
    obtain ⟨hp, hcb⟩ := (mem_encsOf t).mp hp
    exact Or.inl ⟨w, hw, rfl, hv, p.2, by simp [enc_of t hk hp], hcb, hn⟩
  · exact absurd h List.not_mem_nil

theorem qWait_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ qWaitEdges t (index t)) : GE t mw bv x y := by
  unfold qWaitEdges at h
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  by_cases hq0 : w.q = 0
  · simp [hq0] at h
  · rw [show (w.q == 0) = false by simp [hq0]] at h
    simp only [Bool.false_eq_true, ite_false] at h
    rw [least_congr (fun x => mem_index_vals t) w.v] at h
    split at h
    · rename_i v hv
      obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
      obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
      obtain ⟨hpc, _, hqq⟩ := (mem_cbsOfQ t).mp hp
      obtain ⟨q, hq', he⟩ := List.mem_map.mp hql
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hqe, hqcb⟩ := (mem_encsOf t).mp hq'
      cases hk1 : p.2.commit with
      | none => simp [hk1] at hcm
      | some k =>
        simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
        exact Or.inr ⟨w, hw, rfl, hv, hq0, q.2, by simp [enc_of t hk hqe], p.2,
          by simp [hqcb, cb_of t hk hpc], hqq, k, by simp [hk1], hcm⟩
    · exact absurd h List.not_mem_nil

theorem step_ge (hk : KeysUnique t) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ stepEdges t (index t)) : GE t mw bv x y := by
  unfold stepEdges at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
        split at h
        · rename_i s hs
          obtain ⟨q, hq, he⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hq, hcb⟩ := (mem_encsOf t).mp hq
          exact ⟨q.2, by simp [enc_of t hk hq], p.2, by simp [hcb, cb_of t hk hp], hs⟩
        · exact absurd h List.not_mem_nil
      · obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp h
        rw [index_cb] at he
        obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨c, hc, hcs⟩ := Option.bind_eq_some_iff.mp hs
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Or.inl ⟨g, hg, rfl, rfl, c, by simp [hc], hcs⟩
    · obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inr (Or.inl ⟨g, hg, rfl, rfl, rfl⟩)
  · obtain ⟨g, hg, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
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

/-- **Every edge of the sweep is a tracked edge** of the whole list `L` (sorted strictly by `k`):
from the last writer before `o` to `o`, or from a reader after every writer before the writer `o`. -/
theorem sweep_sound (L : List Op) (hp : L.Pairwise (fun x y => k x < k y)) :
    ∀ (S P : List Op) (lw : Option Op) (rs : List Op), L = P ++ S → SSound W k P lw rs →
    ∀ e ∈ sweep W S lw rs, ∃ o ∈ L, e.2 = Node.enc o.enc ∧
      ((∃ w ∈ L, W w = true ∧ k w < k o ∧
          (∀ w' ∈ L, W w' = true → k w' < k o → k w' ≤ k w) ∧ e.1 = Node.enc w.enc) ∨
        (W o = true ∧ ∃ r ∈ L, W r = false ∧ k r < k o ∧
          (∀ w' ∈ L, W w' = true → k w' < k o → k w' < k r) ∧ e.1 = Node.enc r.enc))
  | [], _, _, _, _, _, e, he => absurd he List.not_mem_nil
  | x :: S, P, lw, rs, hL, hinv, e, he => by
    subst hL
    obtain ⟨_, hpS, hPS⟩ := List.pairwise_append.mp hp
    have hxS := List.pairwise_cons.mp hpS
    have hxP : ∀ w ∈ P, k w < k x := fun w hw => hPS w hw x List.mem_cons_self
    have inP : ∀ z ∈ P ++ x :: S, k z < k x → z ∈ P := by
      intro z hz hlt
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with hz | hz
        · rw [hz] at hlt; omega
        · have := hxS.1 z hz; omega
    have hxL : x ∈ P ++ x :: S := List.mem_append_right _ List.mem_cons_self
    have hPL : ∀ z ∈ P, z ∈ P ++ x :: S := fun z hz => List.mem_append_left _ hz
    have heq : P ++ x :: S = (P ++ [x]) ++ S := by simp
    unfold sweep at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      refine ⟨x, hxL, rfl, ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · -- the last writer
        left
        cases lw with
        | none => exact absurd hy List.not_mem_nil
        | some w0 =>
          obtain ⟨h0P, h0W, h0max⟩ := hinv.1
          have : y = w0 := by simpa using hy
          subst this
          exact ⟨y, hPL y h0P, h0W, hxP y h0P,
            fun w' hw' hW hlt => h0max w' (inP w' hw' hlt) hW, rfl⟩
      · -- a reader before the writer `x`
        right
        by_cases hWx : W x = true
        · simp only [hWx, ite_true] at hy
          obtain ⟨hyP, hyW, hyaft⟩ := hinv.2 y hy
          exact ⟨hWx, y, hPL y hyP, hyW, hxP y hyP,
            fun w' hw' hW hlt => hyaft w' (inP w' hw' hlt) hW, rfl⟩
        · simp only [hWx] at hy; exact absurd hy List.not_mem_nil
    · cases hWx : W x
      · rw [hWx] at he
        simp only [Bool.false_eq_true, ite_false] at he
        refine sweep_sound (P ++ x :: S) hp S (P ++ [x]) lw (x :: rs) heq ⟨?_, ?_⟩ e he
        · cases lw with
          | none =>
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hinv.1 w hw
            · rw [List.mem_singleton.mp hw]; exact hWx
          | some w0 =>
            obtain ⟨h0P, h0W, h0max⟩ := hinv.1
            refine ⟨List.mem_append_left _ h0P, h0W, fun w hw hW => ?_⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact h0max w hw hW
            · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
        · intro r hr
          have wP : ∀ w ∈ P ++ [x], W w = true → w ∈ P := by
            intro w hw hW
            rcases List.mem_append.mp hw with hw | hw
            · exact hw
            · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_append_right _ List.mem_cons_self, hWx,
              fun w hw hW => hxP w (wP w hw hW)⟩
          · obtain ⟨hrP, hrW, hraft⟩ := hinv.2 r hr
            exact ⟨List.mem_append_left _ hrP, hrW, fun w hw hW => hraft w (wP w hw hW) hW⟩
      · rw [hWx] at he
        simp only [ite_true] at he
        refine sweep_sound (P ++ x :: S) hp S (P ++ [x]) (some x) [] heq ⟨?_, ?_⟩ e he
        · refine ⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw _ => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact Nat.le_of_lt (hxP w hw)
          · rw [List.mem_singleton.mp hw]; exact Nat.le_refl _
        · intro r hr; exact absurd hr List.not_mem_nil

end Sweep

section Tracked
variable (t : Trace) (mw : Op → Nat → Bool)

theorem tracked_ge (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node} (hne : x ≠ y)
    (h : (x, y) ∈ trackedEdges t mw (index t)) : GE t mw bv x y := by
  unfold trackedEdges at h
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
  have hpw : p.2.Pairwise (fun x y => tkey t x < tkey t y) := by
    have := strictB_pairwise _ _ (List.all_eq_true.mp hok _ hp)
    simpa [index_tkey] using this
  unfold tgroups at hp
  obtain ⟨⟨⟨q, u⟩, L0⟩, hL0, rfl⟩ := List.mem_map.mp hp
  have hL := getD_of_toList hL0
  have hS : ∀ o, o ∈ L0.mergeSort (fun a b => decide ((index t).tkey a ≤ (index t).tkey b)) ↔
      TUse t o u q := fun o => by rw [List.mem_mergeSort, ← hL]; exact mem_tgroup t
  obtain ⟨o, ho, hy, hcase⟩ := sweep_sound (fun o => mw o u) (tkey t) _ hpw _ [] none []
    (by simp) ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ _ he
  simp only at hy hcase
  subst hy
  have hoT := (hS o).mp ho
  have hT : ∀ o', o' ∈ t.ops → TUse t o' u q → o' ∈ L0.mergeSort _ := fun o' _ h => (hS o').mpr h
  rcases hcase with ⟨w, hw, hW, hlt, hmax, rfl⟩ | ⟨hWo, r, hr, hrW, hlt, haft, rfl⟩
  · exact Or.inr (Or.inl (trackedE_of t mw (fun h => hne (by rw [h])) hoT rfl (Or.inl
      ⟨w, ((hS w).mp hw).1, ⟨(hS w).mp hw, hW, hlt,
        fun o' ho' hU hW' hl => hmax o' (hT o' ho' hU) hW' hl⟩, rfl⟩)))
  · exact Or.inr (Or.inl (trackedE_of t mw (fun h => hne (by rw [h])) hoT rfl (Or.inr
      ⟨hWo, r, ((hS r).mp hr).1, (hS r).mp hr, hrW, hlt, rfl,
        fun o' ho' hU hW' hl => haft o' (hT o' ho' hU) hW' hl⟩)))

/-- **Every built edge is a `GE` edge** (the converse of `ge_plus`). -/
theorem edge_ge (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {bv : Bool}
    {x y : Node} (h : (x, y) ∈ edgeList t mw (index t) bv) : GE t mw bv x y := by
  unfold edgeList at h
  obtain ⟨h, hne⟩ := List.mem_filter.mp h
  have hne : x ≠ y := by simpa using hne
  simp only [List.mem_append] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact fence_ge t mw h
  · exact tracked_ge t mw hok hne h
  · exact mlx_ge t mw h
  · exact qBarrier_ge t mw hk h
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
    have hx := hq x List.mem_cons_self
    have hys : ∀ y ∈ (adj.getD x []).filter fun y => !s.contains y, P y :=
      fun y hy => hP x y hx (List.mem_filter.mp hy).1
    apply search_inv P hP n
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hys y hy
      · exact hq y (List.mem_cons_of_mem _ hy)
    · intro y hy
      rcases foldl_insert_contains _ s y hy with hy | hy
      · exact hys y hy
      · exact hs y hy

theorem reach_inv {adj : HashMap Node (List Node)} {fuel : Nat} {start : List Node}
    {s : HashSet Node} (h : reach adj fuel start = .ok s) (P : Node → Prop)
    (hP : ∀ x y, P x → y ∈ adj.getD x [] → P y) (hst : ∀ y ∈ start, P y) :
    ∀ y, s.contains y = true → P y := by
  unfold reach at h
  dsimp only at h
  split at h
  · cases h
    refine search_inv P hP _ _ _ hst fun y hy => ?_
    rcases foldl_insert_contains _ _ y hy with hy | hy
    · exact hst y hy
    · simp at hy
  · cases h

end Search

section Verdict
variable (t : Trace) (mw : Op → Nat → Bool)

theorem succ_edge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).succ.getD x []) :
    (x, y) ∈ edgeList t mw (index t) bv := by
  unfold graph at h; dsimp only at h
  exact mem_group.mp h

theorem pred_edge {bv : Bool} {x y : Node} (h : x ∈ (graph t mw (index t) bv).pred.getD y []) :
    (x, y) ∈ edgeList t mw (index t) bv := by
  unfold graph at h; dsimp only at h
  obtain ⟨e, he, hxy⟩ := List.mem_map.mp (mem_group.mp h)
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  exact he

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
  rcases Star.head_cases h with h | ⟨z, hz, _⟩
  · cases h
  · exact step_of_nodes t (source_mem t mw hz)

theorem stepMax_spec : ∀ (l : List Node) (m : Nat),
    l.foldl (fun m x => match x with | .step k => max m k | _ => m) m = m ∨
    ∃ k, Node.step k ∈ l ∧ l.foldl (fun m x => match x with | .step k => max m k | _ => m) m = k
  | [], m => Or.inl rfl
  | x :: l, m => by
    rw [List.foldl_cons]
    rcases stepMax_spec l _ with h | ⟨k, hk, h⟩
    · rw [h]
      cases x with
      | step k =>
        rcases Nat.le_total m k with hmk | hmk
        · exact Or.inr ⟨k, List.mem_cons_self, by simp [Nat.max_eq_right hmk]⟩
        · exact Or.inl (by simp [Nat.max_eq_left hmk])
      | enc => exact Or.inl rfl
      | ev => exact Or.inl rfl
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem lt_stepMax {h : Nat} {l : List Node} (hl : h < stepMax l) :
    ∃ s, Node.step s ∈ l ∧ h < s := by
  have hs : stepMax l = 0 ∨ ∃ k, Node.step k ∈ l ∧ stepMax l = k := by
    unfold stepMax; exact stepMax_spec l 0
  rcases hs with he | ⟨k, hk, he⟩
  · omega
  · exact ⟨k, hk, he ▸ hl⟩

/-- **`reachF` decides `ReachR`** (the converse of `reachF_of`): given the exact sets and completion
times that are among `tm`'s. -/
theorem reachR_of_reachF {bv : Bool} {tm : Nat → List Nat} {tm' : HashMap Nat (List Nat)}
    (htm : ∀ c x, x ∈ tm'.getD c [] → x ∈ tm c) {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : reachF (index t) tm' F B a b = true) : ReachR t mw (Star (GE t mw bv)) bv tm a b := by
  unfold reachF at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨x, hx, hop⟩
  · obtain ⟨z, hz, hzb⟩ := (hF _ h).head_star
    exact Or.inl ⟨z, target_mem t mw hz, hz, hzb⟩
  · have hax : Star (GE t mw bv) (.enc a.enc) (.enc x) := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Star.refl _
      · simp only [encsIn, List.mem_filterMap] at hx
        obtain ⟨n, hn, hnx⟩ := hx
        cases n with
        | enc e =>
          cases hnx
          exact (hF _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hn))).star
        | ev => cases hnx
        | step => cases hnx
    unfold hopF at hop
    rw [index_enc] at hop
    split at hop
    · rename_i i hi
      have hi' : i ∈ (t.enc x).toList := by simp [hi]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hop
      obtain ⟨hcb, hh, hhm, hcase⟩ := hop
      refine Or.inr ⟨x, enc_mem_keys t hi', hax, i, hi', hcb, hh, htm _ _ hhm, ?_⟩
      rcases hcase with hc | hc
      · left
        rw [index_cb] at hc
        split at hc
        · rename_i k hk
          obtain ⟨c, hc', hck⟩ := Option.bind_eq_some_iff.mp hk
          exact ⟨c, by simp [hc'], k, by simp [hck], by simpa using hc⟩
        · cases hc
      · right
        obtain ⟨s, hs, hlt⟩ := lt_stepMax hc
        have hsb := hB _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hs))
        exact ⟨s, step_of_star t mw hsb, hlt, hsb⟩
    · cases hop

/-- **`mayF` decides `MayReachR`** (the converse of `mayF_of`). -/
theorem mayReachR_of_mayF {B : HashSet Node} {a b : Op}
    (hB : ∀ y, B.contains y = true → Star (GE t mw false) y (.enc a.enc))
    (h : mayF (index t) B b = true) : MayReachR t (Star (GE t mw false)) b a := by
  unfold mayF at h
  obtain ⟨x, hx, hm⟩ := List.any_eq_true.mp h
  have hxB := hB x (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hx))
  cases x with
  | enc e =>
    simp only [index_enc] at hm
    split at hm
    · rename_i ib hib
      obtain ⟨i, hi, hle⟩ := List.any_eq_true.mp hm
      have hi' : (e, i) ∈ t.encs := by
        have : i ∈ (group t.encs).getD e [] := hi
        exact mem_group.mp this
      exact Or.inl ⟨ib, by simp [hib], (e, i), hi', by simpa using hle, hxB⟩
    · cases hm
  | ev => cases hm
  | step s => exact Or.inr ⟨s, step_of_star t mw hxB, by simpa using hm, hxB⟩

theorem hostTimes_of_hostList (hk : KeysUnique t) {c x : Nat} (h : (c, x) ∈ hostList t) :
    x ∈ hostTimes t c := by
  unfold hostList at h
  unfold hostTimes
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · apply List.mem_append_left
      obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [cb_of t hk hp, hy]
    · apply List.mem_append_right
      obtain ⟨hv, hm, h⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hg, hc⟩ := List.mem_filter.mp hg
      obtain ⟨g', hg', hge⟩ := List.mem_map.mp (mem_group.mp hg)
      simp only [Prod.mk.injEq] at hge
      obtain ⟨hev, rfl⟩ := hge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      exact ⟨hv, ⟨hm, Or.inl ⟨g', hg', ⟨⟨⟨rfl, hev⟩, hc.1⟩, hc.2⟩⟩⟩, rfl⟩
  · apply List.mem_append_right
    obtain ⟨hv, hm, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨hg1, hc⟩ := List.mem_filter.mp hg
    obtain ⟨g', hg', hge⟩ := List.mem_map.mp (mem_group.mp hg1)
    simp only [Prod.mk.injEq] at hge
    obtain ⟨hev, rfl⟩ := hge
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hp1, hcm⟩ := List.mem_filter.mp hp
    obtain ⟨p', hp', hpf⟩ := List.mem_filterMap.mp (mem_group.mp hp1)
    by_cases hq0 : p'.2.q = 0
    · simp [hq0] at hpf
    · simp only [show (p'.2.q == 0) = false by simp [hq0], Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at hpf
      obtain ⟨hqq, rfl⟩ := hpf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, List.any_eq_true]
      refine ⟨hv, ⟨hm, Or.inr ⟨g', hg', ?_⟩⟩, rfl⟩
      rw [cb_of t hk hp']
      have hgq0 : g'.q ≠ 0 := hqq ▸ hq0
      simp [hqq, hgq0, hcm, hev, hc.1, hc.2]

theorem index_host (hk : KeysUnique t) {c x : Nat} (h : x ∈ (index t).host.getD c []) :
    x ∈ hostTimes t c := by
  have : x ∈ (group (hostList t)).getD c [] := h
  exact hostTimes_of_hostList t hk (mem_group.mp this)

theorem index_lax (hk : KeysUnique t) {c x : Nat} (h : x ∈ (index t).lax.getD c []) :
    x ∈ laxTimes t c := by
  have : x ∈ (group (hostList t ++ t.cbs.filterMap fun p => p.2.complete.map (p.1, ·))).getD c [] := h
  rcases List.mem_append.mp (mem_group.mp this) with h | h
  · exact List.mem_append_left _ (hostTimes_of_hostList t hk h)
  · apply List.mem_append_right
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [doneTimes, cb_of t hk hp, hy]

/-- `pick` is `verdictR`'s choice (the instances are implicit: `verdict` decides classically). -/
theorem pick_eq {o w : Bool} {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (ho : o = true ↔ P)
    (hw : w = true ↔ Q) :
    pick o w = if P then .ordered else if Q then .serialized else .unordered := by
  unfold pick
  by_cases hP : P
  · simp [hP, ho.mpr hP]
  · have ho' : ¬ o = true := fun h => hP (ho.mp h)
    by_cases hQ : Q
    · simp [hP, ho', hQ, hw.mpr hQ]
    · have hw' : ¬ w = true := fun h => hQ (hw.mp h)
      simp [hP, ho', hQ, hw']

/-- **The fast verdict is the specification.** When `verdictFast` (on the trace's tables and
graphs, after `trackedOk`) returns a verdict, it is `CmdOrder.verdict`; errors (a failed closure
check) are excluded and fail closed. `KeysUnique`: no command buffer or encoder id is listed twice. -/
theorem verdictFast_eq (hk : KeysUnique t) (hok : trackedOk t (index t) = true) {a b : Op}
    {u : Nat} {v : Verdict}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok v) :
    v = verdict t mw a b u := by
  unfold verdictFast at h
  dsimp only at h
  unfold verdict verdictR
  split at h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    split
    · rfl
    · rename_i hn
      refine absurd (Or.inl ?_) hn
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr ⟨hc.1, Or.inl hc.2⟩
  rename_i hsc
  split at h
  · rename_i ft bt ff bf hft hbt hff hbf
    cases h
    have host := fun c x (hx : x ∈ hostTimes t c) => host_index t hx
    have lax := fun c x (hx : x ∈ laxTimes t c) => lax_index t hx
    have hFt := fwd_iff t mw hk hok hft
    have hBt := bwd_iff t mw hk hok hbt
    have hFf := fwd_iff t mw hk hok hff
    have hBf := bwd_iff t mw hk hok hbf
    have r1 : reachF (index t) (index t).host ft bt a b = true ↔
        ReachR t mw (Star (GE t mw true)) true (hostTimes t) a b :=
      ⟨reachR_of_reachF t mw (fun _ _ => index_host t hk) (fun y => (hFt y).mp)
        (fun y => (hBt y).mp),
       reachF_of t mw host (fun y => (hFt y).mpr) (fun y => (hBt y).mpr)⟩
    have r2 : reachF (index t) (index t).lax ft bt a b = true ↔
        ReachR t mw (Star (GE t mw true)) true (laxTimes t) a b :=
      ⟨reachR_of_reachF t mw (fun _ _ => index_lax t hk) (fun y => (hFt y).mp)
        (fun y => (hBt y).mp),
       reachF_of t mw lax (fun y => (hFt y).mpr) (fun y => (hBt y).mpr)⟩
    have r3 : reachF (index t) (index t).host ff bf b a = true ↔
        ReachR t mw (Star (GE t mw false)) false (hostTimes t) b a :=
      ⟨reachR_of_reachF t mw (fun _ _ => index_host t hk) (fun y => (hFf y).mp)
        (fun y => (hBf y).mp),
       reachF_of t mw host (fun y => (hFf y).mpr) (fun y => (hBf y).mpr)⟩
    have r4 : reachF (index t) (index t).lax ff bf b a = true ↔
        ReachR t mw (Star (GE t mw false)) false (laxTimes t) b a :=
      ⟨reachR_of_reachF t mw (fun _ _ => index_lax t hk) (fun y => (hFf y).mp)
        (fun y => (hBf y).mp),
       reachF_of t mw lax (fun y => (hFf y).mpr) (fun y => (hBf y).mpr)⟩
    have r5 : mayF (index t) bf b = true ↔ MayReachR t (Star (GE t mw false)) b a :=
      ⟨mayReachR_of_mayF t mw (fun y => (hBf y).mp), mayF_of t mw (fun y => (hBf y).mpr)⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq, not_or, not_and] at hsc
    refine pick_eq ?_ ?_
    · unfold FwdOrd RevOrd
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, r1, r3, r5]
      by_cases hab : a.enc = b.enc
      · simp [hab, hsc.1 hab]
      · simp [hab, hsc.2 hab]
    · unfold FwdWeak RevWeak
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, r2, r4, r5, and_assoc]
  all_goals cases h

end Verdict

end AIRLean.CmdOrder
