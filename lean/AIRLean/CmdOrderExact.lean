import AIRLean.CmdOrderFast

/-!
# "Ordered" from the fast verdict is "ordered" from `verdict`

`CmdOrderFast.verdictFast_sound` proves the direction zero false positives needs: "unordered"
from `verdictFast` is "unordered" from `CmdOrder.verdict`. Lean's own enumeration of candidate
pairs (`HazardPairs`) drops the pairs it finds ordered, so it needs the other direction too, or a
pair could hide:

* `reach_sub` — a search result holds only nodes reachable from its start (the checks of
  `reach` give the converse);
* `edge_ge` — every built edge is an edge of `GE`, on a trace whose command buffer and encoder
  ids are distinct (`wfB`, decided) and whose tracked groups are strictly ordered (`trackedOk`);
* `verdictFast_ordered` — when `verdictFast` says "ordered", so does `verdict`.
-/

namespace AIRLean.CmdOrder.Exact
open Std

/-! ## Searches find only reachable nodes -/

section Search

theorem foldl_insert_contains {x : Node} : ∀ (ys : List Node) (s : HashSet Node),
    (ys.foldl (fun s y => s.insert y) s).contains x = true → s.contains x = true ∨ x ∈ ys
  | [], _, h => Or.inl h
  | y :: ys, s, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_contains ys _ h with h | h
    · rw [HashSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inr (by rw [beq_iff_eq.mp h]; exact List.mem_cons_self)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

variable (adj : HashMap Node (List Node)) (P : Node → Prop)

theorem search_sub (hP : ∀ x y, P x → y ∈ adj.getD x [] → P y) :
    ∀ (k : Nat) (work : List Node) (s : HashSet Node), (∀ x, s.contains x = true → P x) →
      (∀ x ∈ work, P x) → ∀ x, (search adj k work s).contains x = true → P x
  | 0, _, _, hs, _ => by simpa [search] using hs
  | _ + 1, [], _, hs, _ => by simpa [search] using hs
  | k + 1, z :: rest, s, hs, hw => by
    have hz := hw z List.mem_cons_self
    have hys : ∀ y ∈ (adj.getD z []).filter (fun y => !s.contains y), P y := fun y hy =>
      hP z y hz (List.mem_filter.mp hy).1
    unfold search
    apply search_sub hP k
    · intro y hy
      rcases foldl_insert_contains _ s hy with h | h
      · exact hs y h
      · exact hys y h
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hys y h
      · exact hw y (List.mem_cons_of_mem _ h)

/-- **A search result holds only what its start reaches.** -/
theorem reach_sub {fuel : Nat} {start : List Node} {s : HashSet Node}
    (h : reach adj fuel start = .ok s) :
    ∀ x, s.contains x = true → ∃ y ∈ start, Star (fun a b => b ∈ adj.getD a []) y x := by
  unfold reach at h
  dsimp only at h
  split at h
  · cases h
    apply search_sub adj (fun x => ∃ y ∈ start, Star (fun a b => b ∈ adj.getD a []) y x)
    · rintro x y ⟨z, hz, hzx⟩ hy; exact ⟨z, hz, Star.tail hzx hy⟩
    · intro x hx
      rcases foldl_insert_contains start ∅ hx with h | h
      · simp at h
      · exact ⟨x, h, Star.refl _⟩
    · intro x hx; exact ⟨x, hx, Star.refl _⟩
  · cases h

end Search

/-! ## Well-formed traces -/

/-- `l` has no repeated element (decided with a hash set). -/
def nodupB (l : List Nat) : Bool :=
  (l.foldl (fun (p : HashSet Nat × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) (∅, true)).2

theorem nodupB_go : ∀ (l : List Nat) (s : HashSet Nat) (ok : Bool),
    (l.foldl (fun (p : HashSet Nat × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) (s, ok)).2 = true →
      ok = true ∧ l.Nodup ∧ ∀ x ∈ l, s.contains x = false
  | [], _, ok, h => ⟨h, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, s, ok, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := nodupB_go l _ _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    refine ⟨h1.1, List.nodup_cons.mpr ⟨fun hx => ?_, h2⟩, fun y hy => ?_⟩
    · have := h3 x hx; simp [HashSet.contains_insert] at this
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.2
      · have := h3 y hy; rw [HashSet.contains_insert] at this; simp_all

theorem nodupB_nodup {l : List Nat} (h : nodupB l = true) : l.Nodup := (nodupB_go l ∅ true h).2.1

/-- Command buffer and encoder ids are distinct (the Python's dicts guarantee it). -/
def wfB (t : Trace) : Bool := nodupB (t.cbs.map Prod.fst) && nodupB (t.encs.map Prod.fst)

theorem lookup_of_mem {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β},
    (l.map Prod.fst).Nodup → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', v') :: l, k, v, hn, h => by
    rw [List.lookup_cons]
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp h with hm | hm
    · cases hm; simp
    · have hk : k ≠ k' := fun he => hn'.1 (List.mem_map.mpr ⟨_, hm, by simp [he]⟩)
      have : (k == k') = false := by simp [hk]
      rw [this]; exact lookup_of_mem hn'.2 hm

section Wf
variable (t : Trace) (hwf : wfB t = true)
include hwf

theorem cb_of_mem {c : Nat} {ci : CBInfo} (h : (c, ci) ∈ t.cbs) : t.cb c = some ci := by
  unfold wfB at hwf; simp only [Bool.and_eq_true] at hwf
  exact lookup_of_mem (nodupB_nodup hwf.1) h

theorem enc_of_mem {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) : t.enc e = some i := by
  unfold wfB at hwf; simp only [Bool.and_eq_true] at hwf
  exact lookup_of_mem (nodupB_nodup hwf.2) h

end Wf

/-! ## The tables, the other way -/

section Index
variable (t : Trace)

theorem mem_encsOf {c : Nat} {p : Nat × EncInfo} (h : p ∈ (index t).encsOf.getD c []) :
    p ∈ t.encs ∧ p.2.cb = c := by
  have h' : (c, p) ∈ t.encs.map fun p => (p.2.cb, p) := mem_group.mp h
  obtain ⟨q, hq, he⟩ := List.mem_map.mp h'
  cases he; exact ⟨hq, rfl⟩

theorem mem_encsAll {e : Nat} {i : EncInfo} (h : i ∈ (index t).encsAll.getD e []) : (e, i) ∈ t.encs :=
  mem_group.mp h

theorem index_host_sub (hwf : wfB t = true) {c x : Nat} (h : x ∈ (index t).host.getD c []) :
    x ∈ hostTimes t c := by
  have h' : (c, x) ∈ hostList t := mem_group.mp h
  unfold hostList at h'
  unfold hostTimes
  rcases List.mem_append.mp h' with h' | h'
  · rcases List.mem_append.mp h' with h' | h'
    · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h'
      cases hh : p.2.host with
      | none => rw [hh] at he; cases he
      | some y =>
        rw [hh] at he; cases he
        apply List.mem_append_left
        rw [cb_of_mem t hwf hp]; simp [hh]
    · obtain ⟨hv, hm, hx⟩ := List.mem_flatMap.mp h'
      obtain ⟨g, hg, he⟩ := List.mem_map.mp hx
      cases he
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      have hg3 : (hv.ev, g) ∈ t.signals.map fun g => (g.ev, g) := mem_group.mp hg1
      obtain ⟨g', hg', he'⟩ := List.mem_map.mp hg3
      simp only [Prod.mk.injEq] at he'
      obtain ⟨hge, rfl⟩ := he'
      apply List.mem_append_right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2
      refine List.mem_map.mpr ⟨hv, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
      rw [Bool.or_eq_true]; left
      rw [List.any_eq_true]
      exact ⟨g', hg', by simp [hg2.1, hg2.2, hge]⟩
  · obtain ⟨hv, hm, hx⟩ := List.mem_flatMap.mp h'
    obtain ⟨g, hg, hpl⟩ := List.mem_flatMap.mp hx
    obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
    have hg3 : (hv.ev, g) ∈ t.qSignals.map fun g => (g.ev, g) := mem_group.mp hg1
    obtain ⟨g', hg', he'⟩ := List.mem_map.mp hg3
    simp only [Prod.mk.injEq] at he'
    obtain ⟨hge, rfl⟩ := he'
    obtain ⟨p, hp', he⟩ := List.mem_map.mp hpl
    cases he
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp'
    obtain ⟨p', hp'', hpf⟩ := List.mem_filterMap.mp (mem_group.mp hp1)
    by_cases hq0 : p'.2.q = 0
    · simp [hq0] at hpf
    · simp only [show (p'.2.q == 0) = false by simp [hq0], Bool.false_eq_true, ite_false,
        Option.some.injEq, Prod.mk.injEq] at hpf
      obtain ⟨hqq, rfl⟩ := hpf
      apply List.mem_append_right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2
      refine List.mem_map.mpr ⟨hv, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
      rw [Bool.or_eq_true]; right
      rw [List.any_eq_true]
      refine ⟨g', hg', ?_⟩
      rw [cb_of_mem t hwf hp'']
      have hgq0 : g'.q ≠ 0 := hqq ▸ hq0
      simp [hqq, hgq0, hp2, hge, hg2.1, hg2.2]

theorem step_mem_steps {s : Nat} (h : Node.step s ∈ nodes t) : s ∈ stepTimes t := by
  unfold nodes at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with (((((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) |
    ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨s', hs, h⟩
  all_goals (cases h; try exact hs)

end Index

/-! ## Every built edge is a `GE` edge -/

section Sweep
variable (W : Op → Bool) (k : Op → Nat)

/-- What `sweep` carries after the prefix `P`, the other way round from `SInv`: `lw` is a last
writer of `P`, and every member of `rs` a reader of `P` after all of `P`'s writers. -/
def SInv' (P : List Op) (lw : Option Op) (rs : List Op) : Prop :=
  (∀ w0 ∈ lw.toList, w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) ∧
  ∀ r ∈ rs, r ∈ P ∧ W r = false ∧ ∀ w ∈ P, W w = true → k w < k r

/-- **The sweep finds only tracked edges** of a list sorted by `k`. -/
theorem sweep_sound : ∀ (S P : List Op) (lw : Option Op) (rs : List Op), SInv' W k P lw rs →
    (P ++ S).Pairwise (fun x y => k x < k y) → ∀ e ∈ sweep W S lw rs, ∃ o ∈ S, e.2 = .enc o.enc ∧
    ((∃ w ∈ P ++ S, W w = true ∧ k w < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' ≤ k w) ∧ e.1 = .enc w.enc) ∨
     (W o = true ∧ ∃ r ∈ P ++ S, W r = false ∧ k r < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' < k r) ∧ e.1 = .enc r.enc))
  | [], _, _, _, _, _, e, he => by simp [sweep] at he
  | x :: S, P, lw, rs, hinv, hp, e, he => by
    obtain ⟨hpP, hpS, hPS⟩ := List.pairwise_append.mp hp
    have hxS := List.pairwise_cons.mp hpS
    have hxP : ∀ w ∈ P, k w < k x := fun w hw => hPS w hw x List.mem_cons_self
    -- a member of `P ++ x :: S` before `x` is in `P`
    have inP : ∀ z ∈ P ++ x :: S, k z < k x → z ∈ P := by
      intro z hz hlt
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · rcases List.mem_cons.mp hz with hz | hz
        · rw [hz] at hlt; omega
        · have := hxS.1 z hz; omega
    have heq : P ++ [x] ++ S = P ++ x :: S := by simp
    have hp' : (P ++ [x] ++ S).Pairwise (fun x y => k x < k y) := by rw [heq]; exact hp
    unfold sweep at he
    rcases List.mem_append.mp he with he | he
    · -- an edge into `x`
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      refine ⟨x, List.mem_cons_self, rfl, ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hyP, hyW, hymax⟩ := hinv.1 y hy
        refine Or.inl ⟨y, List.mem_append_left _ hyP, hyW, hxP y hyP, fun w' hw' hW' hlt => ?_, rfl⟩
        exact hymax w' (inP w' hw' hlt) hW'
      · split at hy
        · rename_i hWx
          obtain ⟨hyP, hyW, hyafter⟩ := hinv.2 y hy
          refine Or.inr ⟨hWx, y, List.mem_append_left _ hyP, hyW, hxP y hyP,
            fun w' hw' hW' hlt => hyafter w' (inP w' hw' hlt) hW', rfl⟩
        · simp at hy
    · -- an edge of the rest: the invariant after `x`
      have hinv' : SInv' W k (P ++ [x]) (if W x then some x else lw) (if W x then [] else x :: rs) := by
        cases hWx : W x
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun w0 hw0 => ?_, fun r hr => ?_⟩
          · obtain ⟨h0P, h0W, h0max⟩ := hinv.1 w0 hw0
            refine ⟨List.mem_append_left _ h0P, h0W, fun w hw hW => ?_⟩
            rcases List.mem_append.mp hw with hw | hw
            · exact h0max w hw hW
            · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
          · rcases List.mem_cons.mp hr with rfl | hr
            · refine ⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw hW => ?_⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact hxP w hw
              · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
            · obtain ⟨hrP, hrW, hrafter⟩ := hinv.2 r hr
              refine ⟨List.mem_append_left _ hrP, hrW, fun w hw hW => ?_⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact hrafter w hw hW
              · rw [List.mem_singleton.mp hw, hWx] at hW; cases hW
        · simp only [ite_true]
          refine ⟨fun w0 hw0 => ?_, fun r hr => absurd hr List.not_mem_nil⟩
          simp only [Option.toList_some, List.mem_singleton] at hw0
          subst hw0
          refine ⟨List.mem_append_right _ List.mem_cons_self, hWx, fun w hw _ => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact Nat.le_of_lt (hxP w hw)
          · rw [List.mem_singleton.mp hw]; exact Nat.le_refl _
      have he' : e ∈ sweep W S (if W x then some x else lw) (if W x then [] else x :: rs) := by
        cases hWx : W x <;> simp only [hWx] at he ⊢ <;> exact he
      obtain ⟨o, ho, h2, hc⟩ := sweep_sound S (P ++ [x]) _ _ hinv' hp' e he'
      rw [heq] at hc
      exact ⟨o, List.mem_cons_of_mem _ ho, h2, hc⟩

theorem sweep_enc : ∀ (S : List Op) (lw : Option Op) (rs : List Op) (e : Node × Node),
    e ∈ sweep W S lw rs → ∃ e1 e2, e = (Node.enc e1, Node.enc e2)
  | [], _, _, _, h => by simp [sweep] at h
  | x :: S, lw, rs, e, h => by
    unfold sweep at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; exact ⟨_, _, rfl⟩
    · split at h
      · exact sweep_enc S _ _ e h
      · exact sweep_enc S _ _ e h

end Sweep

section Edges
variable (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true)

theorem tracked_ge (hok : trackedOk t (index t) = true) {e1 e2 : Nat}
    (h : (Node.enc e1, Node.enc e2) ∈ trackedEdges t mw (index t)) (hne : e1 ≠ e2) :
    TrackedE t mw e1 e2 := by
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp h
  have hg' := hg
  unfold tgroups at hg'
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hg'
  subst hpe
  have hpg := HashMap.mem_toList_iff_getElem?_eq_some.mp hp
  have hS : ∀ o, o ∈ p.2.mergeSort (fun a b => decide ((index t).tkey a ≤ (index t).tkey b)) ↔
      TUse t o p.1.2 p.1.1 := by
    intro o
    rw [List.mem_mergeSort, ← mem_tgroup t, HashMap.getD_eq_getD_getElem?]
    simp [hpg]
  have hpw := strictB_pairwise _ _ (List.all_eq_true.mp hok _ hg)
  obtain ⟨o, ho, h2, hc⟩ := sweep_sound (fun o => mw o p.1.2) (index t).tkey _ [] none []
    ⟨fun _ h => absurd h (by simp), fun _ h => absurd h List.not_mem_nil⟩ (by simpa using hpw) _ he
  simp only [List.nil_append] at hc
  simp only [Node.enc.injEq] at h2
  subst h2
  have hoT := (hS o).mp ho
  refine ⟨hne, o, hoT.1, rfl, p.1.2, mem_bufs_of_useQ t hoT.2, p.1.1, hoT.2, ?_⟩
  rcases hc with ⟨w, hw, hW, hlt, hmax, he1⟩ | ⟨hWo, r, hr, hWr, hlt, hafter, he1⟩
  · simp only [Node.enc.injEq] at he1
    subst he1
    have hwT := (hS w).mp hw
    refine Or.inl ⟨w, hwT.1, ⟨hwT, hW, by rwa [index_tkey, index_tkey] at hlt, fun o' _ hT hW' hlt' => ?_⟩, rfl⟩
    have := hmax o' ((hS o').mpr hT) hW' (by rwa [index_tkey, index_tkey])
    rwa [index_tkey, index_tkey] at this
  · simp only [Node.enc.injEq] at he1
    subst he1
    have hrT := (hS r).mp hr
    refine Or.inr ⟨hWo, r, hrT.1, hrT, hWr, by rwa [index_tkey, index_tkey] at hlt, rfl,
      fun o' _ hT hW' hlt' => ?_⟩
    have := hafter o' ((hS o').mpr hT) hW' (by rwa [index_tkey, index_tkey])
    rwa [index_tkey, index_tkey] at this

theorem mem_chain : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.1 ∈ l ∧ q.2 ∈ l
  | [], _, h => by simp [chain] at h
  | [_], _, h => by simp [chain] at h
  | a :: b :: l, q, h => by
    unfold chain at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · simp only [List.mem_singleton] at h; subst h; simp
      · simp at h
    · obtain ⟨h1, h2⟩ := mem_chain (b :: l) q h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

include hwf in
/-- **Every built edge is a `GE` edge.** -/
theorem edge_ge (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ edgeList t mw (index t) bv) : GE t mw bv x y := by
  unfold edgeList at h
  obtain ⟨h, hne⟩ := List.mem_filter.mp h
  simp only [bne_iff_ne, ne_eq] at hne
  simp only [List.mem_append] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · -- fences
    unfold fenceEdges at h
    obtain ⟨u, hu, hwl⟩ := List.mem_flatMap.mp h
    obtain ⟨w, hwf', he⟩ := List.mem_map.mp hwl
    cases he
    obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hwf'
    have hw3 : (u.fence, w) ∈ t.fenceWait.map fun w => (w.fence, w) := mem_group.mp hw1
    obtain ⟨w', hw', he'⟩ := List.mem_map.mp hw3
    simp only [Prod.mk.injEq] at he'
    obtain ⟨hf, rfl⟩ := he'
    simp only [decide_eq_true_eq, index_encQ] at hw2
    exact Or.inl ⟨hw2.1, u, hu, w', hw', rfl, rfl, hf.symm, hw2.2⟩
  · -- tracked resources
    obtain ⟨g, _, he⟩ := List.mem_flatMap.mp h
    obtain ⟨e1, e2, hee⟩ := sweep_enc _ _ _ _ _ he
    cases hee
    exact Or.inr (Or.inl (tracked_ge t mw hok h (fun he => hne (by rw [he]))))
  · -- MLX fence kernels
    unfold mlxEdges at h
    obtain ⟨m2, hm2, hm1l⟩ := List.mem_flatMap.mp h
    obtain ⟨m1, hm1f, he⟩ := List.mem_map.mp hm1l
    cases he
    obtain ⟨hm1g, hcond⟩ := List.mem_filter.mp hm1f
    obtain ⟨hm2', hu2⟩ := List.mem_filter.mp hm2
    have h3 : (m2.fence, m1) ∈ (t.mlx.filter (·.upd)).map fun m => (m.fence, m) := mem_group.mp hm1g
    obtain ⟨m1', hm1', he'⟩ := List.mem_map.mp h3
    simp only [Prod.mk.injEq] at he'
    obtain ⟨hf, rfl⟩ := he'
    obtain ⟨hm1'', hu1⟩ := List.mem_filter.mp hm1'
    simp only [decide_eq_true_eq] at hcond
    refine Or.inr (Or.inr (Or.inl ⟨hcond.1, m1', hm1'', m2, hm2', hu1, by simpa using hu2, hf, rfl, rfl,
      fun v hv w hw => ?_⟩))
    have hr := hcond.2 v hv w hw
    unfold Releases at hr ⊢
    rcases hr with hr | ⟨hb, hr⟩
    · exact Or.inl hr
    · refine Or.inr ⟨hb, ?_⟩
      rw [← hr]
      apply least_congr
      intro z
      rw [mem_group]
      simp only [updVals, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
        Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨m, ⟨hm, hu, hmf⟩, hy⟩
        exact ⟨m, ⟨hm, hu⟩, z, hy, hmf, rfl⟩
      · rintro ⟨m, ⟨hm, hu⟩, y, hy, hmf, hyz⟩
        exact ⟨m, ⟨hm, hu, hmf⟩, hyz ▸ hy⟩
  · -- Metal 4 queue barriers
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
          cases he
          obtain ⟨hp, hcond⟩ := List.mem_filter.mp hp
          obtain ⟨hpe, hcb⟩ := mem_encsOf t hp
          simp only [decide_eq_true_eq] at hcond
          exact Or.inr (Or.inr (Or.inr ⟨⟨hcond.1, p.2, by simp [enc_of_mem t hwf hpe], iq,
            by simp [hiq], Or.inl ⟨hcb, hcond.2⟩⟩, qb, hqb, heff, Or.inl ⟨hprod, rfl⟩⟩))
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
                cases he
                obtain ⟨hq', hne'⟩ := List.mem_filter.mp hq'
                obtain ⟨hqe, hqcb⟩ := mem_encsOf t hq'
                cases hk1 : p.2.commit with
                | none => simp [hk1] at hcm
                | some k1 =>
                  simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
                  exact Or.inr (Or.inr (Or.inr ⟨⟨by simpa using hne', q.2,
                    by simp [enc_of_mem t hwf hqe], iq, by simp [hiq],
                    Or.inr ⟨p.2, by simp [hqcb, cb_of_mem t hwf hpc], c2, by simp [hc2],
                    hq1, hqq, k1, by simp [hk1], k2, by simp [hk2], hcm⟩⟩,
                    qb, hqb, heff, Or.inl ⟨hprod, rfl⟩⟩))
      · rw [hprod] at h; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
          cases he
          obtain ⟨hp, hcond⟩ := List.mem_filter.mp hp
          obtain ⟨hpe, hcb⟩ := mem_encsOf t hp
          simp only [decide_eq_true_eq] at hcond
          exact Or.inr (Or.inr (Or.inr ⟨⟨hcond.1, iq, by simp [hiq], p.2,
            by simp [enc_of_mem t hwf hpe], Or.inl ⟨hcb.symm, hcond.2⟩⟩,
            qb, hqb, heff, Or.inr ⟨hprod, rfl⟩⟩))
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
                cases he
                obtain ⟨hq', hne'⟩ := List.mem_filter.mp hq'
                obtain ⟨hqe, hqcb⟩ := mem_encsOf t hq'
                cases hk2 : p.2.commit with
                | none => simp [hk2] at hcm
                | some k2 =>
                  simp only [hk2, Option.any_some, decide_eq_true_eq] at hcm
                  exact Or.inr (Or.inr (Or.inr ⟨⟨by simpa using hne', iq, by simp [hiq], q.2,
                    by simp [enc_of_mem t hwf hqe], Or.inr ⟨c1, by simp [hc1], p.2,
                    by simp [hqcb, cb_of_mem t hwf hpc], hq1, hqq.symm, k1, by simp [hk1], k2,
                    by simp [hk2], hcm⟩⟩,
                    qb, hqb, heff, Or.inr ⟨hprod, rfl⟩⟩))
  · -- signals
    unfold signalEdges at h
    obtain ⟨g, hg, hpl⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hpf, he⟩ := List.mem_map.mp hpl
    cases he
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hpf
    obtain ⟨hpe, hpc⟩ := mem_encsOf t hp1
    simp only [decide_eq_true_eq] at hp2
    exact Or.inl ⟨g, hg, rfl, rfl, p.2, by simp [enc_of_mem t hwf hpe], hpc, hp2⟩
  · -- Metal 4 queue signals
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
      cases he
      obtain ⟨hqe, hqcb⟩ := mem_encsOf t hq'
      cases hk1 : p.2.commit with
      | none => simp [hk1] at hcm
      | some k =>
        simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
        exact Or.inr ⟨g, hg, rfl, rfl, hq0, q.2, by simp [enc_of_mem t hwf hqe], p.2,
          by simp [hqcb, cb_of_mem t hwf hpc], hqq, k, by simp [hk1], hcm⟩
  · -- the values of an event
    split at h
    · rename_i hbv
      unfold valueEdges at h
      obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hql
      cases he
      have hpv : (index t).vals.getD p.1 [] = p.2 := by
        rw [HashMap.getD_eq_getD_getElem?, HashMap.mem_toList_iff_getElem?_eq_some.mp hp]; rfl
      obtain ⟨h1, h2⟩ := mem_chain _ q hq
      rw [List.mem_mergeSort, ← hpv, mem_index_vals] at h1 h2
      exact ⟨hbv, rfl, chain_lt _ q hq, h1, h2⟩
    · simp at h
  · -- waits
    unfold waitEdges at h
    obtain ⟨w, hw, hpl⟩ := List.mem_flatMap.mp h
    split at hpl
    · rename_i v hl
      obtain ⟨p, hpf, he⟩ := List.mem_map.mp hpl
      cases he
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hpf
      obtain ⟨hpe, hpc⟩ := mem_encsOf t hp1
      simp only [decide_eq_true_eq] at hp2
      rw [least_congr (fun x => mem_index_vals t) w.v] at hl
      exact Or.inl ⟨w, hw, rfl, hl, p.2, by simp [enc_of_mem t hwf hpe], hpc, hp2⟩
    · simp at hpl
  · -- Metal 4 queue waits
    unfold qWaitEdges at h
    obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
    by_cases hq0 : w.q = 0
    · simp [hq0] at h
    · rw [show (w.q == 0) = false by simp [hq0]] at h
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i v hl
        obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
        obtain ⟨hp, hcm⟩ := List.mem_filter.mp hp
        obtain ⟨hpc, _, hqq⟩ := (mem_cbsOfQ t).mp hp
        obtain ⟨q, hq', he⟩ := List.mem_map.mp hql
        cases he
        obtain ⟨hqe, hqcb⟩ := mem_encsOf t hq'
        cases hk1 : p.2.commit with
        | none => simp [hk1] at hcm
        | some k =>
          simp only [hk1, Option.any_some, decide_eq_true_eq] at hcm
          rw [least_congr (fun x => mem_index_vals t) w.v] at hl
          exact Or.inr ⟨w, hw, rfl, hl, hq0, q.2, by simp [enc_of_mem t hwf hqe], p.2,
            by simp [hqcb, cb_of_mem t hwf hpc], hqq, k, by simp [hk1], hcm⟩
      · simp at h
  · -- host steps
    unfold stepEdges at h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨p, hp, hql⟩ := List.mem_flatMap.mp h
      split at hql
      · rename_i s hs
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hql
        cases he
        obtain ⟨hqe, hqc⟩ := mem_encsOf t hq
        refine ⟨q.2, by simp [enc_of_mem t hwf hqe], p.2, ?_, hs⟩
        rw [hqc, cb_of_mem t hwf hp]; simp
      · simp at hql
    · obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp h
      cases hc : (index t).cb[g.cb]? with
      | none => rw [hc] at he; cases he
      | some c =>
        cases hs : c.commit with
        | none => rw [hc] at he; simp [hs] at he
        | some s =>
          rw [hc] at he; simp only [Option.bind_some, hs, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [index_cb] at hc
          exact Or.inl ⟨g, hg, rfl, rfl, c, by simp [hc], hs⟩
    · obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      cases he
      exact Or.inr (Or.inl ⟨g, hg, rfl, rfl, rfl⟩)
    · obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      cases he
      exact Or.inr (Or.inr ⟨g, hg, rfl, rfl, rfl⟩)

end Edges

/-! ## "Ordered" -/

section Ordered
variable (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true) (hok : trackedOk t (index t) = true)

theorem succ_ge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).succ.getD x []) :
    (x, y) ∈ edgeList t mw (index t) bv := by
  unfold graph at h; exact mem_group.mp h

theorem pred_ge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).pred.getD x []) :
    (y, x) ∈ edgeList t mw (index t) bv := by
  unfold graph at h
  obtain ⟨e, he, hee⟩ := List.mem_map.mp (mem_group.mp h)
  cases hee; exact he

theorem stepMax_lt {h : Nat} : ∀ (l : List Node) (m : Nat),
    h < l.foldl (fun m x => match x with | .step k => max m k | _ => m) m →
      h < m ∨ ∃ s, Node.step s ∈ l ∧ h < s
  | [], _, hl => Or.inl hl
  | x :: l, m, hl => by
    rw [List.foldl_cons] at hl
    rcases stepMax_lt l _ hl with h1 | ⟨s, hs, hlt⟩
    · cases x with
      | step k =>
        simp only at h1
        rcases Nat.lt_or_ge h m with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨k, List.mem_cons_self, by omega⟩
      | _ => exact Or.inl h1
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hlt⟩

theorem steps_of_star {bv : Bool} {s : Nat} {e : Nat} (h : Star (GE t mw bv) (.step s) (.enc e)) :
    s ∈ stepTimes t := by
  rcases Star.head_cases h with he | ⟨z, hz, _⟩
  · cases he
  · exact step_mem_steps t (source_mem t mw hz)

include hwf hok

/-- A forward search result holds only nodes a path of `GE` reaches from `x`. -/
theorem fwd_sub {bv : Bool} {x : Node} {F : HashSet Node}
    (h : reach (graph t mw (index t) bv).succ (graph t mw (index t) bv).fuel
      ((graph t mw (index t) bv).succ.getD x []) = .ok F) :
    ∀ y, F.contains y = true → Plus (GE t mw bv) x y := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := reach_sub _ h y hy
  exact Plus.of_head (edge_ge t mw hwf hok (succ_ge t mw hz))
    (Star.mono (fun a b hab => edge_ge t mw hwf hok (succ_ge t mw hab)) hzy)

/-- A backward search result holds only nodes with a path of `GE` to `x`. -/
theorem bwd_sub {bv : Bool} {x : Node} {B : HashSet Node}
    (h : reach (graph t mw (index t) bv).pred (graph t mw (index t) bv).fuel [x] = .ok B) :
    ∀ y, B.contains y = true → Star (GE t mw bv) y x := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := reach_sub _ h y hy
  rw [List.mem_singleton.mp hz] at hzy
  exact (Star.flip (Star.mono (fun a b hab => edge_ge t mw hwf hok (pred_ge t mw hab)) hzy))

omit hok in
/-- `reachF` with checked-sound sets is `ReachR` over `GE`. -/
theorem reachR_of {bv : Bool} {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : reachF (index t) (index t).host F B a b = true) :
    ReachR t mw (Star (GE t mw bv)) bv (hostTimes t) a b := by
  unfold reachF at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨z, hz, hzb⟩ := (hF _ h).head_star
    exact Or.inl ⟨z, target_mem t mw hz, hz, hzb⟩
  · obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp h
    unfold hopF at hh
    split at hh
    · rename_i i hi
      rw [index_enc] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hh
      obtain ⟨hcb, hv, hvm, hcase⟩ := hh
      refine Or.inr ⟨x, List.mem_map.mpr ⟨(x, i), lookup_mem _ _ _ hi, rfl⟩, ?_,
        i, by simp [hi], hcb, hv, index_host_sub t hwf hvm, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Star.refl _
        · simp only [encsIn, List.mem_filterMap] at hx
          obtain ⟨n, hn, hne⟩ := hx
          cases n with
          | enc e => cases hne; exact (hF _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hn))).star
          | _ => cases hne
      · rcases hcase with hk | hs
        · left
          cases hc : (index t).cb[b.cb]? with
          | none => rw [hc] at hk; cases hk
          | some c =>
            rw [hc] at hk
            cases hcm : c.commit with
            | none => simp [hcm] at hk
            | some k =>
              simp only [Option.bind_some, hcm, decide_eq_true_eq] at hk
              rw [index_cb] at hc
              exact ⟨c, by simp [hc], k, by simp [hcm], hk⟩
        · right
          unfold stepMax at hs
          rcases stepMax_lt _ 0 hs with h0 | ⟨s, hsm, hlt⟩
          · omega
          · have hst := hB _ (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hsm))
            exact ⟨s, steps_of_star t mw hst, hlt, hst⟩
    · cases hh

omit hwf hok in
theorem may_of {B : HashSet Node} {a b : Op}
    (hB : ∀ y, B.contains y = true → Star (GE t mw false) y (.enc a.enc))
    (h : mayF (index t) B b = true) : MayReachR t (Star (GE t mw false)) b a := by
  unfold mayF at h
  obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp h
  have hxB := hB x (HashSet.contains_iff_mem.mpr (HashSet.mem_toList.mp hx))
  cases x with
  | enc e =>
    simp only at hh
    split at hh
    · rename_i ib hib
      rw [index_enc] at hib
      obtain ⟨i, hi, hle⟩ := List.any_eq_true.mp hh
      exact Or.inl ⟨ib, by simp [hib], (e, i), mem_encsAll t hi, by simpa using hle, hxB⟩
    · cases hh
  | step s =>
    simp only [decide_eq_true_eq] at hh
    exact Or.inr ⟨s, steps_of_star t mw hxB, hh, hxB⟩
  | ev _ _ => cases hh

/-- **"Ordered" from the fast verdict is `verdict`'s.** -/
theorem verdictFast_ordered {a b : Op} {u : Nat}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok .ordered) :
    verdict t mw a b u = .ordered := by
  suffices hc : FwdOrd t mw (Star (GE t mw true)) a b u ∨ RevOrd t mw (Star (GE t mw false)) a b by
    unfold verdict verdictR
    split
    · rfl
    · contradiction
  unfold verdictFast at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    rcases hc with ⟨he, hi⟩ | ⟨hne, hs⟩
    · exact Or.inl (Or.inl ⟨he, hi⟩)
    · exact Or.inl (Or.inr ⟨hne, Or.inl hs⟩)
  split at h
  · rename_i ft bt ff bf hft hbt hff hbf
    have hpick := Except.ok.inj h
    unfold pick at hpick
    split at hpick
    · rename_i ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
      rcases ho with ⟨hne, hr⟩ | ⟨hm, hr⟩
      · exact Or.inl (Or.inr ⟨hne, Or.inr (reachR_of t mw hwf (fwd_sub t mw hwf hok hft)
          (bwd_sub t mw hwf hok hbt) hr)⟩)
      · exact Or.inr ⟨may_of t mw (bwd_sub t mw hwf hok hbf) hm,
          reachR_of t mw hwf (fwd_sub t mw hwf hok hff) (bwd_sub t mw hwf hok hbf) hr⟩
    · split at hpick <;> cases hpick
  all_goals cases h

end Ordered

end AIRLean.CmdOrder.Exact
