import AIRLean.Hazard.CmdOrderExactDefs
import AIRLean.Hazard.CmdOrderFastComplete

/-!
# "Ordered" from the fast verdict is "ordered" from `verdict`

Bridges the hash-set well-formedness predicate `wfB` (`CmdOrderExactDefs`) to `KeysUnique`
(`CmdOrderFastComplete`) so `HazardPairs` and `AxiomAudit` get `reach_sub`, `edge_ge`, and
`verdictFast_ordered` as thin corollaries of `CmdOrderFastComplete`.
-/

namespace AIRLean.CmdOrder.Exact
open Std

/-! ## Searches find only reachable nodes -/

section Search

theorem foldl_insert_contains {x : Node} : ∀ (ys : List Node) (s : HashSet Node),
    (ys.foldl (fun s y => s.insert y) s).contains x = true → s.contains x = true ∨ x ∈ ys :=
  fun ys s h => (CmdOrder.foldl_insert_contains ys s x h).symm

variable (adj : HashMap Node (List Node)) (P : Node → Prop)

theorem search_sub (hP : ∀ x y, P x → y ∈ adj.getD x [] → P y) :
    ∀ (k : Nat) (work : List Node) (s : HashSet Node), (∀ x, s.contains x = true → P x) →
      (∀ x ∈ work, P x) → ∀ x, (search adj k work s).contains x = true → P x :=
  fun k work s hs hw => CmdOrder.search_inv P hP k work s hw hs

/-- **A search result holds only what its start reaches.** -/
theorem reach_sub {fuel : Nat} {start : List Node} {s : HashSet Node}
    (h : reach adj fuel start = .ok s) :
    ∀ x, s.contains x = true → ∃ y ∈ start, Star (fun a b => b ∈ adj.getD a []) y x :=
  CmdOrder.reach_inv h _ (fun _ _ ⟨z, hz, hzx⟩ hy => ⟨z, hz, Star.tail hzx hy⟩)
    (fun x hx => ⟨x, hx, Star.refl _⟩)

end Search

/-! ## Well-formed traces -/

theorem nodupB_go : ∀ (l : List Nat) (s : HashSet Nat) (ok : Bool),
    (l.foldl (fun (p : HashSet Nat × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) (s, ok)).2 = true →
      ok = true ∧ l.Nodup ∧ ∀ x ∈ l, s.contains x = false
  | [], _, ok, h => ⟨h, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, s, _, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := nodupB_go l _ _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    refine ⟨h1.1, List.nodup_cons.mpr ⟨fun hx => by have := h3 x hx; simp [HashSet.contains_insert] at this, h2⟩,
      fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.2
    · have := h3 y hy; rw [HashSet.contains_insert] at this; simp_all

theorem nodupB_nodup {l : List Nat} (h : nodupB l = true) : l.Nodup := (nodupB_go l ∅ true h).2.1

theorem keysUnique_of_wfB {t : Trace} (hwf : wfB t = true) : KeysUnique t := by
  simp only [wfB, Bool.and_eq_true] at hwf
  exact ⟨nodupB_nodup hwf.1, nodupB_nodup hwf.2⟩

theorem lookup_of_mem {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β},
    (l.map Prod.fst).Nodup → (k, v) ∈ l → l.lookup k = some v :=
  fun hn h => CmdOrder.lookup_of_nodup hn h

section Wf
variable (t : Trace) (hwf : wfB t = true)
include hwf

theorem cb_of_mem {c : Nat} {ci : CBInfo} (h : (c, ci) ∈ t.cbs) : t.cb c = some ci :=
  CmdOrder.cb_of t (keysUnique_of_wfB hwf) h

theorem enc_of_mem {e : Nat} {i : EncInfo} (h : (e, i) ∈ t.encs) : t.enc e = some i :=
  CmdOrder.enc_of t (keysUnique_of_wfB hwf) h

end Wf

/-! ## The tables, the other way -/

section Index
variable (t : Trace)

theorem mem_encsOf {c : Nat} {p : Nat × EncInfo} (h : p ∈ (index t).encsOf.getD c []) :
    p ∈ t.encs ∧ p.2.cb = c := (CmdOrder.mem_encsOf t).mp h

theorem mem_encsAll {e : Nat} {i : EncInfo} (h : i ∈ (index t).encsAll.getD e []) : (e, i) ∈ t.encs :=
  mem_group.mp h

theorem index_host_sub (hwf : wfB t = true) {c x : Nat} (h : x ∈ (index t).host.getD c []) :
    x ∈ hostTimes t c := CmdOrder.index_host t (keysUnique_of_wfB hwf) h

theorem step_mem_steps {s : Nat} (h : Node.step s ∈ nodes t) : s ∈ stepTimes t :=
  CmdOrder.step_of_nodes t h

end Index

/-! ## Every built edge is a `GE` edge -/

section Sweep
variable (W : Op → Bool) (k : Op → Nat)

/-- What `sweep` carries after the prefix `P`, the other way round from `SInv`. -/
def SInv' (P : List Op) (lw : Option Op) (rs : List Op) : Prop :=
  (∀ w0 ∈ lw.toList, w0 ∈ P ∧ W w0 = true ∧ ∀ w ∈ P, W w = true → k w ≤ k w0) ∧
  ∀ r ∈ rs, r ∈ P ∧ W r = false ∧ ∀ w ∈ P, W w = true → k w < k r

/-- **The sweep finds only tracked edges** of a list sorted by `k`. -/
theorem sweep_sound : ∀ (S P : List Op) (lw : Option Op) (rs : List Op), SInv' W k P lw rs →
    (P ++ S).Pairwise (fun x y => k x < k y) → ∀ e ∈ sweep W S lw rs, ∃ o ∈ S, e.2 = .enc o.enc ∧
    ((∃ w ∈ P ++ S, W w = true ∧ k w < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' ≤ k w) ∧ e.1 = .enc w.enc) ∨
     (W o = true ∧ ∃ r ∈ P ++ S, W r = false ∧ k r < k o ∧
        (∀ w' ∈ P ++ S, W w' = true → k w' < k o → k w' < k r) ∧ e.1 = .enc r.enc)) :=
  fun S P lw rs hinv => CmdOrder.sweep_sound_exact W k S P lw rs hinv.1 hinv.2

theorem sweep_enc : ∀ (S : List Op) (lw : Option Op) (rs : List Op) (e : Node × Node),
    e ∈ sweep W S lw rs → ∃ e1 e2, e = (Node.enc e1, Node.enc e2)
  | [], _, _, _, h => by simp [sweep] at h
  | _ :: S, lw, rs, e, h => by
    unfold sweep at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨_, _, rfl⟩
    · split at h <;> exact sweep_enc S _ _ e h

end Sweep

section Edges
variable (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true)

theorem tracked_ge (hok : trackedOk t (index t) = true) {e1 e2 : Nat}
    (h : (Node.enc e1, Node.enc e2) ∈ trackedEdges t mw (index t)) (hne : e1 ≠ e2) :
    TrackedE t mw e1 e2 :=
  CmdOrder.trackedE_of_trackedEdges t mw hok h hne

theorem mem_chain : ∀ (l : List Nat) (q : Nat × Nat), q ∈ chain l → q.1 ∈ l ∧ q.2 ∈ l :=
  CmdOrder.chain_mem

include hwf in
/-- **Every built edge is a `GE` edge.** -/
theorem edge_ge (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ edgeList t mw (index t) bv) : GE t mw bv x y :=
  CmdOrder.edge_ge t mw (keysUnique_of_wfB hwf) hok h

end Edges

/-! ## "Ordered" -/

section Ordered
variable (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true) (hok : trackedOk t (index t) = true)

theorem succ_ge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).succ.getD x []) :
    (x, y) ∈ edgeList t mw (index t) bv := CmdOrder.succ_edge t mw h

theorem pred_ge {bv : Bool} {x y : Node} (h : y ∈ (graph t mw (index t) bv).pred.getD x []) :
    (y, x) ∈ edgeList t mw (index t) bv := CmdOrder.pred_edge t mw h

theorem stepMax_lt {h : Nat} : ∀ (l : List Node) (m : Nat),
    h < l.foldl (fun m x => match x with | .step k => max m k | _ => m) m →
      h < m ∨ ∃ s, Node.step s ∈ l ∧ h < s := fun l m hl => by
  rcases CmdOrder.stepMax_spec l m with he | ⟨k, hk, he⟩
  · exact Or.inl (he ▸ hl)
  · exact Or.inr ⟨k, hk, he ▸ hl⟩

theorem steps_of_star {bv : Bool} {s : Nat} {e : Nat} (h : Star (GE t mw bv) (.step s) (.enc e)) :
    s ∈ stepTimes t := CmdOrder.step_of_star t mw h

include hwf hok

/-- A forward search result holds only nodes a path of `GE` reaches from `x`. -/
theorem fwd_sub {bv : Bool} {x : Node} {F : HashSet Node}
    (h : reach (graph t mw (index t) bv).succ (graph t mw (index t) bv).fuel
      ((graph t mw (index t) bv).succ.getD x []) = .ok F) :
    ∀ y, F.contains y = true → Plus (GE t mw bv) x y :=
  fun y => (CmdOrder.fwd_iff t mw (keysUnique_of_wfB hwf) hok h y).mp

/-- A backward search result holds only nodes with a path of `GE` to `x`. -/
theorem bwd_sub {bv : Bool} {x : Node} {B : HashSet Node}
    (h : reach (graph t mw (index t) bv).pred (graph t mw (index t) bv).fuel [x] = .ok B) :
    ∀ y, B.contains y = true → Star (GE t mw bv) y x :=
  fun y => (CmdOrder.bwd_iff t mw (keysUnique_of_wfB hwf) hok h y).mp

omit hok in
/-- `reachF` with checked-sound sets is `ReachR` over `GE`. -/
theorem reachR_of {bv : Bool} {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : reachF (index t) (index t).host F B a b = true) :
    ReachR t mw (Star (GE t mw bv)) bv (hostTimes t) a b :=
  CmdOrder.reachR_of_reachF t mw (fun _ _ => CmdOrder.index_host t (keysUnique_of_wfB hwf)) hF hB h

omit hwf hok in
theorem may_of {B : HashSet Node} {a b : Op}
    (hB : ∀ y, B.contains y = true → Star (GE t mw false) y (.enc a.enc))
    (h : mayF (index t) B b = true) : MayReachR t (Star (GE t mw false)) b a :=
  CmdOrder.mayReachR_of_mayF t mw hB h

omit hok in
theorem m4Ord_of {bv : Bool} {F B : HashSet Node} {a b : Op}
    (hF : ∀ y, F.contains y = true → Plus (GE t mw bv) (.enc a.enc) y)
    (hB : ∀ y, B.contains y = true → Star (GE t mw bv) y (.enc b.enc))
    (h : m4OrdF t (index t) (index t).host F B a b = true) :
    M4Ord t mw (Star (GE t mw bv)) bv (hostTimes t) a b :=
  CmdOrder.m4Ord_of_m4OrdF t mw (fun _ _ => CmdOrder.index_host t (keysUnique_of_wfB hwf)) hF hB h

/-- **"Ordered" from the fast verdict is `verdict`'s.** -/
theorem verdictFast_ordered {a b : Op} {u : Nat}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok .ordered) :
    verdict t mw a b u = .ordered :=
  (CmdOrder.verdictFast_eq t mw (keysUnique_of_wfB hwf) hok h).symm

end Ordered

end AIRLean.CmdOrder.Exact
