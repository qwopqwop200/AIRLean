import AIRLean.Hazard.CmdOrderExactDefs
import AIRLean.Hazard.CmdOrderFastComplete

/-!
# "Ordered" from the fast verdict is "ordered" from `verdict`

Bridges `wfB` (`CmdOrderExactDefs`) to `KeysUnique` (`CmdOrderFastComplete`) so `HazardPairs` and
`AxiomAudit` get `reach_sub`, `edge_ge`, and `verdictFast_ordered`.
-/

namespace AIRLean.CmdOrder.Exact
open Std

/-- **A search result holds only what its start reaches.** -/
theorem reach_sub (adj : HashMap Node (List Node)) {fuel : Nat} {start : List Node} {s : HashSet Node}
    (h : reach adj fuel start = .ok s) :
    ∀ x, s.contains x = true → ∃ y ∈ start, Star (fun a b => b ∈ adj.getD a []) y x :=
  CmdOrder.reach_inv h _ (fun _ _ ⟨z, hz, hzx⟩ hy => ⟨z, hz, Star.tail hzx hy⟩)
    (fun x hx => ⟨x, hx, Star.refl _⟩)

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

theorem index_host_sub (t : Trace) (hwf : wfB t = true) {c x : Nat} (h : x ∈ (index t).host.getD c []) :
    x ∈ hostTimes t c := CmdOrder.index_host t (keysUnique_of_wfB hwf) h

theorem step_mem_steps (t : Trace) {s : Nat} (h : Node.step s ∈ nodes t) : s ∈ stepTimes t :=
  CmdOrder.step_of_nodes t h

/-- **Every built edge is a `GE` edge.** -/
theorem edge_ge (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true)
    (hok : trackedOk t (index t) = true) {bv : Bool} {x y : Node}
    (h : (x, y) ∈ edgeList t mw (index t) bv) : GE t mw bv x y :=
  CmdOrder.edge_ge t mw (keysUnique_of_wfB hwf) hok h

theorem succ_ge (t : Trace) (mw : Op → Nat → Bool) {bv : Bool} {x y : Node}
    (h : y ∈ (graph t mw (index t) bv).succ.getD x []) :
    (x, y) ∈ edgeList t mw (index t) bv := CmdOrder.succ_edge t mw h

theorem pred_ge (t : Trace) (mw : Op → Nat → Bool) {bv : Bool} {x y : Node}
    (h : y ∈ (graph t mw (index t) bv).pred.getD x []) :
    (y, x) ∈ edgeList t mw (index t) bv := CmdOrder.pred_edge t mw h

/-- **"Ordered" from the fast verdict is `verdict`'s.** -/
theorem verdictFast_ordered (t : Trace) (mw : Op → Nat → Bool) (hwf : wfB t = true)
    (hok : trackedOk t (index t) = true) {a b : Op} {u : Nat}
    (h : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u =
      .ok .ordered) :
    verdict t mw a b u = .ordered :=
  (CmdOrder.verdictFast_eq t mw (keysUnique_of_wfB hwf) hok h).symm

end AIRLean.CmdOrder.Exact
