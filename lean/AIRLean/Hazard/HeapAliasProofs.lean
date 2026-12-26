import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.CmdOrder
import AIRLean.Hazard.CmdOrderFast

/-! Soundness proofs for cross-object `MTLHeap` aliasing hazards (`AIRLean.HeapAlias`). -/

namespace AIRLean.HeapAlias
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact AIRLean.HazardRules AIRLean.HazardPairs

/-- **Disjoint sub-allocations never alias** (zero false positives). -/
theorem aliasOverlap_disjoint_none {r1 r2 : BufRange} {b1 b2 : Nat}
    (hb : pairBases? r1 r2 = some (b1, b2))
    (hdisj : b1 + r1.len ≤ b2 ∨ b2 + r2.len ≤ b1) :
    aliasOverlap r1 r2 = none := by
  unfold aliasOverlap; split
  · rfl
  · rw [hb]; dsimp only; split <;> first | rfl | omega

/-- **Aliased dispatch-race DEFINITE soundness**. -/
theorem aliasRaceTier_sound (t : Trace) (mw : Op → Nat → Bool) (BothOrders : Rel → Dir → Prop)
    (hM4 : ∀ r d, measured r d = true → BothOrders r d) (hok : trackedOk t (index t) = true)
    {cx : HazardRules.Ctx} {ov : AliasOverlap} {ws : List Byte} {a b : Op} {v : Verdict} {r : Rel}
    (h : aliasRaceTier t (index t) (graph t mw (index t) true) (graph t mw (index t) false)
      cx ov ws a b = .ok (v, r, .definite)) :
    ov.exact = true ∧ v = .unordered ∧
      (verdict t mw a b ov.u1 = .unordered ∨ verdict t mw a b ov.u2 = .unordered) ∧
      r = aliasRelation t a b ov.u1 ov.u2 ∧ unmeasured t cx a b r = false ∧
      ∃ x ∈ ws, ∃ d, x.backs = some d ∧ BothOrders r d ∧ x.seen d true ≠ x.seen d false := by
  unfold aliasRaceTier at h
  cases hav : aliasVerdict t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u1 ov.u2 with
  | error _ => simp [hav, bind, Except.bind] at h
  | ok v' =>
    simp only [hav, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    have hc : (ov.exact && v' == .unordered &&
        ws.any (fun x => match x.backs with | some d => measured (aliasRelation t a b ov.u1 ov.u2) d | none => false) &&
        !unmeasured t cx a b (aliasRelation t a b ov.u1 ov.u2) &&
        (graph t mw (index t) false).acyclic && (index t).eventsMonotonic) = true := by grind
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hex, rfl⟩, x, hx, hb⟩, hm⟩, _⟩, _⟩ := hc
    have hu : verdict t mw a b ov.u1 = .unordered ∨ verdict t mw a b ov.u2 = .unordered := by
      unfold aliasVerdict at hav
      cases hv1 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u1 with
      | error _ => simp [hv1, bind, Except.bind] at hav
      | ok v1 =>
        cases hv2 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u2 with
        | error _ => simp [hv1, hv2, bind, Except.bind] at hav
        | ok v2 =>
          simp only [hv1, hv2, bind, Except.bind, pure, Except.pure] at hav
          rcases (show v1 = .unordered ∨ v2 = .unordered by grind) with rfl | rfl
          · exact Or.inl (verdictFast_sound t mw hok hv1)
          · exact Or.inr (verdictFast_sound t mw hok hv2)
    refine ⟨hex, rfl, hu, rfl, hm, x, hx, ?_⟩
    cases hd : x.backs with
    | none => simp [hd] at hb
    | some d => exact ⟨d, rfl, hM4 _ _ (by simpa [hd] using hb), by unfold Byte.backs at hd; split at hd <;> grind⟩

end AIRLean.HeapAlias
