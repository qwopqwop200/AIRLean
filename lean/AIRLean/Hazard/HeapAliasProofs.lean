import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.CmdOrder
import AIRLean.Hazard.CmdOrderFast

/-! Soundness proofs for cross-object `MTLHeap` aliasing hazards (`AIRLean.HeapAlias`). -/

namespace AIRLean.HeapAlias
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact AIRLean.HazardRules AIRLean.HazardPairs

/-- **Aliased dispatch-race DEFINITE soundness**: a `DEFINITE` aliased race requires exact physical
overlap (`ov.exact = true`), an unordered `CmdOrder.verdict` on at least one of the two buffers,
a non-`unmeasured` relation, and a witness byte backing a measured direction with differing values. -/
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
  | error e => rw [hav] at h; cases h
  | ok v' =>
    rw [hav] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    split at ht
    · cases ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hex, hvun⟩, x, hx, hb⟩, hm⟩, _hacyc⟩, _hmono⟩ := hc
      subst hvun
      have hu : verdict t mw a b ov.u1 = .unordered ∨ verdict t mw a b ov.u2 = .unordered := by
        unfold aliasVerdict at hav
        cases hv1 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u1 with
        | error e => rw [hv1] at hav; cases hav
        | ok v1 =>
          rw [hv1] at hav
          cases hv2 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u2 with
          | error e => rw [hv2] at hav; cases hav
          | ok v2 =>
            rw [hv2] at hav
            simp only [bind, Except.bind, pure, Except.pure] at hav
            split at hav
            · cases hav
            · split at hav
              · rename_i hor
                rcases Bool.or_eq_true_iff.mp hor with h1 | h2
                · left; rw [beq_iff_eq.mp h1] at hv1; exact verdictFast_sound t mw hok hv1
                · right; rw [beq_iff_eq.mp h2] at hv2; exact verdictFast_sound t mw hok hv2
              · cases hav
      refine ⟨hex, rfl, hu, rfl, hm, x, hx, ?_⟩
      cases hd : x.backs with
      | none => rw [hd] at hb; cases hb
      | some d =>
        rw [hd] at hb
        refine ⟨d, rfl, hM4 _ _ hb, ?_⟩
        unfold Byte.backs at hd
        split at hd
        · rename_i hc'
          cases hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hc'
          exact hc'.2
        · cases hd
    · cases ht

end AIRLean.HeapAlias
