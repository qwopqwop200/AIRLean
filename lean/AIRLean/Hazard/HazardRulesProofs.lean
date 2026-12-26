import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.CmdOrder
import AIRLean.Hazard.CmdOrderFast

/-! Soundness proofs for `AIRLean.Hazard.HazardRules`. -/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

section Race
variable (t : Trace)

/-- **dispatch-race DEFINITE.** -/
theorem race_definite (mw : Op → Nat → Bool) (BothOrders : Rel → Dir → Prop)
    (hM4 : ∀ r d, measured r d = true → BothOrders r d) (hok : trackedOk t (index t) = true)
    {cx : Ctx} {ws : List Byte} {a b : Op} {u : Nat} {v : Verdict} {r : Rel}
    (h : raceTier t (index t) (graph t mw (index t) true) (graph t mw (index t) false) cx ws a b u =
      .ok (v, r, .definite)) :
    verdict t mw a b u = .unordered ∧ r = relation t a b u ∧ unmeasured t cx a b r = false ∧
      (∀ x, ¬ Plus (GE t mw false) x x) ∧ eventsMonotonicB t = true ∧
      ∃ x ∈ ws, ∃ d, x.backs = some d ∧ BothOrders r d ∧ x.seen d true ≠ x.seen d false := by
  unfold raceTier at h
  cases hv : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b u with
  | error _ => simp [hv, bind, Except.bind] at h
  | ok v' =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    have hc : (v' == .unordered && ws.any (fun x => match x.backs with | some d => measured (relation t a b u) d | none => false) &&
        !unmeasured t cx a b (relation t a b u) && (graph t mw (index t) false).acyclic && (index t).eventsMonotonic) = true := by grind
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true, index_eventsMonotonic] at hc
    obtain ⟨⟨⟨⟨rfl, x, hx, hb⟩, hm⟩, hacyc⟩, hmono⟩ := hc
    refine ⟨verdictFast_sound t mw hok hv, rfl, hm, acyclic_of_acyclicB t mw hok hacyc, hmono, x, hx, ?_⟩
    cases hd : x.backs with
    | none => simp [hd] at hb
    | some d => exact ⟨d, rfl, hM4 _ _ (by simpa [hd] using hb), by unfold Byte.backs at hd; split at hd <;> grind⟩

end Race

namespace Launch
variable (l : Launch)

theorem threads_definite (Skipped : Launch → Prop)
    (hskip : ∀ l : Launch, l.grid = true → l.limit < l.threads → Skipped l)
    (h : l.threadsTier = .definite) : Skipped l := by
  unfold threadsTier at h; grind

theorem tgmem_definite (Corrupt : Launch → Prop)
    (hcorrupt : ∀ (l : Launch) d, l.dynamic = some d → l.tgLimit < l.static + d → Corrupt l)
    (h : l.tgTier = .definite) : Corrupt l := by
  unfold tgTier at h; grind

theorem tgmem_suspect_works (h : l.tgTier = .suspect) :
    ∃ d, l.dynamic = some d ∧ tgApi < l.static + d ∧ l.static + d ≤ l.tgLimit := by
  unfold tgTier at h; grind

end Launch

section GpuError
variable (t : Trace)

theorem gpu_error_confirmed (e : CbError) (h : gpuErrorTier t e = .confirmed) :
    LaterUse t e.cb ∧ e.domainOk = true ∧ ∃ c, e.code = some c ∧ c ∈ programCodes := by
  unfold gpuErrorTier at h
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; grind

end GpuError

section Host
variable (t : Trace)

theorem host_definite (cx : Ctx) (x : Trap) (h : hostTier t cx x = .definite) :
    Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false := by
  unfold hostTier at h; grind

end Host

theorem unwritten_definite (x : Unwritten) (h : unwrittenTier x = .definite) :
    x.hold = true ∧ x.sees = some true ∧ x.generated = false ∧ x.saturated = false ∧
      x.readerWrites = false ∧ x.clean = true := by
  unfold unwrittenTier at h; grind

end AIRLean.HazardRules
