import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.CmdOrder
import AIRLean.Hazard.CmdOrderFast

/-!
# Soundness proofs for `AIRLean.Hazard.HazardRules`

Soundness theorems for inter-dispatch verdict rules (`race_definite`, `threads_definite`,
`tgmem_definite`, `tgmem_suspect_works`, `gpu_error_confirmed`, `host_definite`,
`unwritten_definite`), decoupled from the runtime definitions in `AIRLean.Hazard.HazardRules`.
-/

namespace AIRLean.HazardRules
open AIRLean.CmdOrder

section Race
variable (t : Trace)

/-- **dispatch-race DEFINITE.** Under `hM4`, a DEFINITE pair is unordered by `verdict`, the exact
synchronization graph `GE t mw false` is certified acyclic, recorded event signals are monotonic,
and some byte both access exactly shows differing known values in the two orders. -/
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
  | error e => simp [hv, bind, Except.bind] at h
  | ok v' =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    have hc : (v' == .unordered && ws.any (fun x => match x.backs with | some d => measured (relation t a b u) d | none => false) &&
        !unmeasured t cx a b (relation t a b u) && (graph t mw (index t) false).acyclic && (index t).eventsMonotonic) = true := by grind
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true, index_eventsMonotonic] at hc
    obtain ⟨⟨⟨⟨rfl, x, hx, hb⟩, hm⟩, hacyc⟩, hmono⟩ := hc
    refine ⟨verdictFast_sound t mw hok hv, rfl, hm, acyclic_of_acyclicB t mw hok hacyc, hmono, x, hx, ?_⟩
    cases hd : x.backs with
    | none => rw [hd] at hb; cases hb
    | some d =>
      rw [hd] at hb
      refine ⟨d, rfl, hM4 _ _ hb, ?_⟩
      unfold Byte.backs at hd; split at hd <;> grind

end Race

namespace Launch
variable (l : Launch)

/-- **launch-limit DEFINITE (threads).** -/
theorem threads_definite (Skipped : Launch → Prop)
    (hskip : ∀ l : Launch, l.grid = true → l.limit < l.threads → Skipped l)
    (h : l.threadsTier = .definite) : Skipped l := by
  unfold threadsTier at h; grind

/-- **launch-limit DEFINITE (threadgroup memory).** -/
theorem tgmem_definite (Corrupt : Launch → Prop)
    (hcorrupt : ∀ (l : Launch) d, l.dynamic = some d → l.tgLimit < l.static + d → Corrupt l)
    (h : l.tgTier = .definite) : Corrupt l := by
  unfold tgTier at h; grind

/-- Between the API's 32 KiB and `l.tgLimit` the verdict is SUSPECT only. -/
theorem tgmem_suspect_works (h : l.tgTier = .suspect) :
    ∃ d, l.dynamic = some d ∧ tgApi < l.static + d ∧ l.static + d ≤ l.tgLimit := by
  unfold tgTier at h; grind

end Launch

section GpuError
variable (t : Trace)

/-- **gpu-error CONFIRMED**: the status Error has a program-caused code and later use. -/
theorem gpu_error_confirmed (e : CbError) (h : gpuErrorTier t e = .confirmed) :
    LaterUse t e.cb ∧ e.domainOk = true ∧ ∃ c, e.code = some c ∧ c ∈ programCodes := by
  unfold gpuErrorTier at h
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; grind

end GpuError

section Host
variable (t : Trace)

/-- **host-race DEFINITE**: racing exact write with differing known values and no ordering. -/
theorem host_definite (cx : Ctx) (x : Trap) (h : hostTier t cx x = .definite) :
    Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false := by
  unfold hostTier at h; grind

end Host

/-- **unwritten-read DEFINITE**: every observation the rule needs holds. -/
theorem unwritten_definite (x : Unwritten) (h : unwrittenTier x = .definite) :
    x.hold = true ∧ x.sees = some true ∧ x.generated = false ∧ x.saturated = false ∧
      x.readerWrites = false ∧ x.clean = true := by
  unfold unwrittenTier at h; grind

end AIRLean.HazardRules
