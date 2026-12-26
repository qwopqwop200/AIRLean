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

/-- **dispatch-race DEFINITE.** Under the hypothesis `hM4` that the measured relations run in
both orders on M4 (`BothOrders r d`: unordered operations of relation `r` can run with the
later-encoded access of direction `d` first), a DEFINITE pair is unordered by `verdict` (so by
nothing the program did, `CmdOrder.definite_sound`), the exact synchronization graph `GE t mw false`
is certified acyclic, recorded event signals are monotonic, and some byte both access exactly shows,
in the two orders, values known to differ. -/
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
  | error e => rw [hv] at h; cases h
  | ok v' =>
    rw [hv] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    split at ht
    · cases ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hc
      obtain ⟨⟨⟨⟨hu, x, hx, hb⟩, hm⟩, hacyc⟩, hmono⟩ := hc
      subst hu
      rw [index_eventsMonotonic] at hmono
      refine ⟨verdictFast_sound t mw hok hv, rfl, hm,
        acyclic_of_acyclicB t mw hok hacyc, hmono, x, hx, ?_⟩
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

end Race

namespace Launch
variable (l : Launch)

/-- **launch-limit DEFINITE (threads).** Under `hskip` (MEASURED, `hazards.limits`: a dispatch
with more threads per threadgroup than the pipeline's limit or 1024 runs no thread and
completes without error), a DEFINITE launch was skipped. -/
theorem threads_definite (Skipped : Launch → Prop)
    (hskip : ∀ l : Launch, l.grid = true → l.limit < l.threads → Skipped l)
    (h : l.threadsTier = .definite) : Skipped l := by
  unfold threadsTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hskip l hc.1 hc.2
  · cases h

/-- **launch-limit DEFINITE (threadgroup memory).** Under `hcorrupt` (MEASURED: bytes of
threadgroup memory past `l.tgLimit` — 48 KiB on M1/M2, 64 KiB on M4 — are not kept, with no error),
a DEFINITE launch has corrupt threadgroup memory. -/
theorem tgmem_definite (Corrupt : Launch → Prop)
    (hcorrupt : ∀ (l : Launch) d, l.dynamic = some d → l.tgLimit < l.static + d → Corrupt l)
    (h : l.tgTier = .definite) : Corrupt l := by
  unfold tgTier at h
  split at h
  · rename_i d hd
    split at h
    · rename_i hc; exact hcorrupt l d hd hc
    · split at h <;> cases h
  · cases h

/-- Between the API's 32 KiB and `l.tgLimit` the verdict is SUSPECT only: MEASURED, such launches
compute correct results on that chip (a portability violation, not an observed failure). -/
theorem tgmem_suspect_works (h : l.tgTier = .suspect) :
    ∃ d, l.dynamic = some d ∧ tgApi < l.static + d ∧ l.static + d ≤ l.tgLimit := by
  unfold tgTier at h
  split at h
  · rename_i d hd
    split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i hc'; exact ⟨d, hd, hc', Nat.le_of_not_lt hc⟩
      · cases h
  · cases h

end Launch

section GpuError
variable (t : Trace)

/-- **gpu-error CONFIRMED**: the status Error (an observation on the GPU) has a code the program
causes, and the program then encoded work on the failed command buffer's buffers. -/
theorem gpu_error_confirmed (e : CbError) (h : gpuErrorTier t e = .confirmed) :
    LaterUse t e.cb ∧ e.domainOk = true ∧ ∃ c, e.code = some c ∧ c ∈ programCodes := by
  unfold gpuErrorTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hc
    obtain ⟨⟨hl, hd⟩, c, hc, hm⟩ := hc
    exact ⟨hl, hd, c, hc, by simpa using hm⟩
  · cases h

end GpuError

section Host
variable (t : Trace)

/-- **host-race DEFINITE**: the CPU read, at the trap, a byte that a dispatch of a committed
command buffer still in flight writes exactly, with known values before and after that differ
(so the CPU read either one depending on timing), and the trace shows no completion, event or
fence word that orders them. -/
theorem host_definite (cx : Ctx) (x : Trap) (h : hostTier t cx x = .definite) :
    Racing t x ∧ Exact x ∧ ¬ EventSync t x.cb ∧ t.mlx = [] ∧ cx.efault = false := by
  unfold hostTier at h
  split at h
  · cases h
  split at h
  · assumption
  · cases h

end Host

/-- **unwritten-read DEFINITE**: every observation the rule needs holds. -/
theorem unwritten_definite (x : Unwritten) (h : unwrittenTier x = .definite) :
    x.hold = true ∧ x.sees = some true ∧ x.generated = false ∧ x.saturated = false ∧
      x.readerWrites = false ∧ x.clean = true := by
  unfold unwrittenTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · cases h

end AIRLean.HazardRules
