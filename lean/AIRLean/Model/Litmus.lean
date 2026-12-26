import AIRLean.Model.LitmusDefs

/-!
# Hardware Weak Memory Model Litmus Suite & Axiom Decider for Apple Silicon Metal

Models the seven standard concurrency litmus tests (`MP`, `SB`, `LB`, `IRIW`, `CoRR`, `WRC`, `RWC`)
parameterized by memory scope (`threadgroup` / `device`), atomic memory order (`relaxed` /
`acqRel` / `seqCst`), fence/barrier kind (`none` / `tgBarrier` / `deviceBarrier` / `mtlFence`),
and committed Apple Silicon hardware profiles (`AIRLean.Verdict.HardwareProfile`).

## Predicates
* `allowedUnderMslSpec`: whether an observed litmus outcome is permitted by the Metal Shading
  Language (MSL) scoped memory model.
* `allowedUnderProfile`: whether an observed outcome is permitted by both the MSL specification and
  the hardware profile's measured weak-memory envelope (`HwProfiles.lean`).

## Main theorems
* `corr_never_reorders_under_msl`: read-read coherence (`CoRR`) violations are unconditionally
  forbidden by MSL and hardware coherence across all scopes, orders, and fences.
* `mp_acqRel_forbids_weak`: message passing (`MP`) with acquire-release ordering forbids `(1, 0)`.
* `mp_barrier_forbids_weak`: message passing (`MP`) with a scope-covering barrier/fence forbids
  `(1, 0)`.
* `mp_relaxed_allowed_when_profile_permits`: relaxed message passing respects `HardwareProfile`
  (e.g. Apple M4 Pro / M5 Pro / M6 profiles where `race-relaxed-flag` is verified) with zero false
  positives.
* `litmus_specViolation_implies_not_allowed`: any MSL spec violation is disallowed under both the
  MSL specification and every hardware profile.
-/

namespace AIRLean.Model.Litmus

open AIRLean.Verdict

theorem canonicalWeakOutcome_isWeak (kind : LitmusKind) :
    isWeakOutcome kind (canonicalWeakOutcome kind) = true := by
  cases kind <;> decide

/-! ## Soundness & Specification Theorems -/

/-- Hardware profiles never override the MSL specification: any outcome allowed by a profile is
necessarily allowed by MSL. -/
theorem allowedUnderProfile_implies_msl (profile : HardwareProfile) (kind : LitmusKind)
    (scope : MemScope) (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (h : allowedUnderProfile profile kind scope order fence out = true) :
    allowedUnderMslSpec kind scope order fence out = true := by
  unfold allowedUnderProfile at h
  cases hmsl : allowedUnderMslSpec kind scope order fence out with
  | true => rfl
  | false => simp [hmsl] at h

/-- Non-weak (sequentially consistent) outcomes are always allowed by both MSL and every hardware
profile. -/
theorem nonWeak_always_allowed (profile : HardwareProfile) (kind : LitmusKind)
    (scope : MemScope) (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (hnw : isWeakOutcome kind out = false) :
    allowedUnderMslSpec kind scope order fence out = true ∧
    allowedUnderProfile profile kind scope order fence out = true := by
  simp [allowedUnderMslSpec, allowedUnderProfile, hnw]

/-- **Headline theorem 1**: CoRR (per-location read-read coherence) violations are NEVER permitted
under MSL, regardless of memory scope, ordering, or fence. -/
theorem corr_never_reorders_under_msl (scope : MemScope) (order : MemOrder) (fence : FenceKind)
    (out : LitmusOutcome) (hw : isWeakOutcome .CoRR out = true) :
    allowedUnderMslSpec .CoRR scope order fence out = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, hw]

/-- Corollary: CoRR violations are never permitted under any hardware profile either. -/
theorem corr_never_reorders_under_profile (profile : HardwareProfile) (scope : MemScope)
    (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (hw : isWeakOutcome .CoRR out = true) :
    allowedUnderProfile profile .CoRR scope order fence out = false := by
  have hmsl := corr_never_reorders_under_msl scope order fence out hw
  simp [allowedUnderProfile, hmsl]

/-- **Headline theorem 2**: Message Passing (`MP`) with acquire-release ordering forbids the weak
outcome `(r0 = 1, r1 = 0)` at every scope and fence setting. -/
theorem mp_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .MP scope .acqRel fence { r0 := 1, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

/-- Message Passing (`MP`) with any scope-covering barrier/fence forbids the weak outcome
`(r0 = 1, r1 = 0)` even with relaxed atomics. -/
theorem mp_barrier_forbids_weak (scope : MemScope) (order : MemOrder) (fence : FenceKind)
    (hcov : fenceCoversScope fence scope = true) :
    allowedUnderMslSpec .MP scope order fence { r0 := 1, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome, hcov]

/-- **Headline theorem 3**: Relaxed Message Passing (`MP`) without a fence is allowed under both
MSL and any `HardwareProfile` that permits relaxed weak reordering (such as Apple M4 Pro, M5 Pro,
and M6 in `HwProfiles.lean`), guaranteeing zero false positives on expected weak MP outcomes. -/
theorem mp_relaxed_allowed_when_profile_permits (profile : HardwareProfile) (scope : MemScope)
    (out : LitmusOutcome) (hperm : profilePermitsRelaxedWeak profile = true) :
    allowedUnderMslSpec .MP scope .relaxed .none out = true ∧
    allowedUnderProfile profile .MP scope .relaxed .none out = true := by
  cases hw : isWeakOutcome .MP out with
  | false =>
    exact nonWeak_always_allowed profile .MP scope .relaxed .none out hw
  | true =>
    simp [allowedUnderMslSpec, allowedUnderProfile, weakAllowedUnderMslSpec, fenceCoversScope,
      hw, hperm]

/-- **Headline theorem 4**: Any MSL spec violation implies the outcome is disallowed under both the
MSL specification and every hardware profile. -/
theorem litmus_specViolation_implies_not_allowed (profile : HardwareProfile) (t : LitmusTest)
    (out : LitmusOutcome) (hv : isSpecViolation t out = true) :
    allowedUnderMslSpec t.kind t.scope t.order t.fence out = false ∧
    allowedUnderProfile profile t.kind t.scope t.order t.fence out = false := by
  unfold isSpecViolation at hv
  cases hmsl : allowedUnderMslSpec t.kind t.scope t.order t.fence out with
  | true => simp [hmsl] at hv
  | false => exact ⟨rfl, by simp [allowedUnderProfile, hmsl]⟩

/-- Store Buffering (`SB`) weak `(0, 0)` is forbidden under `seqCst` (or any scope-covering fence),
while `acqRel` without a fence still permits `(0, 0)` under MSL. -/
theorem sb_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .SB scope .seqCst fence { r0 := 0, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem sb_acqRel_unfenced_allows_weak (scope : MemScope) :
    allowedUnderMslSpec .SB scope .acqRel .none { r0 := 0, r1 := 0 } = true := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, fenceCoversScope, isWeakOutcome]

/-- Load Buffering (`LB`) and Write-to-Read Causality (`WRC`) weak outcomes are forbidden under
`acqRel`. -/
theorem lb_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .LB scope .acqRel fence { r0 := 1, r1 := 1 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem wrc_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .WRC scope .acqRel fence { r0 := 1, r1 := 1, r2 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

/-- `IRIW` and `RWC` weak outcomes are forbidden under `seqCst`. -/
theorem iriw_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .IRIW scope .seqCst fence { r0 := 1, r1 := 0, r2 := 1, r3 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem rwc_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .RWC scope .seqCst fence { r0 := 1, r1 := 0, r2 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

/-- A `tgBarrier` does NOT synchronize across threadgroups at `device` scope (`docs/apple-gpu.md`
§2 measured ~2% weak outcomes on cross-TG MP with `threadgroup_barrier(mem_device)`). -/
theorem tgBarrier_does_not_forbid_device_mp :
    allowedUnderMslSpec .MP .device .relaxed .tgBarrier { r0 := 1, r1 := 0 } = true := by
  decide

/-- Concrete check against committed `HwProfiles.testedProfiles`: Apple M6 (`Apple11`, macOS 27.2
`26B123`) permits relaxed device-scope MP weak `(1, 0)` without false positives, whereas Apple M1
(`Apple7`, macOS 27.2 `26B131`) flags it as outside its profile envelope (`profile-drift`). -/
theorem testedProfiles_m6_allows_relaxed_mp :
    (match testedProfiles.find? (fun p => p.id == "apple-m6-macos-27.2-26b123") with
     | some p => allowedUnderProfile p .MP .device .relaxed .none { r0 := 1, r1 := 0 }
     | none => false) = true := by
  decide

theorem testedProfiles_m1_flags_relaxed_device_mp_drift :
    (match testedProfiles.find? (fun p => p.id == "apple-m1-macos-27.2-26b131") with
     | some p => allowedUnderProfile p .MP .device .relaxed .none { r0 := 1, r1 := 0 }
     | none => true) = false := by
  decide

end AIRLean.Model.Litmus
