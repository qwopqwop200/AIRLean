import AIRLean.Verdict.HwProfiles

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

/-- Standard weak-memory litmus test families. -/
inductive LitmusKind where
  | MP
  | SB
  | LB
  | IRIW
  | CoRR
  | WRC
  | RWC
  deriving DecidableEq, BEq, Repr

/-- Canonical short identifier for a litmus test kind. -/
def LitmusKind.code : LitmusKind → String
  | .MP => "MP"
  | .SB => "SB"
  | .LB => "LB"
  | .IRIW => "IRIW"
  | .CoRR => "CoRR"
  | .WRC => "WRC"
  | .RWC => "RWC"

/-- Memory synchronization scope in Metal Shading Language. -/
inductive MemScope where
  | threadgroup
  | device
  deriving DecidableEq, BEq, Repr

def MemScope.code : MemScope → String
  | .threadgroup => "threadgroup"
  | .device => "device"

/-- Atomic memory ordering strength. -/
inductive MemOrder where
  | relaxed
  | acqRel
  | seqCst
  deriving DecidableEq, BEq, Repr

def MemOrder.code : MemOrder → String
  | .relaxed => "relaxed"
  | .acqRel => "acq_rel"
  | .seqCst => "seq_cst"

/-- Explicit barrier or fence synchronization mechanism. -/
inductive FenceKind where
  | none
  | tgBarrier
  | deviceBarrier
  | mtlFence
  deriving DecidableEq, BEq, Repr

def FenceKind.code : FenceKind → String
  | .none => "none"
  | .tgBarrier => "tg_barrier"
  | .deviceBarrier => "device_barrier"
  | .mtlFence => "mtl_fence"

/-- Parameterized litmus test configuration. -/
structure LitmusTest where
  kind : LitmusKind
  scope : MemScope
  order : MemOrder
  fence : FenceKind
  deriving DecidableEq, BEq, Repr

/-- Observed register outcome of one litmus trial (up to 4 registers: `r0..r3`). -/
structure LitmusOutcome where
  r0 : Nat
  r1 : Nat
  r2 : Nat := 0
  r3 : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Whether `out` exhibits the characteristic non-SC weak outcome of `kind`:
* `MP`: `r0 = 1 ∧ r1 = 0` (saw flag, missed data)
* `SB`: `r0 = 0 ∧ r1 = 0` (store-load reordering on both threads)
* `LB`: `r0 = 1 ∧ r1 = 1` (cyclic load-store reordering)
* `IRIW`: `r0 = 1 ∧ r1 = 0 ∧ r2 = 1 ∧ r3 = 0` (non-multi-copy-atomic write order)
* `CoRR`: `r1 < r0` (same-location coherence violation: observed newer write then older write)
* `WRC`: `r0 = 1 ∧ r1 = 1 ∧ r2 = 0` (non-transitive write-to-read causality)
* `RWC`: `r0 = 1 ∧ r1 = 0 ∧ r2 = 0` (read-to-write causality violation) -/
def isWeakOutcome (kind : LitmusKind) (out : LitmusOutcome) : Bool :=
  match kind with
  | .MP => out.r0 == 1 && out.r1 == 0
  | .SB => out.r0 == 0 && out.r1 == 0
  | .LB => out.r0 == 1 && out.r1 == 1
  | .IRIW => out.r0 == 1 && out.r1 == 0 && out.r2 == 1 && out.r3 == 0
  | .CoRR => decide (out.r1 < out.r0)
  | .WRC => out.r0 == 1 && out.r1 == 1 && out.r2 == 0
  | .RWC => out.r0 == 1 && out.r1 == 0 && out.r2 == 0

/-- Canonical witness outcome for the weak behavior of each litmus test. -/
def canonicalWeakOutcome (kind : LitmusKind) : LitmusOutcome :=
  match kind with
  | .MP => { r0 := 1, r1 := 0 }
  | .SB => { r0 := 0, r1 := 0 }
  | .LB => { r0 := 1, r1 := 1 }
  | .IRIW => { r0 := 1, r1 := 0, r2 := 1, r3 := 0 }
  | .CoRR => { r0 := 2, r1 := 1 }
  | .WRC => { r0 := 1, r1 := 1, r2 := 0 }
  | .RWC => { r0 := 1, r1 := 0, r2 := 0 }

theorem canonicalWeakOutcome_isWeak (kind : LitmusKind) :
    isWeakOutcome kind (canonicalWeakOutcome kind) = true := by
  cases kind <;> decide

/-- Whether `fence` establishes memory visibility and ordering across `scope`.
`tgBarrier` (`threadgroup_barrier`) synchronizes threads within one threadgroup only; it does NOT
synchronize distinct threadgroups at `device` scope. `deviceBarrier` (`atomic_thread_fence` at
`thread_scope_device`) and `mtlFence` (`MTLFence` / `MTLBarrierScope`) cover both scopes. -/
def fenceCoversScope (fence : FenceKind) (scope : MemScope) : Bool :=
  match fence, scope with
  | .none, _ => false
  | .tgBarrier, .threadgroup => true
  | .tgBarrier, .device => false
  | .deviceBarrier, _ => true
  | .mtlFence, _ => true

/-- Whether an atomic memory order provides at least acquire-release synchronization. -/
@[simp] def MemOrder.isAcqRelOrStronger : MemOrder → Bool
  | .relaxed => false
  | .acqRel => true
  | .seqCst => true

/-- Whether an atomic memory order is sequentially consistent (`seq_cst`). -/
@[simp] def MemOrder.isSeqCst : MemOrder → Bool
  | .relaxed => false
  | .acqRel => false
  | .seqCst => true

/-- Whether the MSL scoped memory model permits observing a weak outcome for `(kind, scope, order,
fence)`.
* `CoRR`: per-location read-read coherence holds unconditionally (`false`).
* `MP`, `LB`, `WRC`: forbidden by acquire-release (`acqRel`), sequentially consistent (`seqCst`),
  or a scope-covering fence/barrier.
* `SB`, `IRIW`, `RWC`: require `seqCst` or a scope-covering fence/barrier; `acqRel` alone does not
  forbid store-load reordering or non-multi-copy-atomic visibility. -/
def weakAllowedUnderMslSpec (kind : LitmusKind) (scope : MemScope) (order : MemOrder)
    (fence : FenceKind) : Bool :=
  let fenced := fenceCoversScope fence scope
  match kind with
  | .CoRR => false
  | .MP => !(order.isAcqRelOrStronger || fenced)
  | .LB => !(order.isAcqRelOrStronger || fenced)
  | .WRC => !(order.isAcqRelOrStronger || fenced)
  | .SB => !(order.isSeqCst || fenced)
  | .IRIW => !(order.isSeqCst || fenced)
  | .RWC => !(order.isSeqCst || fenced)

/-- Decidable MSL specification allowance predicate for `(kind, scope, order, fence, out)`.
Non-weak outcomes are always permitted; weak outcomes are permitted iff `weakAllowedUnderMslSpec`
holds. -/
def allowedUnderMslSpec (kind : LitmusKind) (scope : MemScope) (order : MemOrder)
    (fence : FenceKind) (out : LitmusOutcome) : Bool :=
  if isWeakOutcome kind out then
    weakAllowedUnderMslSpec kind scope order fence
  else
    true

/-- Whether `profile` (`HwProfiles.lean`) records hardware-verified weak relaxed-atomic reordering
(`"race-relaxed-flag" ∈ profile.verifiedRules`, e.g. Apple M4 Pro, M5 Pro, M6). Profiles without
this rule (e.g. Apple M1 / M2 where 0/163,840 relaxed-flag weak outcomes were measured) do not
expect cross-threadgroup weak outcomes, so reproducible weak outcomes on them signal profile drift. -/
def profilePermitsRelaxedWeak (profile : HardwareProfile) : Bool :=
  profile.verifiedRules.contains "race-relaxed-flag"

/-- Decidable hardware-profile allowance predicate for `(profile, kind, scope, order, fence, out)`.
Never permits an outcome forbidden by `allowedUnderMslSpec`. For an MSL-allowed weak outcome,
permits it when either:
* `profilePermitsRelaxedWeak profile` holds (`race-relaxed-flag` is verified in `HwProfiles.lean`),
  or
* `scope = .threadgroup` and `fence = .none` (cross-SIMD-group non-lockstep without a barrier is
  observed across all Apple Silicon GPU families, `docs/apple-gpu.md` §1.2). -/
def allowedUnderProfile (profile : HardwareProfile) (kind : LitmusKind) (scope : MemScope)
    (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome) : Bool :=
  if !allowedUnderMslSpec kind scope order fence out then
    false
  else if !isWeakOutcome kind out then
    true
  else
    profilePermitsRelaxedWeak profile || (scope == .threadgroup && fence == .none)

/-- Predicate indicating `out` violates the MSL specification for test `t`. -/
def isSpecViolation (t : LitmusTest) (out : LitmusOutcome) : Bool :=
  !allowedUnderMslSpec t.kind t.scope t.order t.fence out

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
