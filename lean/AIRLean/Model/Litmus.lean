import AIRLean.Model.LitmusDefs

/-! # Hardware Weak Memory Model Litmus Suite & Axiom Decider Theorems (`Model/Litmus`) -/

namespace AIRLean.Model.Litmus
open AIRLean.Verdict

theorem canonicalWeakOutcome_isWeak (kind : LitmusKind) :
    isWeakOutcome kind (canonicalWeakOutcome kind) = true := by cases kind <;> decide

theorem allowedUnderProfile_implies_msl (profile : HardwareProfile) (kind : LitmusKind)
    (scope : MemScope) (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (h : allowedUnderProfile profile kind scope order fence out = true) :
    allowedUnderMslSpec kind scope order fence out = true := by
  unfold allowedUnderProfile at h; cases hmsl : allowedUnderMslSpec kind scope order fence out <;> simp_all

theorem nonWeak_always_allowed (profile : HardwareProfile) (kind : LitmusKind)
    (scope : MemScope) (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (hnw : isWeakOutcome kind out = false) :
    allowedUnderMslSpec kind scope order fence out = true ∧
    allowedUnderProfile profile kind scope order fence out = true := by
  simp [allowedUnderMslSpec, allowedUnderProfile, hnw]

theorem corr_never_reorders_under_msl (scope : MemScope) (order : MemOrder) (fence : FenceKind)
    (out : LitmusOutcome) (hw : isWeakOutcome .CoRR out = true) :
    allowedUnderMslSpec .CoRR scope order fence out = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, hw]

theorem corr_never_reorders_under_profile (profile : HardwareProfile) (scope : MemScope)
    (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome)
    (hw : isWeakOutcome .CoRR out = true) :
    allowedUnderProfile profile .CoRR scope order fence out = false := by
  simp [allowedUnderProfile, corr_never_reorders_under_msl scope order fence out hw]

theorem mp_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .MP scope .acqRel fence { r0 := 1, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem mp_barrier_forbids_weak (scope : MemScope) (order : MemOrder) (fence : FenceKind)
    (hcov : fenceCoversScope fence scope = true) :
    allowedUnderMslSpec .MP scope order fence { r0 := 1, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome, hcov]

theorem mp_relaxed_allowed_when_profile_permits (profile : HardwareProfile) (scope : MemScope)
    (out : LitmusOutcome) (hperm : profilePermitsRelaxedWeak profile = true) :
    allowedUnderMslSpec .MP scope .relaxed .none out = true ∧
    allowedUnderProfile profile .MP scope .relaxed .none out = true := by
  cases hw : isWeakOutcome .MP out with
  | false => exact nonWeak_always_allowed profile .MP scope .relaxed .none out hw
  | true => simp [allowedUnderMslSpec, allowedUnderProfile, weakAllowedUnderMslSpec, fenceCoversScope, hw, hperm]

theorem litmus_specViolation_implies_not_allowed (profile : HardwareProfile) (t : LitmusTest)
    (out : LitmusOutcome) (hv : isSpecViolation t out = true) :
    allowedUnderMslSpec t.kind t.scope t.order t.fence out = false ∧
    allowedUnderProfile profile t.kind t.scope t.order t.fence out = false := by
  unfold isSpecViolation at hv; cases hmsl : allowedUnderMslSpec t.kind t.scope t.order t.fence out <;> simp_all [allowedUnderProfile]

theorem sb_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .SB scope .seqCst fence { r0 := 0, r1 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem sb_acqRel_unfenced_allows_weak (scope : MemScope) :
    allowedUnderMslSpec .SB scope .acqRel .none { r0 := 0, r1 := 0 } = true := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, fenceCoversScope, isWeakOutcome]

theorem lb_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .LB scope .acqRel fence { r0 := 1, r1 := 1 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem wrc_acqRel_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .WRC scope .acqRel fence { r0 := 1, r1 := 1, r2 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem iriw_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .IRIW scope .seqCst fence { r0 := 1, r1 := 0, r2 := 1, r3 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem rwc_seqCst_forbids_weak (scope : MemScope) (fence : FenceKind) :
    allowedUnderMslSpec .RWC scope .seqCst fence { r0 := 1, r1 := 0, r2 := 0 } = false := by
  simp [allowedUnderMslSpec, weakAllowedUnderMslSpec, isWeakOutcome]

theorem tgBarrier_does_not_forbid_device_mp :
    allowedUnderMslSpec .MP .device .relaxed .tgBarrier { r0 := 1, r1 := 0 } = true := by decide

theorem testedProfiles_m6_allows_relaxed_mp :
    (match testedProfiles.find? (fun p => p.id == "apple-m6-macos-27.2-26b123") with
     | some p => allowedUnderProfile p .MP .device .relaxed .none { r0 := 1, r1 := 0 }
     | none => false) = true := by decide

theorem testedProfiles_m1_flags_relaxed_device_mp_drift :
    (match testedProfiles.find? (fun p => p.id == "apple-m1-macos-27.2-26b131") with
     | some p => allowedUnderProfile p .MP .device .relaxed .none { r0 := 1, r1 := 0 }
     | none => true) = false := by decide

end AIRLean.Model.Litmus
