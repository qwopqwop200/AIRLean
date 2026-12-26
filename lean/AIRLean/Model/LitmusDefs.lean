import AIRLean.Verdict.HwProfiles

/-!
# Runtime definitions for Hardware Weak Memory Model Litmus Suite (`Model/LitmusDefs`)

Executable data structures and decidable allowance predicates (`LitmusKind`, `MemScope`,
`MemOrder`, `FenceKind`, `LitmusTest`, `LitmusOutcome`, `isWeakOutcome`, `canonicalWeakOutcome`,
`fenceCoversScope`, `weakAllowedUnderMslSpec`, `allowedUnderMslSpec`,
`profilePermitsRelaxedWeak`, `allowedUnderProfile`, `isSpecViolation`), decoupled from the
soundness theorems in `AIRLean.Model.Litmus`.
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

end AIRLean.Model.Litmus
