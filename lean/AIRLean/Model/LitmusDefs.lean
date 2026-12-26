import AIRLean.Verdict.HwProfiles

/-! # Runtime definitions for Hardware Weak Memory Model Litmus Suite (`Model/LitmusDefs`) -/

namespace AIRLean.Model.Litmus
open AIRLean.Verdict

inductive LitmusKind where | MP | SB | LB | IRIW | CoRR | WRC | RWC deriving DecidableEq, BEq, Repr

def LitmusKind.code : LitmusKind → String
  | .MP => "MP" | .SB => "SB" | .LB => "LB" | .IRIW => "IRIW" | .CoRR => "CoRR" | .WRC => "WRC" | .RWC => "RWC"

inductive MemScope where | threadgroup | device deriving DecidableEq, BEq, Repr

def MemScope.code : MemScope → String | .threadgroup => "threadgroup" | .device => "device"

inductive MemOrder where | relaxed | acqRel | seqCst deriving DecidableEq, BEq, Repr

def MemOrder.code : MemOrder → String | .relaxed => "relaxed" | .acqRel => "acq_rel" | .seqCst => "seq_cst"

inductive FenceKind where | none | tgBarrier | deviceBarrier | mtlFence deriving DecidableEq, BEq, Repr

def FenceKind.code : FenceKind → String
  | .none => "none" | .tgBarrier => "tg_barrier" | .deviceBarrier => "device_barrier" | .mtlFence => "mtl_fence"

structure LitmusTest where
  kind : LitmusKind
  scope : MemScope
  order : MemOrder
  fence : FenceKind
  deriving DecidableEq, BEq, Repr

structure LitmusOutcome where
  r0 : Nat
  r1 : Nat
  r2 : Nat := 0
  r3 : Nat := 0
  deriving DecidableEq, BEq, Repr

def isWeakOutcome (kind : LitmusKind) (out : LitmusOutcome) : Bool :=
  match kind with
  | .MP => out.r0 == 1 && out.r1 == 0
  | .SB => out.r0 == 0 && out.r1 == 0
  | .LB => out.r0 == 1 && out.r1 == 1
  | .IRIW => out.r0 == 1 && out.r1 == 0 && out.r2 == 1 && out.r3 == 0
  | .CoRR => decide (out.r1 < out.r0)
  | .WRC => out.r0 == 1 && out.r1 == 1 && out.r2 == 0
  | .RWC => out.r0 == 1 && out.r1 == 0 && out.r2 == 0

def canonicalWeakOutcome : LitmusKind → LitmusOutcome
  | .MP => { r0 := 1, r1 := 0 }
  | .SB => { r0 := 0, r1 := 0 }
  | .LB => { r0 := 1, r1 := 1 }
  | .IRIW => { r0 := 1, r1 := 0, r2 := 1, r3 := 0 }
  | .CoRR => { r0 := 2, r1 := 1 }
  | .WRC => { r0 := 1, r1 := 1, r2 := 0 }
  | .RWC => { r0 := 1, r1 := 0, r2 := 0 }

def fenceCoversScope : FenceKind → MemScope → Bool
  | .none, _ | .tgBarrier, .device => false
  | .tgBarrier, .threadgroup | .deviceBarrier, _ | .mtlFence, _ => true

@[simp] def MemOrder.isAcqRelOrStronger : MemOrder → Bool
  | .relaxed => false | .acqRel | .seqCst => true

@[simp] def MemOrder.isSeqCst : MemOrder → Bool
  | .seqCst => true | .relaxed | .acqRel => false

def weakAllowedUnderMslSpec (kind : LitmusKind) (scope : MemScope) (order : MemOrder)
    (fence : FenceKind) : Bool :=
  let fenced := fenceCoversScope fence scope
  match kind with
  | .CoRR => false
  | .MP | .LB | .WRC => !(order.isAcqRelOrStronger || fenced)
  | .SB | .IRIW | .RWC => !(order.isSeqCst || fenced)

def allowedUnderMslSpec (kind : LitmusKind) (scope : MemScope) (order : MemOrder)
    (fence : FenceKind) (out : LitmusOutcome) : Bool :=
  if isWeakOutcome kind out then weakAllowedUnderMslSpec kind scope order fence else true

def profilePermitsRelaxedWeak (profile : HardwareProfile) : Bool :=
  profile.verifiedRules.contains "race-relaxed-flag"

def allowedUnderProfile (profile : HardwareProfile) (kind : LitmusKind) (scope : MemScope)
    (order : MemOrder) (fence : FenceKind) (out : LitmusOutcome) : Bool :=
  if !allowedUnderMslSpec kind scope order fence out then false
  else if !isWeakOutcome kind out then true
  else profilePermitsRelaxedWeak profile || (scope == .threadgroup && fence == .none)

def isSpecViolation (t : LitmusTest) (out : LitmusOutcome) : Bool :=
  !allowedUnderMslSpec t.kind t.scope t.order t.fence out

end AIRLean.Model.Litmus
