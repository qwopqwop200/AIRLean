import AIRLean.Model.LitmusDefs

/-! # Zero-FP Hardware/Driver Litmus Verdict Gate (`AIRLean.Verdict.LitmusGate`) -/

namespace AIRLean.Verdict.LitmusGate
open AIRLean.Model.Litmus AIRLean.Verdict

inductive LitmusClassification where | mslSpecViolation | profileDrift | expectedWeak | consistent
  deriving DecidableEq, BEq, Repr

def LitmusClassification.code : LitmusClassification → String
  | .mslSpecViolation => "msl-spec-violation" | .profileDrift => "profile-drift"
  | .expectedWeak => "expected-weak" | .consistent => "consistent"

inductive LitmusTier where | none | suspect | confirmed
  deriving DecidableEq, BEq, Repr

def LitmusTier.code : LitmusTier → String | .none => "none" | .suspect => "suspect" | .confirmed => "confirmed"

structure LitmusObservation where
  test : LitmusTest
  profile : HardwareProfile
  totalIterations : Nat
  weakCount : Nat
  weakOutcome : LitmusOutcome
  hardwareConfirmed : Bool
  reproducibleRuns : Nat
  deriving Repr, BEq

structure LitmusVerdict where
  classification : LitmusClassification
  tier : LitmusTier
  flagged : Bool
  reason : String
  deriving DecidableEq, BEq, Repr

def isReproducibleConfirmed (obs : LitmusObservation) : Bool :=
  obs.hardwareConfirmed && decide (obs.reproducibleRuns ≥ 2) && decide (obs.weakCount ≤ obs.totalIterations)

def flagVerdict (cls : LitmusClassification) (repro : Bool) (confReason suspReason : String) : LitmusVerdict :=
  { classification := cls, tier := if repro then .confirmed else .suspect, flagged := true,
    reason := if repro then confReason else suspReason }

def decideLitmus (obs : LitmusObservation) : LitmusVerdict :=
  if obs.weakCount == 0 then
    { classification := .consistent, tier := .none, flagged := false, reason := "no weak outcomes observed" }
  else
    let mslAllowed := allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome
    let profAllowed := allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome
    if !mslAllowed then
      flagVerdict .mslSpecViolation (isReproducibleConfirmed obs)
        "reproducible hardware weak outcome forbidden by MSL memory model"
        "unconfirmed or single-run weak outcome forbidden by MSL memory model"
    else if !profAllowed then
      flagVerdict .profileDrift (isReproducibleConfirmed obs)
        "reproducible MSL-allowed weak outcome contradicts HardwareProfile assumptions"
        "unconfirmed or single-run MSL-allowed weak outcome outside HardwareProfile"
    else
      { classification := .expectedWeak, tier := .none, flagged := false,
        reason := "weak outcome allowed by both MSL spec and HardwareProfile" }

end AIRLean.Verdict.LitmusGate
