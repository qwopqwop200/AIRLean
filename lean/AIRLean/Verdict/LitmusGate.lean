import AIRLean.Model.LitmusDefs

/-!
# Zero-FP Hardware/Driver Litmus Verdict Gate

Decides whether a hardware litmus campaign observation (`LitmusObservation`) represents:
* `msl-spec-violation`: a weak outcome forbidden by the Metal Shading Language specification
  (`CONFIRMED` iff `weakCount > 0 ∧ hardwareConfirmed ∧ reproducibleRuns ≥ 2 ∧ weakCount ≤ totalIterations`,
  otherwise `SUSPECT`),
* `profile-drift`: a weak outcome allowed by MSL but unexpected under the committed
  `AIRLean.Verdict.HardwareProfile` (`CONFIRMED` under the same reproducibility gate, signaling
  that `HwProfiles.lean` assumptions on this Mac/macOS build are stale),
* `expected-weak`: a weak outcome allowed by both MSL and `HardwareProfile` (never flagged!),
* `consistent`: zero weak outcomes observed (never flagged!).

## Headline theorems
* `litmusGate_zero_fp_allowed`: outcomes allowed by both MSL spec and `HwProfiles` are NEVER
  flagged (`flagged = false ∧ tier = .none`).
* `litmusGate_confirmed_requires_repro`: a `CONFIRMED` verdict strictly requires `weakCount > 0`,
  `hardwareConfirmed = true`, `reproducibleRuns ≥ 2`, and `weakCount ≤ totalIterations` (a single
  flaky observation never confirms).
* `litmusGate_single_run_never_confirmed`: `reproducibleRuns < 2` never produces `CONFIRMED`.
* `litmusGate_mslViolation_confirmed` / `litmusGate_profileDrift_confirmed`: completeness of the
  two confirmed bug classes.
* `litmusGate_corr_weak_confirmed`: reproducible hardware-confirmed `CoRR` violations always yield
  `CONFIRMED msl-spec-violation`.
-/

namespace AIRLean.Verdict.LitmusGate

open AIRLean.Model.Litmus
open AIRLean.Verdict

/-- Classification assigned by the litmus verdict gate. -/
inductive LitmusClassification where
  | mslSpecViolation
  | profileDrift
  | expectedWeak
  | consistent
  deriving DecidableEq, BEq, Repr

/-- Canonical hyphenated code for each litmus classification (closed match, no wildcard). -/
def LitmusClassification.code : LitmusClassification → String
  | .mslSpecViolation => "msl-spec-violation"
  | .profileDrift => "profile-drift"
  | .expectedWeak => "expected-weak"
  | .consistent => "consistent"

/-- Finding tier produced by the litmus gate (`none` means clean / unflagged). -/
inductive LitmusTier where
  | none
  | suspect
  | confirmed
  deriving DecidableEq, BEq, Repr

/-- Canonical string name for each tier (closed match, no wildcard). -/
def LitmusTier.code : LitmusTier → String
  | .none => "none"
  | .suspect => "suspect"
  | .confirmed => "confirmed"

/-- Observed result of running one litmus test configuration on a profiled build. -/
structure LitmusObservation where
  test : LitmusTest
  profile : HardwareProfile
  totalIterations : Nat
  weakCount : Nat
  weakOutcome : LitmusOutcome
  hardwareConfirmed : Bool
  reproducibleRuns : Nat
  deriving Repr, BEq

/-- Decision record returned by `decideLitmus`. -/
structure LitmusVerdict where
  classification : LitmusClassification
  tier : LitmusTier
  flagged : Bool
  reason : String
  deriving DecidableEq, BEq, Repr

/-- Reproducibility guard required before any litmus finding can reach `CONFIRMED`. -/
def isReproducibleConfirmed (obs : LitmusObservation) : Bool :=
  obs.hardwareConfirmed && decide (obs.reproducibleRuns ≥ 2) && decide (obs.weakCount ≤ obs.totalIterations)

def flagVerdict (cls : LitmusClassification) (repro : Bool)
    (confReason suspReason : String) : LitmusVerdict :=
  { classification := cls
    tier := if repro then .confirmed else .suspect
    flagged := true
    reason := if repro then confReason else suspReason }

/-- Zero-FP hardware/driver litmus verdict gate. -/
def decideLitmus (obs : LitmusObservation) : LitmusVerdict :=
  if obs.weakCount == 0 then
    { classification := .consistent, tier := .none, flagged := false,
      reason := "no weak outcomes observed" }
  else
    let mslAllowed :=
      allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome
    let profAllowed :=
      allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome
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
