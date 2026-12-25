import Lean.Data.Json
import AIRLean.Prove.AtomicCellDefs
import AIRLean.Prove.RoundoffExtDefs
import AIRLean.Prove.UniversalSafetyDefs

/-!
# Executable definitions for the Determinism Gate (`DeterminismCertDefs`)

Decouples `DetMode`, `AtomicRmwSpec`, `checkRmwDeterminismB`, `DetGateSpec`, `checkDetGateB`,
`NondetWitness`, `checkNondetWitnessB`, and JSON serializers from the heavy proof modules
(`CrossRace`, `AtomicCell`, `BenignWrite`, `RoundoffExt`, `UniversalSafety`).
-/

namespace AIRLean.Prove.DeterminismCert

open Lean (Json)
open AIRLean.Prove
open AIRLean.Prove.UniversalSafety

/-- Determinism verification mode:
* `strictDet`: requires bit-exact schedule independence (rejects ALL floating-point atomics).
* `boundedFloatDet maxDrift`: permits float atomic additions whose unordered reduction envelope
  `DyEst.permInvariantSum` stays within `maxDrift`. -/
inductive DetMode where
  | strictDet
  | boundedFloatDet (maxDrift : Dy)
  deriving Repr, DecidableEq, Inhabited

/-- Specification of an atomic RMW site in a kernel. -/
inductive AtomicRmwSpec where
  | intRed (op : AtomicRedOp) (width : Nat) (retUsed : Bool)
  | floatAdd (u eta : Dy) (terms : List DyEst) (retUsed : Bool)
  | nonCommuting (name : String)
  deriving Repr, Inhabited

/-- Decidable RMW determinism checker. -/
def checkRmwDeterminismB (mode : DetMode) (spec : AtomicRmwSpec) : Bool :=
  match spec with
  | .intRed _ width retUsed =>
    !retUsed && decide (0 < width)
  | .floatAdd u eta terms retUsed =>
    match mode with
    | .strictDet => false
    | .boundedFloatDet maxDrift =>
      !retUsed &&
      (Dy.zero.leB u) &&
      (Dy.zero.leB eta) &&
      ((DyEst.permInvariantSum terms u eta).absErr.leB maxDrift)
  | .nonCommuting _ => false

/-- Complete determinism gate specification. -/
structure DetGateSpec where
  kernelName       : String := ""
  mode             : DetMode := .strictDet
  gridDim          : Nat
  writes           : List ThreadWriteSpec
  barriers         : List BarrierEpochSpec := []
  crossTgDisjoint  : Bool := true
  benignWWAllAgree : Bool := true
  rmws             : List AtomicRmwSpec := []
  deriving Repr, Inhabited

/-- Unified Determinism Gate Checker. -/
def checkDetGateB (spec : DetGateSpec) : Bool :=
  spec.crossTgDisjoint &&
  spec.benignWWAllAgree &&
  (checkUniversalDrfB spec.gridDim spec.writes ||
   checkEpochDrfB spec.gridDim spec.writes spec.barriers) &&
  spec.rmws.all (checkRmwDeterminismB spec.mode)

/-- Concrete replay nondeterminism witness (from Stage A 3x replay on identical inputs). -/
structure NondetWitness where
  runAHash        : String
  runBHash        : String
  diffByteOffset  : Nat
  byteA           : UInt8
  byteB           : UInt8
  inputsIdentical : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Verify a concrete nondeterminism witness: identical inputs with a concrete differing byte. -/
def checkNondetWitnessB (w : NondetWitness) : Bool :=
  w.inputsIdentical && (w.byteA != w.byteB)

def DetMode.toString : DetMode → String
  | .strictDet => "strict_det"
  | .boundedFloatDet _ => "bounded_float_det"

def DetGateSpec.toJson (spec : DetGateSpec) : Json :=
  Json.mkObj [
    ("kernel", Json.str spec.kernelName),
    ("mode", Json.str spec.mode.toString),
    ("grid_dim", Json.num spec.gridDim),
    ("num_writes", Json.num spec.writes.length),
    ("num_rmws", Json.num spec.rmws.length),
    ("det_certified", Json.bool (checkDetGateB spec))
  ]

def NondetWitness.toJson (w : NondetWitness) : Json :=
  Json.mkObj [
    ("run_a_hash", Json.str w.runAHash),
    ("run_b_hash", Json.str w.runBHash),
    ("diff_byte_offset", Json.num w.diffByteOffset),
    ("byte_a", Json.num w.byteA.toNat),
    ("byte_b", Json.num w.byteB.toNat),
    ("inputs_identical", Json.bool w.inputsIdentical),
    ("refutes_det", Json.bool (checkNondetWitnessB w))
  ]

end AIRLean.Prove.DeterminismCert
