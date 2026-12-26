import Lean.Data.Json
import AIRLean.Prove.AtomicCellDefs
import AIRLean.Prove.RoundoffExtDefs
import AIRLean.Prove.UniversalSafetyDefs

namespace AIRLean.Prove.DeterminismCert
open Lean (Json)
open AIRLean.Prove AIRLean.Prove.UniversalSafety

inductive DetMode where
  | strictDet | boundedFloatDet (maxDrift : Dy)
  deriving Repr, DecidableEq, Inhabited

inductive AtomicRmwSpec where
  | intRed (op : AtomicRedOp) (width : Nat) (retUsed : Bool)
  | floatAdd (u eta : Dy) (terms : List DyEst) (retUsed : Bool)
  | nonCommuting (name : String)
  deriving Repr, Inhabited

def checkRmwDeterminismB (mode : DetMode) : AtomicRmwSpec → Bool
  | .intRed _ width retUsed => !retUsed && decide (0 < width)
  | .floatAdd u eta terms retUsed =>
    match mode with
    | .strictDet => false
    | .boundedFloatDet maxDrift =>
      !retUsed && (Dy.zero.leB u) && (Dy.zero.leB eta) &&
      ((DyEst.permInvariantSum terms u eta).absErr.leB maxDrift)
  | .nonCommuting _ => false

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

def checkDetGateB (spec : DetGateSpec) : Bool :=
  spec.crossTgDisjoint && spec.benignWWAllAgree &&
  (checkUniversalDrfB spec.gridDim spec.writes || checkEpochDrfB spec.gridDim spec.writes spec.barriers) &&
  spec.rmws.all (checkRmwDeterminismB spec.mode)

structure NondetWitness where
  runAHash        : String
  runBHash        : String
  diffByteOffset  : Nat
  byteA           : UInt8
  byteB           : UInt8
  inputsIdentical : Bool
  deriving Repr, DecidableEq, Inhabited

def checkNondetWitnessB (w : NondetWitness) : Bool := w.inputsIdentical && (w.byteA != w.byteB)

def DetMode.toString : DetMode → String
  | .strictDet => "strict_det" | .boundedFloatDet _ => "bounded_float_det"

def DetGateSpec.toJson (spec : DetGateSpec) : Json :=
  Json.mkObj [("kernel", .str spec.kernelName), ("mode", .str spec.mode.toString),
    ("grid_dim", .num spec.gridDim), ("num_writes", .num spec.writes.length),
    ("num_rmws", .num spec.rmws.length), ("det_certified", .bool (checkDetGateB spec))]

def NondetWitness.toJson (w : NondetWitness) : Json :=
  Json.mkObj [("run_a_hash", .str w.runAHash), ("run_b_hash", .str w.runBHash),
    ("diff_byte_offset", .num w.diffByteOffset), ("byte_a", .num w.byteA.toNat),
    ("byte_b", .num w.byteB.toNat), ("inputs_identical", .bool w.inputsIdentical),
    ("refutes_det", .bool (checkNondetWitnessB w))]

end AIRLean.Prove.DeterminismCert
