import Lean.Data.Json
import AIRLean.Prove.RelSimDefs

/-!
# Runtime Definitions for `AIRLean.Prove.ChainEquiv`

Lightweight runtime definitions (`BufId`, `BufMem`, `DispatchStep`, `ChainState`, `runStep`,
`runChain`, `StepCert`, `ChainFusionCert`, `disjointBufs`, `allStepsSafe`,
`checkChainFusionCert`, and JSON codecs) decoupled from the equivalence and safety proofs in
`AIRLean.Prove.ChainEquiv`.
-/

namespace AIRLean.Prove.ChainEquiv

open Lean

/-- Logical buffer identifier across a multi-dispatch graph. -/
abbrev BufId := Nat

/-- Flat buffer-indexed memory map `(bufId, elementOrByteOffset) → V`. -/
abbrev BufMem (V : Type) := BufId → Nat → V

/-- A single sequential GPU compute dispatch step. -/
structure DispatchStep (V : Type) where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  exec : BufMem V → BufMem V
  isSafe : BufMem V → Bool

/-- Execution state of a multi-dispatch chain across observable and intermediate buffers.
`safe` is latching: once any intermediate dispatch violates safety, `safe` stays `false`. -/
structure ChainState (V : Type) where
  mem : BufMem V
  safe : Bool := true

/-- Execute one dispatch step, conjoining its safety check with prior chain safety. -/
def runStep {V : Type} (st : ChainState V) (d : DispatchStep V) : ChainState V :=
  { mem := d.exec st.mem
    safe := st.safe && d.isSafe st.mem }

/-- Execute a sequential chain of dispatches `[k1, ..., km]`. -/
def runChain {V : Type} : List (DispatchStep V) → ChainState V → ChainState V
  | [], st => st
  | d :: ds, st => runChain ds (runStep st d)

/-! ## Executable `ChainFusionCert` -/

/-- Metadata and verified safety bit for one dispatch in a `ChainFusionCert`. -/
structure StepCert where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  safetyOk : Bool
  airSha256 : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Certificate for fusing sequential chain `baseSteps = [k1, ..., km]` into
`fusedSteps = [f1, ..., fn]`, preserving `obsOutBufs` while eliminating `scratchBufs`. -/
structure ChainFusionCert where
  obsOutBufs : List BufId
  scratchBufs : List BufId
  baseSteps : List StepCert
  fusedSteps : List StepCert
  equivVerified : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True when `obs` and `scratch` share no buffer IDs. -/
def disjointBufs (obs scratch : List BufId) : Bool :=
  obs.all (fun b => !scratch.contains b)

/-- True when every step in `steps` passed safety verification. -/
def allStepsSafe (steps : List StepCert) : Bool :=
  steps.all (fun s => s.safetyOk)

/-- Pure Lean executable decision rule for a `ChainFusionCert`. -/
def checkChainFusionCert (cert : ChainFusionCert) : Bool :=
  !cert.obsOutBufs.isEmpty &&
  !cert.baseSteps.isEmpty &&
  !cert.fusedSteps.isEmpty &&
  disjointBufs cert.obsOutBufs cert.scratchBufs &&
  allStepsSafe cert.baseSteps &&
  allStepsSafe cert.fusedSteps &&
  cert.equivVerified

/-! ## JSON Codecs -/

private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"ChainEquiv: expected non-negative integer, got {n}"
  | other => .error s!"ChainEquiv: expected non-negative integer, got {other.compress}"

private def parseNatList : List Json → Except String (List Nat)
  | [] => .ok []
  | j :: rest => do
    let x ← jsonToNat? j
    let xs ← parseNatList rest
    .ok (x :: xs)

private def getNatList (j : Json) (k : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr a) => parseNatList a.toList
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"

def StepCert.toJson (s : StepCert) : Json :=
  Json.mkObj [
    ("name", .str s.name),
    ("read_bufs", .arr (s.readBufs.map fun (n : Nat) => Json.num n).toArray),
    ("write_bufs", .arr (s.writeBufs.map fun (n : Nat) => Json.num n).toArray),
    ("safety_ok", .bool s.safetyOk),
    ("air_sha256", .str s.airSha256)
  ]

def StepCert.ofJson? (j : Json) : Except String StepCert := do
  let name ← j.getObjValAs? String "name"
  let readBufs ← getNatList j "read_bufs"
  let writeBufs ← getNatList j "write_bufs"
  let safetyOk ← j.getObjValAs? Bool "safety_ok"
  let airSha256 := (j.getObjValAs? String "air_sha256").toOption.getD ""
  .ok { name, readBufs, writeBufs, safetyOk, airSha256 }

private def parseStepList : List Json → Except String (List StepCert)
  | [] => .ok []
  | j :: rest => do
    let x ← StepCert.ofJson? j
    let xs ← parseStepList rest
    .ok (x :: xs)

private def getStepList (j : Json) (k : String) : Except String (List StepCert) :=
  match j.getObjVal? k with
  | .ok (.arr a) => parseStepList a.toList
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"
  | .error e => .error s!"ChainEquiv: missing {k}: {e}"

def ChainFusionCert.toJson (c : ChainFusionCert) : Json :=
  Json.mkObj [
    ("obs_out_bufs", .arr (c.obsOutBufs.map fun (n : Nat) => Json.num n).toArray),
    ("scratch_bufs", .arr (c.scratchBufs.map fun (n : Nat) => Json.num n).toArray),
    ("base_steps", .arr (c.baseSteps.map StepCert.toJson).toArray),
    ("fused_steps", .arr (c.fusedSteps.map StepCert.toJson).toArray),
    ("equiv_verified", .bool c.equivVerified)
  ]

def ChainFusionCert.ofJson? (j : Json) : Except String ChainFusionCert := do
  let obsOutBufs ← getNatList j "obs_out_bufs"
  let scratchBufs ← getNatList j "scratch_bufs"
  let baseSteps ← getStepList j "base_steps"
  let fusedSteps ← getStepList j "fused_steps"
  let equivVerified ← j.getObjValAs? Bool "equiv_verified"
  .ok { obsOutBufs, scratchBufs, baseSteps, fusedSteps, equivVerified }

def verifyChainFusionCertJson (j : Json) : Json :=
  match ChainFusionCert.ofJson? j with
  | .error err =>
    Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok cert =>
    let ok := checkChainFusionCert cert
    Json.mkObj [
      ("ok", .bool ok),
      ("status", .str (if ok then "proved" else "rejected")),
      ("base_steps", .num cert.baseSteps.length),
      ("fused_steps", .num cert.fusedSteps.length),
      ("obs_out_bufs", .num cert.obsOutBufs.length),
      ("scratch_bufs_eliminated", .num cert.scratchBufs.length)
    ]

end AIRLean.Prove.ChainEquiv
