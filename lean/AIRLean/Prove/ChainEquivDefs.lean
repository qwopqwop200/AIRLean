import Lean.Data.Json
import AIRLean.Prove.RelSimDefs

namespace AIRLean.Prove.ChainEquiv
open Lean

abbrev BufId := Nat
abbrev BufMem (V : Type) := BufId → Nat → V

structure DispatchStep (V : Type) where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  exec : BufMem V → BufMem V
  isSafe : BufMem V → Bool

structure ChainState (V : Type) where
  mem : BufMem V
  safe : Bool := true

def runStep {V : Type} (st : ChainState V) (d : DispatchStep V) : ChainState V :=
  { mem := d.exec st.mem, safe := st.safe && d.isSafe st.mem }

def runChain {V : Type} : List (DispatchStep V) → ChainState V → ChainState V
  | [], st => st
  | d :: ds, st => runChain ds (runStep st d)

structure StepCert where
  name : String
  readBufs : List BufId
  writeBufs : List BufId
  safetyOk : Bool
  airSha256 : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

structure ChainFusionCert where
  obsOutBufs : List BufId
  scratchBufs : List BufId
  baseSteps : List StepCert
  fusedSteps : List StepCert
  equivVerified : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def disjointBufs (obs scratch : List BufId) : Bool := obs.all (fun b => !scratch.contains b)
def allStepsSafe (steps : List StepCert) : Bool := steps.all (fun s => s.safetyOk)

def checkChainFusionCert (cert : ChainFusionCert) : Bool :=
  !cert.obsOutBufs.isEmpty && !cert.baseSteps.isEmpty && !cert.fusedSteps.isEmpty &&
  disjointBufs cert.obsOutBufs cert.scratchBufs && allStepsSafe cert.baseSteps &&
  allStepsSafe cert.fusedSteps && cert.equivVerified

private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"ChainEquiv: expected non-negative integer, got {n}"
  | other => .error s!"ChainEquiv: expected non-negative integer, got {other.compress}"

private def getNatList (j : Json) (k : String) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok []
  | .ok (.arr a) => a.toList.mapM jsonToNat?
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"

private def natListJson (ns : List Nat) : Json := .arr (ns.map fun (n : Nat) => Json.num n).toArray

def StepCert.toJson (s : StepCert) : Json :=
  Json.mkObj [("name", .str s.name), ("read_bufs", natListJson s.readBufs),
    ("write_bufs", natListJson s.writeBufs), ("safety_ok", .bool s.safetyOk),
    ("air_sha256", .str s.airSha256)]

def StepCert.ofJson? (j : Json) : Except String StepCert := do
  .ok { name := ← j.getObjValAs? String "name", readBufs := ← getNatList j "read_bufs",
        writeBufs := ← getNatList j "write_bufs", safetyOk := ← j.getObjValAs? Bool "safety_ok",
        airSha256 := (j.getObjValAs? String "air_sha256").toOption.getD "" }

private def getStepList (j : Json) (k : String) : Except String (List StepCert) :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.mapM StepCert.ofJson?
  | .ok v => .error s!"ChainEquiv: {k} is not an array: {v.compress}"
  | .error e => .error s!"ChainEquiv: missing {k}: {e}"

def ChainFusionCert.toJson (c : ChainFusionCert) : Json :=
  Json.mkObj [("obs_out_bufs", natListJson c.obsOutBufs), ("scratch_bufs", natListJson c.scratchBufs),
    ("base_steps", .arr (c.baseSteps.map StepCert.toJson).toArray),
    ("fused_steps", .arr (c.fusedSteps.map StepCert.toJson).toArray),
    ("equiv_verified", .bool c.equivVerified)]

def ChainFusionCert.ofJson? (j : Json) : Except String ChainFusionCert := do
  .ok { obsOutBufs := ← getNatList j "obs_out_bufs", scratchBufs := ← getNatList j "scratch_bufs",
        baseSteps := ← getStepList j "base_steps", fusedSteps := ← getStepList j "fused_steps",
        equivVerified := ← j.getObjValAs? Bool "equiv_verified" }

def verifyChainFusionCertJson (j : Json) : Json :=
  match ChainFusionCert.ofJson? j with
  | .error err => Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok cert =>
    let ok := checkChainFusionCert cert
    Json.mkObj [("ok", .bool ok), ("status", .str (if ok then "proved" else "rejected")),
      ("base_steps", .num cert.baseSteps.length), ("fused_steps", .num cert.fusedSteps.length),
      ("obs_out_bufs", .num cert.obsOutBufs.length), ("scratch_bufs_eliminated", .num cert.scratchBufs.length)]

end AIRLean.Prove.ChainEquiv
