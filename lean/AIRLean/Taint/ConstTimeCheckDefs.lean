import Lean.Data.Json

/-!
# Executable definitions for Constant-Time Checker (`ConstTimeCheckDefs`)

Decouples `CtFindingTier`, `CtKind`, `CtStaticLead`, `CtRunObs`, `CtTwoRunWitness`,
`checkPublicAgreeB`, `checkBranchLeakWitnessB`, `checkAddrLeakWitnessB`,
`SelectRegressionWitness`, `checkSelectRegressionB`, `classifyCtFinding`, and JSON serializers
from `AIRLean.Taint.TaintNI` proofs.
-/

namespace AIRLean.Taint.ConstTimeCheck

open Lean (Json)

inductive CtFindingTier where
  | suspect
  | definite
  deriving Repr, DecidableEq, Inhabited

inductive CtKind where
  | ctBranchLeak
  | ctAddrLeak
  | ctSelectRegression
  deriving Repr, DecidableEq, Inhabited

structure CtStaticLead where
  kernel     : String := ""
  line       : Nat := 0
  kind       : CtKind
  taintedReg : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure CtRunObs where
  branchTrace : List (Nat × Bool) := []
  addrTrace   : List (Nat × Nat × Int) := []
  deriving Repr, DecidableEq, Inhabited

structure CtTwoRunWitness where
  kernel     : String := ""
  secretBufs : List Nat
  regs1      : List (Nat × Int) := []
  regs2      : List (Nat × Int) := []
  mem1       : List (Nat × Int × Int) := []
  mem2       : List (Nat × Int × Int) := []
  obs1       : CtRunObs
  obs2       : CtRunObs
  deriving Repr, DecidableEq, Inhabited

def lookupReg (rs : List (Nat × Int)) (r : Nat) : Int :=
  match rs.find? (fun p => p.1 == r) with
  | some (_, v) => v
  | none => 0

def lookupMem (ms : List (Nat × Int × Int)) (b : Nat) (o : Int) : Int :=
  match ms.find? (fun p => p.1 == b && p.2.1 == o) with
  | some (_, _, v) => v
  | none => 0

def publicMemEntries (secretBufs : List Nat) (ms : List (Nat × Int × Int)) :
    List (Nat × Int × Int) :=
  ms.filter fun p => !secretBufs.contains p.1

def checkPublicAgreeB (w : CtTwoRunWitness) : Bool :=
  (w.regs1 == w.regs2) &&
  (publicMemEntries w.secretBufs w.mem1 == publicMemEntries w.secretBufs w.mem2)

def findBranchDiv : List (Nat × Bool) → List (Nat × Bool) → Option (Nat × Bool × Bool)
  | (pc1, t1) :: r1, (pc2, t2) :: r2 =>
    if pc1 == pc2 && t1 != t2 then some (pc1, t1, t2)
    else findBranchDiv r1 r2
  | _, _ => none

def findAddrDiv :
    List (Nat × Nat × Int) → List (Nat × Nat × Int) → Option (Nat × Nat × Int × Nat × Int)
  | (pc1, al1, o1) :: r1, (pc2, al2, o2) :: r2 =>
    if pc1 == pc2 && (al1 != al2 || o1 != o2) then some (pc1, al1, o1, al2, o2)
    else findAddrDiv r1 r2
  | _, _ => none

def checkBranchLeakWitnessB (w : CtTwoRunWitness) : Option (Nat × Bool × Bool) :=
  if checkPublicAgreeB w then findBranchDiv w.obs1.branchTrace w.obs2.branchTrace
  else none

def checkAddrLeakWitnessB (w : CtTwoRunWitness) : Option (Nat × Nat × Int × Nat × Int) :=
  if checkPublicAgreeB w then findAddrDiv w.obs1.addrTrace w.obs2.addrTrace
  else none

structure SelectRegressionWitness where
  sourceHasSelect      : Bool
  airHasCondBrOnSecret : Bool
  pc                   : Nat
  twoRun               : CtTwoRunWitness
  deriving Repr, DecidableEq, Inhabited

def checkSelectRegressionB (w : SelectRegressionWitness) : Bool :=
  w.sourceHasSelect &&
  w.airHasCondBrOnSecret &&
  (checkBranchLeakWitnessB w.twoRun).isSome

def classifyCtFinding (staticLead : Option CtStaticLead) (wit : Option CtTwoRunWitness) :
    Option (CtFindingTier × CtKind) :=
  match wit with
  | some w =>
    if (checkBranchLeakWitnessB w).isSome then some (.definite, .ctBranchLeak)
    else if (checkAddrLeakWitnessB w).isSome then some (.definite, .ctAddrLeak)
    else
      match staticLead with
      | some lead => some (.suspect, lead.kind)
      | none => none
  | none =>
    match staticLead with
    | some lead => some (.suspect, lead.kind)
    | none => none

def CtFindingTier.toString : CtFindingTier → String
  | .suspect  => "suspect"
  | .definite => "definite"

def CtKind.toString : CtKind → String
  | .ctBranchLeak       => "ct-branch-leak"
  | .ctAddrLeak         => "ct-addr-leak"
  | .ctSelectRegression => "ct-select-regression"

def CtTwoRunWitness.toJson (w : CtTwoRunWitness) : Json :=
  Json.mkObj [
    ("kernel", Json.str w.kernel),
    ("secret_bufs", Json.arr (w.secretBufs.toArray.map fun (x : Nat) => Json.num x)),
    ("public_agree", Json.bool (checkPublicAgreeB w)),
    ("branch_leak", Json.bool (checkBranchLeakWitnessB w).isSome),
    ("addr_leak", Json.bool (checkAddrLeakWitnessB w).isSome)
  ]

end AIRLean.Taint.ConstTimeCheck
