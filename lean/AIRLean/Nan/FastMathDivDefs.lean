import AIRLean.IR.Syntax
import AIRLean.Nan.BirthDefs
import AIRLean.Fuzz.Check

/-!
# Executable definitions for Fast-Math vs Safe/IEEE Divergence (`FastMathDivDefs`)

Decouples `ReplayLane`, `DivKind`, `FastMathTier`, `FastMathObs`, `classifyFastMathDiv`,
and `decideFastMathDiv` from `Nan.Birth` (which pulls `Sem.FloatProof`).
-/

namespace AIRLean.Nan.FastMathDiv

open AIRLean.IR (FKind)
open AIRLean.Nan (Cls)
open AIRLean.Fuzz (pow2 flog2)

def precBits : FKind → Nat
  | .half => 11
  | .bfloat => 8
  | .float => 24
  | .double => 53

def eminExp : FKind → Int
  | .half => -14
  | .bfloat => -126
  | .float => -126
  | .double => -1022

def ulpSpacing (fk : FKind) (x : Rat) : Rat :=
  let e : Int := if pow2 (eminExp fk) ≤ x.abs then flog2 x.abs else eminExp fk
  pow2 (e - (precBits fk : Int) + 1)

structure ReplayLane where
  cls : Cls := .zero
  neg : Bool := false
  val : Option Rat := none
  deriving DecidableEq, Repr

instance : Inhabited ReplayLane := ⟨{}⟩

def clsIsFinite : Cls → Bool
  | .fin | .zero => true
  | .nan | .inf => false

inductive DivKind where
  | none
  | finiteVsNan
  | finiteVsInf
  | nanVsInf
  | signFlip
  | ulpGapExceeded
  deriving DecidableEq, Repr, Inhabited

inductive FastMathTier where
  | clean
  | suspect
  | definite
  deriving DecidableEq, Repr, Inhabited

structure FastMathObs where
  format : FKind
  inputsFinite : Bool
  taintFree : Bool
  safeDeterministic : Bool
  fastDeterministic : Bool
  safeReps : Nat
  fastReps : Nat
  safeLane : ReplayLane
  fastLane : ReplayLane
  maxUlp : Nat
  deriving DecidableEq, Repr, Inhabited

def classifyFastMathDiv (obs : FastMathObs) : DivKind :=
  let s := obs.safeLane
  let f := obs.fastLane
  if s == f then
    .none
  else if (s.cls == .nan && clsIsFinite f.cls) || (f.cls == .nan && clsIsFinite s.cls) then
    .finiteVsNan
  else if (s.cls == .inf && clsIsFinite f.cls) || (f.cls == .inf && clsIsFinite s.cls) then
    .finiteVsInf
  else if (s.cls == .nan && f.cls == .inf) || (f.cls == .nan && s.cls == .inf) then
    .nanVsInf
  else if (s.cls == .inf && f.cls == .inf && s.neg != f.neg) ||
          (s.cls == .fin && f.cls == .fin && s.neg != f.neg) then
    .signFlip
  else if clsIsFinite s.cls && clsIsFinite f.cls then
    match s.val, f.val with
    | some sv, some fv =>
      let tol := (obs.maxUlp : Rat) * ulpSpacing obs.format sv
      if decide (tol < (fv - sv).abs) then .ulpGapExceeded else .none
    | _, _ => .none
  else
    .none

def guardsHold (obs : FastMathObs) : Bool :=
  obs.inputsFinite &&
  obs.taintFree &&
  obs.safeDeterministic &&
  obs.fastDeterministic &&
  decide (2 ≤ obs.safeReps) &&
  decide (2 ≤ obs.fastReps)

def decideFastMathDiv (obs : FastMathObs) : FastMathTier × DivKind :=
  let kind := classifyFastMathDiv obs
  if kind == .none then
    (.clean, .none)
  else if guardsHold obs then
    (.definite, kind)
  else
    (.suspect, kind)

end AIRLean.Nan.FastMathDiv
