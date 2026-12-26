import AIRLean.Sem.Float

/-!
# Runtime NaN/Inf birth-cause rules (`Nan/BirthDefs`)

Executable definitions for `AIRLean.Nan.birth` and `AIRLean.Nan.birthExt`, decoupled from
`AIRLean.Nan.Ieee` and `AIRLean.Sem.FloatProof`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

inductive Cls where
  | nan | inf | zero | fin
  deriving DecidableEq, Repr

structure Lane where
  cls : Cls
  neg : Bool
  tiny : Bool
  deriving DecidableEq, Repr

open AIRLean.Sem.Float in
def lane (k : Option FKind) (b : UInt64) : Lane :=
  let flush := k == some .float || k == some .bfloat
  if isNaN .double b then ⟨.nan, false, false⟩
  else if isInf .double b then ⟨.inf, neg .double b, false⟩
  else if isZero .double b then ⟨.zero, neg .double b, false⟩
  else ⟨.fin, neg .double b, flush && (b &&& absMask .double) < 0x3810000000000000⟩

inductive BOp where
  | fadd | fsub | fmul | fdiv | frem | fptrunc | itofp | sqrt | fma | other
  deriving DecidableEq, Repr

def base (callee : String) : String :=
  match callee.splitOn "." with
  | p :: b :: _ :: _ => if p == "air" || p == "llvm" then AIRLean.Sem.Float.stripPrec b else ""
  | _ => ""

def bop (op callee : String) : BOp :=
  match op with
  | "fadd" => .fadd | "fsub" => .fsub | "fmul" => .fmul | "fdiv" => .fdiv | "frem" => .frem
  | "fptrunc" => .fptrunc | "sitofp" | "uitofp" => .itofp
  | "call" =>
    let b := base callee
    if b == "sqrt" then .sqrt else if b == "fma" || b == "fmuladd" then .fma else .other
  | _ => .other

def Lane.z (l : Lane) : Bool := l.cls == .zero || (l.cls == .fin && l.tiny)

def birth (o : BOp) (os : List Lane) (r : Cls) : Option String :=
  match o, os, r with
  | .fadd, [_, _], .nan | .fsub, [_, _], .nan | .fmul, [_, _], .nan => none
  | .fdiv, [a, b], .nan => if a.z && b.z then some "0/0" else none
  | .fdiv, [_, b], .inf => some (if b.z then "division by zero" else "overflow")
  | .frem, [_, b], .nan => if b.z then some "remainder by zero" else none
  | .fptrunc, [_], .nan | .itofp, [_], .nan | .fma, [_, _, _], .nan => none
  | .sqrt, [a], .nan => if a.cls == .fin && a.neg then some "square root of a negative" else none
  | .fadd, [_, _], .inf | .fsub, [_, _], .inf | .fmul, [_, _], .inf | .frem, [_, _], .inf
  | .fptrunc, [_], .inf | .itofp, [_], .inf | .fma, [_, _, _], .inf | .sqrt, [_], .inf =>
    some "overflow"
  | _, _, _ => some ""

def Lane.ftzZero (l : Lane) : Bool := l.cls == .fin && l.tiny

inductive ExtBOp where
  | core (o : BOp) | fdivFast | divide | rsqrt | convert (fromInt : Bool)
  | logOp | expOp | domainOp
  deriving DecidableEq, Repr

def convertKind (callee : String) : Option Bool :=
  match callee.splitOn "." with
  | "air" :: "convert" :: "f" :: _ :: srcKind :: _ =>
    if srcKind == "s" || srcKind == "u" then some true
    else if srcKind == "f" then some false else none
  | _ => none

def bopExt (op callee : String) (fast : Bool := false) (ftzTag : Bool := false) : ExtBOp :=
  if op == "fdiv" && fast then .fdivFast
  else if op == "call" then
    match convertKind callee with
    | some fromInt => .convert fromInt
    | none =>
      let b := base callee
      if b == "divide" then
        if fast || callee.startsWith "air.fast_" then .fdivFast else .divide
      else if b == "rsqrt" then .rsqrt
      else if ["log2", "log10"].contains b || (ftzTag && b == "log") then .logOp
      else if ["exp2", "exp10", "sinh", "cosh"].contains b || (ftzTag && b == "exp") then .expOp
      else if ["pow", "powr", "asin", "acos", "acosh", "atanh"].contains b then .domainOp
      else .core (bop op callee)
  else .core (bop op callee)

abbrev ftzCause (msg : String) (ftz : Bool) : String :=
  if ftz then msg ++ " (FTZ)" else msg

abbrev divCause (a b : Lane) (r : Cls) (fast : Bool) : Option String :=
  match r with
  | .nan =>
    if a.z && b.z then some (ftzCause "0/0" (a.ftzZero || b.ftzZero))
    else if fast && a.z then some "fast-math reciprocal overflow"
    else none
  | .inf =>
    some (if b.z then ftzCause "division by zero" b.ftzZero
          else if fast then "overflow (fast-math)" else "overflow")
  | _ => some ""

def birthExt (o : ExtBOp) (os : List Lane) (r : Cls) (ftzTag : Bool := false) : Option String :=
  match o, os, r with
  | .core bo, os, r =>
    if !ftzTag then birth bo os r
    else match bo, os, r with
      | .fdiv, [a, b], .nan => divCause a b .nan false
      | .fdiv, [a, b], .inf => divCause a b .inf false
      | .frem, [_, b], .nan => if b.z then some (ftzCause "remainder by zero" b.ftzZero) else none
      | _, _, _ => birth bo os r
  | .fdivFast, [a, b], r => divCause a b r true
  | .divide, [a, b], r => divCause a b r false
  | .rsqrt, [a], .nan => if a.cls == .fin && a.neg then some "rsqrt of a negative" else none
  | .rsqrt, [a], .inf => some (if a.z then ftzCause "division by zero" a.ftzZero else "overflow")
  | .convert _, [_], .nan => none
  | .convert _, [_], .inf => some "overflow"
  | .logOp, [a], .nan => if a.cls == .fin && a.neg then some "log of a negative" else none
  | .logOp, [a], .inf => some (if a.z then ftzCause "log of zero" a.ftzZero else "overflow")
  | .expOp, [_], .inf => some "overflow"
  | .domainOp, _, .nan => some "domain error"
  | .domainOp, _, .inf => some "overflow"
  | _, _, _ => some ""

end AIRLean.Nan
