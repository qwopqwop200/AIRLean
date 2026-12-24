import AIRLean.Sem.Float

/-!
# Runtime NaN/Inf birth-cause rules (`Nan/BirthDefs`)

Executable definitions for `AIRLean.Nan.birth` and `AIRLean.Nan.birthExt`, decoupled from
`AIRLean.Nan.Ieee` and `AIRLean.Sem.FloatProof` so `Cmd.NanCheck` does not pull the float
proof stack into `airlean-bin`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

/-- The class of an observed value. -/
inductive Cls where
  | nan | inf | zero | fin
  deriving DecidableEq, Repr

/-- One lane of an interpreter value: its class, its sign, and whether the format flushes it to
zero (nonzero and below binary32's smallest normal, in binary32 or bfloat16). -/
structure Lane where
  cls : Cls
  neg : Bool
  tiny : Bool
  deriving DecidableEq, Repr

open AIRLean.Sem.Float in
/-- The lane of binary64 bits `b` for an instruction of format `k` (`none`: not a float format). -/
def lane (k : Option FKind) (b : UInt64) : Lane :=
  let flush := k == some .float || k == some .bfloat
  if isNaN .double b then ⟨.nan, false, false⟩
  else if isInf .double b then ⟨.inf, neg .double b, false⟩
  else if isZero .double b then ⟨.zero, neg .double b, false⟩
  else ⟨.fin, neg .double b, flush && (b &&& absMask .double) < 0x3810000000000000⟩

/-- The instructions whose NaN/Inf results the IEEE facts explain. -/
inductive BOp where
  | fadd | fsub | fmul | fdiv | frem | fptrunc | itofp | sqrt | fma | other
  deriving DecidableEq, Repr

/-- `llvm.fma.f32`, `air.fast_sqrt.f32` -> `fma`, `sqrt`: the operation of an LLVM or AIR
intrinsic name (`nan_search_reference._base`). -/
def base (callee : String) : String :=
  match callee.splitOn "." with
  | p :: b :: _ :: _ =>
    if p == "air" || p == "llvm" then
      if b.startsWith "fast_" then (b.drop 5).toString
      else if b.startsWith "precise_" then (b.drop 8).toString else b
    else ""
  | _ => ""

def bop (op callee : String) : BOp :=
  match op with
  | "fadd" => .fadd | "fsub" => .fsub | "fmul" => .fmul | "fdiv" => .fdiv | "frem" => .frem
  | "fptrunc" => .fptrunc | "sitofp" => .itofp | "uitofp" => .itofp
  | "call" =>
    let b := base callee
    if b == "sqrt" then .sqrt else if b == "fma" || b == "fmuladd" then .fma else .other
  | _ => .other

/-- Zero after the format's flush. -/
def Lane.z (l : Lane) : Bool := l.cls == .zero || (l.cls == .fin && l.tiny)

/-- The cause of a result lane of class `r` (NaN or Inf) from finite operand lanes `os`:
`some ""` when the IEEE facts say nothing (another intrinsic, another shape), `none` when no
IEEE execution of the operation on such operands gives such a result. -/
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

/-- Nonzero finite operand that FTZ flushes to zero in binary32 / bfloat16. -/
def Lane.ftzZero (l : Lane) : Bool := l.cls == .fin && l.tiny

/-- Extended operation classification covering fast-math division, `air.divide`, `air.rsqrt`,
`air.convert`, and transcendental intrinsics while preserving `BOp` / `birth` theorems verbatim. -/
inductive ExtBOp where
  | core (o : BOp)
  | fdivFast
  | divide
  | rsqrt
  | convert (fromInt : Bool)
  | logOp
  | expOp
  | domainOp
  deriving DecidableEq, Repr

/-- True when `callee` is an `air.convert.f.*` conversion (and whether its source is integer). -/
def convertKind (callee : String) : Option Bool :=
  match callee.splitOn "." with
  | "air" :: "convert" :: "f" :: _ :: srcKind :: _ =>
    if srcKind == "s" || srcKind == "u" then some true
    else if srcKind == "f" then some false
    else none
  | _ => none

/-- Classify an instruction + callee + fast-math flag for extended birth-cause attribution.
When `ftzTag` is false (legacy requests), `air.log`/`air.exp` remain `.core .other` to preserve
frozen `nan_expected.json` answers; `fdiv fast`, `divide`, `rsqrt`, `convert`, and other
transcendentals are always classified. -/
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
      else if b == "log2" || b == "log10" || (ftzTag && b == "log") then .logOp
      else if b == "exp2" || b == "exp10" || b == "sinh" || b == "cosh" ||
          (ftzTag && b == "exp") then .expOp
      else if b == "pow" || b == "powr" || b == "asin" || b == "acos" ||
          b == "acosh" || b == "atanh" then .domainOp
      else .core (bop op callee)
  else .core (bop op callee)

/-- Extended birth cause with explicit FTZ and fast-math attribution. When `o = .core bo` and
`ftzTag = false`, this is identically `birth bo os r`. -/
def birthExt (o : ExtBOp) (os : List Lane) (r : Cls) (ftzTag : Bool := false) : Option String :=
  match o, os, r with
  | .core bo, os, r =>
    if !ftzTag then birth bo os r
    else match bo, os, r with
      | .fdiv, [a, b], .nan =>
        if a.z && b.z then some (if a.ftzZero || b.ftzZero then "0/0 (FTZ)" else "0/0") else none
      | .fdiv, [_, b], .inf =>
        some (if b.z then (if b.ftzZero then "division by zero (FTZ)" else "division by zero") else "overflow")
      | .frem, [_, b], .nan =>
        if b.z then some (if b.ftzZero then "remainder by zero (FTZ)" else "remainder by zero") else none
      | _, _, _ => birth bo os r
  | .fdivFast, [a, b], .nan =>
    if a.z && b.z then some (if a.ftzZero || b.ftzZero then "0/0 (FTZ)" else "0/0")
    else if a.z then some "fast-math reciprocal overflow"
    else none
  | .fdivFast, [_, b], .inf =>
    some (if b.z then (if b.ftzZero then "division by zero (FTZ)" else "division by zero")
          else "overflow (fast-math)")
  | .divide, [a, b], .nan =>
    if a.z && b.z then some (if a.ftzZero || b.ftzZero then "0/0 (FTZ)" else "0/0") else none
  | .divide, [_, b], .inf =>
    some (if b.z then (if b.ftzZero then "division by zero (FTZ)" else "division by zero") else "overflow")
  | .rsqrt, [a], .nan =>
    if a.cls == .fin && a.neg then some "rsqrt of a negative" else none
  | .rsqrt, [a], .inf =>
    some (if a.z then (if a.ftzZero then "division by zero (FTZ)" else "division by zero") else "overflow")
  | .convert _, [_], .nan => none
  | .convert _, [_], .inf => some "overflow"
  | .logOp, [a], .nan =>
    if a.cls == .fin && a.neg then some "log of a negative" else none
  | .logOp, [a], .inf =>
    some (if a.z then (if a.ftzZero then "log of zero (FTZ)" else "log of zero") else "overflow")
  | .expOp, [_], .inf => some "overflow"
  | .domainOp, _, .nan => some "domain error"
  | .domainOp, _, .inf => some "overflow"
  | _, _, _ => some ""

end AIRLean.Nan
