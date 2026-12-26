import AIRLean.Fuzz.ValueMove

/-!
# Documented NaN and Inf conventions for `fuzzcheck`

Models ONLY conventions explicitly documented by IEEE 754-2019 or by the target library
(PyTorch / MLX). Undocumented or library-varying edge cases return `unchecked` (`throw ...`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-- Pure special-value decision core (`expected` must match `gpu` under `vmEq`, else `confirmed`). -/
def decideSpecial (f : Option Fmt) (es : List FV) (g : FV) (what : String) : Outcome :=
  decideExact f es g what

/-- **Soundness of `decideSpecial`**: a `confirmed` GPU value disagrees with every accepted
documented special-value outcome in `es`. -/
theorem special_confirmed_ne {f : Option Fmt} {es : List FV} {g : FV} {what : String}
    (hc : (decideSpecial f es g what).verdict = .confirmed) :
    ∀ e ∈ es, vmEq f g e = false :=
  decideExact_confirmed_ne hc

def fvIsNonFinite : FV → Bool | .num _ => false | _ => true
private def isInfSign (neg : Bool) : FV → Bool | .inf b => b == neg | _ => false

/-- Documented NaN propagation for extreme reductions (PyTorch only; MLX undocumented). -/
def extNanProp (lib op : String) : Bool :=
  lib == "torch" && ["max", "min", "cummax", "cummin"].contains op

/-- Documented NaN propagation for elementwise ops (adds `logaddexp` to `nanProp`). -/
def elemNanProp (lib op : String) : Bool :=
  nanProp lib op || op == "logaddexp"

/-! ## Elementwise NaN and ±Inf conventions -/

def kElemSpecial (r : Req) (op : String) : M (Option Outcome) := do
  let fullOp ← r.str "op"; let lib := (fullOp.splitOn ".").headD ""
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  let x ← r.fv "x"
  let yOpt ← if r.has "y" then some <$> r.fv "y" else pure none
  if !(fvIsNonFinite x || (yOpt.map fvIsNonFinite |>.getD false)) then return none
  if isNaN x || (yOpt.map isNaN |>.getD false) then
    unless elemNanProp lib op do throw s!"NaN input: no documented NaN rule for {lib}.{op}"
    return some (← judgeExactAs r dt [.nan] s!"NaN ({lib}.{op} propagates NaN)")
  let checkSub (v : FV) : M Unit := do
    if vmHasSub (some f) [v] then throw "subnormal operand with infinity (flush-dependent)"
  let mulInfNum (infNeg : Bool) (q : Rat) : M (List FV) := do
    checkSub (.num q)
    pure [if q == 0 then .nan else .inf (xor infNeg (decide (q < 0)))]
  let es : List FV ← match op, x, yOpt with
    | "abs", .inf _, _ | "square", .inf _, _ => pure [.inf false]
    | "negative", .inf neg, _ => pure [.inf (!neg)]
    | "reciprocal", .inf _, _ => pure [.num 0]
    | "sqrt", .inf neg, _ | "log", .inf neg, _ => pure [if neg then .nan else .inf false]
    | "rsqrt", .inf neg, _ => pure [if neg then .nan else .num 0]
    | "exp", .inf neg, _ => pure [if neg then .num 0 else .inf false]
    | "expm1", .inf neg, _ => pure [if neg then .num (-1) else .inf false]
    | "add", .inf a, some (.inf b) => pure [if a == b then .inf a else .nan]
    | "add", .inf a, some (.num _) => pure [.inf a]
    | "add", .num _, some (.inf b) => pure [.inf b]
    | "subtract", .inf a, some (.inf b) => pure [if a == b then .nan else .inf a]
    | "subtract", .inf a, some (.num _) => pure [.inf a]
    | "subtract", .num _, some (.inf b) => pure [.inf (!b)]
    | "multiply", .inf a, some (.inf b) => pure [.inf (xor a b)]
    | "multiply", .inf a, some (.num q) | "multiply", .num q, some (.inf a) => mulInfNum a q
    | "divide", .inf _, some (.inf _) => pure [.nan]
    | "divide", .num _, some (.inf _) => pure [.num 0]
    | "divide", .inf a, some (.num q) => do
      checkSub (.num q)
      if q == 0 then throw "inf / 0 (sign of zero not tracked)"
      pure [.inf (xor a (decide (q < 0)))]
    | "logaddexp", .inf false, some _ | "logaddexp", _, some (.inf false) => pure [.inf false]
    | "logaddexp", .inf true, some (.inf true) => pure [.inf true]
    | "logaddexp", .inf true, some (.num q) | "logaddexp", .num q, some (.inf true) =>
      pure (withSubFlush (some f) (.num q))
    | "maximum", a, some b | "minimum", a, some b =>
      let isMax := op == "maximum"
      let pick (u v : FV) : FV :=
        if (toXVN u).le (toXVN v) then (if isMax then v else u) else (if isMax then u else v)
      let e0 := pick a b
      pure (if vmHasSub (some f) [a, b] then [e0, pick (vmFlush (some f) a) (vmFlush (some f) b)] else [e0])
    | _, _, _ => throw s!"special-value rule for {lib}.{op} not modelled"
  return some (← judgeExactAs r dt es s!"the IEEE 754 special-value result of {lib}.{op}")

/-! ## Sum / Mean / Cumsum, Extremes, Logsumexp, Softmax, Dot, Norm -/

def kSumSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  let xs ← r.fvs "x"
  if !xs.any fvIsNonFinite then return none
  if xs.any isNaN then return some (← judgeExactAs r dt [.nan] "NaN (NaN in sum/mean/cumsum)")
  let hasPInf := xs.any (isInfSign false); let hasNInf := xs.any (isInfSign true)
  if hasPInf && hasNInf then
    return some (← judgeExactAs r dt [.nan] "NaN (+inf and -inf in sum/mean/cumsum)")
  let finAbs := xs.foldl (fun a v => match v with | .num q => a + ab q | _ => a) (0 : Rat)
  if f.mx ≤ (1 + ((xs.size : Rat) - 1) * f.u) * finAbs then
    throw "finite terms in sum with infinity may overflow to the opposite sign"
  return some (← judgeExactAs r dt [.inf (!hasPInf)]
    s!"{if hasPInf then "+inf" else "-inf"} (single-sign infinity in sum)")

def kExtSpecial (r : Req) : M (Option Outcome) := do
  let fullOp ← r.str "op"; let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  if !xs.any isNaN then return none
  let (lib, name) := match fullOp.splitOn "." with | [l, n] => (l, n) | _ => ("", fullOp)
  unless extNanProp lib name do throw s!"NaN input: no documented NaN rule for {lib}.{name}"
  return some (← judgeExactAs r dt [.nan] s!"NaN ({lib}.{name} propagates NaN)")

def kLseSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  if xs.isEmpty then throw "empty row"
  if xs.any isNaN then return some (← judgeExactAs r dt [.nan] "NaN (NaN in logsumexp)")
  if xs.any (isInfSign false) then return some (← judgeExactAs r dt [.inf false] "+inf (+inf in logsumexp)")
  if xs.all (isInfSign true) then return some (← judgeExactAs r dt [.inf true] "-inf (all -inf in logsumexp)")
  return none

def kSoftmaxSpecial (r : Req) (isLog : Bool) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"; let j ← r.nat "j"
  if j ≥ xs.size then throw "position out of range"
  if xs.any isNaN then
    return some (← judgeExactAs r dt [.nan] s!"NaN (NaN in {if isLog then "log_softmax" else "softmax"})")
  if xs.any (isInfSign false) then throw "+inf in softmax/log_softmax (convention not modelled)"
  if xs.all (isInfSign true) then throw "all -inf in softmax/log_softmax (convention varies across kernels)"
  match xs[j]! with
  | .inf true =>
    return some (← judgeExactAs r dt [if isLog then .inf true else .num 0]
      (if isLog then "-inf (log_softmax of -inf with finite max)" else "0 (softmax of -inf with finite max)"))
  | _ => return none

def kDotSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  if (← r.str "op").endsWith ".addmm" then
    if !r.has "alpha" then return none
    match ← r.fv "alpha" with
    | .num al => if al == 0 || (f.ftz && f.sub al) then return none
    | _ => return none
  if (← r.fvs "a").any isNaN || (← r.fvs "b").any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN input in dot product)")
  return none

def kNormSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  if (← r.fvs "x").any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN input in normalization)")
  return none

end AIRLean.Fuzz
