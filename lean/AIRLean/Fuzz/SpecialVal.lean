import AIRLean.Fuzz.ValueMove

/-!
# Documented NaN and Inf conventions for `fuzzcheck`

Models ONLY conventions that are explicitly documented by IEEE 754-2019 or by the target library
(PyTorch / MLX). Undocumented or library-varying edge cases — such as `mlx.max`/`mlx.min`/
`mlx.maximum`/`mlx.minimum` on NaN, `argmax`/`argmin` on NaN, `max_pool` on NaN, `softmax` on
`+inf` or all-`-inf`, subnormal ×/÷ `±inf` on flushing formats, and `±inf` in dot products or
norms — return `unchecked` (`throw ...`) so cross-library differences are not confirmed.

With these rules in `fuzzcheck`, `--oracle special` graduates out of preview (`Guards.previewTable`).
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

def fvIsInf : FV → Bool
  | .inf _ => true
  | _ => false

def fvIsNonFinite : FV → Bool
  | .num _ => false
  | _ => true

/-- Documented NaN propagation for extreme reductions:
PyTorch explicitly documents NaN propagation for `max`, `min`, `cummax`, `cummin`;
MLX does NOT document NaN propagation for its max/min reductions (returns `false` -> `unchecked`). -/
def extNanProp (lib op : String) : Bool :=
  lib == "torch" && ["max", "min", "cummax", "cummin"].contains op

/-- Documented NaN propagation for elementwise ops (adds `logaddexp` to `nanProp`). -/
def elemNanProp (lib op : String) : Bool :=
  nanProp lib op || op == "logaddexp"

/-! ## Elementwise NaN and ±Inf conventions -/

/-- Exact IEEE 754-2019 §6.1/§6.2/§7.2 special-value result for elementwise ops when at least one
input is NaN or ±Inf. Returns `none` if all inputs are finite (caller falls through to the finite
numeric model). Throws (yielding `unchecked`) whenever the convention is undocumented or depends
on subnormal flushing. -/
def kElemSpecial (r : Req) (op : String) : M (Option Outcome) := do
  let fullOp ← r.str "op"
  let lib := (fullOp.splitOn ".").headD ""
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  let x ← r.fv "x"
  let yOpt ← if r.has "y" then some <$> r.fv "y" else pure none
  let hasSpecial := fvIsNonFinite x || (yOpt.map fvIsNonFinite |>.getD false)
  if !hasSpecial then return none
  -- 1. NaN inputs
  if isNaN x || (yOpt.map isNaN |>.getD false) then
    unless elemNanProp lib op do
      throw s!"NaN input: no documented NaN rule for {lib}.{op}"
    return some (← judgeExactAs r dt [.nan] s!"NaN ({lib}.{op} propagates NaN)")
  -- 2. ±Inf inputs (no NaN)
  let checkSub (v : FV) : M Unit := do
    if vmHasSub (some f) [v] then throw "subnormal operand with infinity (flush-dependent)"
  let es : List FV ← match op, x, yOpt with
    | "abs", .inf _, _ => pure [.inf false]
    | "negative", .inf neg, _ => pure [.inf (!neg)]
    | "square", .inf _, _ => pure [.inf false]
    | "reciprocal", .inf _, _ => pure [.num 0]
    | "sqrt", .inf false, _ => pure [.inf false]
    | "sqrt", .inf true, _ => pure [.nan]
    | "rsqrt", .inf false, _ => pure [.num 0]
    | "rsqrt", .inf true, _ => pure [.nan]
    | "exp", .inf false, _ => pure [.inf false]
    | "exp", .inf true, _ => pure [.num 0]
    | "expm1", .inf false, _ => pure [.inf false]
    | "expm1", .inf true, _ => pure [.num (-1)]
    | "log", .inf false, _ => pure [.inf false]
    | "log", .inf true, _ => pure [.nan]
    | "add", .inf a, some (.inf b) => pure [if a == b then .inf a else .nan]
    | "add", .inf a, some (.num _) => pure [.inf a]
    | "add", .num _, some (.inf b) => pure [.inf b]
    | "subtract", .inf a, some (.inf b) => pure [if a == b then .nan else .inf a]
    | "subtract", .inf a, some (.num _) => pure [.inf a]
    | "subtract", .num _, some (.inf b) => pure [.inf (!b)]
    | "multiply", .inf a, some (.inf b) => pure [.inf (xor a b)]
    | "multiply", .inf a, some (.num q) => do
      checkSub (.num q)
      pure [if q == 0 then .nan else .inf (xor a (decide (q < 0)))]
    | "multiply", .num q, some (.inf b) => do
      checkSub (.num q)
      pure [if q == 0 then .nan else .inf (xor (decide (q < 0)) b)]
    | "divide", .inf _, some (.inf _) => pure [.nan]
    | "divide", .num _, some (.inf _) => pure [.num 0]
    | "divide", .inf a, some (.num q) => do
      checkSub (.num q)
      if q == 0 then throw "inf / 0 (sign of zero not tracked)"
      pure [.inf (xor a (decide (q < 0)))]
    | "logaddexp", .inf false, some _ => pure [.inf false]
    | "logaddexp", _, some (.inf false) => pure [.inf false]
    | "logaddexp", .inf true, some (.inf true) => pure [.inf true]
    | "logaddexp", .inf true, some (.num q) =>
      pure (if vmHasSub (some f) [.num q] then [.num q, vmFlush (some f) (.num q)] else [.num q])
    | "logaddexp", .num q, some (.inf true) =>
      pure (if vmHasSub (some f) [.num q] then [.num q, vmFlush (some f) (.num q)] else [.num q])
    | "maximum", a, some b =>
      let pick (u v : FV) : FV := if (toXVN u).le (toXVN v) then v else u
      let e0 := pick a b
      pure (if vmHasSub (some f) [a, b] then [e0, pick (vmFlush (some f) a) (vmFlush (some f) b)] else [e0])
    | "minimum", a, some b =>
      let pick (u v : FV) : FV := if (toXVN u).le (toXVN v) then u else v
      let e0 := pick a b
      pure (if vmHasSub (some f) [a, b] then [e0, pick (vmFlush (some f) a) (vmFlush (some f) b)] else [e0])
    | _, _, _ => throw s!"special-value rule for {lib}.{op} not modelled"
  return some (← judgeExactAs r dt es s!"the IEEE 754 special-value result of {lib}.{op}")

/-! ## Sum / Mean / Cumsum with NaN or ±Inf -/

/-- Exact special-value check for float `sum`, `mean`, `cumsum`:
* any NaN -> NaN;
* both `+inf` and `-inf` -> NaN;
* single-sign `±inf` with finite partial sums bounded strictly below `f.mx` -> `±inf`.
Returns `none` when all elements are finite. -/
def kSumSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  let xs ← r.fvs "x"
  if !xs.any fvIsNonFinite then return none
  if xs.any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN in sum/mean/cumsum)")
  let hasPInf := xs.any fun | .inf false => true | _ => false
  let hasNInf := xs.any fun | .inf true => true | _ => false
  if hasPInf && hasNInf then
    return some (← judgeExactAs r dt [.nan] "NaN (+inf and -inf in sum/mean/cumsum)")
  let finAbs := xs.foldl (fun a v => match v with | .num q => a + ab q | _ => a) (0 : Rat)
  let n : Rat := xs.size
  if f.mx ≤ (1 + (n - 1) * f.u) * finAbs then
    throw "finite terms in sum with infinity may overflow to the opposite sign"
  let exp : FV := if hasPInf then .inf false else .inf true
  return some (← judgeExactAs r dt [exp] s!"{if hasPInf then "+inf" else "-inf"} (single-sign infinity in sum)")

/-! ## Extreme reductions (`max`, `min`, `cummax`, `cummin`) with NaN -/

/-- NaN rule for `max`, `min`, `cummax`, `cummin`:
PyTorch documents NaN propagation (`confirmed` if GPU is not NaN); MLX documents no NaN rule
for max/min reductions (`unchecked`). Returns `none` when no NaN is present. -/
def kExtSpecial (r : Req) : M (Option Outcome) := do
  let fullOp ← r.str "op"
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  if !xs.any isNaN then return none
  let (lib, name) := match fullOp.splitOn "." with
    | [l, n] => (l, n)
    | _ => ("", fullOp)
  unless extNanProp lib name do
    throw s!"NaN input: no documented NaN rule for {lib}.{name}"
  return some (← judgeExactAs r dt [.nan] s!"NaN ({lib}.{name} propagates NaN)")

/-! ## Logsumexp and Softmax / Log-softmax with NaN or ±Inf -/

/-- Special-value check for `logsumexp`:
* any NaN -> NaN;
* any `+inf` (no NaN) -> `+inf`;
* all `-inf` -> `-inf`.
Returns `none` when the row has at least one finite value and no NaN/`+inf`. -/
def kLseSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  if xs.isEmpty then throw "empty row"
  if xs.any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN in logsumexp)")
  if xs.any fun | .inf false => true | _ => false then
    return some (← judgeExactAs r dt [.inf false] "+inf (+inf in logsumexp)")
  if xs.all fun | .inf true => true | _ => false then
    return some (← judgeExactAs r dt [.inf true] "-inf (all -inf in logsumexp)")
  return none

/-- Special-value check for `softmax` and `log_softmax`:
* any NaN in row -> NaN;
* `+inf` or all-`-inf` -> `unchecked` (conventions vary across kernels);
* target element `x[j] = -inf` with at least one finite entry in the row -> `0` (`softmax`) or
  `-inf` (`log_softmax`).
Returns `none` when `x[j]` is finite and no NaN/`+inf` is present. -/
def kSoftmaxSpecial (r : Req) (isLog : Bool) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  let j := (← r.int "j").toNat
  if j ≥ xs.size then throw "position out of range"
  if xs.any isNaN then
    return some (← judgeExactAs r dt [.nan] s!"NaN (NaN in {if isLog then "log_softmax" else "softmax"})")
  if xs.any fun | .inf false => true | _ => false then
    throw "+inf in softmax/log_softmax (convention not modelled)"
  if xs.all fun | .inf true => true | _ => false then
    throw "all -inf in softmax/log_softmax (convention varies across kernels)"
  match xs[j]! with
  | .inf true =>
    let exp : FV := if isLog then .inf true else .num 0
    return some (← judgeExactAs r dt [exp]
      (if isLog then "-inf (log_softmax of -inf with finite max)" else "0 (softmax of -inf with finite max)"))
  | _ => return none

/-! ## Dot products and Norms with NaN -/

/-- Any NaN in `a` or `b` of a dot product propagates to NaN (IEEE 754). `±inf` stays `unchecked`.
For `addmm`, BLAS GEMM with `alpha = 0` (or FTZ-flushed subnormal `alpha`) may skip `A * B`,
so missing, non-finite, zero, or FTZ-subnormal `alpha` falls through to `unchecked`. -/
def kDotSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some f := fmtOf dt | return none
  let op ← r.str "op"
  if op.endsWith ".addmm" then
    if !r.has "alpha" then return none
    match ← r.fv "alpha" with
    | .num al =>
      if al == 0 || (f.ftz && f.sub al) then return none
    | _ => return none
  let a ← r.fvs "a"
  let b ← r.fvs "b"
  if a.any isNaN || b.any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN input in dot product)")
  return none

/-- Any NaN in the row `x` of `rms_norm`, `layer_norm`, or `group_norm` propagates to NaN. -/
def kNormSpecial (r : Req) : M (Option Outcome) := do
  let dt ← r.str "dt"
  let some _ := fmtOf dt | return none
  let xs ← r.fvs "x"
  if xs.any isNaN then
    return some (← judgeExactAs r dt [.nan] "NaN (NaN input in normalization)")
  return none

end AIRLean.Fuzz
