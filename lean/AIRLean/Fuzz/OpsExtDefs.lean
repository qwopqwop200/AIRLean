import AIRLean.Fuzz.Special
import AIRLean.Fuzz.SpecialVal
import AIRLean.Bounds.Fuzz
import AIRLean.Bounds.ErrorBoundsDefs

/-!
# Runtime definitions for extended op coverage in `fuzzcheck` (`Fuzz/OpsExtDefs`)

Executable interval enclosures, exact unary/binary/ternary/promotion/reduction/complex/DAG
evaluators, and top-level `checkExt` dispatcher decoupled from the soundness theorems in
`AIRLean.Fuzz.OpsExt`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Interval arithmetic helpers -/

def Iv.sub (I J : Iv) : Iv := I.plus J.neg

/-- Reciprocal of a strictly positive or strictly negative interval. -/
def ivInv (I : Iv) : Option Iv :=
  if 0 < I.lo then some ⟨1 / I.hi, 1 / I.lo⟩
  else if I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩
  else none

/-- Division `I / J` when `0 ∉ J`. -/
def ivDiv (I J : Iv) : Option Iv := do
  return ivMul I (← ivInv J)

/-- `d / σ` for a positive interval `σ` (`σ.lo > 0`). -/
def divPosIv (d : Rat) (σ : Iv) : Iv :=
  if 0 ≤ d then ⟨d / σ.hi, d / σ.lo⟩ else ⟨d / σ.lo, d / σ.hi⟩

def numModelRefTol (f : Fmt) (encl : List Iv) (B refTol : Rat) : M Model := do
  let m ← numModel f encl B
  pure { m with refTol }

/-! ## Range-reduced trig & elementary function enclosures -/

/-- `sin` or `cos` for any `x` with `|x| ≤ 10^9`, reducing modulo `2π` when `|x| > 24`. -/
def trigReduced (isSin : Bool) (x : Rat) : Option Iv := do
  if ab x ≤ 24 then if isSin then sinIv x else cosIv x
  else if ab x ≤ 10 ^ 9 then
    let k : Int := (x / (2 * piIv.lo)).floor
    let r := (Iv.pt x).sub ((⟨2 * piIv.lo, 2 * piIv.hi⟩ : Iv).cmul (k : Rat))
    if r.hi - r.lo > pow2 (-24) then none else trigAt isSin r.lo r.hi
  else none

def tanIv (x : Rat) : Option Iv := do ivDiv (← trigReduced true x) (← trigReduced false x)

def tanhIv (x : Rat) : Option Iv := do
  if 28 < x then return ⟨1 - pow2 (-48), 1⟩
  if x < -28 then return ⟨-1, -1 + pow2 (-48)⟩
  let e2 ← expFast prec (2 * x)
  let q ← ivDiv ⟨e2.lo - 1, e2.hi - 1⟩ ⟨e2.lo + 1, e2.hi + 1⟩
  return ⟨max (-1) q.lo, min 1 q.hi⟩

def sigmoidIv (x : Rat) : Option Iv := do
  if 40 < x then return ⟨1 - pow2 (-48), 1⟩
  if x < -128 then return ⟨0, pow2 (-184)⟩
  let e ← expFast prec (-x)
  let q ← ivDiv (Iv.pt 1) ⟨1 + e.lo, 1 + e.hi⟩
  return ⟨max 0 q.lo, min 1 q.hi⟩

def softplusIv (x : Rat) : Option Iv := do
  if 40 < x then return ⟨x, x + pow2 (-48)⟩
  if x < -128 then return ⟨0, pow2 (-184)⟩
  let e ← expFast prec x
  logIvI ⟨1 + e.lo, 1 + e.hi⟩

def extExpm1Iv (x : Rat) : Option Iv := do
  if x < -128 then return ⟨-1, -1 + pow2 (-184)⟩
  if 128 < x then none
  let I ← if ab x ≤ 1 / 4 then expEncl (prec + 32) x (pow2 (-(prec : Int) - 24)) 4000 else expFast prec x
  return ⟨I.lo - 1, I.hi - 1⟩

def log1pIv (x : Rat) : Option Iv := if x ≤ -1 then none else logIv (1 + x)
def log2Iv (x : Rat) : Option Iv := do ivDiv (← logIv x) (← logIv 2)
def log10Iv (x : Rat) : Option Iv := do ivDiv (← logIv x) (← logIv 10)

def exp2Iv (x : Rat) : Option Iv := do
  if ab x > 180 then none
  expIvI ((← logIv 2).cmul x)

/-! ## Certified inverse-monotone checks (same pattern as `Check.logCheck_sound`) -/

/-- Shared inverse-monotone checker for increasing (`inc = true`) or decreasing (`inc = false`)
functions `fn` on domain `dom`. -/
def invMonoCheck (fn : Rat → Option Iv) (inc : Bool) (dom : Prop) [Decidable dom]
    (y zl zh : Rat) : Option Iv :=
  if dom then
    match fn zl, fn zh with
    | some fl, some fh =>
      if (if inc then fl.hi ≤ y ∧ y ≤ fh.lo else fh.hi ≤ y ∧ y ≤ fl.lo) then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

def asinCheck (y zl zh : Rat) : Option Iv :=
  invMonoCheck sinIv true (-(piIv.lo / 2) ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo / 2) y zl zh

def acosCheck (y zl zh : Rat) : Option Iv :=
  invMonoCheck cosIv false (0 ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo) y zl zh

def atanCheck (y zl zh : Rat) : Option Iv :=
  invMonoCheck tanIv true (-(piIv.lo / 2) < zl ∧ zl ≤ zh ∧ zh < piIv.lo / 2) y zl zh

def asinhCheck (y zl zh : Rat) : Option Iv := invMonoCheck sinhIv true (zl ≤ zh) y zl zh
def acoshCheck (y zl zh : Rat) : Option Iv := invMonoCheck coshIv true (0 ≤ zl ∧ zl ≤ zh) y zl zh
def atanhCheck (y zl zh : Rat) : Option Iv := invMonoCheck tanhIv true (zl ≤ zh) y zl zh

private def hintCheck (chk : Rat → Rat → Rat → Option Iv) (y z : Rat)
    (loC : Option Rat := none) (hiC : Option Rat := none) : Option Iv :=
  let d := pow2 (-36) * (1 + ab z)
  let lo := match loC with | some c => max c (dn prec (z - d)) | none => dn prec (z - d)
  let hi := match hiC with | some c => min c (up prec (z + d)) | none => up prec (z + d)
  chk y lo hi

def asinIv (y : Rat) : Option Iv :=
  if y < -1 ∨ 1 < y then none
  else if y = 1 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
  else if y = -1 then some ⟨-(piIv.hi / 2), -(piIv.lo / 2)⟩
  else if y = 0 then some (Iv.pt 0)
  else hintCheck asinCheck y (floatToRat (Float.asin (ratToFloat y))) (some (-(piIv.lo / 2))) (some (piIv.lo / 2))

def acosIv (y : Rat) : Option Iv :=
  if y < -1 ∨ 1 < y then none
  else if y = 1 then some (Iv.pt 0)
  else if y = -1 then some piIv
  else if y = 0 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
  else hintCheck acosCheck y (floatToRat (Float.acos (ratToFloat y))) (some 0) (some piIv.lo)

def atanIv (y : Rat) : Option Iv :=
  if y = 0 then some (Iv.pt 0)
  else if ab y > pow2 30 then
    let e := 1 / ab y
    if 0 < y then some ⟨piIv.lo / 2 - e, piIv.hi / 2⟩ else some ⟨-(piIv.hi / 2), -(piIv.lo / 2) + e⟩
  else
    let lim := piIv.lo / 2 - pow2 (-48)
    hintCheck atanCheck y (floatToRat (Float.atan (ratToFloat y))) (some (-lim)) (some lim)

def asinhIv (y : Rat) : Option Iv :=
  if y = 0 then some (Iv.pt 0)
  else if ab y > pow2 16 then do
    let ay := ab y; let sq ← sqrtEncl prec (ay * ay + 1)
    let lg ← logIvI ⟨ay + sq.lo, ay + sq.hi⟩
    return if 0 < y then lg else lg.neg
  else
    let yf := ratToFloat y
    let z := floatToRat (Float.log (Float.abs yf + Float.sqrt (yf * yf + 1.0)))
    hintCheck asinhCheck y (if y < 0 then -z else z)

def acoshIv (y : Rat) : Option Iv :=
  if y < 1 then none
  else if y = 1 then some (Iv.pt 0)
  else if y > pow2 16 then do
    let sq ← sqrtEncl prec (y * y - 1)
    logIvI ⟨y + sq.lo, y + sq.hi⟩
  else
    let yf := ratToFloat y
    hintCheck acoshCheck y (floatToRat (Float.log (yf + Float.sqrt (yf * yf - 1.0)))) (some 0)

def atanhIv (y : Rat) : Option Iv :=
  if y ≤ -1 ∨ 1 ≤ y then none
  else if y = 0 then some (Iv.pt 0)
  else do return (← logIv ((1 + y) / (1 - y))).cmul (1 / 2)

def atan2IvSigned (y x : Rat) (yNeg : Bool) : Option Iv :=
  if x = 0 then
    if y > 0 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
    else if y < 0 then some ⟨-(piIv.hi / 2), -(piIv.lo / 2)⟩
    else none
  else if x > 0 then atanIv (y / x)
  else do
    let a ← atanIv (y / x)
    return if y > 0 ∨ (y = 0 ∧ yNeg = false) then a.plus piIv else a.sub piIv

def atan2Iv (y x : Rat) : Option Iv :=
  if y = 0 ∧ x < 0 then none else atan2IvSigned y x false

def powIv (x y : Rat) : Option Iv := do
  if y = 0 then return Iv.pt 1
  if y.den = 1 ∧ ab y ≤ 64 then
    let k := y.num.natAbs
    if y ≥ 0 then return Iv.pt (x ^ k)
    else if x ≠ 0 then return Iv.pt (1 / (x ^ k))
    else none
  else if x > 0 then
    let p := (← logIv x).cmul y
    if p.mag > 120 then none else expIvI p
  else if x = 0 ∧ y > 0 then return Iv.pt 0
  else none

/-! ## Exact rounding helpers & exact unary ops -/

/-- Truncation toward zero. -/
def truncRat (q : Rat) : Int := if 0 ≤ q then q.floor else -((-q).floor)

/-- IEEE 754 round-to-nearest-even integer of a rational `q`. -/
def roundEven (q : Rat) : Int :=
  let fl := q.floor; let rem := q - (fl : Rat)
  if rem < 1 / 2 then fl
  else if 1 / 2 < rem then fl + 1
  else if fl % 2 == 0 then fl else fl + 1

def kUnaryExact (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"; let f ← fmtReq dt
  match op with
  | "isfinite" =>
    judgeIntList r [match ← r.fv "x" with | .num _ => 1 | _ => 0] "isfinite(x)"
  | "signbit" =>
    let bits ← parseHex (← r.str "x")
    match decode bits with
    | .nan => throw "signbit(NaN) is undocumented"
    | .num q =>
      if q = 0 then throw "signbit(±0) depends on zero sign"
      else if f.sub q && f.ftz then throw "signbit(subnormal) under FTZ"
      else judgeIntList r [if bits >>> 63 == 1 then 1 else 0] "signbit(x)"
    | .inf neg => judgeIntList r [if neg then 1 else 0] "signbit(x)"
  | _ =>
    let x ← r.num "x"
    let fn (a : Rat) : Rat := match op with
      | "ceil" => (a.ceil : Rat) | "floor" => (a.floor : Rat)
      | "round" => (roundEven a : Rat) | "trunc" => (truncRat a : Rat)
      | "sign" | "sgn" => if a > 0 then 1 else if a < 0 then -1 else 0
      | "frac" => a - (truncRat a : Rat) | _ => a
    judgeExactAs r dt ((variants f #[x]).map fun v => FV.num (fn v[0]!)) s!"exact {op}(x)"

/-! ## Extended unary & activation float ops -/

private def eluIv (a x : Rat) : Option Iv := do
  if x > 0 then return Iv.pt x
  return (← extExpm1Iv x).cmul a

private def seluAlpha (lib : String) : Rat :=
  if lib == "mlx" then 167326 / 100000 else 16732632423543772848170429916717 / 10 ^ 31

private def seluScale (lib : String) : Rat :=
  if lib == "mlx" then 10507 / 10000 else 10507009873554804934193349852946 / 10 ^ 31

private def tanhIvI (I : Iv) : M Iv := do
  pure ⟨(← opt "tanh" (tanhIv I.lo)).lo, (← opt "tanh" (tanhIv I.hi)).hi⟩

/-- Exact/interval enclosure and conservative error bound for unary & activation ops. -/
def kUnaryExt (r : Req) (f : Fmt) (lib op : String) : M Model := do
  let x ← r.num "x"; let u := f.u
  if op == "hardswish" ∧ ab x * 6 ≥ f.mx / 2 then throw "hardswish intermediate may overflow"
  let pert (mag extra : Rat) : Rat := 16 * f.ulp mag + 64 * u32 * mag + extra + f.tau
  let pt (y B : Rat) : M (Iv × Rat) := pure (Iv.pt y, B)
  let iv16 (nm : String) (o : Option Iv) (extra : Rat := 0) : M (Iv × Rat) := do
    let I ← opt nm o; pure (I, 16 * f.ulp I.mag + extra + f.tau)
  let invSing (nm : String) (o : Option Iv) (rad num : Rat) (extra : Rat := 0) : M (Iv × Rat) := do
    let I ← opt nm o; let den ← opt "sqrt" (sqrtEncl prec rad)
    if den.lo ≤ 0 then throw s!"{nm} near singularity"
    pure (I, 16 * f.ulp I.mag + 2 * u * (num / den.lo) + extra + f.tau)
  evalVariants f #[x] fun v => do
    let a := v[0]!
    match op with
    | "relu" => let y := max 0 a; pt y (f.ulp y + f.tau)
    | "relu6" => let y := min 6 (max 0 a); pt y (f.ulp y + f.tau)
    | "hardtanh" => let y := min 1 (max (-1) a); pt y (f.ulp (ab y) + f.tau)
    | "hardshrink" => let y := if ab a > 1 / 2 then a else 0; pt y (f.ulp (ab y) + f.tau)
    | "softshrink" =>
      let y := if a > 1 / 2 then a - 1 / 2 else if a < -(1 / 2) then a + 1 / 2 else 0
      pt y (2 * f.ulp (ab y) + 2 * u + f.tau)
    | "leaky_relu" => let y := if a > 0 then a else a / 100; pt y (2 * f.ulp (ab y) + f.tau)
    | "prelu" => let y := if a > 0 then a else a / 4; pt y (pert (ab y) 0)
    | "rrelu_eval" => let y := if a ≥ 0 then a else (11 / 48) * a; pt y (pert (ab y) 0)
    | "threshold" =>
      let t ← r.num "t"; let tv ← r.num "v"
      let y := if a > t then a else tv; pt y (pert (ab y) 0)
    | "hardsigmoid" => let y := min 1 (max 0 (a / 6 + 1 / 2)); pt y (4 * f.ulp y + 2 * u + f.tau)
    | "hardswish" => let y := a * min 6 (max 0 (a + 3)) / 6; pt y (4 * f.ulp (ab y) + 2 * u * ab a + f.tau)
    | "softsign" => let y := a / (1 + ab a); pt y (pert (ab y) (8 * u32 * ab a))
    | "sin" => iv16 "sin" (trigReduced true a) (2 * u)
    | "cos" => iv16 "cos" (trigReduced false a) (2 * u)
    | "sinh" => if ab a > 95 then throw "sinh argument beyond 95" else iv16 "sinh" (sinhIv a)
    | "cosh" => if ab a > 95 then throw "cosh argument beyond 95" else iv16 "cosh" (coshIv a)
    | "tanh" => iv16 "tanh" (tanhIv a)
    | "tanhshrink" =>
      let I := (Iv.pt a).sub (← opt "tanh" (tanhIv a))
      pure (I, 16 * f.ulp I.mag + 64 * u * I.mag + 8 * u * ab a + f.tau)
    | "sigmoid" | "expit" => let I ← opt "sigmoid" (sigmoidIv a); pure (I, pert I.mag (4 * u))
    | "silu" => let I := (← opt "sigmoid" (sigmoidIv a)).cmul a; pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
    | "softplus" =>
      let I ← if lib == "torch" ∧ a > 20 then pure (Iv.pt a) else opt "softplus" (softplusIv a)
      pure (I, 32 * f.ulp I.mag + 8 * u + f.tau)
    | "log_sigmoid" =>
      let I := (← opt "softplus" (softplusIv (-a))).neg
      pure (I, 32 * f.ulp I.mag + 8 * u + 64 * u32 * I.mag + 8 * u32 * ab a + f.tau)
    | "mish" =>
      let I ← if ab a > 40 then pure (if a > 40 then Iv.pt a else Iv.pt 0)
        else do pure ((← tanhIvI (← opt "softplus" (softplusIv a))).cmul a)
      pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
    | "elu" | "celu" => let I ← opt "elu" (eluIv 1 a); pure (I, 32 * f.ulp I.mag + 4 * u + f.tau)
    | "selu" =>
      let I := (← opt "selu" (eluIv (seluAlpha lib) a)).cmul (seluScale lib)
      pure (I, 32 * f.ulp I.mag + 8 * u + f.tau)
    | "gelu_tanh" =>
      if ab a > 20 then
        let I := if a > 20 then Iv.pt a else Iv.pt 0
        pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
      else
        let sq ← opt "sqrt" (sqrtIvI (← opt "2/pi" (ivDiv (Iv.pt 2) piIv)))
        let T ← tanhIvI (sq.cmul (a + (44715 / 1000000) * (a * a * a)))
        let I := (T.plus (Iv.pt 1)).cmul (a / 2)
        pure (I, 32 * f.ulp I.mag + 4 * u * ab a * (1 + ab a) + 8 * u * ab a + f.tau)
    | "log1p" => iv16 "log1p" (log1pIv a)
    | "log2" => iv16 "log2" (log2Iv a)
    | "log10" => iv16 "log10" (log10Iv a)
    | "exp2" => let I ← opt "exp2" (exp2Iv a); pure (I, pert I.mag (4 * u32 * ab a * I.mag))
    | "arctan" => iv16 "arctan" (atanIv a)
    | "arcsin" => if ab a ≥ 1 then throw "arcsin near boundary |x| >= 1" else invSing "arcsin" (asinIv a) (1 - a * a) (ab a)
    | "arccos" => if ab a ≥ 1 then throw "arccos near boundary |x| >= 1" else invSing "arccos" (acosIv a) (1 - a * a) (ab a) (2 * u)
    | "arcsinh" => iv16 "arcsinh" (asinhIv a)
    | "arccosh" => if a ≤ 1 then throw "arccosh at x <= 1" else invSing "arccosh" (acoshIv a) (a * a - 1) a
    | "arctanh" => if ab a ≥ 1 then throw "arctanh at |x| >= 1" else iv16 "arctanh" (atanhIv a) (2 * u * ab a / (1 - a * a))
    | "rad2deg" => let I ← opt "rad2deg" (ivDiv (Iv.pt (180 * a)) piIv); pure (I, pert I.mag 0)
    | "logit" =>
      let x1 ← if r.has "eps" then do
          let ep ← r.num "eps"; if ep < 0 ∨ ep > 1 / 2 then throw "bad logit eps"
          pure (min (1 - ep) (max ep a))
        else pure a
      if x1 ≤ 0 ∨ x1 ≥ 1 then throw "logit outside (0, 1)"
      let I ← opt "logit" (logIv (x1 / (1 - x1)))
      pure (I, pert I.mag (2 * eps18 * ab x1 / (x1 * (1 - x1))))
    | "entr" =>
      if a < 0 then throw "entr(x < 0)" else if a = 0 then pt 0 f.tau
      else
        let lg ← opt "log" (logIv a); let I := (lg.cmul a).neg
        pure (I, pert I.mag (2 * eps18 * ab a * (1 + lg.mag)))
    | "sinc" =>
      if a = 0 then pt 1 (16 * f.ulp 1 + f.tau)
      else if ab a > 10 ^ 6 then throw "sinc argument too large"
      else
        let px := piIv.cmul a
        let I ← opt "sinc" (ivDiv (← opt "sin" (trigAt true px.lo px.hi)) px)
        pure (I, pert I.mag (2 * eps18 * (1 + I.mag)))
    | _ => throw s!"extended unary op {op} not modelled"

/-! ## Binary & ternary float ops -/

private def guardAddc (f : Fmt) (tag : String) (ovfs : List Rat) (udfs : List (Rat × Bool)) : M Unit := do
  if ovfs.any (fun q => decide (f.mx / 4 < q)) then throw s!"{tag} intermediate may overflow"
  if udfs.any (fun (q, big) => decide (0 < q) && (decide (q < 4 * f.tau) || (decide (q < 4 * f.mn) && big))) then
    throw s!"{tag} intermediate may underflow"

def kBinaryExt (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"
  match op with
  | "copysign" =>
    let f ← fmtReq dt; let x ← r.num "x"; let neg := (← parseHex (← r.str "y")) >>> 63 == 1
    judgeExactAs r dt ((variants f #[x]).map fun v => FV.num (if neg then -ab v[0]! else ab v[0]!)) "copysign(x, y)"
  | "fmax" | "fmin" =>
    let f ← fmtReq dt
    match ← r.fv "x", ← r.fv "y" with
    | .nan, .num b => judgeExactAs r dt ((variants f #[b]).map fun v => FV.num v[0]!) op
    | .num a, .nan => judgeExactAs r dt ((variants f #[a]).map fun v => FV.num v[0]!) op
    | .num a, .num b =>
      let fn (u v : Rat) : Rat := if op == "fmax" then max u v else min u v
      judgeExactAs r dt ((variants f #[a, b]).map fun v => FV.num (fn v[0]! v[1]!)) op
    | _, _ => throw "non-finite fmax/fmin"
  | "heaviside" =>
    let f ← fmtReq dt; let x ← r.num "x"; let y ← r.num "y"
    let fn (a b : Rat) : Rat := if a < 0 then 0 else if a = 0 then b else 1
    judgeExactAs r dt ((variants f #[x, y]).map fun v => FV.num (fn v[0]! v[1]!)) "heaviside(x, y)"
  | "isclose" =>
    let f ← fmtReq dt
    match ← r.fv "x", ← r.fv "y" with
    | .nan, .nan => judgeIntList r [1] "isclose(NaN, NaN)"
    | .num a, .num b =>
      let check (u v : Rat) : M Int := do
        let diff := ab (u - v); let lim : Rat := 1 / 100000 + (1 / 1000) * ab v
        let margin := 16 * (f.ulp (max (ab u) (ab v)) + f.tau)
        if diff + margin < lim then pure 1
        else if lim + margin < diff then pure 0
        else throw "isclose near threshold"
      judgeIntList r (← (variants f #[a, b]).mapM fun v => check v[0]! v[1]!) "isclose(x, y)"
    | _, _ => throw "non-finite isclose"
  | "true_divide_int" =>
    let f ← fmtReq (r.kv.getD "odt" "float32") "not a float odt"
    let a ← r.int "x"; let b ← r.int "y"
    if b = 0 then throw "division by zero"
    let q : Rat := (a : Rat) / (b : Rat)
    judgeModel r (← numModel f [Iv.pt q] (16 * f.ulp (ab q) + 64 * u32 * ab q + f.tau))
  | _ =>
    viaModel r fun f => do
      let u := f.u
      match op with
      | "floor_divide" =>
        let x ← r.num "x"; let y ← r.num "y"; if y = 0 then throw "division by zero"
        evalVariantsIv f #[x, y] (fun v => do
            if v[1]! = 0 then throw "flushed divisor is zero"
            pure (Iv.pt (((v[0]! / v[1]!).floor : Int) : Rat)))
          fun mag => 1 + 2 * f.ulp mag + f.tau
      | "fmod" =>
        let x ← r.num "x"; let y ← r.num "y"; if y = 0 then throw "division by zero"
        let vs := variants f #[x, y]
        let encl ← vs.mapM fun v => do
          if v[1]! = (0 : Rat) then throw "flushed divisor is zero"
          pure (Iv.pt (v[0]! - v[1]! * (truncRat (v[0]! / v[1]!) : Rat)))
        let ymag := vs.foldl (fun m v => max m (ab v[1]!)) 0
        numModel f encl (2 * f.ulp ymag + 2 * f.ulp (enclMag encl) + f.tau)
      | "hypot" =>
        let x ← r.num "x"; let y ← r.num "y"
        evalVariantsIv f #[x, y] (fun v => opt "hypot" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!)))
          fun mag => 8 * f.ulp mag + f.tau
      | "arctan2" | "atan2" =>
        let yNeg := (← parseHex (← r.str "x")) >>> 63 == 1
        let y ← r.num "x"; let x ← r.num "y"
        if f.ftz && f.sub y && decide (x < 0) then
          throw "atan2 of subnormal on negative x-axis (FTZ sign-dependent)"
        evalVariantsIv f #[y, x] (fun v => opt "atan2" (atan2IvSigned v[0]! v[1]! yNeg))
          fun mag => 16 * f.ulp mag + 64 * u32 * mag + f.tau
      | "power" | "float_power" =>
        let x ← r.num "x"; let y ← r.num "y"
        evalVariants f #[x, y] fun v => do
          let a := v[0]!; let b := v[1]!
          let I ← opt "pow" (powIv a b)
          let la := if a > 0 then (logIv a).map Iv.mag |>.getD 0 else 0
          let c := ab b * (1 + la)
          pure (I, (16 + 2 * c) * f.ulp I.mag + 64 * u32 * I.mag + 2 * eps18 * c * I.mag + f.tau)
      | "lerp" =>
        let a ← r.num "x"; let b ← r.num "y"; let w ← r.num "w"
        if ab (b - a) * max 1 (ab w) ≥ f.mx / 4 then throw "lerp intermediate may overflow"
        evalVariantsIv f #[a, b, w] (fun v => pure (Iv.pt (v[0]! + v[2]! * (v[1]! - v[0]!))))
          fun mag => 8 * f.ulp mag + 4 * u * (ab a + ab b) + f.tau
      | "addcmul" =>
        let x ← r.num "x"; let t1 ← r.num "t1"; let t2 ← r.num "t2"; let val ← r.num "val"
        evalVariantsIv f #[x, t1, t2, val] (fun v => do
            let t1' := v[1]!; let t2' := v[2]!; let val' := v[3]!
            let p12 := ab (t1' * t2'); let pv1 := ab (val' * t1'); let pv2 := ab (val' * t2')
            guardAddc f "addcmul" [ab val' * p12, p12, pv1, pv2]
              [(p12, decide (1 < ab val')), (pv1, decide (1 < ab t2')), (pv2, decide (1 < ab t1'))]
            pure (Iv.pt (v[0]! + val' * t1' * t2')))
          fun mag => 8 * f.ulp mag + 8 * u * (ab x + ab val * ab t1 * ab t2) + f.tau
      | "addcdiv" =>
        let x ← r.num "x"; let t1 ← r.num "t1"; let t2 ← r.num "t2"; let val ← r.num "val"
        if t2 = 0 then throw "division by zero"
        evalVariantsIv f #[x, t1, t2, val] (fun v => do
            let t1' := v[1]!; let t2' := v[2]!; let val' := v[3]!
            if t2' = (0 : Rat) then throw "flushed divisor is zero"
            let at2 := ab t2'; let pv1 := ab (val' * t1'); let q12 := ab t1' / at2; let qv2 := ab val' / at2
            guardAddc f "addcdiv" [pv1 / at2, pv1, q12, qv2, 1 / at2]
              [(pv1, decide (at2 < 1)), (q12, decide (1 < ab val')), (qv2, decide (1 < ab t1'))]
            pure (Iv.pt (v[0]! + val' * t1' / t2')))
          fun mag => 16 * f.ulp mag + 16 * u * (ab x + ab val * ab t1 / ab t2) + f.tau
      | "ldexp" =>
        let x ← r.num "x"; let y ← r.int "y"
        if y < -200 ∨ y > 200 then throw "ldexp exponent out of range"
        evalVariantsIv f #[x] (fun v => pure (Iv.pt (v[0]! * pow2 y)))
          fun mag => 16 * f.ulp mag + 64 * u32 * mag + f.tau
      | "xlogy" | "xlog1py" =>
        let x ← r.num "x"; let y ← r.num "y"
        evalVariants f #[x, y] fun v => do
          let a := v[0]!; let b := v[1]!
          if a = 0 then pure (Iv.pt 0, f.tau)
          else
            let lg ← opt (if op == "xlogy" then "log" else "log1p")
              (if op == "xlogy" then logIv b else log1pIv b)
            let I := lg.cmul a
            let cond := ab a * (if op == "xlogy" then 1 + lg.mag else lg.mag + ab b / ab (1 + b))
            pure (I, 16 * f.ulp I.mag + 64 * u32 * I.mag + 2 * eps18 * cond + f.tau)
      | "glu" =>
        let a ← r.num "x"; let b ← r.num "y"
        evalVariants f #[a, b] fun v => do
          let I := (← opt "sigmoid" (sigmoidIv v[1]!)).cmul v[0]!
          pure (I, 16 * f.ulp I.mag + 64 * u32 * I.mag + 8 * u32 * ab v[0]! * (1 + ab v[1]!) + f.tau)
      | _ => throw s!"binary op {op} not modelled"

/-! ## Mixed-dtype promotion, reductions, compiled graphs, shape/cast/pool -/

def kPromote (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"
  match intBits dt with
  | some (bits, signed) =>
    if dt == "bool" then
      let res : Int ← match op with
        | "promote_add" | "promote_maximum" => pure (if (← r.int "x") ≠ 0 || (← r.int "y") ≠ 0 then 1 else 0)
        | "promote_mul" | "promote_minimum" => pure (if (← r.int "x") ≠ 0 && (← r.int "y") ≠ 0 then 1 else 0)
        | "promote_where" =>
          let c ← r.int "c"; let a ← r.int "x"; let b ← r.int "y"
          pure (if c ≠ 0 then (if a ≠ 0 then 1 else 0) else (if b ≠ 0 then 1 else 0))
        | _ => throw s!"promote bool op {op} not modelled"
      judgeIntList r [res] op
    else
      let raw : Int ← match op with
        | "promote_add" => pure ((← r.int "x") + (← r.int "y"))
        | "promote_sub" => pure ((← r.int "x") - (← r.int "y"))
        | "promote_mul" => pure ((← r.int "x") * (← r.int "y"))
        | "promote_maximum" => pure (max (← r.int "x") (← r.int "y"))
        | "promote_minimum" => pure (min (← r.int "x") (← r.int "y"))
        | "promote_where" => let c ← r.int "c"; let a ← r.int "x"; let b ← r.int "y"; pure (if c ≠ 0 then a else b)
        | _ => throw s!"promote int op {op} not modelled"
      judgeIntList r [wrap bits signed raw] s!"exact {op}"
  | none =>
    viaModel r fun f => do
      let a ← r.num "x"; let b ← r.num "y"
      let c : Int ← if op == "promote_where" then r.int "c" else pure 0
      let encl := (variants f #[a, b]).map fun v => Iv.pt <| match op with
        | "promote_add" => v[0]! + v[1]! | "promote_sub" => v[0]! - v[1]! | "promote_mul" => v[0]! * v[1]!
        | "promote_maximum" => max v[0]! v[1]! | "promote_minimum" => min v[0]! v[1]!
        | "promote_where" => if c ≠ 0 then v[0]! else v[1]! | _ => 0
      let mag := enclMag encl; let B := 2 * f.ulp mag + f.tau
      numModelRefTol f encl B (max (B / 16) (f.ulp mag + f.tau))

def kProd (r : Req) : M Outcome := do
  match intBits (← r.str "dt") with
  | some (bits, signed) =>
    judgeIntList r [wrap bits signed ((← r.ints "x").foldl (· * ·) 1)] "the exact integer product"
  | none =>
    viaModel r fun f => do
      let xs ← r.nums "x"
      if xs.size > 4096 then throw "product too long"
      let mut hiMag : Rat := 1; let mut loMag : Rat := 1
      for x in xs do
        let ax := ab x
        if ax > 1 then hiMag := hiMag * ax else if ax > 0 then loMag := loMag * ax
        if hiMag > f.mx / 2 ∨ loMag < f.mn * 2 then throw "partial product may overflow or underflow"
      let rel := max (((2 * xs.size + 4 : Nat) : Rat) * f.u) (powUp (1 + f.u) xs.size - 1)
      if hiMag * (1 + rel) > f.mx ∨ loMag < f.mn * (1 + rel) then
        throw "partial product may overflow or underflow"
      evalVariantsIv f xs (fun v => pure (Iv.pt (v.foldl (· * ·) 1)))
        fun mag => rel * mag + 2 * f.ulp mag + f.tau

def kVarStd (r : Req) (isStd : Bool) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"; let ddof ← r.int "ddof"; let n := xs.size
    if n = 0 ∨ (n : Int) ≤ ddof then throw "var/std invalid ddof"
    let N : Rat := ((n : Int) - ddof : Int); let u := f.u
    if Bounds.varOvf n u (maxAbs xs) ≥ f.mx then throw "var/std partial sum may overflow"
    if f.mx ≤ (1 + ((n : Rat) - 1) * u) * asum xs then throw "sum may overflow"
    evalVariants f xs fun v => do
      let mean := rsum v / (n : Rat); let s2 := sumSqDiff v mean; let vr := s2 / N
      let kappa ← if s2 > 0 then sqrtHi (1 + (n : Rat) * mean * mean / s2) else pure 1
      let bv := max (Bounds.varBound n u (asum v) s2 N vr) (Bounds.varUpdating n u kappa s2 (maxAbs v) N)
      let flSq := (n : Rat) * f.tau / N
      if isStd then
        let sd ← opt "sqrt" (sqrtEncl prec vr)
        let sMin ← sqrtHi (f.mn + flSq); let sb ← sqrtHi bv
        pure (sd, (if sd.lo > 0 then min (bv / sd.lo) sb else sb) + 4 * f.ulp sd.mag + sMin + f.tau)
      else
        pure (Iv.pt vr, bv + flSq + 4 * f.ulp vr + f.tau)

def kNorm (r : Req) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"; let ord ← r.str "ord"; let n := xs.size; let u := f.u
    if n = 0 then throw "empty norm"
    match ord with
    | "inf" => evalVariantsIv f xs (fun v => pure (Iv.pt (maxAbs v))) fun _ => f.tau
    | "1" =>
      evalVariants f xs fun v => do
        let A := asum v
        if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A then throw "L1 norm may overflow"
        pure (Iv.pt A, sumB n u A + flushB f (v.map ab) (v.map ([·])) false + f.tau)
    | "2" =>
      evalVariants f xs fun v => do
        let s2 := sumSq v
        if f.mx ≤ (1 + ((n : Rat) - 1) * u) * (1 + u) * s2 then throw "L2 norm sum of squares may overflow"
        let nm ← opt "sqrt" (sqrtEncl prec s2)
        let w := (1 + u) ^ 3 - 1; let c := ((n : Rat) - 1) * u * (1 + w) + w
        let t := if c ≤ 1 then c / (2 - c) else c
        pure (nm, t * nm.hi + 8 * f.ulp nm.mag + (← sqrtHi ((n : Rat) * f.mn)) + f.tau)
    | _ => throw s!"norm ord {ord} not modelled"

def kCompiled (r : Req) (op : String) : M Outcome :=
  viaModel r fun f => do
    let a ← r.num "a"; let b ← r.num "b"; let c ← r.num "c"; let u := f.u; let lim := f.mx / 2
    let chk (xs : List Rat) : M Unit := do
      if xs.any (fun q => decide (lim < q)) then throw "compiled intermediate may overflow"
    evalVariants f #[a, b, c] fun v => do
      let a := v[0]!; let b := v[1]!; let c := v[2]!
      let (y, sc) ← match op with
        | "cg_fma_where" =>
          let p := a * b; let arm1 := p - c; let arm2 := max a c + ab b
          chk [ab p, ab arm1, ab arm2]
          pure (if a > b then arm1 else arm2, 3 * (ab p + ab c + ab a + ab b))
        | "cg_poly" =>
          let a2 := a * a; let s := a2 + b; let p := s * c
          chk [a2, ab s, ab p]
          pure (p - a, 4 * ((a2 + ab b) * ab c + ab a))
        | "cg_minmax" =>
          let t := min (max a b) c * 2; chk [ab t]
          pure (t + b, 2 * (ab t + ab b))
        | "cg_cast" =>
          let p := a * b; chk [ab p]; pure (p + c, 2 * (ab p + ab c))
        | "cg_square_div" =>
          let d := ab c + 1; let df := a - b; let sq := df * df
          chk [d, ab df, sq]; pure (sq / d, 6 * (ab a + ab b) * (ab a + ab b) / d)
        | _ => throw s!"compiled op {op} not modelled"
      pure (Iv.pt y, 4 * u * sc + 4 * f.ulp (ab y) + f.tau)

def kKronOuter (r : Req) : M Outcome := kPromote r "promote_mul"

def kAvgPool (r : Req) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"; let denom ← r.num "denom"
    if denom ≤ 0 then throw "non-positive avg_pool divisor"
    let n := xs.size; let u := f.u; let A := asum xs
    if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A then throw "avg_pool sum may overflow"
    let q := rsum xs / denom; let fl := flushB f xs (xs.map ([·])) false
    let noise := (1 + maxAbs xs) / 10 ^ 30
    numModel f [Iv.pt q] (((n + 4 : Nat) : Rat) * u * A / denom + max fl (fl / denom) + 4 * f.ulp (ab q) + noise + f.tau)

def kAstype (r : Req) : M Outcome := do
  let src ← r.str "dt"; let dst ← r.str "odt"
  match intBits src, intBits dst with
  | some _, some (dbits, dsigned) =>
    let a ← r.int "x"
    judgeIntList r [if dst == "bool" then (if a ≠ 0 then 1 else 0) else wrap dbits dsigned a] "exact integer cast"
  | some _, none =>
    let f ← fmtReq dst "unknown float odt"; let q : Rat := ((← r.int "x") : Rat)
    let B := 2 * f.ulp (ab q) + f.tau
    judgeModel r (← numModelRefTol f [Iv.pt q] B (max (B / 16) (f.ulp (ab q) + f.tau)))
  | none, some (dbits, dsigned) =>
    let f ← fmtReq src "unknown float dt"; let x ← r.num "x"
    let lo : Int := if dsigned then -(2 ^ (dbits - 1)) else 0
    let hi : Int := if dsigned then 2 ^ (dbits - 1) - 1 else 2 ^ dbits - 1
    let es ← (variants f #[x]).mapM fun v => do
      let q : Rat := v[0]!
      let t := if dst == "bool" then (if q ≠ 0 then 1 else 0) else truncRat q
      if dst ≠ "bool" ∧ (t < lo ∨ t > hi) then throw "float-to-int out of range"
      pure t
    if r.has "ref" then
      unless es.contains (← r.int "ref") do throw "the fuzzer's reference differs from the exact value"
    return decideIntList es (← r.int "gpu") "exact float-to-int cast"
  | none, none =>
    let sf ← fmtReq src "unknown float dt"; let df ← fmtReq dst "unknown float odt"
    let encl := (variants sf #[← r.num "x"]).map fun v => Iv.pt v[0]!
    let mag := enclMag encl; let B := df.ulp mag + df.tau
    judgeModel r (← numModelRefTol df encl B (max (B / 16) (df.ulp mag + df.tau)))

/-! ## Complex ops (`c_*`, `cu_*`, `polar`, `complex_abs`) -/

private def cIvMul (z w : Iv × Iv) : Iv × Iv :=
  ((ivMul z.1 w.1).sub (ivMul z.2 w.2), (ivMul z.1 w.2).plus (ivMul z.2 w.1))

private def cIvDiv (z w : Iv × Iv) : Option (Iv × Iv) := do
  let den := (ivMul w.1 w.1).plus (ivMul w.2 w.2)
  if den.lo ≤ 0 then none
  return (← ivDiv ((ivMul z.1 w.1).plus (ivMul z.2 w.2)) den,
          ← ivDiv ((ivMul z.2 w.1).sub (ivMul z.1 w.2)) den)

private def cIvSqrt (a b : Rat) : Option (Iv × Iv) := do
  if a = 0 ∧ b = 0 then return (Iv.pt 0, Iv.pt 0)
  let m ← sqrtEncl prec (a * a + b * b)
  let L ← sqrtIvI ⟨(m.lo + ab a) / 2, (m.hi + ab a) / 2⟩
  if L.lo ≤ 0 then none
  let S : Iv := ⟨ab b / (2 * L.hi), ab b / (2 * L.lo)⟩
  if 0 ≤ a then return (L, if 0 ≤ b then S else S.neg)
  if b = 0 then none else return (S, if 0 < b then L else L.neg)

private def cIvExp (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let ea ← expFast prec a
  return (ivMul ea (← trigReduced false b), ivMul ea (← trigReduced true b))

private def cIvTrigHyp (isHyp isCos : Bool) (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let (sa, ca, sb, cb) ←
    if isHyp then do pure (← sinhIv a, ← coshIv a, ← trigReduced true b, ← trigReduced false b)
    else do pure (← trigReduced true a, ← trigReduced false a, ← sinhIv b, ← coshIv b)
  return if isCos then (ivMul ca cb, if isHyp then ivMul sa sb else (ivMul sa sb).neg)
    else (ivMul sa cb, ivMul ca sb)

private def cIvLog (a b : Rat) : Option (Iv × Iv) := do
  if b = 0 ∧ a ≤ 0 then none
  let r2 := a * a + b * b
  if r2 ≤ 0 then none
  return ((← logIv r2).cmul (1 / 2), ← atan2Iv b a)

private def cDivCheck (f : Fmt) (a b c d : Rat) (tag : String) : M Unit := do
  let den := c * c + d * d
  if den < 4 * f.mn ∨ f.mx / 4 < den then throw s!"{tag} denominator may underflow or overflow"
  if f.mx / 4 < ab (a * c) + ab (b * d) ∨ f.mx / 4 < ab (b * c) + ab (a * d) then
    throw s!"{tag} numerator may overflow"

private def cNormSum (a b : Array Rat) : M Rat := do
  let mut S : Rat := 0
  for k in [:a.size] do S := S + (← sqrtHi (a[k]! * a[k]! + b[k]! * b[k]!))
  return S

private def cTanTanh (isHyp : Bool) (x y : Rat) : M ((Iv × Iv) × Rat) := do
  let sn ← opt "sin" (cIvTrigHyp isHyp false x y)
  let cs ← opt "cos" (cIvTrigHyp isHyp true x y)
  let w ← opt "tan" (cIvDiv sn cs)
  let sec2 ← opt "sec2" (cIvDiv (Iv.pt 1, Iv.pt 0) (cIvMul cs cs))
  pure (w, ← cMag sec2)

private def cLogBase (x y base : Rat) (nm : String) : M ((Iv × Iv) × Rat) := do
  let w0 ← opt "log" (cIvLog x y); let lb ← opt nm (logIv base)
  pure ((← opt "div" (ivDiv w0.1 lb), ← opt "div" (ivDiv w0.2 lb)), 1 / lb.lo)

private def cRsqrt (x y : Rat) : M (Iv × Iv) := do
  opt "rsqrt" (cIvDiv (Iv.pt 1, Iv.pt 0) (← opt "sqrt" (cIvSqrt x y)))

/-- Complex perturbation verdict helper shared by `kComplexTorch` and `More.kCSinh`. -/
def cJudgePert (r : Req) (f : Fmt) (boxes : List (Iv × Iv)) (dev : Rat) (extra : Rat := 0)
    (checkMax := true) : M Outcome := do
  if checkMax && boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then
    throw "complex result > max/8"
  let mag ← boxes.foldlM (fun m w => do return max m (← cMag w)) 0
  judgeC r boxes (Bounds.pertBound (f.ulp mag) u32 mag dev + Bounds.complexExtra u32 mag (f.ulp mag) + extra + f.tau)

/-- MLX `cu_*` and `c_*` complex ops (output is one part `part=0/1`, or real for `c_abs`). -/
def kComplexMlx (r : Req) (op : String) : M Outcome :=
  viaModel r fun f => do
    let u := f.u
    match op with
    | "c_abs" =>
      let a ← r.num "re"; let b ← r.num "im"
      evalVariantsIv f #[a, b] (fun v => opt "c_abs" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!)))
        fun mag => 4 * u * mag + 4 * f.ulp mag + f.tau
    | "c_multiply" =>
      let a ← r.num "re"; let b ← r.num "im"; let c ← r.num "re2"; let d ← r.num "im2"
      let part ← r.int "part"
      let az ← sqrtHi (a * a + b * b); let az2 ← sqrtHi (c * c + d * d)
      evalVariantsIv f #[a, b, c, d] (fun v => do
          let a' := v[0]!; let b' := v[1]!; let c' := v[2]!; let d' := v[3]!
          if f.mx / 4 < ab (a' * c') + ab (b' * d') ∨ f.mx / 4 < ab (b' * c') + ab (a' * d') then
            throw "c_multiply intermediate may overflow"
          pure (Iv.pt (if part = 0 then a' * c' + b' * d' else b' * c' - a' * d')))
        fun mag => 4 * u * az * az2 + 4 * f.ulp mag + f.tau
    | "c_divide" =>
      let a ← r.num "re"; let b ← r.num "im"; let c ← r.num "re2"; let d ← r.num "im2"
      let part ← r.int "part"
      let az ← sqrtHi (a * a + b * b); let az2 ← sqrtHi (c * c + d * d)
      if az2 < 1 / 10 ^ 20 then throw "c_divide near zero divisor"
      evalVariantsIv f #[a, b, c, d] (fun v => do
          let a' := v[0]!; let b' := v[1]!; let c' := v[2]!; let d' := v[3]!
          cDivCheck f a' b' c' d' "c_divide"
          let q ← opt "c_div" (cIvDiv (Iv.pt a', Iv.pt b') (Iv.pt c', Iv.pt d'))
          pure (if part = 0 then q.1 else q.2))
        fun mag => 16 * u * az / az2 + 4 * f.ulp mag + f.tau
    | "c_sum" | "c_cumsum" =>
      let re ← r.nums "re"; let im ← r.nums "im"; let part ← r.int "part"; let n := re.size
      if re.size ≠ im.size ∨ re.isEmpty then throw "bad c_sum lengths"
      evalVariants f (re ++ im) fun v => do
        let re' := v.extract 0 n; let im' := v.extract n (2 * n)
        let xs := if part = 0 then re' else im'; let s := rsum xs
        let A ← cNormSum re' im'
        if f.mx / 4 < A then throw "c_sum may overflow"
        pure (Iv.pt s, ((n + 2 : Nat) : Rat) * u * A + flushB f xs (xs.map ([·])) false + 4 * f.ulp (ab s) + f.tau)
    | "c_matmul" =>
      let re ← r.nums "re"; let im ← r.nums "im"; let re2 ← r.nums "re2"; let im2 ← r.nums "im2"
      let part ← r.int "part"; let n := re.size
      if im.size ≠ n ∨ re2.size ≠ n ∨ im2.size ≠ n ∨ n = 0 then throw "bad c_matmul lengths"
      evalVariants f (re ++ im ++ re2 ++ im2) fun v => do
        let re' := v.extract 0 n; let im' := v.extract n (2 * n)
        let re2' := v.extract (2 * n) (3 * n); let im2' := v.extract (3 * n) (4 * n)
        let mut s : Rat := 0; let mut A : Rat := 0
        let mut terms : Array Rat := #[]; let mut fs : Array (List Rat) := #[]
        for k in [:n] do
          let (t1, f1, t2, f2) := if part = 0 then
              (re'[k]! * re2'[k]!, [re'[k]!, re2'[k]!], -(im'[k]! * im2'[k]!), [im'[k]!, im2'[k]!])
            else (re'[k]! * im2'[k]!, [re'[k]!, im2'[k]!], im'[k]! * re2'[k]!, [im'[k]!, re2'[k]!])
          s := s + t1 + t2; terms := (terms.push t1).push t2; fs := (fs.push f1).push f2
          A := A + (← sqrtHi (re'[k]! * re'[k]! + im'[k]! * im'[k]!)) * (← sqrtHi (re2'[k]! * re2'[k]! + im2'[k]! * im2'[k]!))
        if f.mx / 4 < A then throw "c_matmul may overflow"
        pure (Iv.pt s, ((n + 4 : Nat) : Rat) * u * A + flushB f terms fs true + 4 * f.ulp (ab s) + f.tau)
    | _ =>
      let a ← r.num "re"; let b ← r.num "im"; let part ← r.int "part"
      evalVariants f #[a, b] fun v => do
        let x := v[0]!; let y := v[1]!; let zmag ← sqrtHi (x * x + y * y)
        let (w, zdf) ← match op with
          | "cu_exp" => let w ← opt "cu_exp" (cIvExp x y); pure (w, zmag * (← cMag w))
          | "cu_sin" => pure (← opt "cu_sin" (cIvTrigHyp false false x y), zmag * (← cMag (← opt "cu_cos" (cIvTrigHyp false true x y))))
          | "cu_cos" => pure (← opt "cu_cos" (cIvTrigHyp false true x y), zmag * (← cMag (← opt "cu_sin" (cIvTrigHyp false false x y))))
          | "cu_sinh" => pure (← opt "cu_sinh" (cIvTrigHyp true false x y), zmag * (← cMag (← opt "cu_cosh" (cIvTrigHyp true true x y))))
          | "cu_cosh" => pure (← opt "cu_cosh" (cIvTrigHyp true true x y), zmag * (← cMag (← opt "cu_sinh" (cIvTrigHyp true false x y))))
          | "cu_tan" => let (w, dm) ← cTanTanh false x y; pure (w, zmag * dm)
          | "cu_tanh" => let (w, dm) ← cTanTanh true x y; pure (w, zmag * dm)
          | "cu_log" => pure (← opt "log" (cIvLog x y), 1)
          | "cu_log1p" =>
            let w ← opt "log1p" (cIvLog (1 + x) y); let d ← sqrtHi ((1 + x) * (1 + x) + y * y)
            if d ≤ 0 then throw "log1p at -1" else pure (w, zmag / d)
          | "cu_log2" => cLogBase x y 2 "log2"
          | "cu_log10" => cLogBase x y 10 "log10"
          | "cu_rsqrt" => let w ← cRsqrt x y; pure (w, (← cMag w) / 2)
          | _ => throw s!"cu op {op} not modelled"
        let wm ← cMag w
        if wm > 10 ^ 30 then throw "cu result > 1e30 (loose)"
        let out := if part = 0 then w.1 else w.2
        pure (out, Bounds.cuBound u wm zdf 0 (f.ulp out.mag) + f.tau)

/-- PyTorch complex ops (`c_*`, `polar`, `complex_abs`). -/
def kComplexTorch (r : Req) (op : String) : M Outcome := do
  let f ← r.fmt; let u := f.u
  match op with
  | "c_abs" | "complex_abs" =>
    viaModel r fun f => do
      let a ← r.num "a"; let b ← r.num "b"
      evalVariantsIv f #[a, b] (fun v => opt "abs" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!)))
        fun mag => Bounds.pertBound (f.ulp mag) u32 mag (eps18 * mag) + f.tau
  | "c_angle" =>
    viaModel r fun f => do
      let a ← r.num "a"; let b ← r.num "b"; let bNeg := (← parseHex (← r.str "b")) >>> 63 == 1
      if f.ftz && f.sub b && decide (a < 0) then
        throw "c_angle of subnormal on negative real axis (FTZ sign-dependent)"
      evalVariantsIv f #[a, b] (fun v => opt "angle" (atan2IvSigned v[1]! v[0]! bNeg))
        fun mag => Bounds.pertBound (f.ulp mag) u32 mag (2 * eps18) + f.tau
  | "polar" =>
    let a ← r.num "a"; let b ← r.num "b"; let r_ := ab a
    let boxes ← (variants f #[r_, b]).mapM fun v => do
      pure ((← opt "cos" (trigReduced false v[1]!)).cmul v[0]!, (← opt "sin" (trigReduced true v[1]!)).cmul v[0]!)
    cJudgePert r f boxes (eps18 * r_ * (1 + ab b)) 0 (checkMax := false)
  | "c_sum" | "c_mean" | "c_cumsum" =>
    let a ← r.nums "a"; let b ← r.nums "b"; let K := a.size
    if a.size ≠ b.size ∨ a.isEmpty then throw "bad complex sum"
    let denom : Rat := if op == "c_mean" then K else 1
    let res ← (variants f (a ++ b)).mapM fun v => do
      let a' := v.extract 0 K; let b' := v.extract K (2 * K)
      let S ← cNormSum a' b'
      if f.mx / 8 < S then throw "complex sum may overflow"
      let fl := flushB f a' (a'.map ([·])) false + flushB f b' (b'.map ([·])) false
      pure ((Iv.pt (rsum a' / denom), Iv.pt (rsum b' / denom)),
            ((K + 8 : Nat) : Rat) * 2 * u * (S / denom) + fl / denom + 1 / 10 ^ 30 + f.tau)
    judgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_matmul" =>
    let a ← r.nums "a"; let b ← r.nums "b"; let c ← r.nums "c"; let e ← r.nums "e"; let K := a.size
    if b.size ≠ K ∨ c.size ≠ K ∨ e.size ≠ K ∨ K = 0 then throw "bad complex matmul"
    let res ← (variants f (a ++ b ++ c ++ e)).mapM fun v => do
      let a' := v.extract 0 K; let b' := v.extract K (2 * K)
      let c' := v.extract (2 * K) (3 * K); let e' := v.extract (3 * K) (4 * K)
      let mut sr : Rat := 0; let mut si : Rat := 0; let mut S : Rat := 0
      let mut tr : Array Rat := #[]; let mut fr : Array (List Rat) := #[]
      let mut ti : Array Rat := #[]; let mut fi : Array (List Rat) := #[]
      for k in [:K] do
        let p1 : Rat := a'[k]! * c'[k]!; let p2 : Rat := -(b'[k]! * e'[k]!)
        let p3 : Rat := a'[k]! * e'[k]!; let p4 : Rat := b'[k]! * c'[k]!
        sr := sr + p1 + p2; si := si + p3 + p4
        tr := (tr.push p1).push p2; fr := (fr.push [a'[k]!, c'[k]!]).push [b'[k]!, e'[k]!]
        ti := (ti.push p3).push p4; fi := (fi.push [a'[k]!, e'[k]!]).push [b'[k]!, c'[k]!]
        S := S + (← sqrtHi (a'[k]! * a'[k]! + b'[k]! * b'[k]!)) * (← sqrtHi (c'[k]! * c'[k]! + e'[k]! * e'[k]!))
      if f.mx / 8 < S then throw "complex matmul may overflow"
      pure ((Iv.pt sr, Iv.pt si), ((K + 8 : Nat) : Rat) * 2 * u * S + flushB f tr fr true + flushB f ti fi true + 1 / 10 ^ 30 + f.tau)
    judgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_prod" =>
    let a ← r.nums "a"; let b ← r.nums "b"; let K := a.size
    if a.size ≠ b.size ∨ a.isEmpty ∨ a.size > 1024 then throw "bad complex prod"
    let rel := max (((K + 8 : Nat) : Rat) * 2 * u) (powUp (1 + 2 * u) K - 1)
    let res ← (variants f (a ++ b)).mapM fun v => do
      let a' := v.extract 0 K; let b' := v.extract K (2 * K)
      let mut pr : Rat := 1; let mut pi : Rat := 0; let mut S : Rat := 1
      let mut worst : Rat := 1; let mut loMag : Rat := 1
      for k in [:K] do
        let ak ← sqrtHi (a'[k]! * a'[k]! + b'[k]! * b'[k]!); let zLo := max (ab a'[k]!) (ab b'[k]!)
        S := S * ak
        if ak > 1 then worst := worst * ak
        if 0 < zLo ∧ zLo < 1 then loMag := loMag * zLo
        if worst > f.mx / 8 ∨ loMag < f.mn * 2 then throw "complex partial product may overflow or underflow"
        let nr := pr * a'[k]! - pi * b'[k]!; pi := pr * b'[k]! + pi * a'[k]!; pr := nr
      if worst * (1 + rel) > f.mx / 2 ∨ loMag < f.mn * (1 + rel) then
        throw "complex partial product may overflow or underflow"
      pure ((Iv.pt pr, Iv.pt pi), rel * S + 1 / 10 ^ 30 + f.tau)
    judgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_mul" | "c_conj_mul" | "c_div" =>
    let a ← r.num "a"; let b ← r.num "b"; let c ← r.num "c"; let e ← r.num "e"
    let boxes ← (variants f #[a, b, c, e]).mapM fun v => do
      let z := (Iv.pt v[0]!, Iv.pt (if op == "c_conj_mul" then -v[1]! else v[1]!))
      let w := (Iv.pt v[2]!, Iv.pt v[3]!)
      if op == "c_div" then cDivCheck f v[0]! v[1]! v[2]! v[3]! "c_div"; opt "c_div" (cIvDiv z w)
      else pure (cIvMul z w)
    if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then throw "complex result > max/8"
    let mag ← boxes.foldlM (fun m w => do return max m (← cMag w)) 0
    cJudgePert r f boxes (2 * eps18 * mag) 0 (checkMax := false)
  | _ =>
    let a ← r.num "a"; let b ← r.num "b"
    if op ∈ ["c_exp", "c_expm1", "c_sin", "c_cos", "c_tanh", "c_sigmoid", "c_pow2"] ∧ (80 < ab a ∨ 80 < ab b) then
      throw "|Re z| or |Im z| > 80"
    let zmag ← sqrtHi (a * a + b * b)
    let res ← (variants f #[a, b]).mapM fun v => do
      let x := v[0]!; let y := v[1]!
      match op with
      | "c_square" => pure (cIvMul (Iv.pt x, Iv.pt y) (Iv.pt x, Iv.pt y), 2 * eps18 * zmag * zmag)
      | "c_reciprocal" =>
        let den := x * x + y * y
        if den < 4 * f.mn ∨ f.mx / 4 < den then throw "c_reciprocal denominator may underflow or overflow"
        let w ← opt "recip" (cIvDiv (Iv.pt 1, Iv.pt 0) (Iv.pt x, Iv.pt y))
        pure (w, eps18 * (← cMag w))
      | "c_sgn" =>
        if x = 0 ∧ y = 0 then pure ((Iv.pt 0, Iv.pt 0), 0)
        else
          let m ← opt "abs" (sqrtEncl prec (x * x + y * y))
          pure ((← opt "div" (ivDiv (Iv.pt x) m), ← opt "div" (ivDiv (Iv.pt y) m)), 2 * eps18)
      | "c_sqrt" => let w ← opt "sqrt" (cIvSqrt x y); pure (w, eps18 * (← cMag w))
      | "c_rsqrt" => let w ← cRsqrt x y; pure (w, eps18 * (← cMag w))
      | "c_exp" => let w ← opt "exp" (cIvExp x y); pure (w, eps18 * zmag * (← cMag w))
      | "c_expm1" =>
        let w0 ← opt "exp" (cIvExp x y)
        pure ((w0.1.sub (Iv.pt 1), w0.2), eps18 * zmag * (← cMag w0))
      | "c_log" => pure (← opt "log" (cIvLog x y), 2 * eps18)
      | "c_log1p" =>
        let w ← opt "log1p" (cIvLog (1 + x) y); let d ← sqrtHi ((1 + x) * (1 + x) + y * y)
        if d ≤ 0 then throw "log1p at -1" else pure (w, 2 * eps18 * zmag / d)
      | "c_log2" => let (w, s) ← cLogBase x y 2 "log2"; pure (w, 2 * eps18 * s)
      | "c_sin" | "c_cos" =>
        let w ← opt op (cIvTrigHyp false (op == "c_cos") x y)
        pure (w, eps18 * zmag * (← opt "cosh" (coshIv (ab y * (1 + eps18)))).hi)
      | "c_tanh" => let (w, dm) ← cTanTanh true x y; pure (w, eps18 * zmag * dm)
      | "c_sigmoid" =>
        let e ← opt "exp" (cIvExp (-x) (-y))
        let w ← opt "sigmoid" (cIvDiv (Iv.pt 1, Iv.pt 0) (e.1.plus (Iv.pt 1), e.2))
        let wm ← cMag w; pure (w, eps18 * zmag * wm * (1 + wm))
      | "c_pow2" =>
        let w := cIvMul (cIvMul (Iv.pt x, Iv.pt y) (Iv.pt x, Iv.pt y)) (← opt "sqrt" (cIvSqrt x y))
        pure (w, 3 * eps18 * (← cMag w))
      | _ => throw s!"torch complex op {op} not modelled"
    let boxes := res.map (·.1)
    if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then throw "complex result > max/8"
    let mag ← boxes.foldlM (fun m w => do return max m (← cMag w)) 0
    cJudgePert r f boxes (res.foldl (fun m p => max m p.2) 0) (pow2 (-40) * mag) (checkMax := false)

/-! ## Fused elementwise DAG interval evaluator (`kDag`, `Cmd.FuzzCheck`) -/

def ivAbs (I : Iv) : Iv :=
  if I.lo ≤ 0 ∧ 0 ≤ I.hi then ⟨0, max (-I.lo) I.hi⟩ else if I.hi < 0 then ⟨-I.hi, -I.lo⟩ else I

def ivMax (I J : Iv) : Iv := ⟨max I.lo J.lo, max I.hi J.hi⟩
def ivMin (I J : Iv) : Iv := ⟨min I.lo J.lo, min I.hi J.hi⟩

def ivWhereGt0 (C A B : Iv) : Iv :=
  if 0 < C.lo then A else if C.hi ≤ 0 then B else ⟨min A.lo B.lo, max A.hi B.hi⟩

def ivWiden (I : Iv) (e : Rat) : Iv := ⟨I.lo - e, I.hi + e⟩
def Fmt.exactIntLimit (f : Fmt) : Rat := pow2 (f.p : Int)

structure DagNode where
  op : String
  args : Array Nat
  deriving Repr

/-- Parse semicolon-separated `op:i0[:i1[:i2]]` node specifications. -/
def parseDag (s : String) : M (Array DagNode) := do
  if s.isEmpty then return #[]
  (s.splitOn ";").toArray.mapM fun part =>
    match part.splitOn ":" with
    | op :: rest => do
      let args ← rest.toArray.mapM fun tok => do
        let i ← parseInt tok
        if i < 0 then throw s!"negative dag arg {tok}" else pure i.toNat
      pure ⟨op, args⟩
    | [] => throw "empty dag node"

/-- Sound exact interval for one of the 11 `ALL_OPS` applied to interval operands `vals`. -/
def evalDagNodeRaw (vals : Array Iv) (nd : DagNode) : M Iv := do
  let arg (k : Nat) : M Iv := do
    let some idx := nd.args[k]? | throw s!"missing arg {k} for {nd.op}"
    let some v := vals[idx]? | throw s!"dag arg {idx} out of range for {nd.op}"
    return v
  match nd.op with
  | "abs" => return ivAbs (← arg 0)
  | "neg" => return (← arg 0).neg
  | "floor" => let I ← arg 0; return ⟨(I.lo.floor : Rat), (I.hi.floor : Rat)⟩
  | "ceil" => let I ← arg 0; return ⟨(I.lo.ceil : Rat), (I.hi.ceil : Rat)⟩
  | "sqrt_pos" =>
    let I := (ivAbs (← arg 0)).plus (Iv.pt 1)
    return ⟨(← opt "sqrt_pos lo" (sqrtEncl prec I.lo)).lo, (← opt "sqrt_pos hi" (sqrtEncl prec I.hi)).hi⟩
  | "add" => return (← arg 0).plus (← arg 1)
  | "sub" => return (← arg 0).sub (← arg 1)
  | "mul" => return ivMul (← arg 0) (← arg 1)
  | "maximum" => return ivMax (← arg 0) (← arg 1)
  | "minimum" => return ivMin (← arg 0) (← arg 1)
  | "where_gt0" => return ivWhereGt0 (← arg 0) (← arg 1) (← arg 2)
  | op => throw s!"unsupported dag op {op}"

def dagNodeSlack (f : Fmt) (exactInt : Bool) (op : String) (I : Iv) : Rat :=
  if exactInt then 0
  else match op with
    | "abs" | "neg" | "floor" | "ceil" | "maximum" | "minimum" | "where_gt0" => f.tau
    | _ => 2 * f.ulp I.mag + f.tau

def kDagModel (r : Req) (f : Fmt) : M Model := do
  let xs ← r.nums "x"; let nodes ← parseDag (← r.str "dag"); let outIdx ← r.nat "out"
  let exactInt := (r.kv.getD "exact" "0") == "1"; let lim := f.exactIntLimit
  let encl ← (variants f xs).mapM fun inp => do
    if exactInt then
      for v in inp do
        if v.den != 1 || lim < ab v then throw "exact-int input outside format exact integer range"
    let mut vals : Array Iv := inp.map Iv.pt
    for nd in nodes do
      if exactInt && (nd.op == "sqrt_pos" || nd.op == "mul") then
        throw s!"non-exact-int op {nd.op} in exact_int mode"
      let raw ← evalDagNodeRaw vals nd
      if exactInt then
        if raw.lo != raw.hi || raw.lo.den != 1 || lim < ab raw.lo then
          throw "exact-int intermediate outside format exact integer range"
        vals := vals.push raw
      else
        let w := ivWiden raw (dagNodeSlack f false nd.op raw)
        if f.mx < w.mag then throw "fused dag intermediate may overflow"
        vals := vals.push w
    match vals[outIdx]? with | some iv => pure iv | none => throw "dag output index out of range"
  let mag := enclMag encl; let B := if exactInt then 0 else f.ulp mag + f.tau
  if f.mx < mag + B then throw "fused dag output may overflow"
  return ⟨encl, B, true, f.mx, if exactInt then 0 else max (B / 16) (pow2 (-40) * max 1 mag)⟩

def kDag (r : Req) : M Outcome := viaModel r (kDagModel r ·)

/-! ## Top-level extended dispatcher (`checkExt`) -/

def checkExt (r : Req) : M Outcome := do
  match (← r.str "op").splitOn "." with
  | [lib, name] =>
    match name with
    | "ceil" | "floor" | "round" | "trunc" | "sign" | "sgn" | "frac" | "isfinite" | "signbit" =>
      kUnaryExact r name
    | "relu" | "relu6" | "hardtanh" | "hardshrink" | "softshrink" | "leaky_relu"
    | "hardsigmoid" | "hardswish" | "sin" | "cos" | "sinh" | "cosh" | "tanh"
    | "sigmoid" | "expit" | "silu" | "elu" | "celu" | "selu" | "softplus" | "log_sigmoid"
    | "mish" | "gelu_tanh" | "log1p" | "log2" | "log10" | "exp2"
    | "arctan" | "arcsin" | "arccos" | "arcsinh" | "arccosh" | "arctanh"
    | "tanhshrink" | "softsign" | "threshold" | "rrelu_eval" | "prelu" | "rad2deg"
    | "logit" | "entr" | "sinc" => viaModel r (kUnaryExt r · lib name)
    | "floor_divide" | "fmod" | "hypot" | "arctan2" | "atan2" | "power" | "float_power"
    | "lerp" | "addcmul" | "addcdiv" | "copysign" | "fmax" | "fmin" | "heaviside"
    | "isclose" | "ldexp" | "true_divide_int" | "xlogy" | "xlog1py" | "glu" => kBinaryExt r name
    | "promote_add" | "promote_sub" | "promote_mul"
    | "promote_maximum" | "promote_minimum" | "promote_where" => kPromote r name
    | "prod" | "cumprod" => kProd r
    | "var" | "std" => kVarStd r (name == "std")
    | "norm" => kNorm r
    | "cg_fma_where" | "cg_poly" | "cg_minmax" | "cg_cast" | "cg_square_div" => kCompiled r name
    | "fused_dag" => kDag r
    | "kron" | "outer" => kKronOuter r
    | "astype" => kAstype r
    | "fp_dequantize" => viaModel r fun f => do
        let v ← r.num "x"; let B := f.ulp (ab v) + f.tau
        numModelRefTol f [Iv.pt v] B (max (B / 16) (f.ulp (ab v) + f.tau))
    | "embedding" => kMove r
    | "avg_pool1d" | "avg_pool2d" | "avg_pool3d"
    | "adaptive_avg_pool1d" | "adaptive_avg_pool2d" | "adaptive_avg_pool3d" => kAvgPool r
    | "adaptive_max_pool1d" | "adaptive_max_pool2d" | "adaptive_max_pool3d" => kExt r true
    | "conv_general3d" | "conv_transpose1d" | "conv_transpose2d" | "conv_transpose3d" =>
      viaModel r (kDot r · .conv)
    | "cu_exp" | "cu_sin" | "cu_cos" | "cu_sinh" | "cu_cosh" | "cu_tan" | "cu_tanh"
    | "cu_log" | "cu_log2" | "cu_log10" | "cu_log1p" | "cu_rsqrt"
    | "c_multiply" | "c_divide" => kComplexMlx r name
    | "c_abs" | "c_sum" | "c_cumsum" | "c_matmul" =>
      if lib == "mlx" then kComplexMlx r name else kComplexTorch r name
    | "complex_abs" | "polar" | "c_angle" | "c_mul" | "c_conj_mul" | "c_div"
    | "c_reciprocal" | "c_square" | "c_pow2" | "c_sgn" | "c_sqrt" | "c_rsqrt"
    | "c_exp" | "c_expm1" | "c_log" | "c_log1p" | "c_log2" | "c_sin" | "c_cos"
    | "c_tanh" | "c_sigmoid" | "c_mean" | "c_prod" => kComplexTorch r name
    | _ => check r
  | _ => check r

end AIRLean.Fuzz
