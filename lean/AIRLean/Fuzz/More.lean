import AIRLean.Fuzz.Special
import AIRLean.Fuzz.SpecialVal
import AIRLean.Fuzz.OpsExt
import AIRLean.Bounds.Fuzz

/-!
# More ops for the fuzz check (W4-C)

The ops `Fuzz.Check` had no reference for, each with the exact value of one output element and
the bound of the fuzzer's check of that op (Python names in each definition; the formulas are
the definitions of `Bounds/Fuzz.lean` the fuzzer evaluates through `bounds_gen.py`). `checkAll` decides
them and falls back to `Fuzz.Check.check`; `lake exe airlean-bin fuzzcheck` answers with it.

* exact ops (`judgeExact`, `tolerance.cmp_exact`: NaN equals NaN, the sign of zero is ignored, a
  subnormal of a flushing format is 0): `scatter_reduce`, `m_scatter_set`, the backward of
  `hardtanh` / `relu6`, the indices of `max_pool` read after its backward, PyTorch's `remainder`
  with a finite dividend and an infinite divisor;
* fully masked attention rows (`sdpa`): the conventions the fuzzer accepts;
* numeric ops (`judge`): attention rows, `group_norm`, `irfft`, complex `sqrt` (MLX) and `sinh`
  (PyTorch, `judgeC`: the distance in the complex plane), `gammainc`, `polygamma(2, ·)`, `expm1`,
  `logaddexp`, the quantization round trip (MLX), `rms_norm` / `layer_norm`, the gradient of
  `cumsum` (MLX).

Every element is checked for each accepted input variant: the inputs as given and, for a
flushing format with subnormal inputs, flushed (Apple GPUs flush them; the fuzzer accepts both).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Values and exact comparison -/

/-- A value of the request: an integer of an integer or bool dtype as a number, or a float. -/
def Req.ev (r : Req) (k : String) : M FV := do
  if (intBits (← r.str "dt")).isSome then return .num ((← r.int k) : Rat)
  r.fv k

def Req.evs (r : Req) (k : String) : M (Array FV) := do
  if (intBits (← r.str "dt")).isSome then return (← r.ints k).map fun (i : Int) => FV.num (i : Rat)
  r.fvs k

/-- Equal for the fuzzer's exact comparison. -/
def evEq (f : Option Fmt) : FV → FV → Bool
  | .nan, .nan => true
  | .inf a, .inf b => a == b
  | .num a, .num b => match f with
    | some f => f.flush a == f.flush b
    | none => a == b
  | _, _ => false

def flushFV (f : Option Fmt) : FV → FV
  | .num q => match f with
    | some f => .num (f.flush q)
    | none => .num q
  | v => v

def fvNum : FV → Rat
  | .num q => q
  | _ => 0

/-- An exact op: `es` the exact values of the accepted input variants (the first one the inputs as
given, which the fuzzer's reference must equal). -/
def judgeExact (r : Req) (f : Option Fmt) (es : List FV) (what : String) : M Outcome := do
  let e ← match es with
    | e :: _ => pure e
    | [] => throw "no reference"
  if r.has "ref" then
    unless evEq f (← r.ev "ref") e do throw "the fuzzer's reference differs from the exact value"
  let g ← r.ev "gpu"
  let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := fvNum e, hi := fvNum e }
  return if es.any (evEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }

def Req.fmt (r : Req) : M Fmt := do
  match fmtOf (← r.str "dt") with
  | some f => pure f
  | none => throw "not a float type"

/-- The accepted input variants of a list of values. -/
def variants (f : Fmt) (xs : Array Rat) : List (Array Rat) :=
  if xs.all (fun x => f.flush x = x) then [xs] else [xs, xs.map f.flush]

/-! ## Activation backward (`ops_act_grad`) -/

/-- `g` strictly inside `(min, max)`, 0 elsewhere (PyTorch's CPU and CUDA kernels). -/
def kGradAct (r : Req) : M Outcome := do
  let f ← r.fmt
  let x ← r.num "x"
  let g ← r.num "g"
  let lo ← r.num "lo"
  let hi ← r.num "hi"
  let es := (variants f #[x, g]).map fun v => FV.num (if lo < v[0]! ∧ v[0]! < hi then v[1]! else 0)
  judgeExact r (some f) es "the gradient (g strictly inside (min, max), else 0)"

/-! ## Remainder with an infinite divisor (PyTorch) -/

/-- `torch.remainder` is "Python's modulus operation" (its documentation), whose result has the
sign of the divisor: a finite `x` over an infinite `y` gives `x` when `x` is zero or has `y`'s
sign, else `y` (Python: `-1.0 % inf == inf`). Exact. `none` for other inputs (`Fuzz.Check`'s
elementwise model). -/
def kRemInf (r : Req) : M (Option Outcome) := do
  match ← r.fv "x", ← r.fv "y" with
  | .num x, .inf neg =>
    let f ← r.fmt
    let e (a : Rat) : FV := if a = 0 ∨ decide (a < 0) = neg then .num a else .inf neg
    some <$> judgeExact r (some f) ((variants f #[x]).map (e ·[0]!)) "Python's modulus (the sign of the divisor)"
  | _, _ => return none

/-! ## Max-pooling indices (`ops_torch_grad`, read after the backward) -/

/-- The position of the window's maximum (the fuzzer draws distinct values). -/
def kPoolIdx (r : Req) : M Outcome := do
  let f ← r.fmt
  let xs ← r.nums "x"
  let pos ← r.ints "pos"
  if xs.size ≠ pos.size ∨ xs.isEmpty then throw "empty window or lengths differ"
  if xs.any (f.sub ·) && f.ftz then throw "subnormal inputs (flush to zero)"
  let m := xs.foldl max xs[0]!
  let top := (List.range xs.size).filter (fun k => xs[k]! = m)
  let e ← match top with
    | [k] => pure pos[k]!
    | _ => throw "the window's maximum is not unique"
  if r.has "ref" then
    unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact index"
  let g ← r.int "gpu"
  let o : Outcome := { verdict := .within, why := "the GPU index is the window's maximum", lo := e, hi := e }
  return if g = e then o else { o with verdict := .confirmed, why := s!"the GPU index {g} is not the position {e} of the window's maximum" }

/-! ## Scatter with a reduction (`ops_index.scatter_reduce_ref`) -/

/-- `amax`, `amin` (NaN outside the model) or `prod` of the values; a float product past the
largest finite rounds to infinity, an integer one wraps. -/
def reduceFV (dt red : String) (f : Option Fmt) (vs : List FV) : M FV := do
  match red with
  | "amax" | "amin" =>
    let xs ← vs.mapM (toXV "a value")
    let e := extreme (red == "amax") xs.toArray
    return match e with
      | .fin q => .num q
      | .ninf => .inf true
      | .pinf => .inf false
      | .nan => .nan
  | "prod" =>
    let qs ← vs.mapM fun
      | .num q => pure q
      | _ => throw "non-finite value in a product"
    let p := qs.foldl (· * ·) 1
    match intBits dt, f with
    | some (bits, signed), _ => return .num (wrap bits signed p.floor)
    | none, some f =>
      let mut hiMag : Rat := 1
      let mut loMag : Rat := 1
      let mut hasZero : Bool := false
      for q in qs do
        if q = 0 then
          hasZero := true
        else
          let aq := ab q
          if aq ≠ pow2 (flog2 aq) then throw "a product factor that is not a power of two"
          if aq > 1 then hiMag := hiMag * aq
          else if aq < 1 then loMag := loMag * aq
      if hasZero && decide (hiMag > f.mx) then throw "intermediate product may overflow with zero"
      if hiMag > f.mx ∧ ab p ≤ f.mx then throw "intermediate product may overflow"
      if loMag < f.mn then throw "intermediate product may underflow"
      return if f.mx < ab p then .inf (p < 0) else .num p
    | none, none => throw "unknown dtype"
  | _ => throw s!"reduction {red} not modelled"

/-- The element `t` along the axis: `self` reduced with the values whose index is `t`
(negative indices count from the end, `n` the axis length); `inc` = include_self. -/
def kScatRed (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let self ← r.ev "self"
  let t ← r.int "t"
  let n ← r.int "n"
  let idx ← r.ints "i"
  let vs ← r.evs "v"
  if idx.size ≠ vs.size then throw "index and value lines differ in length"
  let red ← r.str "red"
  let inc := (← r.str "inc") == "1"
  let hits := (List.range idx.size).filterMap fun (k : Nat) =>
    let ik : Int := idx[k]!
    if (if ik < 0 then ik + n else ik) = t then some vs[k]! else none
  let sub (v : FV) : Bool := match v, f with
    | .num q, some f => f.flush q ≠ q
    | _, _ => false
  let flush := sub self || hits.any sub
  let vars := if flush then [(self, hits), (flushFV f self, hits.map (flushFV f))] else [(self, hits)]
  let es ← vars.mapM fun (s, h) => do
    if h.isEmpty then return s
    reduceFV dt red f (if inc then s :: h else h)
  judgeExact r f es s!"the {red} of the {hits.length} update(s){if inc then " and the element" else ""}"

/-! ## Scatter (`ops_cov_mlx.scatter_ref`, `x[idx] = v`) -/

/-- The output element `w` (a flat index of `x`): the value written to it (`ti` the flat targets
of the updates), else `self`. -/
def kScatSet (r : Req) : M Outcome := do
  let f := fmtOf (← r.str "dt")
  let self ← r.ev "self"
  let w ← r.int "w"
  let ti ← r.ints "ti"
  let vs ← r.evs "v"
  if ti.size ≠ vs.size then throw "target and value lists differ in length"
  let hits := (List.range ti.size).filterMap fun k => if ti[k]! = w then some vs[k]! else none
  let e ← match hits with
    | [] => pure self
    | h :: rest => if rest.all (evEq f h) then pure h else throw "different values written to one element"
  judgeExact r f [e] (if hits.isEmpty then "the element (not written)" else "the value written")

/-! ## Numeric helpers -/

def u32 : Rat := pow2 (-24)
/-- The relative perturbation of `ops_torch_extra._pert_bound` (`64 u32`). -/
def eps18 : Rat := pow2 (-18)

def sqrtIvI (I : Iv) : Option Iv := do
  let a ← sqrtEncl prec (max 0 I.lo)
  let b ← sqrtEncl prec I.hi
  return ⟨a.lo, b.hi⟩

def sqrtHi (q : Rat) : M Rat := do
  match sqrtEncl prec (max 0 q) with
  | some I => pure I.hi
  | none => throw "sqrt enclosure failed"

def opt {α : Type} (what : String) : Option α → M α
  | some a => pure a
  | none => throw s!"{what} enclosure failed"

/-- `_pert_bound`: `16 ulp(|r|) + 64 u32 |r| + 2 dev`, `dev` an upper bound of the change of the
result when the inputs move by the relative `eps18`. -/
def pertB (f : Fmt) (R : Iv) (dev : Rat) : Rat := Bounds.pertBound (f.ulp R.mag) u32 R.mag dev

def numModel (f : Fmt) (encl : List Iv) (B : Rat) : M Model := do
  let mag := encl.foldl (fun m I => max m I.mag) 0
  if f.mx < mag + B then throw "the result may overflow"
  return ⟨encl, B, true, f.mx, B / 16⟩

/-! ## gammainc and polygamma (`ops_torch_extra`, mode `pert`) -/

/-- `P(a, x)`; `dev` from the monotonicity of `P` (increasing in `x`, decreasing in `a`):
over the box of perturbed inputs `P` lies between `P(a(1+ε), x(1-ε))` and `P(a(1-ε), x(1+ε))`.
The extra term is `_igamma_extra`. -/
def kGammainc (r : Req) (f : Fmt) : M Model := do
  let a ← r.num "x"
  let x ← r.num "y"
  if a ≤ 0 ∨ x ≤ 0 then throw "gammainc outside a > 0, x > 0"
  if f.flush a ≠ a ∨ f.flush x ≠ x then throw "subnormal inputs (flush to zero)"
  let P ← opt "gammainc" (gincIv a x)
  let P1 ← opt "gammainc" (gincIv (a * (1 - eps18)) (x * (1 + eps18)))
  let P2 ← opt "gammainc" (gincIv (a * (1 + eps18)) (x * (1 - eps18)))
  let small := if a < 1 then 8 / a else 0
  -- `2^-30 |P|`: the rounding of the fuzzer's float64 evaluations in `dev`
  numModel f [P] (pertB f P (P1.hi - P2.lo + pow2 (-30) * P.mag) + Bounds.igammaExtra u32 a x small P.mag + f.tau)

/-- `ψ''(x)`, `x > 0`; `dev` from `ψ''` increasing. -/
def kPsi2 (r : Req) (f : Fmt) : M Model := do
  let x ← r.num "x"
  if x ≤ 0 then throw "polygamma(2, x) for x ≤ 0 not modelled"
  if f.flush x ≠ x then throw "subnormal input (flush to zero)"
  let P ← opt "polygamma" (psi2Iv x)
  let Ph ← opt "polygamma" (psi2Iv (x * (1 + eps18)))
  let Pl ← opt "polygamma" (psi2Iv (x * (1 - eps18)))
  numModel f [P] (pertB f P (max (Ph.hi - P.lo) (P.hi - Pl.lo) + pow2 (-30) * P.mag) + f.tau)

/-! ## Complex sqrt (`ops_mlx_extra2.cu_bound`) -/

/-- The principal square root of `a + bi` without cancellation: `sqrt((|z| + |a|) / 2)` for the
larger part, `|b| / (2 ·)` for the other. For `a < 0` and `b = 0`, either sign of the imaginary
part (the sign of a zero `b` decides it). -/
def csqrt (a b : Rat) : Option (List (Iv × Iv)) := do
  if a = 0 ∧ b = 0 then return [(Iv.pt 0, Iv.pt 0)]
  let m ← sqrtEncl prec (a * a + b * b)
  let L ← sqrtIvI ⟨(m.lo + ab a) / 2, (m.hi + ab a) / 2⟩
  if L.lo ≤ 0 then none
  let S : Iv := ⟨ab b / (2 * L.hi), ab b / (2 * L.lo)⟩
  if 0 ≤ a then return [(L, if 0 ≤ b then S else S.neg)]
  if b = 0 then return [(S, L), (S, L.neg)]
  return [(S, if 0 < b then L else L.neg)]

/-- One part (`part` = 0: real, 1: imaginary) of `sqrt (re + im i)` in float32:
`64 u (|f(z)| + |z f'(z)|) + 4 ulp(r) = 96 u sqrt|z| + 4 ulp(r)`. -/
def kCuSqrt (r : Req) (f : Fmt) : M Model := do
  let a ← r.num "re"
  let b ← r.num "im"
  let part ← r.int "part"
  let parts ← (variants f #[a, b]).mapM fun v => opt "sqrt" (csqrt v[0]! v[1]!)
  let encl := parts.flatten.map fun (R, I) => if part = 0 then R else I
  let rz ← sqrtHi (← sqrtHi (a * a + b * b))
  let mag := encl.foldl (fun m I => max m I.mag) 0
  numModel f encl (Bounds.cuBound f.u rz (rz / 2) 0 (f.ulp mag) + f.tau)

/-! ## Complex sinh (`ops_torch_extra.complex_check`) -/

/-- The smallest squared distance from `(gr, gi)` to the box `R × I`. -/
def boxDist2 (gr gi : Rat) (R I : Iv) : Rat :=
  let dx := max 0 (max (R.lo - gr) (gr - R.hi))
  let dy := max 0 (max (I.lo - gi) (gi - I.hi))
  dx * dx + dy * dy

/-- A complex result: `ratio = |g - z| / B` (`tolerance._complex_ratios`). -/
def judgeC (r : Req) (boxes : List (Iv × Iv)) (B : Rat) : M Outcome := do
  let (R0, I0) ← match boxes with
    | b :: _ => pure b
    | [] => throw "no reference"
  if r.has "ref" then
    let rr ← r.num "ref"
    let ri ← r.num "ref_im"
    unless boxDist2 rr ri ⟨R0.lo - B / 16, R0.hi + B / 16⟩ ⟨I0.lo - B / 16, I0.hi + B / 16⟩ = 0 do
      throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
  let o : Outcome := { verdict := .within, why := "the GPU value is within the bound of the exact value",
                       lo := R0.lo, hi := R0.hi, bound := B }
  match ← r.fv "gpu", ← r.fv "gpu_im" with
  | .num gr, .num gi =>
    if boxes.all fun (R, I) => B * B < boxDist2 gr gi R I then
      return { o with verdict := .confirmed, why := "the GPU value is farther than the bound from the exact value" }
    return o
  | _, _ => return { o with verdict := .confirmed, why := "a non-finite GPU value where every evaluation in the model is finite" }

/-- `sinh (a + bi) = sinh a cos b + i cosh a sin b`. The fuzzer accepts any value when `|a|` or
`|b|` is above 80 or a part of the result above `max / 8`. Bound: `_pert_bound` plus the complex
terms, `32 ulp(|z|) + 128 u32 |z| + 2 dev`, with `dev ≤ ε |z| cosh(|a| (1 + ε))` (the derivative
`cosh` on the segment of perturbed inputs). -/
def kCSinh (r : Req) : M Outcome := do
  let f ← r.fmt
  let a ← r.num "a"
  let b ← r.num "b"
  if 80 < ab a ∨ 80 < ab b then throw "|Re z| or |Im z| above 80: the fuzzer accepts any value"
  let vs := variants f #[a, b]
  let boxes ← vs.mapM fun v => do
    let sa ← opt "sinh" (sinhIv v[0]!)
    let ca ← opt "cosh" (coshIv v[0]!)
    let sb ← opt "sin" (sinIv v[1]!)
    let cb ← opt "cos" (cosIv v[1]!)
    return (ivMul sa cb, ivMul ca sb)
  if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then
    throw "a part of the result above max / 8: the fuzzer accepts any value"
  let mag ← boxes.foldlM (fun m (R, I) => do return max m (← sqrtHi (R.mag * R.mag + I.mag * I.mag))) 0
  let zmag ← sqrtHi (a * a + b * b)
  let ch ← opt "cosh" (coshIv (ab a * (1 + eps18)))
  -- `2^-40 |z|`: the float64 rounding in the fuzzer's `dev`
  judgeC r boxes (Bounds.pertBound (f.ulp mag) u32 mag (eps18 * zmag * ch.hi) + Bounds.complexExtra u32 mag (f.ulp mag)
    + pow2 (-40) * mag + f.tau)

/-! ## irfft (`ops_mlx_grad.fft_vjp_bound`) -/

/-- `y_j = (1/n) [a_0 + 2 Σ_{1 ≤ k ≤ (n-1)/2} (a_k cos θ_k - b_k sin θ_k) + a_{n/2} (-1)^j]`,
`θ_k = 2π jk / n` (the input fit to `n / 2 + 1` frequencies; the last term for even `n`; the
imaginary parts of those two bins are ignored, `numpy.fft.irfft`). Bound
`(40 (log₂ N + 2) + 4N) u ‖·‖ + 10^-30`, `‖·‖ = sqrt(2/n Σ (a² + b²))` (the row's, or `nrm2`, the
fuzzer's float32 sum for its largest row: it only widens the bound). -/
def kIrfft (r : Req) (f : Fmt) : M Model := do
  let a ← r.nums "a"
  let b ← r.nums "b"
  let n ← r.nat "n"
  let j ← r.nat "j"
  if n = 0 ∨ a.size ≠ b.size ∨ a.isEmpty then throw "bad irfft request"
  if j ≥ n then throw "position out of range"
  let m := a.size
  let mut acc : Iv := Iv.pt a[0]!
  for k in [1:(n - 1) / 2 + 1] do
    if k < m then
      let q := j * k % n
      let t : Rat := 2 * ((if 2 * q > n then (q : Int) - n else q : Int) : Rat) / n
      let θ : Iv := if 0 ≤ t then ⟨piIv.lo * t, piIv.hi * t⟩ else ⟨piIv.hi * t, piIv.lo * t⟩
      let c ← opt "cos" (trigAt false θ.lo θ.hi)
      let s ← opt "sin" (trigAt true θ.lo θ.hi)
      acc := (acc.plus (c.cmul (2 * a[k]!))).plus (s.cmul (-2 * b[k]!))
  if n % 2 = 0 ∧ n / 2 < m then
    acc := acc.plus (Iv.pt (if j % 2 = 0 then a[n / 2]! else -a[n / 2]!))
  let y := acc.cmul (1 / n)
  let S := (Array.range m).foldl (fun s k => s + a[k]! * a[k]! + b[k]! * b[k]!) 0
  let S ← if r.has "nrm2" then do pure (max S (← r.num "nrm2")) else pure S
  -- the fuzzer forms the norm in float32: `(1 + 2^-20)` covers its three roundings
  let nrm := (← sqrtHi (2 * S / n)) * (1 + pow2 (-20))
  let N := max (max n m) 2
  let l2 ← match logIv N, logIv 2 with
    | some x, some l => pure (x.hi / l.lo)
    | _, _ => throw "log enclosure failed"
  numModel f [y] (Bounds.fftBound l2 N u32 nrm + 1 / 10 ^ 30 + f.tau)

/-! ## group_norm (`ops_torch_extra.norm_check`) -/

/-- `(x_j - μ) / sqrt(var + eps) · w + b` over the group `x`. Bound `|w| rel + 4u (|z w| + |b|)
+ 8 ulp(r)`, `rel = (n+8) u (m₁/σ)(1 + |z|) + (n+8) u |z| m₂ / σ²` (`m₁`, `m₂` the means of
`|x|`, `x²`). -/
def kGroupNorm (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"
  let j ← r.nat "j"
  let eps ← r.num "eps"
  let w0 ← if r.has "w" then r.num "w" else pure 1
  let b0 ← if r.has "b" then r.num "b" else pure 0
  if xs0.isEmpty ∨ j ≥ xs0.size then throw "bad group_norm request"
  if eps ≤ 0 then throw "eps not positive"
  let u := f.u
  let ms ← (variants f (xs0.push w0 |>.push b0)).mapM fun v => do
    let xs := v.extract 0 xs0.size
    let w := v[xs0.size]!
    let b := v[xs0.size + 1]!
    let n : Rat := xs.size
    let A := asum xs
    let M := xs.foldl (fun m x => max m (ab x)) 0
    let Sx2 := xs.foldl (fun s x => s + x * x) 0
    let vOvf := Bounds.varOvf n u M
    if f.mx ≤ Bounds.ovfBound n u 0 A ∨ f.mx ≤ Bounds.ovfBound n u u Sx2 ∨ f.mx ≤ vOvf then
      throw "a partial sum may overflow"
    let μ := rsum xs / n
    let S2 := xs.foldl (fun s x => s + (x - μ) * (x - μ)) 0
    let s2 := S2 / n + eps
    if f.mx ≤ (vOvf / n + eps) * (1 + u) ∨ f.mx ≤ s2 * (1 + u) then
      throw "variance plus eps may overflow"
    if f.ftz ∧ (s2 < 4 * f.mn ∨ xs.any (fun x =>
        (decide (x ≠ 0) && decide (x * x < 2 * f.mn)) ||
        (decide (x - μ ≠ 0) && decide ((x - μ) * (x - μ) < 2 * f.mn)))) then
      throw "variance or square may underflow under FTZ"
    let σ ← opt "sqrt" (sqrtEncl prec s2)
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let d := xs[j]! - μ
    let z : Iv := if 0 ≤ d then ⟨d / σ.hi, d / σ.lo⟩ else ⟨d / σ.lo, d / σ.hi⟩
    if f.mx ≤ z.mag * ab w * (1 + u) then throw "scaled output may overflow"
    let y := (z.cmul w).plus (Iv.pt b)
    let m1 := A / n
    let m2 := Sx2 / n
    let rel := Bounds.normRel n u (m1 / σ.lo) z.mag (m2 / s2)
    return (y, Bounds.normBound rel u z.mag (ab w) (ab b) (f.ulp y.mag) + f.tau)
  numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## Attention (`ops_nn.sdpa_check`) -/

/-- The softmax weights of the allowed scores, enclosed (`expFast`, rescaled by the maximum). -/
def softW (s : Array Rat) (use : Array Bool) : M (Array Iv) := do
  if s.size > maxRow then throw s!"row of {s.size} > {maxRow} values (too slow to enclose)"
  let ks := (List.range s.size).filter (use[·]!)
  let m ← match ks with
    | k :: _ => pure (ks.foldl (fun m i => max m s[i]!) s[k]!)
    | [] => throw "no allowed key"
  let E ← (List.range s.size).mapM fun k => do
    if use[k]! then opt "exp" (expFast rowPrec (s[k]! - m)) else pure (Iv.pt 0)
  let lo := E.foldl (fun a I => a + I.lo) (0 : Rat)
  let hi := E.foldl (fun a I => a + I.hi) (0 : Rat)
  if lo ≤ 0 then throw "the sum enclosure is not positive"
  return (E.map fun I => (⟨I.lo / hi, I.hi / lo⟩ : Iv)).toArray

/-- `Σ_k P_k v_k`. -/
def wsum (P : Array Iv) (v : Array Rat) : Iv :=
  (Array.range v.size).foldl (fun a k => a.plus (P[k]!.cmul v[k]!)) (Iv.pt 0)

/-- One output of attention: query `q` (`Dh` values), keys `k` (`T × Dh`), the output column of
the values `v` (`T`), `scale`, and the mask (`keep`: 0/1 per key; or `am`: the additive mask,
`-inf` hides a key). A row where every key is hidden: the fuzzer accepts NaN, 0, the mean of `v`
(relative `10^-2`) and the unmasked row (relative `2·10^-2`). Otherwise softmax: bound
`rel Σ P_k |v_k| + 4 ulp(r)`, `rel = 2 (exp(ε) - 1) + (T + 16) u`, `ε` twice the largest
`(Dh + 2) u A_k + 2u |s_k| (+ 2u |m_k|)` (`A_k = |scale| Σ_d |q_d k_kd|`). -/
def kSdpa (r : Req) : M Outcome := do
  let f ← r.fmt
  let q ← r.nums "q"
  let kk ← r.nums "k"
  let v ← r.nums "v"
  let sc ← r.num "scale"
  let T := v.size
  let Dh := q.size
  if Dh = 0 ∨ T = 0 ∨ kk.size ≠ T * Dh then throw "shapes differ"
  let (use, am, add) ← if r.has "keep" then do
      let ks ← r.ints "keep"
      if ks.size ≠ T then throw "mask length differs"
      pure (ks.map (· != 0), Array.replicate T (0 : Rat), false)
    else if r.has "am" then do
      let ms ← r.fvs "am"
      if ms.size ≠ T then throw "mask length differs"
      let p ← ms.mapM fun
        | .num x => pure (true, x)
        | .inf true => pure (false, (0 : Rat))
        | _ => throw "NaN or +inf in the mask"
      pure (p.map (·.1), p.map (·.2), true)
    else pure (Array.replicate T true, Array.replicate T (0 : Rat), false)
  let hasSub :=
    q.any (fun x => f.flush x != x) || kk.any (fun x => f.flush x != x) ||
    v.any (fun x => f.flush x != x) || (f.flush sc != sc) || am.any (fun x => f.flush x != x)
  let varList :=
    if hasSub then
      [(q, kk, v, sc, am), (q.map f.flush, kk.map f.flush, v.map f.flush, f.flush sc, am.map f.flush)]
    else
      [(q, kk, v, sc, am)]
  if ¬ use.any id then
    -- every key hidden
    if r.has "ref" then
      unless isNaN (← r.fv "ref") do throw "a fully masked row, and the fuzzer's reference is not NaN"
    let maskedVars ← varList.mapM fun (qv, kkv, vv, scv, amv) => do
      let dot (k : Nat) : Rat := (List.range Dh).foldl (fun a d => a + qv[d]! * kkv[k * Dh + d]!) 0
      let s := (Array.range T).map fun k => scv * dot k + amv[k]!
      let vm := rsum vv / T
      let P0 ← softW s (Array.replicate T true)
      let o0 := wsum P0 vv
      return (vm, o0)
    let o0First := match maskedVars with
      | (_, o0) :: _ => o0
      | [] => Iv.pt 0
    let near (g c tol : Rat) : Bool := ab (g - c) ≤ tol * (ab c + tol)
    let o : Outcome := { verdict := .within, why := "a fully masked row: an accepted convention" }
    match ← r.fv "gpu" with
    | .nan => return o
    | .num g =>
      let tol : Rat := 2 / 100
      let okVar := maskedVars.any fun (vm, o0) =>
        let w := tol * (o0.mag + tol)
        near g vm (1 / 100) || decide (o0.lo - w ≤ g ∧ g ≤ o0.hi + w)
      if decide (g = 0) || okVar then return o
      return { o with verdict := .confirmed, lo := o0First.lo, hi := o0First.hi,
                      why := "a fully masked row: neither NaN, 0, the mean of v nor the unmasked row" }
    | .inf _ => return { o with verdict := .confirmed, why := "a fully masked row: infinity" }
  let u := f.u
  let allowedKs := (List.range T).filter (use[·]!)
  let ms ← varList.mapM fun (qv, kkv, vv, scv, amv) => do
    let dot (k : Nat) : Rat := (List.range Dh).foldl (fun a d => a + qv[d]! * kkv[k * Dh + d]!) 0
    let dotAbs (k : Nat) : Rat := (List.range Dh).foldl (fun a d => a + ab qv[d]! * ab kkv[k * Dh + d]!) 0
    let A (k : Nat) : Rat := ab scv * dotAbs k
    if qv.any (fun x => decide (f.mx ≤ (1 + u) * ab scv * ab x)) then
      throw "a scaled query element may overflow"
    for k in allowedKs do
      let dOvf := Bounds.ovfBound Dh u u (dotAbs k)
      let scOvf := (1 + u) * Bounds.ovfBound Dh u u (A k)
      let scoreOvf := if scOvf = 0 then (if add then ab amv[k]! else 0)
        else (1 + u) * (scOvf + (if add then ab amv[k]! else 0))
      if f.mx ≤ dOvf ∨ (scOvf = 0 ∧ f.mx < scoreOvf) ∨ (scOvf ≠ 0 ∧ f.mx ≤ scoreOvf) then
        throw "an attention score may overflow"
    let s := (Array.range T).map fun k => scv * dot k + amv[k]!
    let P ← softW s use
    let O := wsum P vv
    -- When every allowed key has an identically zero dot product (every `q_d * k_{k,d} = 0`) and
    -- carries the same finite non-subnormal additive mask `am0`, every score `0 + am0 = am0` and
    -- every shifted score `am0 - am0 = 0` are exact in every IEEE rounding mode and reduction order.
    let exactUniform : Bool := add &&
      match allowedKs with
      | [] => false
      | k0 :: _ =>
        let am0 := amv[k0]!
        f.flush am0 == am0 && allowedKs.all fun k => dotAbs k == 0 && amv[k]! == am0
    let ds := if exactUniform then [0] else allowedKs.map fun k =>
      Bounds.sdpaDs (Dh : Nat) u (A k) (ab s[k]!) (if add then ab amv[k]! else 0)
    let e := 2 * ds.foldl max 0
    let em1 ← if e ≤ 1 then pure (e + e * e) else do
      match expHalve prec (min e 700) with
      | some I => pure (I.hi - 1)
      | none => throw "exp enclosure failed"
    -- `(1 + 2^-30)`: the fuzzer forms the weights in float64
    let Pv := (Array.range T).foldl (fun a k => a + P[k]!.hi * ab vv[k]!) 0 * (1 + pow2 (-30))
    return (O, Bounds.sdpaBound em1 (T : Nat) u Pv (f.ulp O.mag) + f.tau)
  viaModel r fun f => numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## expm1 and logaddexp (`ops_elem`) -/

/-- The ratio of consecutive terms of `(exp x - 1) / x = Σ_k x^k / (k + 1)!`. -/
def em1R (x : Rat) (j : Nat) : Rat := x / ((j : Rat) + 2)

def em1Ok (x : Rat) (k : Nat) : Bool := decide (2 * ab x ≤ (k : Rat) + 2)

theorem em1Ok_sound {x : Rat} {k : Nat} (h : em1Ok x k = true) :
    ∀ j, k ≤ j → 2 * ab (em1R x j) ≤ 1 := by
  intro j hj
  have h2 : 2 * ab x ≤ (k : Rat) + 2 := by simpa [em1Ok] using h
  have hkj : (k : Rat) ≤ (j : Rat) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    push_cast; have := Rat.natCast_nonneg (a := e); grind
  have hk0 := Rat.natCast_nonneg (a := k)
  have hpos : (0 : Rat) < (j : Rat) + 2 := by grind
  have e : ab (em1R x j) = ab x / ((j : Rat) + 2) := by
    unfold em1R
    rw [Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), ← Rat.div_def]
  rw [e]
  exact half_le hpos (by grind)

/-- `Σ_k x^k / (k + 1)!`: `gEncl` with a tail below `2^-88` (the sum is at least `0.78` for
`|x| ≤ 1/2`). -/
def em1S (x : Rat) : Option Iv := gEncl prec 1 (em1R x) (em1Ok x) (pow2 (-88)) 200

theorem em1S_sound {x : Rat} {I : Iv} (h : em1S x = some I) :
    ∃ n, ∀ m, I.Mem (gs 1 (em1R x) (n + m)) :=
  gEncl_sound (fun _ hk => em1Ok_sound hk) h

/-- `exp x - 1`: `x · em1S x` for `|x| ≤ 1/2` (relative precision however small `x` is); else
the `exp` enclosure minus 1 (then `|exp x - 1| ≥ 0.39`); `expFast` below `-128`. -/
def expm1Iv (x : Rat) : Option Iv := do
  if ab x ≤ 1/2 then return (← em1S x).cmul x
  if 128 < x then none
  let E ← if x < -128 then expFast prec x else expIv x
  return ⟨E.lo - 1, E.hi - 1⟩

/-- `log (exp x + exp y) = max x y + log (1 + exp (-|x - y|))` (`log` and `exp` increasing). -/
def logaddexpIv (x y : Rat) : Option Iv := do
  let e ← expFast prec (-(ab (x - y)))
  let l ← logIvI ⟨1 + max 0 e.lo, 1 + e.hi⟩
  return ⟨max x y + l.lo, max x y + l.hi⟩

/-- `expm1` and `logaddexp`, finite inputs (a NaN input of `expm1`: `kElemNaN`). Bound
(`ops_elem`): 16 ulp of the result, the library-function allowance of `elemUlps`, and for
`logaddexp` also `4u max(|x|, |y|)`: the documented form `max + log1p(exp(-|x - y|))` rounds
`x - y` (`2u max`) and adds `max` (`u |r|` within the ulps, so `4u max` with room). -/
def kElemX (r : Req) (op : String) : M Outcome := do
  match ← kElemNaN r op with
  | some o => return o
  | none => viaModel r fun f => do
    let x ← r.num "x"
    let y ← if op == "logaddexp" then r.num "y" else pure 0
    let encl ← (variants f #[x, y]).mapM fun v =>
      opt op (if op == "expm1" then expm1Iv v[0]! else logaddexpIv v[0]! v[1]!)
    let mag := encl.foldl (fun m I => max m I.mag) 0
    let B := 16 * f.ulp mag + (if op == "logaddexp" then 4 * f.u * max (ab x) (ab y) else 0) + f.tau
    numModel f encl B

/-! ## Quantization round trip (`ops_misc.quant_bound`) -/

/-- `mx.dequantize(mx.quantize(w))` (affine) at `w_j` of its group `x` (the values sharing a
scale and a bias), `b` bits, `n = 2^b - 1`. The documented scheme (`mx.quantize`: `s = (α - β) / n`
with `α`, `β` the group's maximum and minimum, `ŵ = round((w - β) / s)`) returns `w` within `s / 2`;
MLX's kernel (`affine_quantize`, MLX 0.32.5 and main) moves the scale so that the end of larger
magnitude, `e`, is a whole number `q₀ = round(e / s)` of steps from 0. A larger step keeps every
`w` within `s n / (2 (n - 1)) ≤ s n / (n + 1)` (`|e| ≥ n s / 2`, `n ≥ 3`); a smaller one has
`|q₀| > |e| / s ≥ n / 2`, so `|q₀| ≥ (n + 1) / 2` (`n` is odd), shrinks the step by at most
`s / (n + 1)` and leaves the far end within `s n / (n + 1)`. The roundings (float32 statistics, the scale stored and the product
and sum formed in the dtype) add at most `2.0002 (n + 1) u s + u (|w| + 2s) + 4.0001 n u₃₂ s`.
Bound: twice the fuzzer's `s (1 + 2^(b+1) u) + 4u (|min| + |w|) + 2 ulp(w)`, above that sum for
every format and `b ≤ 8`. Unchecked: `s` below `2^-22` (the kernel's scale floor `1e-7` may act)
and a range past the float32 maximum. -/
def kQuant (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"
  let j ← r.nat "j"
  let b ← r.nat "bits"
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ b < 2 ∨ 8 < b then throw "bad quantize request"
  let n : Rat := 2 ^ b - 1
  let u := f.u
  let ms ← (variants f xs0).mapM fun xs => do
    let hi := xs.foldl max xs[0]!
    let lo := xs.foldl min xs[0]!
    let s := (hi - lo) / n
    if s < pow2 (-22) then throw "a quantization step below 2^-22 (MLX's scale floor 1e-7 may act)"
    if pow2 127 ≤ hi - lo then throw "the group's range may overflow float32"
    let w := xs[j]!
    return (Iv.pt w, 2 * (s * (1 + pow2 (b + 1) * u) + 4 * u * (ab lo + ab w) + 2 * f.ulp w) + f.tau)
  numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## rms_norm and layer_norm (`ops_nn.rms_bound`, `ops_nn.ln_bound`) -/

/-- MLX's kernels (`rms_norm.metal`, `layer_norm.metal`: two passes for layer norm) accumulate in
float32 (`ops_nn._norm_u`). PyTorch documents no algorithm (2.9.1's MPS layer norm loses the
variance of rows with a large mean), so its norms are not modelled. -/
def normU (r : Req) (f : Fmt) : M Rat := do
  unless (← r.str "op").startsWith "mlx." do throw "only MLX's rms_norm / layer_norm are modelled"
  return min f.u u32

/-- `x_j / sqrt(mean(x²) + eps) · w` over the row `x`. Bound `Bounds.rmsBound` (for `rmsG < 1`).
Unchecked: an all-zero row with `eps = 0` (0/0), a sum of squares that may overflow
(`opbase.sum_overflows`). -/
def kRms (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"
  let j ← r.nat "j"
  let eps ← r.num "eps"
  let w0 ← if r.has "w" then r.num "w" else pure 1
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ eps < 0 then throw "bad rms_norm request"
  let ua ← normU r f
  let n : Rat := xs0.size
  let ms ← (variants f (xs0.push w0)).mapM fun v => do
    let xs := v.extract 0 xs0.size
    let w := v[xs0.size]!
    let S := xs.foldl (fun s x => s + x * x) 0
    if eps = 0 ∧ S = 0 then throw "an all-zero row with eps = 0 (0/0)"
    let sOvf := Bounds.ovfBound n f.u f.u S
    if f.mx ≤ sOvf ∨ f.mx ≤ (sOvf / n + eps) * (1 + f.u) then throw "a partial sum may overflow"
    let cnt : Rat := (xs.filter (fun x => x * x < 2 * f.mn)).size
    let g := Bounds.rmsG n ua S cnt eps f.tau
    if 1 ≤ g then throw "no bound (g ≥ 1)"
    if f.mx ≤ (S / n + eps) * (1 + g) then throw "mean square plus eps may overflow"
    let σ ← opt "sqrt" (sqrtEncl prec (S / n + eps))
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let p := xs[j]! * w
    let y : Iv := if 0 ≤ p then ⟨p / σ.hi, p / σ.lo⟩ else ⟨p / σ.lo, p / σ.hi⟩
    return (y, Bounds.rmsBound n ua f.u S cnt eps f.tau y.mag)
  numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-- `(x_j - μ) / sqrt(var + eps) · w + b` over the row `x` (two passes). Bound `Bounds.lnBound`
(for `lnG < 1`), with `1 / σ` and `|r|` at the top of their enclosures (it increases in both).
Unchecked (`ops_nn.norm_loose`): a sum or the variance that may overflow, a nonzero `|x| < 2^-102`
on a flushing format, and `lnG ≥ 1` (with `eps = 0`, a constant row: 0/0). -/
def kLn (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"
  let j ← r.nat "j"
  let eps ← r.num "eps"
  let w0 ← if r.has "w" then r.num "w" else pure 1
  let b0 ← if r.has "b" then r.num "b" else pure 0
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ eps < 0 then throw "bad layer_norm request"
  let ua ← normU r f
  let u := f.u
  let n : Rat := xs0.size
  let ms ← (variants f ((xs0.push w0).push b0)).mapM fun v => do
    let xs := v.extract 0 xs0.size
    let w := v[xs0.size]!
    let b := v[xs0.size + 1]!
    let A := asum xs
    let M := xs.foldl (fun m x => max m (ab x)) 0
    let vOvf := Bounds.varOvf n u M
    if f.mx ≤ Bounds.ovfBound n u 0 A ∨ f.mx ≤ vOvf ∨ f.mx ≤ (vOvf / n + eps) * (1 + u) then
      throw "a partial sum may overflow"
    if f.ftz ∧ xs.any (fun x => x ≠ 0 ∧ ab x < pow2 (-102)) then throw "terms below 2^-102 (a partial sum may flush)"
    let μ := rsum xs / n
    let S2 := xs.foldl (fun s x => s + (x - μ) * (x - μ)) 0
    if eps = 0 ∧ S2 = 0 then throw "a constant row with eps = 0 (0/0)"
    let δ := Bounds.meanErr n ua A + f.tau
    let phi := 2 * f.tau * (xs.filter (fun x => let t := max (ab (x - μ) - δ) 0; t * t < 4 * f.mn)).size
    let g := Bounds.lnG n ua A S2 phi eps f.tau
    if 1 ≤ g then throw "no bound (g ≥ 1)"
    if f.mx ≤ (S2 / n + eps) * (1 + g) then throw "variance plus eps may overflow"
    let σ ← opt "sqrt" (sqrtEncl prec (S2 / n + eps))
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let d := xs[j]! - μ
    let z : Iv := if 0 ≤ d then ⟨d / σ.hi, d / σ.lo⟩ else ⟨d / σ.lo, d / σ.hi⟩
    let y := (z.cmul w).plus (Iv.pt b)
    return (y, Bounds.lnBound n ua u A S2 phi eps f.tau (ab d) (1 / σ.lo) (ab w) y.mag)
  numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## The gradient of cumsum (`ops_mlx_grad.scan_bound`) -/

/-- `∂/∂x_j Σ_k c_k y_k` for `y = cumsum(x)` along the line (`c` the cotangent line, forward
order): `Σ c_k` over the `k ≥ j` (reverse: `k ≤ j`), `k = j` only when inclusive. Bound
`8 (L + 8) u Σ|c|` over the inclusive range, `+ 10^-30` (the fuzzer's: eight times the proved
sum bound of any evaluation order, so also a scan formed as an inclusive scan minus the element),
and the underflow allowance of the sum. -/
def kScanVjp (r : Req) (f : Fmt) : M Model := do
  let c0 ← r.nums "c"
  let j ← r.nat "j"
  let inc := (← r.str "inc") == "1"
  let rev := (← r.str "rev") == "1"
  let L := c0.size
  if j ≥ L then throw "position out of range"
  let side (k : Nat) : Bool := if rev then k < j else j < k
  let ms ← (variants f c0).mapM fun c => do
    let t := ((List.range L).filter (fun k => side k ∨ (inc ∧ k = j))).toArray.map (c[·]!)
    let sc := ((List.range L).filter (fun k => side k ∨ k = j)).foldl (fun a k => a + ab c[k]!) 0
    if f.mx ≤ Bounds.ovfBound L f.u 0 sc then throw "a partial sum may overflow"
    return (Iv.pt (rsum t), 8 * (L + 8) * f.u * sc + 1 / 10 ^ 30 + flushB f t (t.map ([·])) false + f.tau)
  numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## The op table -/

/-- `Check.check` and the ops of this file. -/
def checkAll (r : Req) : M Outcome := do
  let op ← r.str "op"
  match op.splitOn "." with
  | [_, name] =>
    match name with
    | "sdpa" => kSdpa r
    | "scatter_reduce" => kScatRed r
    | "m_scatter_set" => kScatSet r
    | "grad_hardtanh" | "grad_relu6" => kGradAct r
    | "grad_max_pool1d" | "grad_max_pool2d" | "grad_max_pool3d" => kPoolIdx r
    | "group_norm" =>
      match ← kNormSpecial r with
      | some o => pure o
      | none => viaModel r (kGroupNorm r ·)
    | "irfft_cdc" => viaModel r (kIrfft r ·)
    | "cu_sqrt" => viaModel r (kCuSqrt r ·)
    | "c_sinh" => kCSinh r
    | "gammainc" => viaModel r (kGammainc r ·)
    | "polygamma2" => viaModel r (kPsi2 r ·)
    | "expm1" | "logaddexp" =>
      match ← kElemSpecial r name with
      | some o => pure o
      | none => kElemX r name
    | "quantize" => viaModel r (kQuant r ·)
    | "rms_norm" | "rms_norm_wview" =>
      match ← kNormSpecial r with
      | some o => pure o
      | none => viaModel r (kRms r ·)
    | "layer_norm" | "layer_norm_wview" =>
      match ← kNormSpecial r with
      | some o => pure o
      | none => viaModel r (kLn r ·)
    | "cumsum_vjp" => viaModel r (kScanVjp r ·)
    | "remainder" => if op == "torch.remainder" then (do
        match ← kRemInf r with
        | some o => pure o
        | none =>
          match ← kElemSpecial r name with
          | some o => pure o
          | none => check r) else (do
        match ← kElemSpecial r name with
        | some o => pure o
        | none => check r)
    | "add" | "subtract" | "multiply" | "divide" | "square" | "maximum" | "minimum"
    | "abs" | "negative" | "reciprocal" | "sqrt" | "rsqrt" | "exp" | "log" =>
      match ← kElemSpecial r name with
      | some o => pure o
      | none => check r
    | "sum" | "mean" | "cumsum" | "u_sum" | "u_cumsum" =>
      match ← kSumSpecial r with
      | some o => pure o
      | none => check r
    | "max" | "min" | "cummax" | "cummin" =>
      match ← kExtSpecial r with
      | some o => pure o
      | none => check r
    | "logsumexp" =>
      match ← kLseSpecial r with
      | some o => pure o
      | none => check r
    | "softmax" | "log_softmax" =>
      match ← kSoftmaxSpecial r (name == "log_softmax") with
      | some o => pure o
      | none => check r
    | "matmul" | "addmm" | "gather_mm" | "segmented_mm" | "conv1d" | "conv2d" | "grad_conv1d" =>
      match ← kDotSpecial r with
      | some o => pure o
      | none => check r
    -- Value-movement, indexing, shape, comparison, uint, in-place, search, and order ops (ValueMove.lean)
    | "as_strided" | "diagonal" | "diag_embed" | "flip" | "flip_slice" | "pad"
    | "repeat" | "repeat_interleave" | "roll" | "tile" | "cat"
    | "channel_shuffle" | "pixel_shuffle" | "pixel_unshuffle"
    | "unfold" | "unfold2d" | "masked_select" | "copy_"
    | "nonzero" | "argwhere" | "triu_indices" => kMove r
    | "take" | "take_along_axis" | "take_flat" | "gather" | "index_select"
    | "m_take" | "m_take_along" | "m_gather" | "u_gather" => kLookup r
    | "put_along_axis" | "m_put_along" | "slice_update" | "scatter" | "u_scatter"
    | "index_put" | "index_copy_" | "index_fill_" | "masked_scatter" => kScatSet r
    | "at_add" | "scatter_add" | "index_add" | "index_add_" | "index_put_acc"
    | "u_scatter_add" | "u_index_add" | "put" =>
      if r.has "ti" then kScatSet r
      else if (intBits (← r.str "dt")).isSome then kIntExt r "scatter_sum"
      else viaModel r (kSum r · false)
    | "m_scatter_op" | "index_reduce_" =>
      if r.has "hits" then kIntExt r "scatter_sum"
      else if r.has "x" && !r.has "self" then viaModel r (kSum r · false)
      else kScatRed r
    | "where" | "where_bcast" | "where_promote" | "m_where"
    | "masked_fill" | "masked_fill_" => kSelect r
    | "tril" | "triu" => kTri r
    | "clip" | "clamp_t" => kClamp r
    | "nan_to_num" => kNanToNum r
    | "m_equal" | "m_not_equal" | "m_less" | "m_less_equal" | "m_greater" | "m_greater_equal"
    | "t_eq" | "t_ne" | "t_lt" | "t_le" | "t_gt" | "t_ge"
    | "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "u_eq" | "u_ne" => kCmp r
    | "m_logical_and" | "m_logical_or" | "m_logical_not"
    | "t_logical_and" | "t_logical_or" | "t_logical_xor"
    | "logical_and" | "logical_or" | "logical_xor" | "logical_not" => kLogic r
    | "u_add" => kInt r "add"
    | "u_sub" => kInt r "subtract"
    | "u_mul" => kInt r "multiply"
    | "u_maximum" => kInt r "maximum"
    | "u_minimum" => kIntExt r "minimum"
    | "u_bitwise_and" => kInt r "bitwise_and"
    | "u_bitwise_xor" => kInt r "bitwise_xor"
    | "u_bitwise_or" | "bitwise_or" => kIntExt r "bitwise_or"
    | "bitwise_not" => kIntExt r "bitwise_not"
    | "lshift" => kIntExt r "left_shift"
    | "rshift" => kIntExt r "right_shift"
    | "u_cast" => kIntExt r "cast"
    | "u_prod" | "u_cumprod" => kIntExt r "prod"
    | "u_any" => kAnyAll r false
    | "u_all" => kAnyAll r true
    | "t_gcd" | "gcd" => kIntExt r "gcd"
    | "t_lcm" | "lcm" => kIntExt r "lcm"
    | "m_divmod" =>
      if (← r.str "part") == "0" then kIntExt r "divmod_q" else kIntExt r "divmod_r"
    | "count_nonzero" | "u_count_nonzero" => kCountNZ r
    | "searchsorted" | "searchsorted_batched" | "bucketize" => kSearch r
    | "unique" => kUnique r
    | "topk" => if op == "mlx.topk" then kOrder r "topk_unordered" else kSort r
    | "topk_dt" => kSort r
    | "argpartition" => kOrder r "argpartition"
    | "kthvalue" => kOrder r "kthvalue"
    | "median" => if op == "mlx.median" then kOrder r "mlx_median" else kOrder r "median"
    | "median_dim" => kOrder r "median_dim"
    | "nanmedian_dim" => kOrder r "nanmedian_dim"
    | "mode" => kOrder r "mode"
    | "minmax" => if (← r.str "part") == "0" then kExt r false else kExt r true
    | _ => checkExt r
  | _ => checkExt r

def answerAll (line : String) : String := answerWith checkAll line

end AIRLean.Fuzz
