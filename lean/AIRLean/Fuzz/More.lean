import AIRLean.Fuzz.Special
import AIRLean.Fuzz.SpecialVal
import AIRLean.Fuzz.OpsExtDefs
import AIRLean.Bounds.Fuzz

/-!
# More ops for the fuzz check (W4-C)

Extends `Fuzz.Check` with exact ops (`judgeExact`), fully masked attention rows (`sdpa`),
numeric ops (`group_norm`, `irfft`, complex `sqrt`/`sinh`, `gammainc`, `polygamma(2, ·)`,
`expm1`, `logaddexp`, `quantize`, `rms_norm`/`layer_norm`, `cumsum_vjp`), and the top-level
`checkAll` / `answerAll` entrypoints used by `Cmd.FuzzCheck`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Values and exact comparison -/

def Req.ev (r : Req) (k : String) : M FV := do r.evAs (← r.str "dt") k
def Req.evs (r : Req) (k : String) : M (Array FV) := do r.evsAs (← r.str "dt") k

abbrev evEq := vmEq
abbrev flushFV := vmFlush
abbrev fvNum := vmNum

/-- An exact op: `es` the exact values of the accepted input variants (the first one the inputs as
given, which the fuzzer's reference must equal). -/
def judgeExact (r : Req) (f : Option Fmt) (es : List FV) (what : String) : M Outcome := do
  let e ← match es with | e :: _ => pure e | [] => throw "no reference"
  if r.has "ref" then
    unless evEq f (← r.ev "ref") e do throw "the fuzzer's reference differs from the exact value"
  let g ← r.ev "gpu"
  let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := fvNum e, hi := fvNum e }
  return if es.any (evEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }

/-! ## Activation backward, remainder with infinite divisor, max-pool indices, scatter -/

def kGradAct (r : Req) : M Outcome := do
  let f ← r.fmt; let x ← r.num "x"; let g ← r.num "g"; let lo ← r.num "lo"; let hi ← r.num "hi"
  let es := (variants f #[x, g]).map fun v => FV.num (if lo < v[0]! ∧ v[0]! < hi then v[1]! else 0)
  judgeExact r (some f) es "the gradient (g strictly inside (min, max), else 0)"

def kRemInf (r : Req) : M (Option Outcome) := do
  match ← r.fv "x", ← r.fv "y" with
  | .num x, .inf neg =>
    let f ← r.fmt
    let e (a : Rat) : FV := if a = 0 ∨ decide (a < 0) = neg then .num a else .inf neg
    some <$> judgeExact r (some f) ((variants f #[x]).map (e ·[0]!)) "Python's modulus (the sign of the divisor)"
  | _, _ => return none

def kPoolIdx (r : Req) : M Outcome := do
  let f ← r.fmt; let xs ← r.nums "x"; let pos ← r.ints "pos"
  if xs.size ≠ pos.size ∨ xs.isEmpty then throw "empty window or lengths differ"
  if xs.any (f.sub ·) && f.ftz then throw "subnormal inputs (flush to zero)"
  let m := xs.foldl max xs[0]!
  let e ← match (List.range xs.size).filter (fun k => xs[k]! = m) with
    | [k] => pure pos[k]!
    | _ => throw "the window's maximum is not unique"
  judgeIntList r [e] "the position of the window's maximum"

def reduceFV (dt red : String) (f : Option Fmt) (vs : List FV) : M FV := do
  match red with
  | "amax" | "amin" =>
    return xvToFV (extreme (red == "amax") (← vs.mapM (toXV "a value")).toArray)
  | "prod" =>
    let qs ← vs.mapM fun | .num q => pure q | _ => throw "non-finite value in a product"
    let p := qs.foldl (· * ·) 1
    match intBits dt, f with
    | some (bits, signed), _ => return .num (wrap bits signed p.floor)
    | none, some f =>
      let mut hiMag : Rat := 1; let mut loMag : Rat := 1; let mut hasZero : Bool := false
      for q in qs do
        if q = 0 then hasZero := true
        else
          let aq := ab q
          if aq ≠ pow2 (flog2 aq) then throw "a product factor that is not a power of two"
          if aq > 1 then hiMag := hiMag * aq else if aq < 1 then loMag := loMag * aq
      if hasZero && decide (hiMag > f.mx) then throw "intermediate product may overflow with zero"
      if hiMag > f.mx ∧ ab p ≤ f.mx then throw "intermediate product may overflow"
      if loMag < f.mn then throw "intermediate product may underflow"
      return if f.mx < ab p then .inf (p < 0) else .num p
    | none, none => throw "unknown dtype"
  | _ => throw s!"reduction {red} not modelled"

def kScatRed (r : Req) : M Outcome := do
  let dt ← r.str "dt"; let f := fmtOf dt
  let self ← r.ev "self"; let t ← r.int "t"; let n ← r.int "n"
  let idx ← r.ints "i"; let vs ← r.evs "v"
  if idx.size ≠ vs.size then throw "index and value lines differ in length"
  let red ← r.str "red"; let inc ← r.flag "inc"
  let hits := (List.range idx.size).filterMap fun k =>
    let ik := idx[k]!; if (if ik < 0 then ik + n else ik) = t then some vs[k]! else none
  let vars := if vmHasSub f (self :: hits) then [(self, hits), (flushFV f self, hits.map (flushFV f))] else [(self, hits)]
  let es ← vars.mapM fun (s, h) => if h.isEmpty then pure s else reduceFV dt red f (if inc then s :: h else h)
  judgeExact r f es s!"the {red} of the {hits.length} update(s){if inc then " and the element" else ""}"

def kScatSet (r : Req) : M Outcome := do
  let f := fmtOf (← r.str "dt"); let self ← r.ev "self"; let w ← r.int "w"
  let ti ← r.ints "ti"; let vs ← r.evs "v"
  if ti.size ≠ vs.size then throw "target and value lists differ in length"
  let hits := (List.range ti.size).filterMap fun k => if ti[k]! = w then some vs[k]! else none
  let e ← match hits with
    | [] => pure self
    | h :: rest => if rest.all (evEq f h) then pure h else throw "different values written to one element"
  judgeExact r f [e] (if hits.isEmpty then "the element (not written)" else "the value written")

/-! ## Numeric ops: gammainc, polygamma, complex sqrt/sinh, irfft -/

def pertB (f : Fmt) (R : Iv) (dev : Rat) : Rat := Bounds.pertBound (f.ulp R.mag) u32 R.mag dev

def kGammainc (r : Req) (f : Fmt) : M Model := do
  let a ← r.num "x"; let x ← r.num "y"
  if a ≤ 0 ∨ x ≤ 0 then throw "gammainc outside a > 0, x > 0"
  if f.flush a ≠ a ∨ f.flush x ≠ x then throw "subnormal inputs (flush to zero)"
  let P ← opt "gammainc" (gincIv a x)
  let P1 ← opt "gammainc" (gincIv (a * (1 - eps18)) (x * (1 + eps18)))
  let P2 ← opt "gammainc" (gincIv (a * (1 + eps18)) (x * (1 - eps18)))
  let small := if a < 1 then 8 / a else 0
  numModel f [P] (pertB f P (P1.hi - P2.lo + pow2 (-30) * P.mag) + Bounds.igammaExtra u32 a x small P.mag + f.tau)

def kPsi2 (r : Req) (f : Fmt) : M Model := do
  let x ← r.num "x"
  if x ≤ 0 then throw "polygamma(2, x) for x ≤ 0 not modelled"
  if f.flush x ≠ x then throw "subnormal input (flush to zero)"
  let P ← opt "polygamma" (psi2Iv x)
  let Ph ← opt "polygamma" (psi2Iv (x * (1 + eps18)))
  let Pl ← opt "polygamma" (psi2Iv (x * (1 - eps18)))
  numModel f [P] (pertB f P (max (Ph.hi - P.lo) (P.hi - Pl.lo) + pow2 (-30) * P.mag) + f.tau)

def csqrt (a b : Rat) : Option (List (Iv × Iv)) := do
  if a = 0 ∧ b = 0 then return [(Iv.pt 0, Iv.pt 0)]
  let m ← sqrtEncl prec (a * a + b * b)
  let L ← sqrtIvI ⟨(m.lo + ab a) / 2, (m.hi + ab a) / 2⟩
  if L.lo ≤ 0 then none
  let S : Iv := ⟨ab b / (2 * L.hi), ab b / (2 * L.lo)⟩
  if 0 ≤ a then return [(L, if 0 ≤ b then S else S.neg)]
  if b = 0 then return [(S, L), (S, L.neg)]
  return [(S, if 0 < b then L else L.neg)]

def kCuSqrt (r : Req) (f : Fmt) : M Model := do
  let a ← r.num "re"; let b ← r.num "im"; let part ← r.int "part"
  let parts ← (variants f #[a, b]).mapM fun v => opt "sqrt" (csqrt v[0]! v[1]!)
  let encl := parts.flatten.map fun (R, I) => if part = 0 then R else I
  let rz ← sqrtHi (← sqrtHi (a * a + b * b))
  numModel f encl (Bounds.cuBound f.u rz (rz / 2) 0 (f.ulp (enclMag encl)) + f.tau)

def kCSinh (r : Req) : M Outcome := do
  let f ← r.fmt; let a ← r.num "a"; let b ← r.num "b"
  if 80 < ab a ∨ 80 < ab b then throw "|Re z| or |Im z| above 80: the fuzzer accepts any value"
  let boxes ← (variants f #[a, b]).mapM fun v => do
    let sa ← opt "sinh" (sinhIv v[0]!); let ca ← opt "cosh" (coshIv v[0]!)
    let sb ← opt "sin" (sinIv v[1]!); let cb ← opt "cos" (cosIv v[1]!)
    pure (ivMul sa cb, ivMul ca sb)
  if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then
    throw "a part of the result above max / 8: the fuzzer accepts any value"
  let mag ← boxes.foldlM (fun m w => do return max m (← cMag w)) 0
  let ch ← opt "cosh" (coshIv (ab a * (1 + eps18)))
  cJudgePert r f boxes (eps18 * (← sqrtHi (a * a + b * b)) * ch.hi) (pow2 (-40) * mag) (checkMax := false)

def kIrfft (r : Req) (f : Fmt) : M Model := do
  let a ← r.nums "a"; let b ← r.nums "b"; let n ← r.nat "n"; let j ← r.nat "j"
  if n = 0 ∨ a.size ≠ b.size ∨ a.isEmpty then throw "bad irfft request"
  if j ≥ n then throw "position out of range"
  let m := a.size; let mut acc : Iv := Iv.pt a[0]!
  for k in [1:(n - 1) / 2 + 1] do
    if k < m then
      let q := j * k % n
      let t : Rat := 2 * ((if 2 * q > n then (q : Int) - n else q : Int) : Rat) / n
      let θ := piIv.cmul t
      let c ← opt "cos" (trigAt false θ.lo θ.hi)
      let s ← opt "sin" (trigAt true θ.lo θ.hi)
      acc := (acc.plus (c.cmul (2 * a[k]!))).plus (s.cmul (-2 * b[k]!))
  if n % 2 = 0 ∧ n / 2 < m then
    acc := acc.plus (Iv.pt (if j % 2 = 0 then a[n / 2]! else -a[n / 2]!))
  let S0 := (Array.range m).foldl (fun s k => s + a[k]! * a[k]! + b[k]! * b[k]!) 0
  let S ← if r.has "nrm2" then pure (max S0 (← r.num "nrm2")) else pure S0
  let nrm := (← sqrtHi (2 * S / n)) * (1 + pow2 (-20))
  let N := max (max n m) 2
  let l2 := (← opt "log" (logIv N)).hi / (← opt "log" (logIv 2)).lo
  numModel f [acc.cmul (1 / n)] (Bounds.fftBound l2 N u32 nrm + 1 / 10 ^ 30 + f.tau)

/-! ## Normalization (`group_norm`, `rms_norm`, `layer_norm`) -/

def normU (r : Req) (f : Fmt) : M Rat := do
  unless (← r.str "op").startsWith "mlx." do throw "only MLX's rms_norm / layer_norm are modelled"
  return min f.u u32

def kGroupNorm (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"; let j ← r.nat "j"; let eps ← r.num "eps"
  let w0 ← r.optNum "w" 1; let b0 ← r.optNum "b" 0
  if xs0.isEmpty ∨ j ≥ xs0.size then throw "bad group_norm request"
  if eps ≤ 0 then throw "eps not positive"
  let u := f.u
  evalVariants f ((xs0.push w0).push b0) fun v => do
    let xs := v.extract 0 xs0.size; let w := v[xs0.size]!; let b := v[xs0.size + 1]!
    let n : Rat := xs.size; let A := asum xs; let Sx2 := sumSq xs; let vOvf := Bounds.varOvf n u (maxAbs xs)
    if f.mx ≤ Bounds.ovfBound n u 0 A ∨ f.mx ≤ Bounds.ovfBound n u u Sx2 ∨ f.mx ≤ vOvf then
      throw "a partial sum may overflow"
    let μ := rsum xs / n; let s2 := sumSqDiff xs μ / n + eps
    if f.mx ≤ (vOvf / n + eps) * (1 + u) ∨ f.mx ≤ s2 * (1 + u) then throw "variance plus eps may overflow"
    if f.ftz ∧ (s2 < 4 * f.mn ∨ xs.any (fun x =>
        (decide (x ≠ 0) && decide (x * x < 2 * f.mn)) ||
        (decide (x - μ ≠ 0) && decide ((x - μ) * (x - μ) < 2 * f.mn)))) then
      throw "variance or square may underflow under FTZ"
    let σ ← opt "sqrt" (sqrtEncl prec s2)
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let z := divPosIv (xs[j]! - μ) σ
    if f.mx ≤ z.mag * ab w * (1 + u) then throw "scaled output may overflow"
    let y := (z.cmul w).plus (Iv.pt b)
    let rel := Bounds.normRel n u ((A / n) / σ.lo) z.mag ((Sx2 / n) / s2)
    pure (y, Bounds.normBound rel u z.mag (ab w) (ab b) (f.ulp y.mag) + f.tau)

def kRms (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"; let j ← r.nat "j"; let eps ← r.num "eps"; let w0 ← r.optNum "w" 1
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ eps < 0 then throw "bad rms_norm request"
  let ua ← normU r f; let n : Rat := xs0.size
  evalVariants f (xs0.push w0) fun v => do
    let xs := v.extract 0 xs0.size; let w := v[xs0.size]!; let S := sumSq xs
    if eps = 0 ∧ S = 0 then throw "an all-zero row with eps = 0 (0/0)"
    let sOvf := Bounds.ovfBound n f.u f.u S
    if f.mx ≤ sOvf ∨ f.mx ≤ (sOvf / n + eps) * (1 + f.u) then throw "a partial sum may overflow"
    let cnt : Rat := (xs.filter (fun x => x * x < 2 * f.mn)).size
    let g := Bounds.rmsG n ua S cnt eps f.tau
    if 1 ≤ g then throw "no bound (g ≥ 1)"
    if f.mx ≤ (S / n + eps) * (1 + g) then throw "mean square plus eps may overflow"
    let σ ← opt "sqrt" (sqrtEncl prec (S / n + eps))
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let y := divPosIv (xs[j]! * w) σ
    pure (y, Bounds.rmsBound n ua f.u S cnt eps f.tau y.mag)

def kLn (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"; let j ← r.nat "j"; let eps ← r.num "eps"
  let w0 ← r.optNum "w" 1; let b0 ← r.optNum "b" 0
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ eps < 0 then throw "bad layer_norm request"
  let ua ← normU r f; let u := f.u; let n : Rat := xs0.size
  evalVariants f ((xs0.push w0).push b0) fun v => do
    let xs := v.extract 0 xs0.size; let w := v[xs0.size]!; let b := v[xs0.size + 1]!
    let A := asum xs; let vOvf := Bounds.varOvf n u (maxAbs xs)
    if f.mx ≤ Bounds.ovfBound n u 0 A ∨ f.mx ≤ vOvf ∨ f.mx ≤ (vOvf / n + eps) * (1 + u) then
      throw "a partial sum may overflow"
    if f.ftz ∧ xs.any (fun x => x ≠ 0 ∧ ab x < pow2 (-102)) then throw "terms below 2^-102 (a partial sum may flush)"
    let μ := rsum xs / n; let S2 := sumSqDiff xs μ
    if eps = 0 ∧ S2 = 0 then throw "a constant row with eps = 0 (0/0)"
    let δ := Bounds.meanErr n ua A + f.tau
    let phi := 2 * f.tau * (xs.filter (fun x => let t := max (ab (x - μ) - δ) 0; t * t < 4 * f.mn)).size
    let g := Bounds.lnG n ua A S2 phi eps f.tau
    if 1 ≤ g then throw "no bound (g ≥ 1)"
    if f.mx ≤ (S2 / n + eps) * (1 + g) then throw "variance plus eps may overflow"
    let σ ← opt "sqrt" (sqrtEncl prec (S2 / n + eps))
    if σ.lo ≤ 0 then throw "sigma enclosure not positive"
    let d := xs[j]! - μ; let y := ((divPosIv d σ).cmul w).plus (Iv.pt b)
    pure (y, Bounds.lnBound n ua u A S2 phi eps f.tau (ab d) (1 / σ.lo) (ab w) y.mag)

/-! ## Attention (`ops_nn.sdpa_check`) -/

def softW (s : Array Rat) (use : Array Bool) : M (Array Iv) := do
  if s.size > maxRow then throw s!"row of {s.size} > {maxRow} values (too slow to enclose)"
  let ks := (List.range s.size).filter (use[·]!)
  let m ← match ks with | k :: _ => pure (ks.foldl (fun m i => max m s[i]!) s[k]!) | [] => throw "no allowed key"
  let E ← (List.range s.size).mapM fun k => if use[k]! then opt "exp" (expFast rowPrec (s[k]! - m)) else pure (Iv.pt 0)
  let lo := E.foldl (fun a I => a + I.lo) (0 : Rat); let hi := E.foldl (fun a I => a + I.hi) (0 : Rat)
  if lo ≤ 0 then throw "the sum enclosure is not positive"
  return (E.map fun I => (⟨I.lo / hi, I.hi / lo⟩ : Iv)).toArray

def wsum (P : Array Iv) (v : Array Rat) : Iv :=
  (Array.range v.size).foldl (fun a k => a.plus (P[k]!.cmul v[k]!)) (Iv.pt 0)

def kSdpa (r : Req) : M Outcome := do
  let f ← r.fmt; let q ← r.nums "q"; let kk ← r.nums "k"; let v ← r.nums "v"; let sc ← r.num "scale"
  let T := v.size; let Dh := q.size
  if Dh = 0 ∨ T = 0 ∨ kk.size ≠ T * Dh then throw "shapes differ"
  let (use, am, add) ← if r.has "keep" then do
      let ks ← r.ints "keep"; if ks.size ≠ T then throw "mask length differs"
      pure (ks.map (· != 0), Array.replicate T (0 : Rat), false)
    else if r.has "am" then do
      let ms ← r.fvs "am"; if ms.size ≠ T then throw "mask length differs"
      let p ← ms.mapM fun | .num x => pure (true, x) | .inf true => pure (false, (0 : Rat)) | _ => throw "NaN or +inf in the mask"
      pure (p.map (·.1), p.map (·.2), true)
    else pure (Array.replicate T true, Array.replicate T (0 : Rat), false)
  let hasSub :=
    q.any (fun x => f.flush x != x) || kk.any (fun x => f.flush x != x) ||
    v.any (fun x => f.flush x != x) || (f.flush sc != sc) || am.any (fun x => f.flush x != x)
  let varList := if hasSub then
      [(q, kk, v, sc, am), (q.map f.flush, kk.map f.flush, v.map f.flush, f.flush sc, am.map f.flush)]
    else [(q, kk, v, sc, am)]
  if ¬ use.any id then
    if r.has "ref" then
      unless isNaN (← r.fv "ref") do throw "a fully masked row, and the fuzzer's reference is not NaN"
    let maskedVars ← varList.mapM fun (qv, kkv, vv, scv, amv) => do
      let s := (Array.range T).map fun k => scv * ((List.range Dh).foldl (fun a d => a + qv[d]! * kkv[k * Dh + d]!) 0) + amv[k]!
      return (rsum vv / T, wsum (← softW s (Array.replicate T true)) vv)
    let o0First := (maskedVars.head?.map (·.2)).getD (Iv.pt 0)
    let o : Outcome := { verdict := .within, why := "a fully masked row: an accepted convention" }
    match ← r.fv "gpu" with
    | .nan => return o
    | .num g =>
      let tol : Rat := 2 / 100
      let okVar := maskedVars.any fun (vm, o0) =>
        let w := tol * (o0.mag + tol)
        decide (ab (g - vm) ≤ (1 / 100) * (ab vm + 1 / 100)) || decide (o0.lo - w ≤ g ∧ g ≤ o0.hi + w)
      if decide (g = 0) || okVar then return o
      return { o with verdict := .confirmed, lo := o0First.lo, hi := o0First.hi,
                      why := "a fully masked row: neither NaN, 0, the mean of v nor the unmasked row" }
    | .inf _ => return { o with verdict := .confirmed, why := "a fully masked row: infinity" }
  let u := f.u; let allowedKs := (List.range T).filter (use[·]!)
  let ms ← varList.mapM fun (qv, kkv, vv, scv, amv) => do
    let dot (k : Nat) : Rat := (List.range Dh).foldl (fun a d => a + qv[d]! * kkv[k * Dh + d]!) 0
    let dotAbs (k : Nat) : Rat := (List.range Dh).foldl (fun a d => a + ab qv[d]! * ab kkv[k * Dh + d]!) 0
    let A (k : Nat) : Rat := ab scv * dotAbs k
    if qv.any (fun x => decide (f.mx ≤ (1 + u) * ab scv * ab x)) then throw "a scaled query element may overflow"
    for k in allowedKs do
      let scOvf := (1 + u) * Bounds.ovfBound Dh u u (A k)
      let amk := if add then ab amv[k]! else 0
      let scoreOvf := if scOvf = 0 then amk else (1 + u) * (scOvf + amk)
      if f.mx ≤ Bounds.ovfBound Dh u u (dotAbs k) ∨ (scOvf = 0 ∧ f.mx < scoreOvf) ∨ (scOvf ≠ 0 ∧ f.mx ≤ scoreOvf) then
        throw "an attention score may overflow"
    let s := (Array.range T).map fun k => scv * dot k + amv[k]!
    let P ← softW s use; let O := wsum P vv
    let exactUniform : Bool := add && match allowedKs with
      | [] => false
      | k0 :: _ => let am0 := amv[k0]!; f.flush am0 == am0 && allowedKs.all fun k => dotAbs k == 0 && amv[k]! == am0
    let ds := if exactUniform then [0] else allowedKs.map fun k =>
      Bounds.sdpaDs (Dh : Nat) u (A k) (ab s[k]!) (if add then ab amv[k]! else 0)
    let e := 2 * ds.foldl max 0
    let em1 ← if e ≤ 1 then pure (e + e * e) else do pure ((← opt "exp" (expHalve prec (min e 700))).hi - 1)
    let Pv := (Array.range T).foldl (fun a k => a + P[k]!.hi * ab vv[k]!) 0 * (1 + pow2 (-30))
    return (O, Bounds.sdpaBound em1 (T : Nat) u Pv (f.ulp O.mag) + f.tau)
  viaModel r fun f => numModel f (ms.map (·.1)) (ms.foldl (fun m p => max m p.2) 0)

/-! ## expm1, logaddexp, quantization round trip, cumsum VJP -/

def em1R (x : Rat) (j : Nat) : Rat := x / ((j : Rat) + 2)
def em1Ok (x : Rat) (k : Nat) : Bool := decide (2 * ab x ≤ (k : Rat) + 2)

theorem em1Ok_sound {x : Rat} {k : Nat} (h : em1Ok x k = true) :
    ∀ j, k ≤ j → 2 * ab (em1R x j) ≤ 1 := by
  intro j hj
  have h2 : 2 * ab x ≤ (k : Rat) + 2 := by simpa [em1Ok] using h
  have hkj : (k : Rat) ≤ (j : Rat) := by exact_mod_cast hj
  have hpos : (0 : Rat) < (j : Rat) + 2 := by have := Rat.natCast_nonneg (a := j); grind
  have e : ab (em1R x j) = ab x / ((j : Rat) + 2) := by
    unfold em1R; rw [Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), ← Rat.div_def]
  rw [e]; exact half_le hpos (by grind)

def em1S (x : Rat) : Option Iv := gEncl prec 1 (em1R x) (em1Ok x) (pow2 (-88)) 200

theorem em1S_sound {x : Rat} {I : Iv} (h : em1S x = some I) :
    ∃ n, ∀ m, I.Mem (gs 1 (em1R x) (n + m)) :=
  gEncl_sound (fun _ hk => em1Ok_sound hk) h

def expm1Iv (x : Rat) : Option Iv := do
  if ab x ≤ 1/2 then return (← em1S x).cmul x
  if 128 < x then none
  let E ← if x < -128 then expFast prec x else expIv x
  return ⟨E.lo - 1, E.hi - 1⟩

def logaddexpIv (x y : Rat) : Option Iv := do
  let e ← expFast prec (-(ab (x - y)))
  let l ← logIvI ⟨1 + max 0 e.lo, 1 + e.hi⟩
  return ⟨max x y + l.lo, max x y + l.hi⟩

def kElemX (r : Req) (op : String) : M Outcome :=
  orElseM (kElemNaN r op) <| viaModel r fun f => do
    let x ← r.num "x"; let y ← if op == "logaddexp" then r.num "y" else pure 0
    evalVariantsIv f #[x, y]
      (fun v => opt op (if op == "expm1" then expm1Iv v[0]! else logaddexpIv v[0]! v[1]!))
      fun mag => 16 * f.ulp mag + (if op == "logaddexp" then 4 * f.u * max (ab x) (ab y) else 0) + f.tau

def kQuant (r : Req) (f : Fmt) : M Model := do
  let xs0 ← r.nums "x"; let j ← r.nat "j"; let b ← r.nat "bits"
  if xs0.isEmpty ∨ j ≥ xs0.size ∨ b < 2 ∨ 8 < b then throw "bad quantize request"
  let n : Rat := 2 ^ b - 1; let u := f.u
  evalVariants f xs0 fun xs => do
    let hi := xs.foldl max xs[0]!; let lo := xs.foldl min xs[0]!; let s := (hi - lo) / n
    if s < pow2 (-22) then throw "a quantization step below 2^-22 (MLX's scale floor 1e-7 may act)"
    if pow2 127 ≤ hi - lo then throw "the group's range may overflow float32"
    let w := xs[j]!
    pure (Iv.pt w, 2 * (s * (1 + pow2 (b + 1) * u) + 4 * u * (ab lo + ab w) + 2 * f.ulp w) + f.tau)

def kScanVjp (r : Req) (f : Fmt) : M Model := do
  let c0 ← r.nums "c"; let j ← r.nat "j"; let inc ← r.flag "inc"; let rev ← r.flag "rev"
  let L := c0.size; if j ≥ L then throw "position out of range"
  let side (k : Nat) : Bool := if rev then k < j else j < k
  evalVariants f c0 fun c => do
    let t := ((List.range L).filter (fun k => side k ∨ (inc ∧ k = j))).toArray.map (c[·]!)
    let sc := ((List.range L).filter (fun k => side k ∨ k = j)).foldl (fun a k => a + ab c[k]!) 0
    if f.mx ≤ Bounds.ovfBound L f.u 0 sc then throw "a partial sum may overflow"
    pure (Iv.pt (rsum t), 8 * (L + 8) * f.u * sc + 1 / 10 ^ 30 + flushB f t (t.map ([·])) false + f.tau)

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
    | "group_norm" => orElseM (kNormSpecial r) (viaModel r (kGroupNorm r ·))
    | "irfft_cdc" => viaModel r (kIrfft r ·)
    | "cu_sqrt" => viaModel r (kCuSqrt r ·)
    | "c_sinh" => kCSinh r
    | "gammainc" => viaModel r (kGammainc r ·)
    | "polygamma2" => viaModel r (kPsi2 r ·)
    | "expm1" | "logaddexp" => orElseM (kElemSpecial r name) (kElemX r name)
    | "quantize" => viaModel r (kQuant r ·)
    | "rms_norm" | "rms_norm_wview" => orElseM (kNormSpecial r) (viaModel r (kRms r ·))
    | "layer_norm" | "layer_norm_wview" => orElseM (kNormSpecial r) (viaModel r (kLn r ·))
    | "cumsum_vjp" => viaModel r (kScanVjp r ·)
    | "remainder" =>
      let rest := orElseM (kElemSpecial r name) (check r)
      if op == "torch.remainder" then orElseM (kRemInf r) rest else rest
    | "add" | "subtract" | "multiply" | "divide" | "square" | "maximum" | "minimum"
    | "abs" | "negative" | "reciprocal" | "sqrt" | "rsqrt" | "exp" | "log" =>
      orElseM (kElemSpecial r name) (check r)
    | "sum" | "mean" | "cumsum" | "u_sum" | "u_cumsum" => orElseM (kSumSpecial r) (check r)
    | "max" | "min" | "cummax" | "cummin" => orElseM (kExtSpecial r) (check r)
    | "logsumexp" => orElseM (kLseSpecial r) (check r)
    | "softmax" | "log_softmax" => orElseM (kSoftmaxSpecial r (name == "log_softmax")) (check r)
    | "matmul" | "addmm" | "gather_mm" | "segmented_mm" | "conv1d" | "conv2d" | "grad_conv1d" =>
      orElseM (kDotSpecial r) (check r)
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
    | "where" | "where_bcast" | "where_promote" | "m_where" | "masked_fill" | "masked_fill_" => kSelect r
    | "tril" | "triu" => kTri r
    | "clip" | "clamp_t" => kClamp r
    | "nan_to_num" => kNanToNum r
    | "m_equal" | "m_not_equal" | "m_less" | "m_less_equal" | "m_greater" | "m_greater_equal"
    | "t_eq" | "t_ne" | "t_lt" | "t_le" | "t_gt" | "t_ge"
    | "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "u_eq" | "u_ne" => kCmp r
    | "m_logical_and" | "m_logical_or" | "m_logical_not"
    | "t_logical_and" | "t_logical_or" | "t_logical_xor"
    | "logical_and" | "logical_or" | "logical_xor" | "logical_not" => kLogic r
    | "u_add" => kInt r "add" | "u_sub" => kInt r "subtract" | "u_mul" => kInt r "multiply"
    | "u_maximum" => kInt r "maximum" | "u_minimum" => kIntExt r "minimum"
    | "u_bitwise_and" => kInt r "bitwise_and" | "u_bitwise_xor" => kInt r "bitwise_xor"
    | "u_bitwise_or" | "bitwise_or" => kIntExt r "bitwise_or"
    | "bitwise_not" => kIntExt r "bitwise_not"
    | "lshift" => kIntExt r "left_shift" | "rshift" => kIntExt r "right_shift"
    | "u_cast" => kIntExt r "cast" | "u_prod" | "u_cumprod" => kIntExt r "prod"
    | "u_any" => kAnyAll r false | "u_all" => kAnyAll r true
    | "t_gcd" | "gcd" => kIntExt r "gcd" | "t_lcm" | "lcm" => kIntExt r "lcm"
    | "m_divmod" => kIntExt r (if (← r.str "part") == "0" then "divmod_q" else "divmod_r")
    | "count_nonzero" | "u_count_nonzero" => kCountNZ r
    | "searchsorted" | "searchsorted_batched" | "bucketize" => kSearch r
    | "unique" => kUnique r
    | "topk" => if op == "mlx.topk" then kOrder r "topk_unordered" else kSort r
    | "topk_dt" => kSort r
    | "argpartition" | "kthvalue" | "median_dim" | "nanmedian_dim" | "mode" => kOrder r name
    | "median" => kOrder r (if op == "mlx.median" then "mlx_median" else "median")
    | "minmax" => kExt r ((← r.str "part") != "0")
    | _ => checkExt r
  | _ => checkExt r

def answerAll (line : String) : String := answerWith checkAll line

end AIRLean.Fuzz
