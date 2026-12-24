import Std.Data.HashMap
import AIRLean.Fuzz.FlushDefs

/-!
# Fuzz CONFIRMED decided by Lean

`lake exe airlean-bin fuzzcheck` reads one request per line: a failing output element of a fuzz finding,
with the input values it depends on (binary64 bit patterns, exact), the GPU value and the
fuzzer's float64 reference. For the op it computes the exact reference of the element (`Rat`, or
an interval for `exp`, `log`, `sqrt`) and the error bound `B` of the op's model
(`Fuzz.Bounds`), and decides:

* `confirmed` — the GPU value is farther than `B` from every exact value of every accepted
  input variant (`judge_num_sound`), or it is NaN / ±inf where every evaluation the model allows
  is finite (the inputs are finite and no partial result can overflow,
  `FormatBounds.add_operand_mag`; `inf_accept` for an overflow in the last rounding);
* `within` — the GPU value is within the bound: the check refutes the fuzzer's finding;
* `unchecked` — the op or the case is outside the model (non-finite inputs, possible overflow,
  an op without a Lean reference), or the fuzzer's float64
  reference is farther than `B / 16` from the exact value (the elements the fuzzer sent are not
  the ones its reference used: `refOk`).

The op table (`opKind`) maps each op the check models to its reference and bound; Python only
says which op it is and sends the values, never the bound or the tolerance.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Formats -/

/-- A float format of the fuzzer (`airlean/fuzz/dtypes.py`). -/
structure Fmt where
  /-- significand bits, hidden bit included -/
  p : Nat
  /-- exponent of the smallest normal -/
  emin : Int
  /-- exponent of the largest finite -/
  emax : Int
  /-- Apple GPUs flush float32 and bfloat16 subnormals (measured) -/
  ftz : Bool

def Fmt.u (f : Fmt) : Rat := pow2 (-(f.p : Int))
def Fmt.mn (f : Fmt) : Rat := pow2 f.emin
def Fmt.mx (f : Fmt) : Rat := pow2 f.emax * (2 - pow2 (1 - (f.p : Int)))
/-- The comparator's absolute allowance per output (`tolerance.flush_slack`). -/
def Fmt.tau (f : Fmt) : Rat := if f.ftz then f.mn else pow2 (f.emin - f.p + 1)

def fmtOf : String → Option Fmt
  | "float32" => some ⟨24, -126, 127, true⟩
  | "float16" => some ⟨11, -14, 15, false⟩
  | "bfloat16" => some ⟨8, -126, 127, true⟩
  | _ => none

/-- `⌊log₂ q⌋` for `q > 0`. -/
def flog2 (q : Rat) : Int :=
  let e : Int := (Nat.log2 q.num.natAbs : Int) - Nat.log2 q.den
  if pow2 e ≤ q then e else e - 1

/-- The spacing of `f` at `|a|` (`dtypes.ulp`): `2^(max(⌊log₂|a|⌋, emin) - (p - 1))`. -/
def Fmt.ulp (f : Fmt) (a : Rat) : Rat :=
  let e := if 0 < ab a then max (flog2 (ab a)) f.emin else f.emin
  pow2 (e - ((f.p : Int) - 1))

/-- Flush a subnormal to zero (formats that flush). -/
def Fmt.flush (f : Fmt) (q : Rat) : Rat := if f.ftz ∧ ab q < f.mn then 0 else q

/-! ## Requests -/

/-- One request: `key=value` tokens; a list value is comma-separated. -/
structure Req where
  kv : Std.HashMap String String

abbrev M := Except String

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : M UInt64 := do
  if s.length != 16 then throw s!"bad float bits {s}"
  let mut v : Nat := 0
  for c in s.toList do
    match hexVal c with
    | some d => v := 16 * v + d
    | none => throw s!"bad float bits {s}"
  return v.toUInt64

def parseInt (s : String) : M Int :=
  match s.toInt? with
  | some i => pure i
  | none => throw s!"bad integer {s}"

def Req.has (r : Req) (k : String) : Bool := r.kv.contains k

def Req.str (r : Req) (k : String) : M String :=
  match r.kv[k]? with
  | some v => pure v
  | none => throw s!"missing {k}"

def Req.list (r : Req) (k : String) : M (Array String) := do
  let v ← r.str k
  return if v.isEmpty then #[] else (v.splitOn ",").toArray

def Req.fvs (r : Req) (k : String) : M (Array FV) := do
  (← r.list k).mapM fun s => return decode (← parseHex s)

def Req.fv (r : Req) (k : String) : M FV := do return decode (← parseHex (← r.str k))

def finite (k : String) : FV → M Rat
  | .num q => pure q
  | _ => throw s!"non-finite value in {k}"

/-- Finite floats (else the case is outside the model). -/
def Req.nums (r : Req) (k : String) : M (Array Rat) := do (← r.fvs k).mapM (finite k)
def Req.num (r : Req) (k : String) : M Rat := do finite k (← r.fv k)
def Req.ints (r : Req) (k : String) : M (Array Int) := do (← r.list k).mapM parseInt
def Req.int (r : Req) (k : String) : M Int := do parseInt (← r.str k)
def Req.nat (r : Req) (k : String) : M Nat := do
  let i ← r.int k
  if i < 0 then throw s!"negative {k}"
  return i.toNat

def parseReq (line : String) : Req :=
  let toks := (line.splitOn " ").filter (· ≠ "")
  ⟨toks.foldl (fun m t => match t.splitOn "=" with
    | k :: rest => m.insert k ("=".intercalate rest)
    | [] => m) {}⟩

/-! ## Verdicts -/

inductive Verdict where
  | confirmed
  | within
  | unchecked
  deriving BEq, Inhabited

def Verdict.name : Verdict → String
  | .confirmed => "confirmed"
  | .within => "within"
  | .unchecked => "unchecked"

/-- The result: the verdict, why, and (for the report) the exact enclosure and the bound. -/
structure Outcome where
  verdict : Verdict
  why : String
  lo : Rat := 0
  hi : Rat := 0
  bound : Rat := 0
  deriving Inhabited

/-- The model of one element: enclosures of the exact value of every accepted input variant
(the first one is the inputs as given), the bound `B`, whether every evaluation the model allows
is finite, the largest finite output, and how far the fuzzer's reference may be from the first
enclosure. -/
structure Model where
  encl : List Iv
  bound : Rat
  finite : Bool
  omax : Rat
  refTol : Rat

/-- `v` is farther than `B` from every point of `I`. -/
def far (B v : Rat) (I : Iv) : Bool := decide (v < I.lo - B) || decide (I.hi + B < v)

def judge (m : Model) (g : FV) : Outcome :=
  let (lo, hi) := match m.encl with
    | I :: _ => (I.lo, I.hi)
    | [] => (0, 0)
  let o : Outcome := { verdict := .unchecked, why := "", lo, hi, bound := m.bound }
  match g with
  | .num v =>
    if m.encl.isEmpty then { o with why := "no reference" }
    else if m.encl.all (far m.bound v) then
      { o with verdict := .confirmed, why := "the GPU value is farther than the bound from the exact value" }
    else { o with verdict := .within, why := "the GPU value is within the bound of the exact value" }
  | .nan =>
    if m.finite then { o with verdict := .confirmed, why := "NaN where every evaluation in the model is finite" }
    else { o with why := "NaN, and the model allows a non-finite result" }
  | .inf _ =>
    if m.finite ∧ m.encl.all (fun I => I.mag + m.bound < m.omax) then
      { o with verdict := .confirmed, why := "infinity where every evaluation in the model is finite" }
    else { o with why := "infinity, and the model allows an overflow" }

/-- **Soundness of a numeric verdict.** A `confirmed` finite GPU value is farther than the bound
from every exact value in every enclosure: no evaluation the model allows produces it. -/
theorem judge_num_sound {m : Model} {v : Rat} (h : (judge m (.num v)).verdict = .confirmed) :
    ∀ I ∈ m.encl, ∀ s, I.Mem s → m.bound < ab (v - s) := by
  intro I hI s hs
  have hall : m.encl.all (far m.bound v) = true := by
    simp only [judge] at h
    split at h <;> (try split at h) <;> simp_all
  have hf := List.all_eq_true.mp hall I hI
  obtain ⟨h1, h2⟩ := hs
  simp only [far, Bool.or_eq_true, decide_eq_true_eq] at hf
  have := le_ab (v - s); have := neg_le_ab (v - s)
  rcases hf with hf | hf <;> grind

/-- The fuzzer's float64 reference is within `refTol` of the first enclosure. -/
def refOk (m : Model) (ref : Option FV) : Bool :=
  match ref, m.encl with
  | none, _ => true
  | some (.num r), I :: _ => decide (I.lo - m.refTol ≤ r ∧ r ≤ I.hi + m.refTol)
  | _, _ => false

/-! ## Sums and dot products -/

def rsum (xs : Array Rat) : Rat := xs.foldl (· + ·) 0
def asum (xs : Array Rat) : Rat := xs.foldl (fun a x => a + ab x) 0

/-- `x` is subnormal in `f` (an Apple GPU flushes it to zero when `f.ftz`). -/
def Fmt.sub (f : Fmt) (x : Rat) : Bool := x ≠ 0 && decide (ab x < f.mn)

/-- The underflow allowance of a sum of `n` terms `t k` whose factors are `fs k` (`prod`: the
terms are rounded products): every term with a subnormal factor may be flushed (dropped whole:
`D` of `Flush.dotU_sound`), and every rounding may lose `f.tau` (`f.mn` flushing, the subnormal
spacing otherwise), which `Flush.treeU` bounds by `(1 + u) flushX` over any evaluation order.
The output's own underflow is the check's `+ f.tau`. -/
def flushB (f : Fmt) (t : Array Rat) (fs : Array (List Rat)) (prod : Bool) : Rat :=
  let dropped := (Array.range t.size).foldl (fun a k =>
    if f.ftz && (fs[k]!.any f.sub) then a + ab t[k]! else a) 0
  if t.isEmpty then dropped
  else dropped + (1 + f.u) * flushX t.size f.u f.tau (if prod then f.tau else 0) (gUp f.u t.size)

/-- An exact enclosure from one value. -/
def ptModel (f : Fmt) (s B : Rat) : Model := ⟨[Iv.pt s], B, true, f.mx, B / 16⟩

/-- How the bound of a dot product is built (`opKind`). -/
inductive DotKind where
  | mm | conv | conv2dTile | addmm | masked | int8
  deriving BEq

/-- `Σ a_k b_k` (masked: `mo Σ (a_k ml_k)(b_k mr_k)`), plus `α`, `β c` for addmm. -/
def kDot (r : Req) (f : Fmt) (dk : DotKind) : M Model := do
  let a ← r.nums "a"
  let b ← r.nums "b"
  if a.size ≠ b.size then throw "a and b differ in length"
  let K := a.size
  let (xs, ys, mo, fs) ← if dk == .masked then do
      let ml ← r.nums "ml"
      let mr ← r.nums "mr"
      if ml.size ≠ K ∨ mr.size ≠ K then throw "mask lengths differ"
      let xs := (a.zip ml).map (fun p => p.1 * p.2)
      let ys := (b.zip mr).map (fun p => p.1 * p.2)
      if xs.any (fun x => decide (f.mx ≤ (1 + f.u) * ab x)) ||
         ys.any (fun y => decide (f.mx ≤ (1 + f.u) * ab y)) then
        throw "a masked operand product may overflow"
      let fs := (Array.range K).map (fun k => [a[k]!, b[k]!, ml[k]!, mr[k]!, xs[k]!, ys[k]!])
      pure (xs, ys, ← r.num "mo", fs)
    else pure (a, b, (1 : Rat), (a.zip b).map (fun p => [p.1, p.2]))
  let pr := (xs.zip ys).map (fun p => p.1 * p.2)
  let s := rsum pr
  let A := asum pr
  let fl := flushB f pr fs true
  let u := f.u
  let w := if dk == .masked then (1 + u) ^ 3 - 1 else u
  if f.mx ≤ (1 + ((K : Rat) - 1) * u) * (1 + w) * A then throw "a partial sum may overflow"
  match dk with
  | .mm => return ptModel f s (dotB K u A + fl + f.tau)
  | .conv => return ptModel f s (dotB (K + 1) u A + 4 * f.ulp (ab s) + fl + f.tau)
  | .conv2dTile =>
    -- Winograd tiles mix the inputs of a tile before any tap: 16 u max|x| Σ|w| (ops_linalg)
    let xf ← r.nums "xf"
    let xm := xf.foldl (fun m x => max m (ab x)) 0
    return ptModel f s (dotB (K + 1) u A + 4 * f.ulp (ab s) + 16 * u * xm * asum b + fl + f.tau)
  | .addmm =>
    let al ← r.num "alpha"
    let be ← r.num "beta"
    let c ← r.num "c"
    if f.mx ≤ (ab al * (1 + K * u) * A + ab be * ab c) * (1 + u) ^ 4 then
      throw "the epilogue may overflow"
    let z := al * s + be * c
    -- not proved: the epilogue's underflow (up to eight roundings, each `f.mn` at most)
    return ptModel f z (addmmB K u A al be c (ab z) + ab al * fl * (1 + u) ^ 3
      + (if f.ftz && f.sub al then (1 + u) ^ 3 * ab al * ab s else 0)
      + (if f.ftz && (f.sub be || f.sub c) then (1 + u) ^ 3 * ab be * ab c else 0)
      + 8 * (1 + u) ^ 4 * f.mn + f.tau)
  | .masked =>
    let sMax := (1 + (max (0 : Rat) ((K : Rat) - 1)) * u) * (1 + w) * A
    if f.mx ≤ ab mo * sMax * (1 + u) ^ 2 then
      throw "the masked output may overflow"
    return ptModel f (mo * s) (maskedB K u (ab mo * A) + ab mo * fl * (1 + u) ^ 2
      + (if f.ftz && f.sub mo then ab mo * ab s else 0) + f.tau)
  | .int8 => return ptModel f s ((K + 8) * u * A + 8 * f.ulp (ab s) + fl + f.tau)

/-- Affine quantized matmul `Σ x_k (s_k q_k + z_k)` (fp formats: `s` the dequantized weight,
`q = 1`, `z = 0`). -/
def kQdot (r : Req) (f : Fmt) : M Model := do
  let x ← r.nums "x"
  let sc ← r.nums "s"
  let qi ← r.ints "q"
  let q : Array Rat := qi.map (fun (i : Int) => (i : Rat))
  let z ← r.nums "z"
  let K := x.size
  if sc.size ≠ K ∨ q.size ≠ K ∨ z.size ≠ K then throw "lengths differ"
  let wv := (Array.range K).map (fun k => sc[k]! * q[k]! + z[k]!)
  let pr := (x.zip wv).map (fun p => p.1 * p.2)
  let s := rsum pr
  let fl := flushB f pr ((Array.range K).map (fun k => [x[k]!, sc[k]!, z[k]!, wv[k]!])) true
  let A := rsum ((Array.range K).map (fun k => ab x[k]! * (ab sc[k]! * ab (q[k]! : Rat) + ab z[k]!)))
  let u := f.u
  for k in [:K] do
    let qk := ab q[k]!
    if f.mx ≤ qk ∨ f.mx ≤ (1 + u) * ((1 + u) * ab sc[k]! * qk + ab z[k]!) then
      throw "a dequantized weight may overflow"
  if f.mx ≤ (1 + ((K : Rat) - 1) * u) * (1 + u) ^ 4 * A then throw "a partial sum may overflow"
  return ptModel f s (qmmB K u A + 2 * fl + f.tau)

/-- A sum (`mean`: divided by the count) of the terms `x`. -/
def kSum (r : Req) (f : Fmt) (mean : Bool) : M Model := do
  let x ← r.nums "x"
  let n := x.size
  if mean ∧ n = 0 then throw "mean of nothing"
  let A := asum x
  let fl := flushB f x (x.map (fun t => [t])) false
  let u := f.u
  if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A then throw "a partial sum may overflow"
  if mean then return ptModel f (rsum x / n) (meanB n u A + fl / n + f.tau)
  return ptModel f (rsum x) (sumB n u A + fl + f.tau)

/-! ## Elementwise -/

/-- The grid of interval endpoints. -/
def prec : Nat := 96
/-- `expEncl` on the `2^-96` grid with a tail below `2^-88` after at most 4000 terms; a negative
argument gets `2 |x|` more bits (the series cancels down to `exp x ≥ 2^(-1.45 |x|)`). -/
def expIvP (p : Nat) (x : Rat) : Option Iv :=
  let extra := if x < 0 then (2 * (ab x).floor.toNat) else 0
  expEncl (p + extra) x (pow2 (8 - ((p : Int) + extra))) 4000

def expIv (x : Rat) : Option Iv := expIvP prec x

def ratToFloat (q : Rat) : Float :=
  if q == 0 then 0 else
  let n := q.num.natAbs
  let d := q.den
  let k : Int := 60 - ((Nat.log2 n : Int) - Nat.log2 d)
  let m : Nat := if 0 ≤ k then n * 2 ^ k.toNat / d else n / (d * 2 ^ (-k).toNat)
  let v := (Float.ofNat m).scaleB (-k)
  if q < 0 then -v else v

def floatToRat (x : Float) : Rat :=
  match decode x.toBits with
  | .num q => q
  | _ => 0

/-- `[zl, zh]` if `exp zl ≤ y ≤ exp zh` on the enclosures: then `log y ∈ [zl, zh]`. -/
def logCheck (y zl zh : Rat) : Option Iv :=
  match expIv zl, expIv zh with
  | some el, some eh => if el.hi ≤ y ∧ y ≤ eh.lo then some ⟨zl, zh⟩ else none
  | _, _ => none

/-- An enclosure of `log y`, `y > 0`: a candidate from the native `log`, then checked by
`logCheck` (`exp` is increasing). -/
def logIv (y : Rat) : Option Iv :=
  if y ≤ 0 then none else
  let z := floatToRat (Float.log (ratToFloat y))
  let d := pow2 (-40) * (1 + ab z)
  logCheck y (dn prec (z - d)) (up prec (z + d))

theorem logCheck_sound {y zl zh : Rat} {I : Iv} (h : logCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ ∃ el eh, expIv zl = some el ∧ expIv zh = some eh ∧ el.hi ≤ y ∧ y ≤ eh.lo := by
  unfold logCheck at h
  split at h
  · rename_i el eh h1 h2
    split at h
    · cases h; exact ⟨rfl, el, eh, h1, h2, by grind, by grind⟩
    · cases h
  · cases h

def ivMul (I J : Iv) : Iv :=
  let ps := [I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi]
  ⟨ps.foldl min (I.lo * J.lo), ps.foldl max (I.lo * J.lo)⟩

/-- Ulps of the result the fuzzer allows per elementwise op (`ops_elem`; `exp` allows 128 ULP to
cover M4-measured fast `exp` at 63.3 ULP without relying on Python margin; Metal's precise
functions are within 4-5). -/
def elemUlps : String → Option Rat
  | "add" | "subtract" | "multiply" | "square" => some 1
  | "divide" | "reciprocal" | "sqrt" => some 4
  | "rsqrt" => some 8
  | "exp" => some 128
  | "log" => some 16
  | "maximum" | "minimum" | "abs" | "negative" => some 0
  | "remainder" => some 2
  | _ => none

/-- The exact value of an elementwise op, as an enclosure. -/
def elemIv (op : String) (x y : Rat) : M Iv :=
  match op with
  | "add" => pure (Iv.pt (x + y))
  | "subtract" => pure (Iv.pt (x - y))
  | "multiply" => pure (Iv.pt (x * y))
  | "square" => pure (Iv.pt (x * x))
  | "maximum" => pure (Iv.pt (max x y))
  | "minimum" => pure (Iv.pt (min x y))
  | "abs" => pure (Iv.pt (ab x))
  | "negative" => pure (Iv.pt (-x))
  | "divide" => if y = 0 then throw "division by zero" else pure (Iv.pt (x / y))
  | "remainder" => if y = 0 then throw "division by zero" else pure (Iv.pt (x - y * ((x / y).floor : Rat)))
  | "reciprocal" => if x = 0 then throw "division by zero" else pure (Iv.pt (1 / x))
  | "sqrt" => match sqrtEncl prec x with
    | some I => pure I
    | none => throw "sqrt of a negative value"
  | "rsqrt" => match sqrtEncl prec x with
    | some I => if 0 < I.lo then pure ⟨1 / I.hi, 1 / I.lo⟩ else throw "rsqrt near zero"
    | none => throw "rsqrt of a negative value"
  | "exp" => if ab x ≤ 128 then (match expIv x with
      | some I => pure I
      | none => throw "exp enclosure failed") else throw "exp argument beyond 128"
  | "log" => match logIv x with
    | some I => pure I
    | none => throw "log of a nonpositive value"
  | _ => throw s!"elementwise op {op} not modelled"

/-- Ops whose result is NaN when an input is NaN: IEEE 754-2019 section 6.2 for the arithmetic
ops (both libraries compute them in IEEE mode: MLX's `MTLMathModeSafe`, the fuzzer's reference on
the CPU), and `torch.maximum` / `torch.minimum` ("If one of the elements being compared is a NaN,
then that element is returned"). MLX documents no NaN rule for `maximum` / `minimum`. -/
def nanProp (lib op : String) : Bool :=
  ["add", "subtract", "multiply", "divide", "square", "reciprocal", "sqrt", "rsqrt", "exp", "expm1",
   "log", "abs", "negative", "remainder"].contains op || (lib == "torch" && (op == "maximum" || op == "minimum"))

def isNaN : FV → Bool
  | .nan => true
  | _ => false

/-- An elementwise op with a NaN input: the exact result is NaN. -/
def kElemNaN (r : Req) (op : String) : M (Option Outcome) := do
  let lib := ((← r.str "op").splitOn ".").headD ""
  let ins ← ["x", "y"].filterMapM fun k => if r.has k then some <$> r.fv k else pure none
  unless ins.any isNaN do return none
  unless nanProp lib op do throw s!"NaN input: no documented NaN rule for {lib}.{op}"
  if r.has "ref" then
    unless isNaN (← r.fv "ref") do throw "NaN input, and the fuzzer's reference is not NaN"
  return some <| if isNaN (← r.fv "gpu")
    then { verdict := .within, why := "NaN for a NaN input" }
    else { verdict := .confirmed, why := s!"not NaN for a NaN input ({lib}.{op} propagates NaN)" }

def kElem (r : Req) (f : Fmt) (op : String) : M Model := do
  let x ← r.num "x"
  let y ← if r.has "y" then r.num "y" else pure 0
  let k ← match elemUlps op with
    | some k => pure k
    | none => throw s!"elementwise op {op} not modelled"
  -- the inputs as given, and flushed (Apple GPUs flush float32 / bfloat16 subnormal inputs)
  let vars := if f.flush x = x ∧ f.flush y = y then [(x, y)] else [(x, y), (f.flush x, f.flush y)]
  let encl ← vars.mapM fun (a, b) => elemIv op a b
  let mag := encl.foldl (fun m I => max m I.mag) 0
  let zMag := vars.foldl (fun m (a, _) => max m (ab a)) 0
  -- remainder: `ops_elem.fmod_bound`, 2 ulp of the divisor and 2 of the result;
  -- transcendental/activation ops use `elemLibBound` (`LIB_f(z)`) when available.
  let B := match elemLibBound op f.u f.tau (f.ulp mag) zMag mag with
    | some lb => lb
    | none =>
      if op = "remainder" then 2 * f.ulp (vars.foldl (fun m (_, b) => max m (ab b)) 0) + k * f.ulp mag + f.tau
      else (if k = 0 then 0 else k * f.ulp mag + f.tau)
  if f.mx < mag + B then throw "the result may overflow"
  return ⟨encl, B, true, f.mx, B / 16⟩

/-! ## Rescaled exponential sums: logsumexp, softmax, log_softmax

The bounds of `opbase.rescaled_sum`, `ops_reduce.lse_bound`, `ops_nn.softmax_bound` and
`ops_nn.log_softmax_bound` (`KernelBounds.rescaled_bound`, `KernelBounds.softmax_rescaled`),
evaluated with the exponentials enclosed: every quantity is replaced by an upper bound (the
formulas increase in it) or a lower bound (where they decrease). -/

/-- `exp x` by halving: `exp x = (exp (x / 2^k))^(2^k)` with `|x / 2^k| ≤ 1/2`, the squarings
rounded outward `prec` bits below their leading bit (`exp > 0`, so a negative lower end is raised
to 0). -/
def expHalve (p : Nat) (x : Rat) : Option Iv := do
  if pow2 20 < ab x then none
  let k : Nat := (List.range 40).find? (fun (k : Nat) => ab x ≤ pow2 ((k : Int) - 1)) |>.getD 40
  let I ← expIvP p (x / pow2 (k : Int))
  (List.range k).foldlM (fun (J : Iv) _ =>
    let l := max 0 J.lo
    -- `prec` bits below the leading bit (the grid follows the magnitude)
    let g (q : Rat) : Nat := p + (if 0 < q then (max 0 (-(flog2 q))).toNat else 0)
    some ⟨dn (g (l * l)) (l * l), up (g (J.hi * J.hi)) (J.hi * J.hi)⟩) I

/-- `expHalve`; below `-128` the enclosure `[0, 2^-184]`, below the smallest normal of every
format (`exp` is increasing; `exp (-128) ≤ 2^-184` is checked on its enclosure). -/
def expFast (p : Nat) (x : Rat) : Option Iv := do
  if x < -128 then
    let I ← expHalve p (-128)
    if I.hi ≤ pow2 (-184) then return ⟨0, pow2 (-184)⟩ else none
  expHalve p x

/-- An upper bound of `exp y` for `0 ≤ y ≤ 1`: `1 + y + y²` (the series has nonnegative terms
and `Σ_{k ≥ 2} y^k / k! ≤ y² (e - 2)`); otherwise the enclosure. -/
def expHi (y : Rat) : M Rat :=
  if 0 ≤ y ∧ y ≤ 1 then pure (1 + y + y * y) else
  match expFast prec y with
  | some I => pure I.hi
  | none => throw "exp enclosure failed"

/-- Bits of the row terms of a rescaled sum (relative `2^-64` is far below every bound). -/
def rowPrec : Nat := 64

/-- What `opbase.rescaled_sum` gives for one row: the maximum, `S = Σ exp(x_k - m) ∈ [sLo, sHi]`,
an upper bound of `beta` and of `smax`. -/
structure Rs where
  m : Rat
  sLo : Rat
  sHi : Rat
  beta : Rat
  smax : Rat

def rescales (n : Nat) : Nat := if n ≤ 4096 then 0 else (n + 127) / 128 + 1

/-- `q` rounded up `p` bits below its leading bit (`q > 0`; `up` on the absolute grid otherwise). -/
def upR (p : Nat) (q : Rat) : Rat :=
  up (p + (if 0 < q then (max 0 (-(flog2 q))).toNat else 0)) q

/-- The longest row of a rescaled sum checked (about 0.2 ms per exponential: seconds). -/
def maxRow : Nat := 16384

/-- A row of a rescaled sum: finite values, `-inf` (`none`: a term `exp(-inf) = 0`, exact). -/
def Req.row (r : Req) : M (Array (Option Rat)) := do
  (← r.fvs "x").mapM fun
    | .num q => pure (some q)
    | .inf true => pure none
    | _ => throw "NaN or +inf in the row"

def rescaledSum (f : Fmt) (xr : Array (Option Rat)) : M Rs := do
  let x := xr.filterMap id
  if x.isEmpty then throw "no finite value in the row"
  if xr.size > maxRow then throw s!"row of {x.size} > {maxRow} values (too slow to enclose)"
  let n := xr.size
  let u := f.u
  let R := rescales n
  let Tmn ← match logIv f.mn with
    | some I => pure (-I.lo)
    | none => throw "log enclosure failed"
  let c1 := (1 + ((n : Rat) - 1) * u)
  let cR := upR rowPrec (((1 + 8 * u) * (1 + u)) ^ (R + 1))
  let ef (t : Rat) : M Rat := do
    return upR rowPrec (cR * (← expHi (5 * u * t)))
  let kappa := upR rowPrec (2 * c1 * ((1 + 9 * u) * (1 + u)) ^ 2 * (← expHi (5 * u * Tmn)))
  let m := x.foldl max x[0]!
  let mut sLo : Rat := 0
  let mut sHi : Rat := 0
  let mut cache : Std.HashMap (Int × Nat) Iv := {}
  let mut G : Rat := 0
  for xk in x do
    let t := m - xk
    let key := (t.num, t.den)
    let E ← match cache[key]? with
      | some I => pure I
      | none => match expFast rowPrec (-t) with
        | some I => pure I
        | none => throw "exp enclosure failed"
    cache := cache.insert key E
    sLo := sLo + E.lo
    sHi := sHi + E.hi
    let gTiny ← do
      if E.lo < f.mn then
        pure (some ((← ef (min t (((R : Rat) + 1) * Tmn))) * c1 * (E.hi + kappa * f.tau)))
      else pure none
    let gNorm ← if E.hi < f.mn then pure none else pure (some ((← ef t) * E.hi))
    G := G + upR rowPrec (max (gTiny.getD 0) (gNorm.getD 0))
  if sLo ≤ 0 then throw "the sum enclosure is not positive"
  return ⟨m, sLo, sHi, (((n : Rat) - 1) * u * G + (G - sLo)) / sLo, c1 * G⟩

/-- `bounds_gen.lse_err`: `L = log S ∈ [lLo, lHi]` and an upper bound of `lambda_L` (with its
`9u (L + lambda)`). -/
def lseErr (f : Fmt) (r : Rs) : M (Rat × Rat × Rat) := do
  let lg (y : Rat) : M Iv := match logIv y with
    | some I => pure I
    | none => throw "log enclosure failed"
  let lLo := (← lg r.sLo).lo
  let lHi := (← lg r.sHi).hi
  let viaBeta := if r.beta < 1 then some (r.beta / (1 - r.beta)) else none
  let crude := max lHi ((← lg r.smax).hi - lLo)
  let lam := match viaBeta with
    | some b => min b crude
    | none => crude
  return (lLo, lHi, lam + 9 * f.u * (lHi + lam))

def rowModel (f : Fmt) (I : Iv) (B : Rat) : M Model := do
  if f.mx < I.mag + B then throw "the result may overflow"
  return ⟨[I], B, true, f.mx, B / 16⟩

def kLse (r : Req) (f : Fmt) : M Model := do
  let rs ← rescaledSum f (← r.row)
  if f.mx ≤ rs.smax then throw "the rescaled sum may overflow"
  let (lLo, lHi, e1) ← lseErr f rs
  let I : Iv := ⟨rs.m + lLo, rs.m + lHi⟩
  let u := f.u
  let a := I.mag
  let e2 := e1 + u * (a + e1)
  rowModel f I (e2 + u * (a + e2) + f.tau)

def kSoftmax (r : Req) (f : Fmt) (log : Bool) : M Model := do
  let xr ← r.row
  let j ← r.nat "j"
  if j ≥ xr.size then throw "position out of range"
  let xj ← match xr[j]! with
    | some q => pure q
    | none => throw "the element is -inf"
  let rs ← rescaledSum f xr
  if f.mx ≤ rs.smax then throw "the rescaled sum may overflow"
  let u := f.u
  let tau := f.tau
  if log then
    let (lLo, lHi, lam) ← lseErr f rs
    let d := xj - rs.m
    let I : Iv := ⟨d - lHi, d - lLo⟩
    let lse := Iv.mag ⟨rs.m + lLo, rs.m + lHi⟩
    let e2 := lam + u * (lse + lam)
    let e2 := e2 + u * (lse + e2) + u * ab d
    rowModel f I (e2 + u * (I.mag + e2) + tau)
  else
    let E ← match expFast rowPrec (xj - rs.m) with
      | some I => pure I
      | none => throw "exp enclosure failed"
    let I : Iv := ⟨E.lo / rs.sHi, E.hi / rs.sLo⟩
    let t := rs.m - xj
    let tiny := decide (E.lo < f.mn)
    let ea ← if f.ftz && decide (E.hi < f.mn) then pure 1 else do
      pure (((1 + 8 * u) * (1 + u)) * (← expHi (5 * u * t)))
    let alpha := ea * (1 + u) ^ 3 - 1
    let crude := max (E.hi * (1 + alpha) - I.lo) (I.hi - E.lo * (1 - alpha) / rs.smax) + 4 * tau
    let b := if rs.beta < 1 then
        some (((alpha + rs.beta) * I.hi + (if tiny then 4 * tau else 0) / rs.sLo) / (1 - rs.beta))
      else none
    let B := (match b with | some b => min b crude | none => crude) + 2 * tau
    rowModel f I (B + tau)

/-! ## Integers -/

def intBits : String → Option (Nat × Bool)
  | "int8" => some (8, true) | "int16" => some (16, true) | "int32" => some (32, true)
  | "int64" => some (64, true) | "uint8" => some (8, false) | "uint16" => some (16, false)
  | "uint32" => some (32, false) | "uint64" => some (64, false) | "bool" => some (1, false)
  | _ => none

/-- Two's complement wrap to `bits` (`dtypes.int_wrap`). -/
def wrap (bits : Nat) (signed : Bool) (v : Int) : Int :=
  let m : Int := 2 ^ bits
  let r := v % m
  if signed ∧ r ≥ 2 ^ (bits - 1) then r - m else r

def bitop (bits : Nat) (f : Nat → Nat → Nat) (a b : Int) : Int :=
  ((f (a % (2 ^ bits : Int)).toNat (b % (2 ^ bits : Int)).toNat) : Int)

/-- The exact integer result (`ops_elem.int_ref`, `ops_reduce` integer sums). -/
def intRef (r : Req) (op : String) (bits : Nat) (signed : Bool) : M Int := do
  match op with
  | "sum" => return rsumI (← r.ints "x")
  | _ =>
  let a ← r.int "x"
  match op with
  | "abs" => return a.natAbs
  | "negative" => return -a
  | _ =>
  let b ← r.int "y"
  match op with
  | "add" => return a + b
  | "subtract" => return a - b
  | "multiply" => return a * b
  | "floor_divide" => if b = 0 then throw "division by zero" else return a.fdiv b
  | "remainder" => if b = 0 then throw "division by zero" else return a.fmod b
  | "maximum" => return max a b
  | "bitwise_and" => return bitop bits (· &&& ·) a b
  | "bitwise_xor" => return bitop bits (· ^^^ ·) a b
  | "left_shift" => if b < 0 then throw "negative shift" else return if b ≥ bits then 0 else a * 2 ^ b.toNat
  | "right_shift" => if b < 0 then throw "negative shift" else return if b ≥ bits then (if signed ∧ a < 0 then -1 else 0) else a.fdiv (2 ^ b.toNat)
  | _ => throw s!"integer op {op} not modelled"
where rsumI (xs : Array Int) : Int := xs.foldl (· + ·) 0

def kInt (r : Req) (op : String) : M Outcome := do
  let (bits, signed) ← match intBits (← r.str "dt") with
    | some b => pure b
    | none => throw "not an integer type"
  let odt ← r.str "odt"
  let (obits, osigned) ← match intBits odt with
    | some b => pure b
    | none => throw "not an integer output type"
  let raw ← intRef r op bits signed
  let e : Int := if odt == "bool" then (if raw != 0 then 1 else 0) else wrap obits osigned raw
  let g ← r.int "gpu"
  if r.has "ref" then
    if (← r.int "ref") ≠ e then throw "the fuzzer's reference differs from the exact value"
  let o : Outcome := { verdict := .within, why := "the GPU value is the exact value", lo := e, hi := e }
  return if g ≠ e then { o with verdict := .confirmed, why := "the GPU value differs from the exact integer" } else o

/-! ## Order statistics: extreme values, arg-extremes, sorting -/

/-- An extended value: ±inf, a number or NaN (only sorting takes NaN; the other order statistics
leave it outside the model). -/
inductive XV where
  | ninf
  | fin (q : Rat)
  | pinf
  | nan
  deriving BEq, Inhabited

/-- The order, NaN the largest value. -/
def XV.le : XV → XV → Bool
  | _, .nan => true
  | .nan, _ => false
  | .ninf, _ => true
  | _, .pinf => true
  | .fin a, .fin b => decide (a ≤ b)
  | _, _ => false

/-- The order with NaN the largest (`nanBig`) or the smallest value. -/
def XV.leN (nanBig : Bool) : XV → XV → Bool
  | .nan, .nan => true
  | .nan, _ => !nanBig
  | _, .nan => nanBig
  | a, b => a.le b

def toXV (k : String) : FV → M XV
  | .num q => pure (.fin q)
  | .inf true => pure .ninf
  | .inf false => pure .pinf
  | .nan => throw s!"NaN in {k}"

def toXVN : FV → XV
  | .num q => .fin q
  | .inf true => .ninf
  | .inf false => .pinf
  | .nan => .nan

/-- The values of `x`: floats or, for an integer dtype, integers (`nan`: NaN allowed). -/
def Req.xvs (r : Req) (k : String) (nan := false) : M (Array XV) := do
  if (intBits (← r.str "dt")).isSome then
    let xs ← r.ints k
    return xs.map (fun (i : Int) => XV.fin (i : Rat))
  if nan then return (← r.fvs k).map toXVN
  (← r.fvs k).mapM (toXV k)

def Req.gxv (r : Req) : M (Option XV) := do
  if (intBits (← r.str "dt")).isSome then return some (.fin ((← r.int "gpu") : Rat))
  match ← r.fv "gpu" with
  | .nan => return none
  | v => return some (← toXV "gpu" v)

def Req.refXV (r : Req) : M (Option XV) := do
  if (intBits (← r.str "dt")).isSome then return some (.fin ((← r.int "ref") : Rat))
  match ← r.fv "ref" with
  | .nan => return none
  | v => return some (← toXV "ref" v)

/-- Subnormal inputs of a flushing format: the GPU may compare them as zero. -/
def subnormals (f : Option Fmt) (xs : Array XV) : Bool :=
  match f with
  | some f => xs.any fun | .fin q => q ≠ 0 && ab q < f.mn | _ => false
  | none => false

def extreme (isMax : Bool) (xs : Array XV) : XV :=
  xs.foldl (fun m x => if isMax then (if m.le x then x else m) else (if x.le m then x else m))
    (if isMax then .ninf else .pinf)

def kExt (r : Req) (isMax : Bool) : M Outcome := do
  let f := fmtOf (← r.str "dt")
  let xs ← r.xvs "x"
  if subnormals f xs then throw "subnormal inputs (flush to zero)"
  let e := extreme isMax xs
  if r.has "ref" then
    if (← r.refXV) != some e then throw "the fuzzer's reference differs from the exact value"
  let g ← r.gxv
  return if g == some e then { verdict := .within, why := "the GPU value is the extreme value" }
    else { verdict := .confirmed, why := s!"the GPU value is not the {if isMax then "maximum" else "minimum"} of the {xs.size} values" }

/-- Arg-extremes. Any index that holds the extreme value is correct, except where the library
documents the first one: `torch.argmax` and `torch.argmin` ("the indices of the first maximal
value are returned"). That rule is applied only with the fuzzer's reference, which must then be
the first index (the extraction's order of the row is checked by it), and not to a tie of zeros,
whose signs the values here do not keep. -/
def kArg (r : Req) (isMax : Bool) : M Outcome := do
  let f := fmtOf (← r.str "dt")
  let xs ← r.xvs "x"
  if subnormals f xs then throw "subnormal inputs (flush to zero)"
  let e := extreme isMax xs
  let g ← r.int "gpu"
  let firstDoc := (← r.str "op") == "torch.argmax" || (← r.str "op") == "torch.argmin"
  let mut first : Option Int := none
  if r.has "ref" then
    let rf ← r.int "ref"
    if ¬ (0 ≤ rf ∧ rf < xs.size ∧ xs[rf.toNat]! == e) then throw "the fuzzer's reference is not an extreme index"
    if firstDoc ∧ e != .fin 0 then
      if xs.findIdx? (· == e) != some rf.toNat then
        throw "the fuzzer's reference is not the first extreme index"
      first := some rf
  if 0 ≤ g ∧ g < xs.size ∧ xs[g.toNat]! == e then
    match first with
    | some i =>
      if g ≠ i then
        return { verdict := .confirmed,
                 why := s!"the GPU index {g} holds the extreme value, but the first index that holds it is {i} (documented)" }
    | none => pure ()
    return { verdict := .within, why := "the GPU index holds the extreme value" }
  return { verdict := .confirmed, why := s!"the GPU index {g} is not an index of the extreme of the {xs.size} values" }

/-- Stable sort of the indices by value (descending: larger first, ties in index order), NaN the
largest (`nanBig`) or the smallest value. -/
def sortIdx (xs : Array XV) (desc : Bool) (nanBig := true) : Array Nat :=
  ((List.range xs.size).mergeSort fun i j =>
    if desc then (xs[j]!).leN nanBig xs[i]! else (xs[i]!).leN nanBig xs[j]!).toArray

/-- A subnormal of a flushing format as 0 (`tolerance.ftz`). -/
def ftzXV (f : Option Fmt) : XV → XV
  | .fin q => match f with
    | some f => .fin (f.flush q)
    | none => .fin q
  | v => v

/-- `any` / `all`: whether some / every value is nonzero (`mx.any`, `mx.all`: "an or / and
reduction"; `torch.any`, `torch.all`: whether any / all elements "evaluate to True"). Exact. NaN,
whose truth value neither library documents: unchecked. A subnormal of a flushing format may read
as zero: both readings are accepted. -/
def kAnyAll (r : Req) (isAll : Bool) : M Outcome := do
  let f := fmtOf (← r.str "dt")
  let xs ← r.xvs "x"
  let red (ys : Array XV) : Int :=
    if (if isAll then ys.all (· != .fin 0) else ys.any (· != .fin 0)) then 1 else 0
  let e := red xs
  let es := if subnormals f xs then [e, red (xs.map (ftzXV f))] else [e]
  if r.has "ref" then
    if (← r.int "ref") ≠ e then throw "the fuzzer's reference differs from the exact value"
  let g ← r.int "gpu"
  let o : Outcome := { verdict := .within, why := s!"the GPU value is the {if isAll then "and" else "or"} of the values",
                       lo := e, hi := e }
  return if es.contains g then o else
    { o with verdict := .confirmed, why := s!"the GPU value {g} is not the {if isAll then "and" else "or"} of the {xs.size} values ({e})" }

/-- Sorting. Accepted orders: the comparison of the GPU (subnormals of a flushing format as 0)
and, when the row has such subnormals, the IEEE comparison (`ops_index.sort_check`); values are
compared with subnormals as 0. NaN placement: MLX documents "NaN values are placed at the end"
(`mx.sort`, `mx.argsort`) and NumPy, the fuzzer's reference, "nan values are sorted to the end";
PyTorch's `torch.sort` / `torch.argsort` documentation states no rule, so for `torch.*` the NaN
values may also come first (the largest or the smallest value). -/
def kSort (r : Req) : M Outcome := do
  let f := fmtOf (← r.str "dt")
  let xs ← r.xvs "x" (nan := true)
  let j ← r.nat "j"
  if j ≥ xs.size then throw "position out of range"
  let desc := (← r.str "desc") == "1"
  let torch := (← r.str "op").startsWith "torch."
  let flushes := if subnormals f xs then [true, false] else [false]
  let nans := if torch ∧ xs.any (· == .nan) then [true, false] else [true]
  -- the orders: (flushed comparison, NaN largest); the first is the fuzzer's reference order
  let orders := (nans.flatMap fun n => flushes.map fun fl => (fl, n)).reverse
  let perms := orders.map fun (fl, n) => sortIdx (if fl then xs.map (ftzXV f) else xs) desc n
  let eqv (a b : XV) : Bool := ftzXV f a == ftzXV f b
  let refPerm := sortIdx xs desc true
  match ← r.str "what" with
  | "value" =>
    let g ← r.gxv
    if r.has "ref" then
      match ← r.refXV with
      | some v => if ¬ eqv v xs[refPerm[j]!]! then throw "the fuzzer's reference differs from the exact value"
      | none => if xs[refPerm[j]!]! != .nan then throw "the fuzzer's reference differs from the exact value"
    let gv := g.getD .nan
    return if perms.any (fun p => eqv gv xs[p[j]!]!) then { verdict := .within, why := "the GPU value is the sorted value" }
      else { verdict := .confirmed, why := s!"the GPU value is not the value at sorted position {j}" }
  | "index" =>
    let g ← r.int "gpu"
    let stable := (← r.str "stable") == "1"
    let ok (p : Array Nat) (i : Int) : Bool :=
      if stable then i == (p[j]! : Int) else 0 ≤ i ∧ i < xs.size ∧ eqv xs[i.toNat]! xs[p[j]!]!
    if r.has "ref" then
      if ¬ perms.any (ok · (← r.int "ref")) then throw "the fuzzer's reference differs from the exact index"
    return if perms.any (ok · g) then { verdict := .within, why := "the GPU index is a correct sorted index" }
      else { verdict := .confirmed, why := s!"the GPU index {g} is not the {if stable then "stable " else ""}sorted index at position {j} ({refPerm[j]!})" }
  | w => throw s!"unknown output {w}"

/-! ## The op table -/

/-- What the check does for an op (`lib.name` of the fuzzer's registry). -/
inductive Kind where
  | dot (k : DotKind)
  | qdot
  | sum (mean : Bool)
  | elem (op : String)
  | int (op : String)
  | ext (isMax : Bool)
  | arg (isMax : Bool)
  | sort
  | anyAll (isAll : Bool)
  | lse
  | softmax (log : Bool)

def opKind (op : String) : Option Kind :=
  match (op.splitOn ".") with
  | [lib, name] => kindOf lib name
  | _ => none
where
  kindOf (lib name : String) : Option Kind :=
    match name with
    | "matmul" | "gather_mm" | "segmented_mm" => some (.dot .mm)
    | "addmm" => some (.dot .addmm)
    | "conv1d" => some (.dot .conv)
    -- PyTorch's weight and bias gradients (`leanfuzz._grad_conv`: dw, db as dot products)
    | "grad_conv1d" => some (.dot .conv)
    | "conv2d" => some (.dot (if lib == "torch" then .conv2dTile else .conv))
    | "block_masked_mm" => some (.dot .masked)
    | "weight_int8pack_mm" => some (.dot .int8)
    | "quantized_matmul" | "gather_qmm" | "fp_quantized_matmul" | "fp_gather_qmm" => some .qdot
    | "sum" | "cumsum" | "u_sum" | "u_cumsum" => some (.sum false)
    | "mean" => some (.sum true)
    | "add" | "subtract" | "multiply" | "divide" | "square" | "maximum" | "minimum" | "abs"
    | "negative" | "reciprocal" | "sqrt" | "rsqrt" | "exp" | "log" | "remainder" => some (.elem name)
    | "int_add" => some (.int "add") | "int_sub" => some (.int "subtract")
    | "int_mul" => some (.int "multiply") | "int_floor_divide" => some (.int "floor_divide")
    | "int_remainder" => some (.int "remainder") | "int_maximum" => some (.int "maximum")
    | "int_abs" => some (.int "abs") | "int_negative" => some (.int "negative")
    | "left_shift" => some (.int "left_shift") | "right_shift" => some (.int "right_shift")
    | "bitwise_and" => some (.int "bitwise_and") | "bitwise_xor" => some (.int "bitwise_xor")
    | "max" | "cummax" | "max_pool1d" | "max_pool2d" | "max_pool3d" => some (.ext true)
    | "min" | "cummin" => some (.ext false)
    | "argmax" => some (.arg true)
    | "argmin" => some (.arg false)
    | "sort" | "argsort" | "sort_dt" | "argsort_dt" | "u_sort" => some .sort
    | "any" => some (.anyAll false)
    | "all" => some (.anyAll true)
    | "logsumexp" => some .lse
    | "softmax" => some (.softmax false)
    | "log_softmax" => some (.softmax true)
    | _ => none

/-- A float model, checked against the fuzzer's reference, then judged. -/
def viaModel (r : Req) (mk : Fmt → M Model) : M Outcome := do
  let dt ← r.str "dt"
  if r.has "odt" then
    let odt ← r.str "odt"
    -- NumPy has no bfloat16 dtype (and half-precision arbitration widens float16 to float32);
    -- bfloat16/float16 bounds, overflow and FTZ strictly dominate float32, so widening to float32 is sound.
    if odt != dt && !(odt == "float32" && (dt == "bfloat16" || dt == "float16")) then
      throw s!"output dtype {odt} differs from input dtype {dt}"
  let f ← match fmtOf dt with
    | some f => pure f
    | none => throw "not a float type"
  let m ← mk f
  let ref ← if r.has "ref" then some <$> r.fv "ref" else pure none
  if ¬ refOk m ref then
    throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
  return judge m (← r.fv "gpu")

def check (r : Req) : M Outcome := do
  let op ← r.str "op"
  let isInt := (intBits (← r.str "dt")).isSome
  match opKind op with
  | none => throw s!"op {op} not modelled"
  | some k => match k with
    | .dot dk => viaModel r (kDot r · dk)
    | .qdot => viaModel r (kQdot r ·)
    | .sum mean => if isInt ∧ ¬ mean then kInt r "sum" else viaModel r (kSum r · mean)
    | .elem e => if isInt then throw "integer elementwise op" else
        match ← kElemNaN r e with
        | some o => pure o
        | none => viaModel r (kElem r · e)
    | .int e => kInt r e
    | .ext b => kExt r b
    | .arg b => kArg r b
    | .sort => kSort r
    | .anyAll a => kAnyAll r a
    | .lse => viaModel r (kLse r ·)
    | .softmax l => viaModel r (kSoftmax r · l)

/-- The binary64 bits of (an approximation of) `q`, as 16 hex digits. -/
def hex64 (q : Rat) : String :=
  let b := (ratToFloat q).toBits.toNat
  String.ofList ((List.range 16).reverse.map fun i => Nat.toDigits 16 (b / 16 ^ i % 16) |>.head!)

/-- The request with the CPU backend's value of the element (`cpu`, `cpu_im`) as the value
judged. -/
def Req.cpu (r : Req) (v : String) : Req :=
  let kv := r.kv.insert "gpu" v
  ⟨match r.kv.get? "cpu_im" with
    | some w => kv.insert "gpu_im" w
    | none => kv⟩

/-- One output line: `id verdict lo=.. hi=.. bound=.. [cpu=..] why=..` (numbers as binary64 bits),
with the check `chk` (`Fuzz.More.checkAll` adds the ops of `Fuzz/More.lean`). A request with a
`cpu` value gets the verdict of the same check on it as `cpu=` (the fuzz gate,
`Verdict/FuzzGate.lean`, needs an element wrong on the GPU and within on the CPU). -/
def answerWith (chk : Req → M Outcome) (line : String) : String :=
  let r := parseReq line
  let id := r.kv.getD "id" "?"
  let run (r : Req) : Outcome := match chk r with
    | .ok o => o
    | .error e => { verdict := .unchecked, why := e }
  let o := run r
  let cpu := match r.kv.get? "cpu" with
    | some v => s!" cpu={(run (r.cpu v)).verdict.name}"
    | none => ""
  s!"{id} {o.verdict.name} lo={hex64 o.lo} hi={hex64 o.hi} bound={hex64 o.bound}{cpu} why={o.why}"

end AIRLean.Fuzz
