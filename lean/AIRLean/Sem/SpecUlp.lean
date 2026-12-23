import AIRLean.Sem.Float
import AIRLean.Sem.Value
import AIRLean.Fuzz.OpsExt

/-!
# Spec-ULP interval evaluation for approximate Metal math functions

Metal Shading Language §7.4 specifies maximum ULP error bounds for transcendental and fast-math
intrinsics (`atan2`, `fast_pow`, `fast_log`, `log2`, `exp`, `sin`, `cos`, ...). Rather than
requiring a per-chip measured table for every function, this module encloses each supported
intrinsic's output in a closed IEEE-754 float interval `[lo, hi]` computed from a certified
rational (`Rat`) interval oracle (`Fuzz.Num`, `Fuzz.Series`, `Fuzz.OpsExt`) widened by the MSL
§7.4 ULP bound (no host `libm` dependency in `evalCall`), propagates intervals soundly through
arithmetic (`fneg`, `fadd`, `fsub`, `fmul`, `fdiv`), and collapses an interval to an exact value
**only** when every float in `[lo, hi]` yields the exact same comparison (`fcmp`) or integer
truncation (`fptosi` / `fptoui`).

When an interval straddles a comparison threshold or integer boundary, or flows into an
unsupported operation, collapse returns `none` and the caller keeps the value unknown/approximate
(never collapses an ambiguous interval).

Proved:
* `ordKey_stepDown_le`, `ordKey_le_stepUp`: stepping down/up moves monotonically in `ordKey`.
* `enclose_mem`: the center lies inside `enclose k center u`.
* `decodeRat_ordKey_mono`: `ordKey` respects exact rational value order on finite floats.
* `encloseRat_sound`, `encloseRat_mem_rat`: certified rational-interval enclosure is finite,
  ordered, and contains every finite float whose exact rational value lies in `[lo, hi]`.
* `fcmpIv_olt_sound`, `fcmpIv_ogt_sound`, `fcmpIv_ole_sound`, `fcmpIv_oge_sound`: whenever
  `fcmpIv` returns `some true` on intervals `a` and `b`, the comparison holds for every pair of
  finite floats `x ∈ a` and `y ∈ b`.
* `fcmpIv_overlap_none`: strict comparisons (`olt`, `ogt`) never return `some true` when two
  intervals share a point.
-/

namespace AIRLean.Sem.SpecUlp
open AIRLean.IR AIRLean.Sem
open AIRLean.Fuzz (pow2 flog2)
open AIRLean.ErrorBounds (ab)

/-- Width in bits of a supported interval float format (16 for half/bfloat, 32 for float). -/
def widthBits : FKind → Option Nat
  | .half | .bfloat => some 16
  | .float => some 32
  | .double => none

/-- Maximum finite magnitude bit pattern for format `k` (all exponent bits 1 except LSB, all
mantissa bits 1). -/
def maxFinMag : FKind → Nat
  | .half => 0x7BFF
  | .bfloat => 0x7F7F
  | .float => 0x7F7FFFFF
  | .double => 0

/-- Sign bit mask as `Nat`. -/
def signMask : FKind → Nat
  | .half | .bfloat => 0x8000
  | .float => 0x80000000
  | .double => 0

/-- True when `bits` encodes a finite (non-NaN, non-Inf) float of format `k`. -/
def isFiniteBits (k : FKind) (bits : UInt64) : Bool :=
  match widthBits k with
  | none => false
  | some _ =>
    let mag := bits.toNat % signMask k
    mag ≤ maxFinMag k

/-- True when `bits` encodes a non-zero subnormal float of format `k`. -/
def isSubnormalBits (k : FKind) (bits : UInt64) : Bool :=
  let mag := bits.toNat % signMask k
  match k with
  | .float => mag > 0 && mag < 0x00800000
  | .half => mag > 0 && mag < 0x0400
  | .bfloat => mag > 0 && mag < 0x0080
  | .double => false

/-- Monotone total-order key for finite floats of format `k`:
  * `-maxFin` maps to `0`,
  * `-0` maps to `maxFinMag k`,
  * `+0` maps to `maxFinMag k`,
  * `+maxFin` maps to `2 * maxFinMag k`.
Notice `-0` and `+0` share the same numeric key (`maxFinMag k`), matching IEEE-754 numeric order! -/
def ordKey (k : FKind) (bits : UInt64) : Nat :=
  let s := signMask k
  let m := maxFinMag k
  let mag := bits.toNat % s
  if (bits.toNat / s) % 2 != 0 then
    m - min mag m
  else
    m + min mag m

/-- Inverse of `ordKey` on `[0, 2 * maxFinMag k]` (`maxFinMag k` maps to `+0`). -/
def ofOrdKey (k : FKind) (key : Nat) : UInt64 :=
  let s := signMask k
  let m := maxFinMag k
  if key < m then
    UInt64.ofNat (s + (m - key))
  else
    UInt64.ofNat (min (key - m) m)

/-- Step `bits` downward by `u` representable floats, clamping at `-maxFin` (no NaN/Inf). -/
def stepDown (k : FKind) (bits : UInt64) (u : Nat) : UInt64 :=
  ofOrdKey k (ordKey k bits - u)

/-- Step `bits` upward by `u` representable floats, clamping at `+maxFin` (no NaN/Inf). -/
def stepUp (k : FKind) (bits : UInt64) (u : Nat) : UInt64 :=
  ofOrdKey k (min (2 * maxFinMag k) (ordKey k bits + u))

/-- A closed finite float interval `[lo, hi]` in format `k`, with `ordKey k lo ≤ ordKey k hi`. -/
structure Interval where
  k : FKind
  lo : UInt64
  hi : UInt64
  deriving Repr, BEq, Inhabited

/-- Whether finite float `x` lies in interval `iv`. -/
def mem (iv : Interval) (x : UInt64) : Prop :=
  ordKey iv.k iv.lo ≤ ordKey iv.k x ∧ ordKey iv.k x ≤ ordKey iv.k iv.hi

/-- Enclose finite `center` by `±u` ULPs; returns `none` if `center` is non-finite, unsupported
format, or widening would reach the overflow/infinity boundary (`maxFinMag`). -/
def enclose (k : FKind) (center : UInt64) (u : Nat) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k center then none
  else
    let cKey := ordKey k center
    let top := 2 * maxFinMag k
    if cKey < u || cKey + u > top then none
    else some { k, lo := stepDown k center u, hi := stepUp k center u }

/-- Degenerate exact interval `[x, x]` for a finite float `x`. -/
def point (k : FKind) (x : UInt64) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k x then none
  else some { k, lo := x, hi := x }

/-! ## MSL §7.4 ULP error bounds -/

/-- Strip `air.` / `llvm.` prefix and `.f32`/`.f16` type suffix, returning `(baseName, isFast)`. -/
def parseMathName (name : String) : Option (String × Bool) :=
  let parts := name.splitOn "."
  match parts with
  | pfx :: body :: _ =>
    if pfx != "air" && pfx != "llvm" then none
    else if body.startsWith "fast_" then some ((body.drop 5).toString, true)
    else if body.startsWith "precise_" then some ((body.drop 8).toString, false)
    else some (body, false)
  | _ => none

/-- Conservative MSL §7.4 / multi-generation Apple Silicon (M1/M2/M4 Pro) ULP bound for math
intrinsic `name` in format `k`. Every bound is strictly above the maximum error measured across
Apple7 (M1), Apple8 (M2), and Apple9 (M4 Pro) (`eval/research/results.json`, section `math_ulp`):
* `fast` hyperbolic functions (`fast_sinh` 6,027 ULP, `fast_tanh` 72,282 ULP on M1/M2, `fast_cosh`
  63 ULP) and `fast` trig/log functions whose Apple7/Apple8 hardware SFU exceeds tight bounds
  (`fast_log` 6.48M ULP, `fast_log2` 55k ULP, `fast_log10` 52k ULP, `fast_sin` 14.48M ULP,
  `fast_cos` 4.32M ULP, `fast_tan` unbounded on M1/M2) return `none` so they stay approximate. -/
def specUlp (name : String) (k : FKind) (fastMath : Bool := false) : Option Nat :=
  match k, parseMathName name with
  | .float, some (fn, fast0) =>
    let fast := fast0 || fastMath
    match fn, fast with
    | "log", false | "log2", false | "log10", false => some 4
    | "log", true  | "log2", true  | "log10", true  => none
    | "exp", false | "exp2", false | "exp10", false => some 4
    | "exp2", true => some 6
    | "exp", true  | "exp10", true => some 128      -- M1/M2/M4 measured: fast exp 63.3 ULP, fast exp10 75.8 ULP
    | "sin", false | "cos", false  => some 5
    | "tan", false => some 6
    | "sin", true  | "cos", true   | "tan", true    => none
    | "asin", false | "acos", false | "atan", false => some 5
    | "asin", true  | "acos", true  | "atan", true  => some 16
    | "atan2", false => some 6
    | "atan2", true  => some 16
    | "sinh", false | "cosh", false | "tanh", false => some 5
    | "sinh", true  | "cosh", true  | "tanh", true  => none
    | "asinh", false | "acosh", false | "atanh", false => some 8  -- MSL Table 8.1: 4/4/5 ULP; M4 Pro max 3.88/3.26/3.80 ULP
    | "asinh", true  | "acosh", true  | "atanh", true  => none    -- fast_asinh inf, fast_atanh 793k ULP, fast_acosh uses fast_log
    | "sinpi", false | "cospi", false => some 6                   -- MSL Table 8.1: 4 ULP; M4 Pro max 2.04/1.99 ULP away from zeros
    | "tanpi", false => some 8                                    -- MSL Table 8.1: 6 ULP; M4 Pro max 3.47 ULP away from zeros/poles
    | "sinpi", true  | "cospi", true  | "tanpi", true  => none    -- cross-gen M1/M2 fast trig SFU safety
    | "pow", false  | "powr", false => some 16
    | "pow", true   | "powr", true  => some 64      -- M1/M2/M4 measured: fast pow 37.4 ULP on |y*log2(x)| <= 32
    | "sqrt", false | "rsqrt", false => some 2
    | "sqrt", true  | "rsqrt", true  => some 4
    | _, _ => none
  | .half, some (fn, fast0) =>
    let fast := fast0 || fastMath
    match fn, fast with
    | "log", _ | "log2", _ | "log10", _
    | "exp", _ | "exp2", _ | "exp10", _
    | "sin", _ | "cos", _  | "tan", _
    | "asin", _ | "acos", _ | "atan", _ | "atan2", _
    | "sinh", _ | "cosh", _ | "tanh", _
    | "asinh", _ | "acosh", _ | "atanh", _
    | "sinpi", _ | "cospi", _ | "tanpi", _
    | "pow", _ | "powr", _ | "sqrt", _ | "rsqrt", _ => some (if fast then 8 else 4)
    | _, _ => none
  | _, _ => none

/-! ## Certified rational interval oracle (no host `libm`) -/

/-- `(expBits, mantBits, emin, emax)` for supported interval float formats. -/
def fmtParams : FKind → Option (Nat × Nat × Int × Int)
  | .half => some (5, 10, -14, 15)
  | .bfloat => some (8, 7, -126, 127)
  | .float => some (8, 23, -126, 127)
  | .double => none

/-- Exact nonnegative rational magnitude encoded by raw magnitude bits `mag` for format parameters
`(mb, bias)`. -/
def magRat (mb : Nat) (bias : Int) (mag : Nat) : Rat :=
  let e := mag / 2 ^ mb
  let m := mag % 2 ^ mb
  if e == 0 then (m : Rat) * pow2 (1 - bias - mb)
  else ((m + 2 ^ mb : Nat) : Rat) * pow2 ((e : Int) - bias - mb)

/-- Exact rational value of a finite float bit pattern in format `k`; `none` for `.double`, NaN,
or Inf. -/
def decodeRat (k : FKind) (bits : UInt64) : Option Rat :=
  if !isFiniteBits k bits then none
  else match fmtParams k with
  | none => none
  | some (eb, mb, _, _) =>
    let s := signMask k
    let mag := bits.toNat % s
    let neg := (bits.toNat / s) % 2 != 0
    let bias : Int := 2 ^ (eb - 1) - 1
    let v := magRat mb bias mag
    some (if neg then -v else v)

/-- Flush a binary32 subnormal operand to signed zero when FTZ is enabled. -/
def flushInputBits (k : FKind) (ftz : Bool) (b : UInt64) : UInt64 :=
  if ftz && k == .float && (b.toNat &&& 0x7F800000) == 0 then b &&& 0x80000000 else b

/-- Candidate greatest finite float bit pattern `≤ q` for `q > 0` in format `k`, computed purely
over `Rat` (no host `Float`). -/
def ratFloorPosBits (k : FKind) (q : Rat) : Option UInt64 := do
  let (eb, mb, emin, emax) ← fmtParams k
  let e := flog2 q
  if e > emax then none
  else if e < emin then
    let step := pow2 (emin - mb)
    let m := (q / step).floor.toNat
    if m > maxFinMag k then none else some (UInt64.ofNat m)
  else
    let step := pow2 (e - mb)
    let m := (q / step).floor.toNat
    let bias : Int := 2 ^ (eb - 1) - 1
    let eRaw := (e + bias).toNat
    let twoMb := 2 ^ mb
    if m < twoMb then none
    else
      let raw := (eRaw <<< mb) + (m - twoMb)
      if raw > maxFinMag k then none else some (UInt64.ofNat raw)

/-- Candidate least finite float bit pattern `≥ q` for `q > 0` in format `k`, computed purely
over `Rat` (no host `Float`). -/
def ratCeilPosBits (k : FKind) (q : Rat) : Option UInt64 := do
  let (eb, mb, emin, emax) ← fmtParams k
  let e := flog2 q
  if e > emax then none
  else if e < emin then
    let step := pow2 (emin - mb)
    let m0 := (q / step).floor.toNat
    let m := if (m0 : Rat) * step == q then m0 else m0 + 1
    if m > maxFinMag k then none else some (UInt64.ofNat m)
  else
    let step := pow2 (e - mb)
    let m0 := (q / step).floor.toNat
    let bias : Int := 2 ^ (eb - 1) - 1
    let eRaw := (e + bias).toNat
    let twoMb := 2 ^ mb
    if m0 < twoMb then none
    else if (m0 : Rat) * step == q then
      let raw := (eRaw <<< mb) + (m0 - twoMb)
      if raw > maxFinMag k then none else some (UInt64.ofNat raw)
    else
      let raw := (eRaw <<< mb) + (m0 - twoMb) + 1
      if raw > maxFinMag k then none else some (UInt64.ofNat raw)

/-- Candidate greatest finite float bit pattern `≤ q` in format `k` (pure `Rat`). -/
def ratFloorBits (k : FKind) (q : Rat) : Option UInt64 :=
  if (widthBits k).isNone then none
  else if q == 0 then some 0
  else if 0 < q then ratFloorPosBits k q
  else (ratCeilPosBits k (-q)).map (· ^^^ UInt64.ofNat (signMask k))

/-- Candidate least finite float bit pattern `≥ q` in format `k` (pure `Rat`). -/
def ratCeilBits (k : FKind) (q : Rat) : Option UInt64 :=
  if (widthBits k).isNone then none
  else if q == 0 then some 0
  else if 0 < q then ratCeilPosBits k q
  else (ratFloorPosBits k (-q)).map (· ^^^ UInt64.ofNat (signMask k))

/-- Check-and-certify conversion of a rational enclosure `[lo, hi]` into a finite float `Interval`
in format `k` widened outward by `u` ULPs. Independently verifies `decodeRat k bLo ≤ lo` and
`hi ≤ decodeRat k bHi`, so soundness rests purely on `decodeRat` and `ordKey`. -/
def encloseRat (k : FKind) (lo hi : Rat) (u : Nat) : Option Interval := do
  if (widthBits k).isNone || decide (hi < lo) then none
  let bLo ← ratFloorBits k lo
  let bHi ← ratCeilBits k hi
  if !isFiniteBits k bLo || !isFiniteBits k bHi then none
  let qLo ← decodeRat k bLo
  let qHi ← decodeRat k bHi
  if decide (lo < qLo) || decide (qHi < hi) then none
  let loK := ordKey k bLo
  let hiK := ordKey k bHi
  let top := 2 * maxFinMag k
  if loK > hiK || loK < u || hiK + u > top then none
  some { k, lo := ofOrdKey k (loK - u), hi := ofOrdKey k (hiK + u) }

/-- True when a rational interval intersects `[-1/8, 1/8]` (near a zero crossing or pole
where small absolute range-reduction error amplifies into unbounded ULP error). -/
def nearZero (iv : Fuzz.Iv) : Bool :=
  decide (iv.lo ≤ (1 : Rat) / 8 ∧ -(1 : Rat) / 8 ≤ iv.hi)

/-- Exact period-2 rational reduction for `sinpi(x) = sin(πx)` and `cospi(x) = cos(πx)`:
`r = x - 2 * floor((x + 1) / 2) ∈ [-1, 1)` avoids irrational range-reduction error before
multiplying by `Fuzz.piIv`. -/
def trigPiIv (isSin : Bool) (x : Rat) : Option Fuzz.Iv := do
  let k : Int := ((x + 1) / 2).floor
  let r : Rat := x - 2 * (k : Rat)
  let theta : Fuzz.Iv := Fuzz.piIv.cmul r
  Fuzz.trigAt isSin theta.lo theta.hi

/-- Certified rational interval oracle for supported Metal math intrinsics, backed by
`Fuzz.Num`, `Fuzz.Series`, `Fuzz.Check`, and `Fuzz.OpsExt` (any uncovered function or unsafe
domain returns `none`, failing closed to `SUSPECT`). -/
def evalRatIv (fn : String) (fast : Bool) (k : FKind) (xs : List Rat) : Option Fuzz.Iv :=
  match xs with
  | [x] =>
    -- MSL §7.4: fast trig accuracy is guaranteed only on [-π, π]; precise trig probed on [-100, 100]
    if fast && (fn == "sin" || fn == "cos" || fn == "tan") && decide (Fuzz.piIv.lo < ab x) then none
    else if !fast && (fn == "sin" || fn == "cos" || fn == "tan") && decide (100 < ab x) then none
    else if (fn == "sinpi" || fn == "cospi" || fn == "tanpi") && decide (1000000 < ab x) then none
    -- Fast exp/exp10 near overflow/underflow boundaries can flush or overflow unpredictably
    else if fast && fn == "exp" && ((k == .half && decide ((19 : Rat) / 2 < ab x)) ||
        (k != .half && decide (87 < ab x))) then none
    else if fast && fn == "exp10" && ((k == .half && decide ((41 : Rat) / 10 < ab x)) ||
        (k != .half && decide ((375 : Rat) / 10 < ab x))) then none
    else match fn with
    | "sqrt" => if x < 0 then none else Fuzz.sqrtEncl 64 x
    | "rsqrt" => if x ≤ 0 then none else (Fuzz.sqrtEncl 64 x).bind Fuzz.ivInv
    | "exp" => if 90 < x then none else Fuzz.expFast 64 x
    | "exp2" =>
      if 130 < x then none
      else if x < -160 then some ⟨0, pow2 (-155)⟩
      else Fuzz.exp2Iv x
    | "exp10" =>
      if 40 < ab x then none
      else (Fuzz.logIv 10).bind fun l10 => Fuzz.expIvI (l10.cmul x)
    | "log" => Fuzz.logIv x
    | "log2" => Fuzz.log2Iv x
    | "log10" => Fuzz.log10Iv x
    | "sin" => do
      let iv ← Fuzz.trigReduced true x
      if nearZero iv then none else some iv
    | "cos" => do
      let iv ← Fuzz.trigReduced false x
      if nearZero iv then none else some iv
    | "tan" => do
      let s ← Fuzz.trigReduced true x
      let c ← Fuzz.trigReduced false x
      if nearZero s || nearZero c then none else Fuzz.ivDiv s c
    | "asin" => Fuzz.asinIv x
    | "acos" => Fuzz.acosIv x
    | "atan" => Fuzz.atanIv x
    | "sinh" => if 90 < ab x then none else Fuzz.sinhIv x
    | "cosh" => if 90 < ab x then none else Fuzz.coshIv x
    | "tanh" => Fuzz.tanhIv x
    | "asinh" => if pow2 120 < ab x then none else Fuzz.asinhIv x
    | "acosh" => if x < 1 ∨ pow2 120 < x then none else Fuzz.acoshIv x
    | "atanh" => if 1 ≤ ab x then none else Fuzz.atanhIv x
    | "sinpi" => do
      let iv ← trigPiIv true x
      if nearZero iv then none else some iv
    | "cospi" => do
      let iv ← trigPiIv false x
      if nearZero iv then none else some iv
    | "tanpi" => do
      let s ← trigPiIv true x
      let c ← trigPiIv false x
      if nearZero s || nearZero c then none else Fuzz.ivDiv s c
    | _ => none
  | [x, y] =>
    match fn with
    | "atan2" => if x == 0 && y < 0 then none else Fuzz.atan2Iv x y
    | "pow" =>
      if fast then
        if x ≤ 0 then none
        else do
          let l2 ← Fuzz.log2Iv x
          if (l2.cmul y).mag > 32 then none
          Fuzz.powIv x y
      else Fuzz.powIv x y
    | "powr" =>
      if x < 0 || (x == 0 && y ≤ 0) then none
      else if fast then
        if x ≤ 0 then none
        else do
          let l2 ← Fuzz.log2Iv x
          if (l2.cmul y).mag > 32 then none
          Fuzz.powIv x y
      else Fuzz.powIv x y
    | _ => none
  | _ => none

/-- Evaluate a supported math intrinsic on exact finite scalar float operands using the certified
rational interval oracle (`evalRatIv` + `encloseRat`, widened by `specUlp + 1` ULPs beyond the
outward-rounded `[bLo, bHi]` bracket). Rejects inputs outside the safe normal domain, non-finite
inputs, or subnormal/overflowing outputs under FTZ. -/
def evalCall (name : String) (ftz : Bool) (rty : Ty) (args : Array Val)
    (fastMath : Bool := false) : Option Interval := do
  let .float k := rty | none
  let ulps ← specUlp name k fastMath
  let (fn, fast0) ← parseMathName name
  let fast := fast0 || fastMath
  let toRat : Val → Option Rat
    | .flt k' b =>
      if k' != k || !isFiniteBits k b then none
      else decodeRat k (flushInputBits k ftz b)
    | _ => none
  let xs ← args.toList.mapM toRat
  let rIv ← evalRatIv fn fast k xs
  let iv ← encloseRat k rIv.lo rIv.hi (ulps + 1)
  -- Under FTZ (denorms_disable), fail closed when the interval touches subnormals.
  if ftz && (isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

/-! ## Sound interval arithmetic -/

/-- Exact negation of a finite float interval. -/
def fnegIv (a : Interval) : Option Interval :=
  if (widthBits a.k).isNone then none
  else
    let sb := UInt64.ofNat (signMask a.k)
    let lo := a.hi ^^^ sb
    let hi := a.lo ^^^ sb
    if isFiniteBits a.k lo && isFiniteBits a.k hi then
      some { k := a.k, lo, hi }
    else none

/-- Combine four corner results of a monotone/bilinear binary float op and widen by ±2 ULP
(covers IEEE rounding + FTZ). -/
def combineCorners (k : FKind) (cs : List UInt64) : Option Interval := do
  if (widthBits k).isNone || cs.isEmpty then none
  if !cs.all (isFiniteBits k) then none
  let keys := cs.map (ordKey k)
  let loK := keys.foldl min (keys.head!)
  let hiK := keys.foldl max (keys.head!)
  let top := 2 * maxFinMag k
  let margin := 2
  if loK < margin || hiK + margin > top then none
  some { k, lo := ofOrdKey k (loK - margin), hi := ofOrdKey k (hiK + margin) }

/-- Sound interval propagation for `fadd`, `fsub`, `fmul`, `fdiv` (for `fdiv`, rejects any divisor
interval containing `0`). Rejects `reassoc`/`afn`/`fast` fast-math flags (and `arcp` on `fdiv`),
and fails closed when FTZ is enabled and an operand or output interval touches subnormals. -/
def fbinIv (op : BinOp) (ftz : Bool) (a b : Interval) (fl : Flags := []) : Option Interval := do
  if a.k != b.k || (widthBits a.k).isNone then none
  if fl.contains "reassoc" || fl.contains "afn" || fl.contains "fast" then none
  if op == .fdiv && fl.contains "arcp" then none
  let k := a.k
  if ftz && (isSubnormalBits k a.lo || isSubnormalBits k a.hi ||
      isSubnormalBits k b.lo || isSubnormalBits k b.hi) then none
  let fop : Float.FBin ← match op with
    | .fadd => some .add
    | .fsub => some .sub
    | .fmul => some .mul
    | .fdiv =>
      let z := maxFinMag k
      if ordKey k b.lo ≤ z && z ≤ ordKey k b.hi then none else some .div
    | _ => none
  let cs := [
    (Float.binop fop k ftz a.lo b.lo).bits,
    (Float.binop fop k ftz a.lo b.hi).bits,
    (Float.binop fop k ftz a.hi b.lo).bits,
    (Float.binop fop k ftz a.hi b.hi).bits
  ]
  let iv ← combineCorners k cs
  if ftz && (isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

/-- Sound interval propagation for `fma(a, b, c)` / `fmuladd(a, b, c)` (`a * b + c`). -/
def fmaIv (ftz : Bool) (a b c : Interval) : Option Interval := do
  let p ← fbinIv .fmul ftz a b
  fbinIv .fadd ftz p c

/-- Recognise `@air.convert.{s,u}.i<W>.f.f{32,16}` (Metal float-to-integer conversion intrinsic;
rejects `w < 2` since `i1` is boolean `x != 0`, not monotone truncation). -/
def airConvertInt? (name : String) : Option (Bool × Nat) :=
  match name.splitOn "." with
  | ["air", "convert", su, it, "f", ft] =>
    if (su == "s" || su == "u") && it.startsWith "i" && (ft == "f32" || ft == "f16") then
      ((it.drop 1).toString.toNat?).bind (fun w => if w < 2 then none else some (su == "s", w))
    else none
  | _ => none

/-- True for `llvm.fmuladd.*`, `llvm.fma.*`, `air.fma.*`, `air.fast_fma.*`. -/
def isFmaName (name : String) : Bool :=
  name.startsWith "llvm.fmuladd." || name.startsWith "llvm.fma." ||
    name.startsWith "air.fma." || name.startsWith "air.fast_fma."

/-! ## Interval collapse: comparisons and integer conversions -/

/-- Decide `fcmp pred a b` when the truth value is identical for EVERY `(x, y) ∈ a × b`
(both intervals finite, no NaNs); returns `none` when the intervals overlap or the result is not
constant across `a × b`. -/
def fcmpIv (p : FCmp) (a b : Interval) : Option Bool :=
  if a.k != b.k then none else
  let k := a.k
  let alo := ordKey k a.lo
  let ahi := ordKey k a.hi
  let blo := ordKey k b.lo
  let bhi := ordKey k b.hi
  match p with
  | .olt | .ult =>
    if ahi < blo then some true
    else if bhi ≤ alo then some false
    else none
  | .ole | .ule =>
    if ahi ≤ blo then some true
    else if bhi < alo then some false
    else none
  | .ogt | .ugt =>
    if bhi < alo then some true
    else if ahi ≤ blo then some false
    else none
  | .oge | .uge =>
    if bhi ≤ alo then some true
    else if ahi < blo then some false
    else none
  | .oeq | .ueq =>
    if ahi < blo || bhi < alo then some false
    else if alo == ahi && blo == bhi && alo == blo then some true
    else none
  | .one | .une =>
    if ahi < blo || bhi < alo then some true
    else if alo == ahi && blo == bhi && alo == blo then some false
    else none
  | .ord => some true
  | .uno => some false
  | .true => some true
  | .false => some false

/-- Collapse `fptosi`/`fptoui` across interval `a`: because truncation toward zero is monotone on
finite floats, if both endpoints convert without overflow to the exact same `w`-bit integer `v`,
every float in `[a.lo, a.hi]` converts to `v`. -/
def fptoiIv (signed : Bool) (w : Nat) (a : Interval) : Option UInt64 :=
  if w == 0 || w > 64 || (widthBits a.k).isNone || !isFiniteBits a.k a.lo || !isFiniteBits a.k a.hi ||
      ordKey a.k a.lo > ordKey a.k a.hi then none else
  match Float.fptoi signed w a.k a.lo, Float.fptoi signed w a.k a.hi with
  | some v1, some v2 => if v1 == v2 then some v1 else none
  | _, _ => none

/-! ## Soundness theorems -/

private theorem fkind_eq_of_bne_false {a b : FKind} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem ordKey_ofOrdKey (k : FKind) (hk : (widthBits k).isSome) (key : Nat)
    (h : key ≤ 2 * maxFinMag k) : ordKey k (ofOrdKey k key) = key := by
  by_cases hlt : key < maxFinMag k <;>
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat | float =>
    simp only [ordKey, ofOrdKey, signMask, maxFinMag] at h hlt ⊢
    simp only [hlt, ↓reduceIte, UInt64.toNat_ofNat']
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    split <;> simp_all <;> omega

theorem ordKey_le_top (k : FKind) (b : UInt64) : ordKey k b ≤ 2 * maxFinMag k := by
  dsimp only [ordKey]
  split <;> omega

theorem ordKey_stepDown_le (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k (stepDown k b u) ≤ ordKey k b := by
  unfold stepDown
  have hle : ordKey k b - u ≤ 2 * maxFinMag k :=
    Nat.le_trans (Nat.sub_le _ _) (ordKey_le_top k b)
  rw [ordKey_ofOrdKey k hk _ hle]
  omega

theorem ordKey_le_stepUp (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k b ≤ ordKey k (stepUp k b u) := by
  unfold stepUp
  have hle : min (2 * maxFinMag k) (ordKey k b + u) ≤ 2 * maxFinMag k := Nat.min_le_left _ _
  rw [ordKey_ofOrdKey k hk _ hle]
  have hb := ordKey_le_top k b
  omega

theorem enclose_mem {k : FKind} {center : UInt64} {u : Nat} {iv : Interval}
    (h : enclose k center u = some iv) : mem iv center := by
  unfold enclose at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
    have hk : (widthBits k).isSome = true := by
      cases hw : widthBits k <;> simp_all
    split at h
    · cases h
    · cases h
      exact ⟨ordKey_stepDown_le k hk center u, ordKey_le_stepUp k hk center u⟩

theorem fcmpIv_olt_sound {a b : Interval} (h : fcmpIv .olt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x < ordKey a.k y := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hlt
      have hx2 := hx.2
      have hy1 := hy.1
      rw [← hk] at hy1
      omega
    · split at h <;> cases h

theorem fcmpIv_ogt_sound {a b : Interval} (h : fcmpIv .ogt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y < ordKey a.k x := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hlt
      have hx1 := hx.1
      have hy2 := hy.2
      rw [← hk] at hy2
      omega
    · split at h <;> cases h

theorem fcmpIv_ole_sound {a b : Interval} (h : fcmpIv .ole a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x ≤ ordKey a.k y := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hle
      have hx2 := hx.2
      have hy1 := hy.1
      rw [← hk] at hy1
      omega
    · split at h <;> cases h

theorem fcmpIv_oge_sound {a b : Interval} (h : fcmpIv .oge a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y ≤ ordKey a.k x := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hle
      have hx1 := hx.1
      have hy2 := hy.2
      rw [← hk] at hy2
      omega
    · split at h <;> cases h

theorem fcmpIv_overlap_none {a b : Interval}
    {z : UInt64} (ha : mem a z) (hb : mem b z) :
    fcmpIv .olt a b ≠ some true ∧ fcmpIv .ogt a b ≠ some true := by
  constructor
  · intro h
    have := fcmpIv_olt_sound h ha hb
    omega
  · intro h
    have := fcmpIv_ogt_sound h ha hb
    omega

/-! ### Interval arithmetic and conversion soundness (`fnegIv`, `fbinIv`, `fptoiIv`) -/

private theorem xor_pow2_mod_div (x n : Nat) :
    (x ^^^ 2 ^ n) % 2 ^ n = x % 2 ^ n ∧
    ((x ^^^ 2 ^ n) / 2 ^ n) % 2 = 1 - (x / 2 ^ n) % 2 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : i < n
    · have hne : n ≠ i := by omega
      simp [h, hne]
    · simp [h]
  · have htb : ((x ^^^ 2 ^ n) / 2 ^ n) % 2 = if (x ^^^ 2 ^ n).testBit n then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : ((x ^^^ 2 ^ n) / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hc : ((x ^^^ 2 ^ n) / 2 ^ n) % 2 = 1
      · simp [hc]
      · simp [hc]; omega
    have htbx : (x / 2 ^ n) % 2 = if x.testBit n then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hc : (x / 2 ^ n) % 2 = 1
      · simp [hc]
      · simp [hc]; omega
    rw [htb, htbx, Nat.testBit_xor, Nat.testBit_two_pow]
    cases x.testBit n <;> simp

private theorem isFiniteBits_xor_sign {k : FKind} (hk : (widthBits k).isSome) (x : UInt64) :
    isFiniteBits k (x ^^^ UInt64.ofNat (signMask k)) = isFiniteBits k x := by
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat =>
    have h := (xor_pow2_mod_div x.toNat 15).1
    simp only [isFiniteBits, widthBits, signMask, maxFinMag, UInt64.toNat_xor, UInt64.toNat_ofNat',
      show (0x8000 : Nat) % 2 ^ 64 = 2 ^ 15 by decide, show (0x8000 : Nat) = 2 ^ 15 by decide, h]
  | float =>
    have h := (xor_pow2_mod_div x.toNat 31).1
    simp only [isFiniteBits, widthBits, signMask, maxFinMag, UInt64.toNat_xor, UInt64.toNat_ofNat',
      show (0x80000000 : Nat) % 2 ^ 64 = 2 ^ 31 by decide, show (0x80000000 : Nat) = 2 ^ 31 by decide, h]

theorem ordKey_neg {k : FKind} (hk : (widthBits k).isSome) {x : UInt64}
    (hfin : isFiniteBits k x = true) :
    ordKey k (x ^^^ UInt64.ofNat (signMask k)) = 2 * maxFinMag k - ordKey k x := by
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat =>
    have h := xor_pow2_mod_div x.toNat 15
    simp only [isFiniteBits, widthBits, signMask, maxFinMag] at hfin
    have hfin' := of_decide_eq_true hfin
    simp only [ordKey, signMask, maxFinMag, UInt64.toNat_xor, UInt64.toNat_ofNat']
    have hm : (x.toNat ^^^ 0x8000 % 2 ^ 64) % 0x8000 = x.toNat % 0x8000 := by
      simpa [show (0x8000 : Nat) % 2 ^ 64 = 2 ^ 15 by decide, show (0x8000 : Nat) = 2 ^ 15 by decide] using h.1
    have hd : ((x.toNat ^^^ 0x8000 % 2 ^ 64) / 0x8000) % 2 = 1 - (x.toNat / 0x8000) % 2 := by
      simpa [show (0x8000 : Nat) % 2 ^ 64 = 2 ^ 15 by decide, show (0x8000 : Nat) = 2 ^ 15 by decide] using h.2
    rw [hm, hd, Nat.min_eq_left hfin']
    have hlt : (x.toNat / 0x8000) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h0 : (x.toNat / 0x8000) % 2 = 0
    · simp [h0]; omega
    · have h1 : (x.toNat / 0x8000) % 2 = 1 := by omega
      simp [h1]; omega
  | float =>
    have h := xor_pow2_mod_div x.toNat 31
    simp only [isFiniteBits, widthBits, signMask, maxFinMag] at hfin
    have hfin' : x.toNat % 0x80000000 ≤ 0x7F7FFFFF := of_decide_eq_true hfin
    simp only [ordKey, signMask, maxFinMag, UInt64.toNat_xor, UInt64.toNat_ofNat']
    have hm : (x.toNat ^^^ 0x80000000 % 2 ^ 64) % 0x80000000 = x.toNat % 0x80000000 := by
      simpa [show (0x80000000 : Nat) % 2 ^ 64 = 2 ^ 31 by decide, show (0x80000000 : Nat) = 2 ^ 31 by decide] using h.1
    have hd : ((x.toNat ^^^ 0x80000000 % 2 ^ 64) / 0x80000000) % 2 = 1 - (x.toNat / 0x80000000) % 2 := by
      simpa [show (0x80000000 : Nat) % 2 ^ 64 = 2 ^ 31 by decide, show (0x80000000 : Nat) = 2 ^ 31 by decide] using h.2
    rw [hm, hd, Nat.min_eq_left hfin']
    have hlt : (x.toNat / 0x80000000) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h0 : (x.toNat / 0x80000000) % 2 = 0
    · simp [h0]; omega
    · have h1 : (x.toNat / 0x80000000) % 2 = 1 := by omega
      simp [h1]; omega

/-- `fnegIv` soundly encloses exact IEEE negation of every finite float in `a`. -/
theorem fnegIv_sound {a iv : Interval} (h : fnegIv a = some iv) {x : UInt64}
    (hfin : isFiniteBits a.k x = true) (hx : mem a x) :
    mem iv (x ^^^ UInt64.ofNat (signMask a.k)) := by
  unfold fnegIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : (widthBits a.k).isSome = true := by
      cases hw : widthBits a.k <;> simp_all
    split at h
    · rename_i hok
      cases h
      simp only [Bool.and_eq_true] at hok
      have hhi : isFiniteBits a.k a.hi = true := by
        have := isFiniteBits_xor_sign hk a.hi; simpa [this] using hok.1
      have hlo : isFiniteBits a.k a.lo = true := by
        have := isFiniteBits_xor_sign hk a.lo; simpa [this] using hok.2
      unfold mem at hx ⊢
      dsimp only
      rw [ordKey_neg hk hhi, ordKey_neg hk hlo, ordKey_neg hk hfin]
      have h1 := ordKey_le_top a.k a.lo
      have h2 := ordKey_le_top a.k x
      have h3 := ordKey_le_top a.k a.hi
      omega
    · cases h

private theorem foldl_min_le : ∀ (l : List Nat) (acc : Nat),
    l.foldl min acc ≤ acc ∧ ∀ x ∈ l, l.foldl min acc ≤ x
  | [], acc => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | a :: t, acc => by
    simp only [List.foldl_cons]
    obtain ⟨hacc, hmem⟩ := foldl_min_le t (min acc a)
    refine ⟨Nat.le_trans hacc (Nat.min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans hacc (Nat.min_le_right _ _)
    · exact hmem x ht

private theorem foldl_max_ge : ∀ (l : List Nat) (acc : Nat),
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc
  | [], acc => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | a :: t, acc => by
    simp only [List.foldl_cons]
    obtain ⟨hacc, hmem⟩ := foldl_max_ge t (max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hacc, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) hacc
    · exact hmem x ht

/-- `combineCorners` encloses every corner value in `cs`. -/
theorem combineCorners_mem {k : FKind} {cs : List UInt64} {iv : Interval}
    (h : combineCorners k cs = some iv) {c : UInt64} (hc : c ∈ cs) : mem iv c := by
  unfold combineCorners at h
  dsimp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i hne
    simp only [Bool.or_eq_true, not_or] at hne
    have hk : (widthBits k).isSome = true := by
      cases hw : widthBits k <;> simp_all
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hbd
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbd
        have hmem : ordKey k c ∈ cs.map (ordKey k) := List.mem_map.mpr ⟨c, hc, rfl⟩
        have hlo_le : (cs.map (ordKey k)).foldl min ((cs.map (ordKey k)).head!) ≤ ordKey k c :=
          (foldl_min_le _ _).2 _ hmem
        have hhi_ge : ordKey k c ≤ (cs.map (ordKey k)).foldl max ((cs.map (ordKey k)).head!) :=
          (foldl_max_ge _ _).2 _ hmem
        unfold mem
        dsimp only
        have hlo_top : (cs.map (ordKey k)).foldl min ((cs.map (ordKey k)).head!) - 2 ≤ 2 * maxFinMag k := by
          have := ordKey_le_top k c; omega
        have hhi_top : (cs.map (ordKey k)).foldl max ((cs.map (ordKey k)).head!) + 2 ≤ 2 * maxFinMag k := hbd.2
        rw [ordKey_ofOrdKey k hk _ hlo_top, ordKey_ofOrdKey k hk _ hhi_top]
        omega

/-- Every corner result of `fbinIv` lies inside its returned interval. -/
theorem fbinIv_corners_sound {op : BinOp} {ftz : Bool} {a b iv : Interval} {fl : Flags}
    (h : fbinIv op ftz a b fl = some iv) :
    ∃ fop : Float.FBin,
      mem iv (Float.binop fop a.k ftz a.lo b.lo).bits ∧
      mem iv (Float.binop fop a.k ftz a.lo b.hi).bits ∧
      mem iv (Float.binop fop a.k ftz a.hi b.lo).bits ∧
      mem iv (Float.binop fop a.k ftz a.hi b.hi).bits := by
  unfold fbinIv at h
  dsimp only [bind, Option.bind] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  have finish : ∀ fop : Float.FBin,
      (Option.bind (combineCorners a.k [
        (Float.binop fop a.k ftz a.lo b.lo).bits,
        (Float.binop fop a.k ftz a.lo b.hi).bits,
        (Float.binop fop a.k ftz a.hi b.lo).bits,
        (Float.binop fop a.k ftz a.hi b.hi).bits])
        (fun iv0 =>
          if (ftz && (isSubnormalBits a.k iv0.lo || isSubnormalBits a.k iv0.hi)) = true then none
          else some iv0)) = some iv →
      ∃ fop : Float.FBin,
        mem iv (Float.binop fop a.k ftz a.lo b.lo).bits ∧
        mem iv (Float.binop fop a.k ftz a.lo b.hi).bits ∧
        mem iv (Float.binop fop a.k ftz a.hi b.lo).bits ∧
        mem iv (Float.binop fop a.k ftz a.hi b.hi).bits := by
    intro fop hm
    cases hc : combineCorners a.k [
      (Float.binop fop a.k ftz a.lo b.lo).bits,
      (Float.binop fop a.k ftz a.lo b.hi).bits,
      (Float.binop fop a.k ftz a.hi b.lo).bits,
      (Float.binop fop a.k ftz a.hi b.hi).bits] with
    | none => rw [hc] at hm; cases hm
    | some iv0 =>
      rw [hc] at hm
      dsimp only [Option.bind] at hm
      split at hm
      · cases hm
      · cases hm
        exact ⟨fop,
          combineCorners_mem hc (by simp),
          combineCorners_mem hc (by simp),
          combineCorners_mem hc (by simp),
          combineCorners_mem hc (by simp)⟩
  cases op with
  | fadd => dsimp only at h; exact finish .add h
  | fsub => dsimp only at h; exact finish .sub h
  | fmul => dsimp only at h; exact finish .mul h
  | fdiv =>
    dsimp only at h
    split at h
    · cases h
    · exact finish .div h
  | _ => cases h

/-- `fbinIv` refuses `reassoc`/`afn`/`fast` fast-math flags and `arcp` on `fdiv`. -/
theorem fbinIv_rejects_fast {op : BinOp} {ftz : Bool} {a b : Interval} {fl : Flags}
    (h : fl.contains "reassoc" = true ∨ fl.contains "afn" = true ∨ fl.contains "fast" = true ∨
         (op == .fdiv && fl.contains "arcp") = true) :
    fbinIv op ftz a b fl = none := by
  unfold fbinIv
  dsimp only [bind, Option.bind]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i h1 h2 h3
        rcases h with hr | ha | hf | hd
        · simp only [hr, Bool.true_or, Bool.or_true, not_true_eq_false] at h2
        · simp only [ha, Bool.true_or, Bool.or_true, not_true_eq_false] at h2
        · simp only [hf, Bool.true_or, Bool.or_true, not_true_eq_false] at h2
        · exact absurd hd h3

private def magTrunc (p : Nat) (em : Int) (mag : Nat) : Nat :=
  let f := mag / 2 ^ (p - 1)
  let frac := mag % 2 ^ (p - 1)
  let m := if f == 0 then frac else frac + 2 ^ (p - 1)
  let e : Int := if f == 0 then em else (f - 1 : Int) + em
  if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat

private theorem magTrunc_mono (p : Nat) (hp : 2 ≤ p) (em : Int) {a b : Nat} (hab : a ≤ b) :
    magTrunc p em a ≤ magTrunc p em b := by
  unfold magTrunc
  dsimp only
  have hP : 0 < 2 ^ (p - 1) := Nat.pow_pos (by omega)
  have hfa_le : a / 2 ^ (p - 1) ≤ b / 2 ^ (p - 1) := Nat.div_le_div_right hab
  have hfrA_lt : a % 2 ^ (p - 1) < 2 ^ (p - 1) := Nat.mod_lt _ hP
  have hfrB_lt : b % 2 ^ (p - 1) < 2 ^ (p - 1) := Nat.mod_lt _ hP
  have hmul_div : ∀ (m k : Nat), m <<< k = m * 2 ^ k := fun m k => Nat.shiftLeft_eq m k
  have hshr_div : ∀ (m k : Nat), m >>> k = m / 2 ^ k := fun m k => Nat.shiftRight_eq_div_pow m k
  by_cases hfeq : a / 2 ^ (p - 1) = b / 2 ^ (p - 1)
  · have hfr_le : a % 2 ^ (p - 1) ≤ b % 2 ^ (p - 1) := by
      have ha_eq := Nat.div_add_mod a (2 ^ (p - 1))
      have hb_eq := Nat.div_add_mod b (2 ^ (p - 1))
      rw [hfeq] at ha_eq
      omega
    rw [hfeq]
    split
    · split
      · rw [hmul_div, hmul_div]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [hshr_div, hshr_div]; exact Nat.div_le_div_right (by omega)
    · split
      · rw [hmul_div, hmul_div]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [hshr_div, hshr_div]; exact Nat.div_le_div_right (by omega)
  · have hflt : a / 2 ^ (p - 1) < b / 2 ^ (p - 1) := by omega
    have hfb0 : ((b / 2 ^ (p - 1)) == 0) = false := by
      have hpos : 0 < b / 2 ^ (p - 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) hflt
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hfb0, Bool.false_eq_true, ↓reduceIte]
    let mA := if a / 2 ^ (p - 1) == 0 then a % 2 ^ (p - 1) else a % 2 ^ (p - 1) + 2 ^ (p - 1)
    let mB := b % 2 ^ (p - 1) + 2 ^ (p - 1)
    let eA : Int := if a / 2 ^ (p - 1) == 0 then em else ((a / 2 ^ (p - 1) : Nat) : Int) - 1 + em
    let eB : Int := ((b / 2 ^ (p - 1) : Nat) : Int) - 1 + em
    change (if eA ≥ 0 then mA <<< eA.toNat else mA >>> (-eA).toNat) ≤
           (if eB ≥ 0 then mB <<< eB.toNat else mB >>> (-eB).toNat)
    have hmA_le : mA ≤ 2 * 2 ^ (p - 1) := by
      dsimp only [mA]; split <;> omega
    have hmB_ge : 2 ^ (p - 1) ≤ mB := by
      dsimp only [mB]; omega
    have hstep : mA ≤ mB ∧ eA ≤ eB ∨ mA ≤ 2 * mB ∧ eA + 1 ≤ eB := by
      by_cases hfa0 : a / 2 ^ (p - 1) = 0
      · left; refine ⟨?_, ?_⟩
        · dsimp only [mA, mB]; simp only [hfa0, beq_self_eq_true, ↓reduceIte]; omega
        · dsimp only [eA, eB]; simp only [hfa0, beq_self_eq_true, ↓reduceIte]; omega
      · right; refine ⟨by omega, ?_⟩
        have hf : ((a / 2 ^ (p - 1)) == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        dsimp only [eA, eB]; simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega
    rcases hstep with ⟨hm, he⟩ | ⟨hm, he⟩
    · split
      · next ha_pos =>
        have hb_pos : eB ≥ 0 := by omega
        rw [ite_eq_left hb_pos, hmul_div, hmul_div]
        have hp_le : 2 ^ eA.toNat ≤ 2 ^ eB.toNat := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul hm hp_le
      · next ha_neg =>
        split
        · next hb_pos =>
          rw [hshr_div, hmul_div]
          calc mA / 2 ^ (-eA).toNat ≤ mA := Nat.div_le_self _ _
            _ ≤ mB := hm
            _ ≤ mB * 2 ^ eB.toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        · next hb_neg =>
          rw [hshr_div, hshr_div]
          have hp_le : 2 ^ (-eB).toNat ≤ 2 ^ (-eA).toNat := Nat.pow_le_pow_right (by omega) (by omega)
          calc mA / 2 ^ (-eA).toNat ≤ mA / 2 ^ (-eB).toNat := Nat.div_le_div_left hp_le (Nat.pow_pos (by omega))
            _ ≤ mB / 2 ^ (-eB).toNat := Nat.div_le_div_right hm
    · split
      · next ha_pos =>
        have hb_pos : eB ≥ 0 := by omega
        rw [ite_eq_left hb_pos, hmul_div, hmul_div]
        calc mA * 2 ^ eA.toNat ≤ (2 * mB) * 2 ^ eA.toNat := Nat.mul_le_mul_right _ hm
          _ = mB * (2 ^ eA.toNat * 2) := by rw [Nat.mul_comm 2 mB, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ eA.toNat)]
          _ = mB * 2 ^ (eA.toNat + 1) := by rw [Nat.pow_succ]
          _ ≤ mB * 2 ^ eB.toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      · next ha_neg =>
        split
        · next hb_pos =>
          rw [hshr_div, hmul_div]
          have h1 : 1 ≤ (-eA).toNat := by omega
          have h2 : 2 ≤ 2 ^ (-eA).toNat := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (-eA).toNat := Nat.pow_le_pow_right (by omega) h1
          calc mA / 2 ^ (-eA).toNat ≤ mA / 2 := Nat.div_le_div_left h2 (by omega)
            _ ≤ mB := by omega
            _ ≤ mB * 2 ^ eB.toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        · next hb_neg =>
          rw [hshr_div, hshr_div]
          have hpow : 2 * 2 ^ (-eB).toNat ≤ 2 ^ (-eA).toNat := by
            calc 2 * 2 ^ (-eB).toNat = 2 ^ ((-eB).toNat + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              _ ≤ 2 ^ (-eA).toNat := Nat.pow_le_pow_right (by omega) (by omega)
          calc mA / 2 ^ (-eA).toNat
              ≤ mA / (2 * 2 ^ (-eB).toNat) := Nat.div_le_div_left hpow (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
            _ = (mA / 2) / 2 ^ (-eB).toNat := by rw [Nat.div_div_eq_div_mul]
            _ ≤ mB / 2 ^ (-eB).toNat := Nat.div_le_div_right (by omega)

private theorem and_pow2_ne_zero_iff (n k : Nat) :
    (n &&& 2 ^ k ≠ 0) ↔ ((n / 2 ^ k) % 2 ≠ 0) := by
  have h1 : (n &&& 2 ^ k ≠ 0) ↔ n.testBit k = true := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro hc
      apply h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : k = i
      · subst hi; simp_all
      · simp [hi]
    · intro h heq
      have := congrArg (fun z => z.testBit k) heq
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at this
      simp [h] at this
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  have : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [decide_eq_true_eq]
  omega

private theorem band_exp_mask (n f e : Nat) :
    n &&& ((2 ^ e - 1) * 2 ^ f) = ((n % 2 ^ (f + e)) / 2 ^ f) * 2 ^ f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ e - 1) f, Nat.testBit_shiftLeft]
  rw [← Nat.shiftLeft_eq _ f, ← Nat.shiftRight_eq_div_pow _ f, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h1 : f ≤ i
  · have hadd : f + (i - f) = i := by omega
    rw [Nat.testBit_two_pow_sub_one, hadd]
    by_cases h2 : i < f + e
    · have h3 : i - f < e := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i - f < e) := by omega
      simp [h1, h2, h3]
  · simp [h1]

private theorem truncI_eq_magTrunc_fmt (k : FKind) (f e : Nat)
    (he : 1 ≤ e) (hfe : f + e < 64)
    (hprec : Float.prec k = f + 1)
    (hsign : signMask k = 2 ^ (f + e))
    (hsb : (Float.signBit k).toNat = 2 ^ (f + e))
    (habs : (Float.absMask k).toNat = 2 ^ (f + e) - 1)
    (hfrac : (Float.fracMask k).toNat = 2 ^ f - 1)
    (hinf : (Float.infBits k).toNat = (2 ^ e - 1) * 2 ^ f)
    (hmax : maxFinMag k < (Float.infBits k).toNat)
    (x : UInt64) (hmag : x.toNat % signMask k ≤ maxFinMag k) :
    Float.truncI k x =
      some (if (x.toNat / signMask k) % 2 != 0
            then -(magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)
            else (magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)) := by
  have h2f : 0 < 2 ^ f := Nat.pow_pos (by omega)
  have h2fe : 2 ^ f ∣ 2 ^ (f + e) := ⟨2 ^ e, by rw [Nat.pow_add]⟩
  have h_abs : (x &&& Float.absMask k).toNat = x.toNat % 2 ^ (f + e) := by
    rw [UInt64.toNat_and, habs, Nat.and_two_pow_sub_one_eq_mod]
  have h_not_nan : Float.isNaN k x = false := by
    unfold Float.isNaN
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, h_abs]
    rw [hsign] at hmag; omega
  have h_not_inf : Float.isInf k x = false := by
    unfold Float.isInf
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt64.toNat heq
    rw [h_abs] at this; rw [hsign] at hmag; omega
  have h_neg : Float.neg k x = ((x.toNat / signMask k) % 2 != 0) := by
    unfold Float.neg
    rw [hsign]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    have h0 : ((x &&& Float.signBit k) ≠ 0) ↔ ((x &&& Float.signBit k).toNat ≠ 0) := by
      constructor
      · intro h heq; apply h; exact UInt64.toNat_inj.mp heq
      · intro h heq; apply h; exact congrArg UInt64.toNat heq
    rw [h0, UInt64.toNat_and, hsb, and_pow2_ne_zero_iff]
  have h_exp_band : (x &&& Float.infBits k).toNat = ((x.toNat % 2 ^ (f + e)) / 2 ^ f) * 2 ^ f := by
    rw [UInt64.toNat_and, hinf, band_exp_mask]
  have h_exp : (((x &&& Float.infBits k) >>> (Float.prec k - 1).toUInt64).toNat) =
      (x.toNat % 2 ^ (f + e)) / 2 ^ f := by
    have hsh : ((Float.prec k - 1).toUInt64.toNat % 64) = f := by
      rw [hprec, Nat.add_sub_cancel, UInt64.toNat_ofNat']
      have : f < 2 ^ 64 := by
        have : f < 64 := by omega
        omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow, h_exp_band, Nat.mul_div_cancel _ h2f]
  have h_exp0 : (x &&& Float.infBits k == 0) = ((x.toNat % 2 ^ (f + e)) / 2 ^ f == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rw [h_exp_band] at this
      exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
    · intro h
      apply UInt64.toNat_inj.mp
      rw [h_exp_band, h, Nat.zero_mul]; rfl
  have h_frac : (x &&& Float.fracMask k).toNat = (x.toNat % 2 ^ (f + e)) % 2 ^ f := by
    rw [UInt64.toNat_and, hfrac, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨m, hm⟩ := h2fe
    rw [hm, Nat.mod_mul_right_mod]
  have h_mant : (Float.mant k x).toNat =
      if (x.toNat % 2 ^ (f + e)) / 2 ^ f == 0 then (x.toNat % 2 ^ (f + e)) % 2 ^ f
      else (x.toNat % 2 ^ (f + e)) % 2 ^ f + 2 ^ f := by
    unfold Float.mant
    rw [h_exp0]
    split
    · exact h_frac
    · have hlt_f : (x.toNat % 2 ^ (f + e)) % 2 ^ f < 2 ^ f := Nat.mod_lt _ h2f
      have h2f_64 : 2 * 2 ^ f < 2 ^ 64 := by
        have : f + 1 ≤ 63 := by omega
        calc 2 * 2 ^ f = 2 ^ (f + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) this
          _ < 2 ^ 64 := by decide
      rw [UInt64.toNat_add, UInt64.toNat_add, h_frac, hfrac]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold Float.truncI
  rw [h_not_nan, h_not_inf]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, h_neg, Float.expo, h_exp, h_mant]
  simp only [magTrunc, hsign, hprec, Nat.add_sub_cancel]

private theorem truncI_eq_magTrunc (k : FKind) (hk : (widthBits k).isSome) (x : UInt64)
    (hfin : isFiniteBits k x = true) :
    Float.truncI k x =
      some (if (x.toNat / signMask k) % 2 != 0 then -(magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)
            else (magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)) := by
  have hmag : x.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hfin; cases hw : widthBits k <;> simp_all
  cases k with
  | double => simp [widthBits] at hk
  | half =>
    exact truncI_eq_magTrunc_fmt .half 10 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag
  | bfloat =>
    exact truncI_eq_magTrunc_fmt .bfloat 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag
  | float =>
    exact truncI_eq_magTrunc_fmt .float 23 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag

/-- `Float.truncI` is monotone with respect to `ordKey` on finite floats of format `k`. -/
theorem truncI_mono {k : FKind} (hk : (widthBits k).isSome) {x y : UInt64}
    (hx : isFiniteBits k x = true) (hy : isFiniteBits k y = true)
    (hle : ordKey k x ≤ ordKey k y) :
    ∃ vx vy, Float.truncI k x = some vx ∧ Float.truncI k y = some vy ∧ vx ≤ vy := by
  have hp : 2 ≤ Float.prec k := by cases k <;> simp [Float.prec] at hk ⊢
  rw [truncI_eq_magTrunc k hk x hx, truncI_eq_magTrunc k hk y hy]
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hxm : x.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hx; cases hw : widthBits k <;> simp_all
  have hym : y.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hy; cases hw : widthBits k <;> simp_all
  unfold ordKey at hle
  dsimp only at hle
  rw [Nat.min_eq_left hxm, Nat.min_eq_left hym] at hle
  by_cases hnx : (x.toNat / signMask k) % 2 = 0 <;> by_cases hny : (y.toNat / signMask k) % 2 = 0
  · simp only [hnx, hny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hmt := magTrunc_mono (Float.prec k) hp (Float.emin k) (show x.toNat % signMask k ≤ y.toNat % signMask k by omega)
    omega
  · have hny' : ((y.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hny
    simp only [hnx, hny', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hx0 : x.toNat % signMask k = 0 := by omega
    have hy0 : y.toNat % signMask k = 0 := by omega
    have hm0 : magTrunc (Float.prec k) (Float.emin k) 0 = 0 := by simp [magTrunc]
    rw [hx0, hy0, hm0]; omega
  · have hnx' : ((x.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hnx
    simp only [hnx', hny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    omega
  · have hnx' : ((x.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hnx
    have hny' : ((y.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hny
    simp only [hnx', hny', ↓reduceIte] at hle ⊢
    have hmt := magTrunc_mono (Float.prec k) hp (Float.emin k) (show y.toNat % signMask k ≤ x.toNat % signMask k by omega)
    omega

private theorem intBits_inj {signed : Bool} {w : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 64) {v1 v2 : Int}
    (h1 : (if signed then -(2 ^ (w - 1) : Int) ≤ v1 ∧ v1 < 2 ^ (w - 1) else 0 ≤ v1 ∧ v1 < 2 ^ w))
    (h2 : (if signed then -(2 ^ (w - 1) : Int) ≤ v2 ∧ v2 < 2 ^ (w - 1) else 0 ≤ v2 ∧ v2 < 2 ^ w))
    (heq : Float.intBits w v1 = Float.intBits w v2) : v1 = v2 := by
  have hpow : (2 ^ w : Nat) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw2
  have heqN := congrArg UInt64.toNat heq
  simp only [Float.intBits, UInt64.toNat_ofNat'] at heqN
  have h2w_cast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  have h2w_nat : 0 < 2 ^ w := Nat.pow_pos (by omega)
  have h2w_pos : (0 : Int) < (2 ^ w : Int) := by omega
  have hm1_lt : (v1 % (2 ^ w : Int)).toNat < 2 ^ w := by
    have hnn : 0 ≤ v1 % (2 ^ w : Int) := Int.emod_nonneg _ (by omega)
    have hlt : v1 % (2 ^ w : Int) < (2 ^ w : Int) := Int.emod_lt_of_pos _ h2w_pos
    omega
  have hm2_lt : (v2 % (2 ^ w : Int)).toNat < 2 ^ w := by
    have hnn : 0 ≤ v2 % (2 ^ w : Int) := Int.emod_nonneg _ (by omega)
    have hlt : v2 % (2 ^ w : Int) < (2 ^ w : Int) := Int.emod_lt_of_pos _ h2w_pos
    omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heqN
  have hmod : v1 % (2 ^ w : Int) = v2 % (2 ^ w : Int) := by
    have hp1 : 0 ≤ v1 % (2 ^ w : Int) := Int.emod_nonneg _ (by omega)
    have hp2 : 0 ≤ v2 % (2 ^ w : Int) := Int.emod_nonneg _ (by omega)
    omega
  cases signed
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [Int.emod_eq_of_lt h1.1 h1.2, Int.emod_eq_of_lt h2.1 h2.2] at hmod
    exact hmod
  · simp only [↓reduceIte] at h1 h2
    have h2w_n : 2 ^ w = 2 * 2 ^ (w - 1) := by
      cases w with
      | zero => omega
      | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    have h2w : (2 ^ w : Int) = 2 * (2 ^ (w - 1) : Int) := by
      have := congrArg Int.ofNat h2w_n
      simpa using this
    have hshift : ∀ z : Int, -(2 ^ w : Int) ≤ z → z < 0 → z % (2 ^ w : Int) = z + (2 ^ w : Int) := by
      intro z hz1 hz2
      have h1 : (z + (2 ^ w : Int)) % (2 ^ w : Int) = z % (2 ^ w : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    by_cases hv1 : 0 ≤ v1 <;> by_cases hv2 : 0 ≤ v2
    · rw [Int.emod_eq_of_lt hv1 (by omega), Int.emod_eq_of_lt hv2 (by omega)] at hmod; exact hmod
    · have hm1 : v1 % (2 ^ w : Int) = v1 := Int.emod_eq_of_lt hv1 (by omega)
      have hm2 := hshift v2 (by omega) (by omega)
      omega
    · have hm1 := hshift v1 (by omega) (by omega)
      have hm2 : v2 % (2 ^ w : Int) = v2 := Int.emod_eq_of_lt hv2 (by omega)
      omega
    · have hm1 := hshift v1 (by omega) (by omega)
      have hm2 := hshift v2 (by omega) (by omega)
      omega

/-- `fptoiIv` soundness: if both endpoints of finite interval `a` convert without overflow to `v`,
then EVERY finite float `x ∈ a` converts without overflow to the exact same `w`-bit integer `v`. -/
theorem fptoiIv_sound {signed : Bool} {w : Nat} {a : Interval} {v : UInt64}
    (h : fptoiIv signed w a = some v) {x : UInt64}
    (hxfin : isFiniteBits a.k x = true) (hx : mem a x) :
    Float.fptoi signed w a.k x = some v := by
  unfold fptoiIv at h
  split at h
  · simp at h
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hne
    have hw1 : 1 ≤ w := by omega
    have hw2 : w ≤ 64 := by omega
    have hk : (widthBits a.k).isSome = true := by
      cases hw : widthBits a.k <;> simp_all
    have hlo_fin : isFiniteBits a.k a.lo = true := by
      cases hf : isFiniteBits a.k a.lo <;> simp_all
    have hhi_fin : isFiniteBits a.k a.hi = true := by
      cases hf : isFiniteBits a.k a.hi <;> simp_all
    cases h1 : Float.fptoi signed w a.k a.lo with
    | none => rw [h1] at h; simp at h
    | some v1 =>
      cases h2 : Float.fptoi signed w a.k a.hi with
      | none => rw [h1, h2] at h; simp at h
      | some v2 =>
        rw [h1, h2] at h
        dsimp only at h
        by_cases hv12 : (v1 == v2) = true
        · rw [ite_eq_left hv12] at h
          injection h with hv1_v; subst hv1_v
          have hv_eq : v1 = v2 := beq_iff_eq.mp hv12
          obtain ⟨tlo, tx, htlo, htx, hle1⟩ := truncI_mono hk hlo_fin hxfin hx.1
          obtain ⟨tx', thi, htx', hthi, hle2⟩ := truncI_mono hk hxfin hhi_fin hx.2
          rw [htx] at htx'; injection htx' with htx_eq; subst htx_eq
          unfold Float.fptoi at h1 h2 ⊢
          rw [htlo] at h1; rw [hthi] at h2; rw [htx]
          dsimp only at h1 h2 ⊢
          cases hok1 : (if signed then decide (-(2 ^ (w - 1) : Int) ≤ tlo) && decide (tlo < 2 ^ (w - 1))
                        else decide (0 ≤ tlo) && decide (tlo < 2 ^ w)) with
          | false => rw [hok1] at h1; simp at h1
          | true =>
            cases hok2 : (if signed then decide (-(2 ^ (w - 1) : Int) ≤ thi) && decide (thi < 2 ^ (w - 1))
                          else decide (0 ≤ thi) && decide (thi < 2 ^ w)) with
            | false => rw [hok2] at h2; simp at h2
            | true =>
              rw [hok1] at h1; rw [hok2] at h2
              simp only [↓reduceIte, Option.some.injEq] at h1 h2
              have hok1' : (if signed then -(2 ^ (w - 1) : Int) ≤ tlo ∧ tlo < 2 ^ (w - 1) else 0 ≤ tlo ∧ tlo < 2 ^ w) := by
                cases signed <;> simp_all
              have hok2' : (if signed then -(2 ^ (w - 1) : Int) ≤ thi ∧ thi < 2 ^ (w - 1) else 0 ≤ thi ∧ thi < 2 ^ w) := by
                cases signed <;> simp_all
              have hinj := intBits_inj hw1 hw2 hok1' hok2' (by rw [h1, h2, hv_eq])
              have htx_eq : tx = tlo := by omega
              subst htx_eq
              rw [hok1]; simp [h1]
        · rw [ite_eq_right hv12] at h; cases h

/-! ### Certified rational interval enclosure soundness (`encloseRat`, `decodeRat`) -/

private theorem pow2_pos (e : Int) : (0 : Rat) < pow2 e := by
  unfold pow2
  split
  · have : (0 : Nat) < 2 ^ e.toNat := Nat.pow_pos (by omega)
    exact_mod_cast this
  · have hpos : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat) := by
      exact_mod_cast (Nat.pow_pos (by omega) : 0 < 2 ^ (-e).toNat)
    rw [Rat.mkRat_eq_div, Rat.div_def]; push_cast; rw [Rat.one_mul]
    exact Rat.inv_pos.mpr hpos

private theorem pow2_succ (e : Int) : pow2 (e + 1) = 2 * pow2 e := by
  unfold pow2
  by_cases h0 : 0 ≤ e
  · have h1 : 0 ≤ e + 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    have ht : (e + 1).toNat = e.toNat + 1 := by omega
    rw [ht, Nat.pow_succ, Nat.mul_comm]
    push_cast; rfl
  · by_cases h1 : 0 ≤ e + 1
    · have he : e = -1 := by omega
      subst he
      simp [Rat.mkRat_eq_div]; grind
    · simp only [h0, h1, ↓reduceIte]
      have ht : (-e).toNat = (-(e + 1)).toNat + 1 := by omega
      rw [ht, Nat.pow_succ, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
      have hp : (0 : Rat) < ((2 ^ (-(e + 1)).toNat : Nat) : Rat) := by
        exact_mod_cast (Nat.pow_pos (by omega) : 0 < 2 ^ (-(e + 1)).toNat)
      push_cast
      have hne : ((2 ^ (-(e + 1)).toNat : Nat) : Rat) ≠ 0 := by grind
      have hprodne : ((2 ^ (-(e + 1)).toNat : Nat) : Rat) * 2 ≠ 0 := by grind
      have hcancel1 := Rat.div_mul_cancel (a := (1 : Rat)) hne
      have hcancel2 := Rat.div_mul_cancel (a := (1 : Rat)) hprodne
      have : (1 / ((2 ^ (-(e + 1)).toNat : Nat) : Rat)) * ((2 ^ (-(e + 1)).toNat : Nat) : Rat) =
          (2 * (1 / (((2 ^ (-(e + 1)).toNat : Nat) : Rat) * 2))) * ((2 ^ (-(e + 1)).toNat : Nat) : Rat) := by
        grind
      grind

private theorem pow2_add_nat (e : Int) (n : Nat) : pow2 (e + n) = (2 ^ n : Nat) * pow2 e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : e + ((n + 1 : Nat) : Int) = (e + (n : Int)) + 1 := by omega
    rw [he, pow2_succ, ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
    push_cast; grind

private theorem pow2_le_pow2 {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  subst hk
  rw [pow2_add_nat]
  have h1 : (1 : Rat) ≤ (2 ^ k : Nat) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact_mod_cast this
  have hp := pow2_pos a
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  simpa using this

private theorem magRat_nonneg (mb : Nat) (bias : Int) (mag : Nat) : 0 ≤ magRat mb bias mag := by
  unfold magRat
  dsimp only
  split
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos _))
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos _))

private theorem magRat_pos_of_ne_zero (mb : Nat) (bias : Int) {mag : Nat} (h : mag ≠ 0) :
    0 < magRat mb bias mag := by
  unfold magRat
  dsimp only
  by_cases he : mag / 2 ^ mb = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte]
    have hm : 0 < mag % 2 ^ mb := by
      have hdm := Nat.div_add_mod mag (2 ^ mb)
      rw [he, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    exact Rat.mul_pos (by exact_mod_cast hm) (pow2_pos _)
  · have hbe : (mag / 2 ^ mb == 0) = false := beq_false_of_ne he
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hm : 0 < mag % 2 ^ mb + 2 ^ mb := by
      have : 0 < 2 ^ mb := Nat.pow_pos (by omega)
      omega
    exact Rat.mul_pos (by exact_mod_cast hm) (pow2_pos _)

private theorem magRat_strict_mono (mb : Nat) (bias : Int) {a b : Nat} (hab : a < b) :
    magRat mb bias a < magRat mb bias b := by
  have hP : 0 < 2 ^ mb := Nat.pow_pos (by omega)
  have hfa : a / 2 ^ mb ≤ b / 2 ^ mb := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hma_lt : a % 2 ^ mb < 2 ^ mb := Nat.mod_lt _ hP
  have hmb_lt : b % 2 ^ mb < 2 ^ mb := Nat.mod_lt _ hP
  unfold magRat
  dsimp only
  by_cases hfeq : a / 2 ^ mb = b / 2 ^ mb
  · have hmlt : a % 2 ^ mb < b % 2 ^ mb := by
      have ha_eq := Nat.div_add_mod a (2 ^ mb)
      have hb_eq := Nat.div_add_mod b (2 ^ mb)
      rw [hfeq] at ha_eq
      omega
    rw [hfeq]
    split
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hmlt) (pow2_pos _)
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast (Nat.add_lt_add_right hmlt (2 ^ mb))) (pow2_pos _)
  · have hflt : a / 2 ^ mb < b / 2 ^ mb := by omega
    have hfb : (b / 2 ^ mb == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hflt)
    simp only [hfb, Bool.false_eq_true, ↓reduceIte]
    have hloB : (2 ^ mb : Nat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) ≤
        ((b % 2 ^ mb + 2 ^ mb : Nat) : Rat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) := by
      exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ mb ≤ b % 2 ^ mb + 2 ^ mb by omega))
        (Rat.le_of_lt (pow2_pos _))
    by_cases hfa0 : a / 2 ^ mb = 0
    · simp only [hfa0, beq_self_eq_true, ↓reduceIte]
      have h1 : ((a % 2 ^ mb : Nat) : Rat) * pow2 (1 - bias - mb) <
          ((2 ^ mb : Nat) : Rat) * pow2 (1 - bias - mb) :=
        Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hma_lt) (pow2_pos _)
      have h2 : pow2 (1 - bias - mb) ≤ pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
        pow2_le_pow2 (by omega)
      have h3 : ((2 ^ mb : Nat) : Rat) * pow2 (1 - bias - mb) ≤
          ((2 ^ mb : Nat) : Rat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
        Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg)
      grind
    · have hfa' : (a / 2 ^ mb == 0) = false := beq_false_of_ne hfa0
      simp only [hfa', Bool.false_eq_true, ↓reduceIte]
      have h1 : ((a % 2 ^ mb + 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) <
          ((2 * 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) :=
        Rat.mul_lt_mul_of_pos_right (by exact_mod_cast (show a % 2 ^ mb + 2 ^ mb < 2 * 2 ^ mb by omega)) (pow2_pos _)
      have h2 : ((2 * 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) =
          ((2 ^ mb : Nat) : Rat) * pow2 ((((a / 2 ^ mb : Nat) : Int) - bias - mb) + 1) := by
        rw [pow2_succ]; push_cast; grind
      have h3 : pow2 ((((a / 2 ^ mb : Nat) : Int) - bias - mb) + 1) ≤
          pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
        pow2_le_pow2 (by omega)
      have h4 : ((2 ^ mb : Nat) : Rat) * pow2 ((((a / 2 ^ mb : Nat) : Int) - bias - mb) + 1) ≤
          ((2 ^ mb : Nat) : Rat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
        Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg)
      rw [h2] at h1
      grind

theorem isFiniteBits_ofOrdKey (k : FKind) (hk : (widthBits k).isSome) (key : Nat)
    (h : key ≤ 2 * maxFinMag k) : isFiniteBits k (ofOrdKey k key) = true := by
  by_cases hlt : key < maxFinMag k <;>
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat | float =>
    simp only [isFiniteBits, widthBits, ofOrdKey, signMask, maxFinMag] at h hlt ⊢
    simp only [hlt, ↓reduceIte, UInt64.toNat_ofNat']
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)

/-- Exact rational order on finite floats agrees with `ordKey`: if `decodeRat k x = some qx`,
`decodeRat k y = some qy`, and `qx ≤ qy`, then `ordKey k x ≤ ordKey k y`. -/
theorem decodeRat_ordKey_mono {k : FKind} {x y : UInt64} {qx qy : Rat}
    (hx : decodeRat k x = some qx) (hy : decodeRat k y = some qy) (hle : qx ≤ qy) :
    ordKey k x ≤ ordKey k y := by
  unfold decodeRat at hx hy
  split at hx; · cases hx
  split at hy; · cases hy
  rename_i hxfin hyfin
  have hxfin' : isFiniteBits k x = true := by simpa using hxfin
  have hyfin' : isFiniteBits k y = true := by simpa using hyfin
  cases hf : fmtParams k with
  | none => rw [hf] at hx; cases hx
  | some p =>
    obtain ⟨eb, mb, emin, emax⟩ := p
    rw [hf] at hx hy
    simp only [Option.some.injEq] at hx hy
    have hxm : x.toNat % signMask k ≤ maxFinMag k := by
      unfold isFiniteBits at hxfin'; cases hw : widthBits k <;> simp_all
    have hym : y.toNat % signMask k ≤ maxFinMag k := by
      unfold isFiniteBits at hyfin'; cases hw : widthBits k <;> simp_all
    unfold ordKey
    dsimp only
    rw [Nat.min_eq_left hxm, Nat.min_eq_left hym]
    let bias : Int := 2 ^ (eb - 1) - 1
    let vx := magRat mb bias (x.toNat % signMask k)
    let vy := magRat mb bias (y.toNat % signMask k)
    have hvx : 0 ≤ vx := magRat_nonneg mb bias _
    have hvy : 0 ≤ vy := magRat_nonneg mb bias _
    by_cases hnx : ((x.toNat / signMask k) % 2 != 0) = true <;>
    by_cases hny : ((y.toNat / signMask k) % 2 != 0) = true
    · simp only [hnx, hny, ↓reduceIte] at hx hy ⊢
      have hle' : vy ≤ vx := by grind
      by_cases hmag : y.toNat % signMask k ≤ x.toNat % signMask k
      · omega
      · have hlt := magRat_strict_mono mb bias (show x.toNat % signMask k < y.toNat % signMask k by omega)
        exact absurd hlt (by grind)
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have hvx0 : vx = 0 := by grind
      have hvy0 : vy = 0 := by grind
      have hx0 : x.toNat % signMask k = 0 := by
        by_cases h0 : x.toNat % signMask k = 0
        · exact h0
        · have := magRat_pos_of_ne_zero mb bias h0; grind
      have hy0 : y.toNat % signMask k = 0 := by
        by_cases h0 : y.toNat % signMask k = 0
        · exact h0
        · have := magRat_pos_of_ne_zero mb bias h0; grind
      omega
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have hle' : vx ≤ vy := by grind
      by_cases hmag : x.toNat % signMask k ≤ y.toNat % signMask k
      · omega
      · have hlt := magRat_strict_mono mb bias (show y.toNat % signMask k < x.toNat % signMask k by omega)
        exact absurd hlt (by grind)

/-- **Certified rational enclosure soundness (`encloseRat`):** whenever `encloseRat k lo hi u`
returns `some iv`, `iv` is a valid finite float interval bracketing certified float endpoints
`bLo, bHi` with `decodeRat k bLo ≤ lo ≤ hi ≤ decodeRat k bHi`, widened outward by `u` ULPs on
both sides. -/
theorem encloseRat_sound {k : FKind} {lo hi : Rat} {u : Nat} {iv : Interval}
    (h : encloseRat k lo hi u = some iv) :
    (widthBits k).isSome ∧ isFiniteBits k iv.lo = true ∧ isFiniteBits k iv.hi = true ∧
    ordKey k iv.lo ≤ ordKey k iv.hi ∧
    ∃ bLo bHi qLo qHi,
      isFiniteBits k bLo = true ∧ isFiniteBits k bHi = true ∧
      decodeRat k bLo = some qLo ∧ decodeRat k bHi = some qHi ∧
      qLo ≤ lo ∧ hi ≤ qHi ∧
      mem iv bLo ∧ mem iv bHi ∧
      ordKey k iv.lo + u = ordKey k bLo ∧ ordKey k bHi + u = ordKey k iv.hi := by
  unfold encloseRat at h
  dsimp only [bind, Option.bind] at h
  split at h; · cases h
  rename_i hok1
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok1
  have hk : (widthBits k).isSome = true := by
    cases hw : widthBits k <;> simp_all
  cases hbLo : ratFloorBits k lo with
  | none => rw [hbLo] at h; cases h
  | some bLo =>
    rw [hbLo] at h; dsimp only at h
    cases hbHi : ratCeilBits k hi with
    | none => rw [hbHi] at h; cases h
    | some bHi =>
      rw [hbHi] at h; dsimp only at h
      split at h; · cases h
      rename_i hfin
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hfin
      have hbLoFin : isFiniteBits k bLo = true := by
        cases hf : isFiniteBits k bLo <;> simp_all
      have hbHiFin : isFiniteBits k bHi = true := by
        cases hf : isFiniteBits k bHi <;> simp_all
      cases hqLo : decodeRat k bLo with
      | none => rw [hqLo] at h; cases h
      | some qLo =>
        rw [hqLo] at h; dsimp only at h
        cases hqHi : decodeRat k bHi with
        | none => rw [hqHi] at h; cases h
        | some qHi =>
          rw [hqHi] at h; dsimp only at h
          split at h; · cases h
          rename_i hordq
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hordq
          split at h; · cases h
          rename_i hbd
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbd
          cases h
          have hloTop : ordKey k bLo - u ≤ 2 * maxFinMag k :=
            Nat.le_trans (Nat.sub_le _ _) (ordKey_le_top k bLo)
          have hhiTop : ordKey k bHi + u ≤ 2 * maxFinMag k := hbd.2
          have hloKey := ordKey_ofOrdKey k hk (ordKey k bLo - u) hloTop
          have hhiKey := ordKey_ofOrdKey k hk (ordKey k bHi + u) hhiTop
          have hloFin := isFiniteBits_ofOrdKey k hk (ordKey k bLo - u) hloTop
          have hhiFin := isFiniteBits_ofOrdKey k hk (ordKey k bHi + u) hhiTop
          refine ⟨hk, hloFin, hhiFin, by dsimp only; rw [hloKey, hhiKey]; omega,
            bLo, bHi, qLo, qHi, hbLoFin, hbHiFin, hqLo, hqHi,
            by grind, by grind, ?_, ?_, by dsimp only; rw [hloKey]; omega, by dsimp only; rw [hhiKey]⟩
          · unfold mem; dsimp only; rw [hloKey, hhiKey]; omega
          · unfold mem; dsimp only; rw [hloKey, hhiKey]; omega

/-- Every finite float `x` whose exact rational value lies in `[lo, hi]` lies inside `encloseRat k lo hi u`. -/
theorem encloseRat_mem_rat {k : FKind} {lo hi q : Rat} {u : Nat} {iv : Interval} {x : UInt64}
    (h : encloseRat k lo hi u = some iv) (hx : decodeRat k x = some q)
    (hlo : lo ≤ q) (hhi : q ≤ hi) : mem iv x := by
  obtain ⟨_, _, _, _, bLo, bHi, qLo, qHi, _, _, hqLo, hqHi, hqLo_le, hhi_le, hmLo, hmHi, _, _⟩ :=
    encloseRat_sound h
  have hk : iv.k = k := by
    unfold encloseRat at h
    dsimp only [bind, Option.bind] at h
    split at h; · cases h
    cases h1 : ratFloorBits k lo with
    | none => rw [h1] at h; cases h
    | some _ =>
      rw [h1] at h; dsimp only at h
      cases h2 : ratCeilBits k hi with
      | none => rw [h2] at h; cases h
      | some _ =>
        rw [h2] at h; dsimp only at h
        split at h; · cases h
        cases h3 : decodeRat k _ with
        | none => rw [h3] at h; cases h
        | some _ =>
          rw [h3] at h; dsimp only at h
          cases h4 : decodeRat k _ with
          | none => rw [h4] at h; cases h
          | some _ =>
            rw [h4] at h; dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h; rfl
  have hle1 : ordKey k bLo ≤ ordKey k x := decodeRat_ordKey_mono hqLo hx (Rat.le_trans hqLo_le hlo)
  have hle2 : ordKey k x ≤ ordKey k bHi := decodeRat_ordKey_mono hx hqHi (Rat.le_trans hhi hhi_le)
  unfold mem at hmLo hmHi ⊢
  rw [hk] at hmLo hmHi ⊢
  exact ⟨Nat.le_trans hmLo.1 hle1, Nat.le_trans hle2 hmHi.2⟩

end AIRLean.Sem.SpecUlp
