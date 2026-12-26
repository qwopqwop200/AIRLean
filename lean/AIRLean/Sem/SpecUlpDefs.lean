import AIRLean.Sem.Float
import AIRLean.Sem.Value
import AIRLean.Fuzz.OpsExtDefs

/-!
# Spec-ULP interval evaluation for approximate Metal math functions (runtime definitions)

Runtime definitions for `AIRLean.Sem.SpecUlp`, decoupled from the soundness proofs in
`AIRLean.Sem.SpecUlp` so `airlean-bin` does not import proof-heavy modules.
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

end AIRLean.Sem.SpecUlp
