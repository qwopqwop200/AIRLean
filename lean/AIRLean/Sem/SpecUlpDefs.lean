import AIRLean.Sem.Float
import AIRLean.Sem.Value
import AIRLean.Fuzz.OpsExtDefs

/-!
# Spec-ULP interval evaluation for approximate Metal math functions (runtime definitions)

Runtime definitions for `AIRLean.Sem.SpecUlp` (proof-free for `airlean-bin`).
-/

namespace AIRLean.Sem.SpecUlp
open AIRLean.IR AIRLean.Sem
open AIRLean.Fuzz (pow2 flog2)
open AIRLean.ErrorBounds (ab)

def widthBits : FKind → Option Nat | .half | .bfloat => some 16 | .float => some 32 | .double => none
def maxFinMag : FKind → Nat | .half => 0x7BFF | .bfloat => 0x7F7F | .float => 0x7F7FFFFF | .double => 0
def signMask : FKind → Nat | .half | .bfloat => 0x8000 | .float => 0x80000000 | .double => 0

def isFiniteBits (k : FKind) (bits : UInt64) : Bool :=
  match widthBits k with | none => false | some _ => bits.toNat % signMask k ≤ maxFinMag k

def isSubnormalBits (k : FKind) (bits : UInt64) : Bool :=
  let mag := bits.toNat % signMask k
  match k with
  | .float => mag > 0 && mag < 0x00800000
  | .half => mag > 0 && mag < 0x0400
  | .bfloat => mag > 0 && mag < 0x0080
  | .double => false

def ordKey (k : FKind) (bits : UInt64) : Nat :=
  let s := signMask k; let m := maxFinMag k; let mag := bits.toNat % s
  if (bits.toNat / s) % 2 != 0 then m - min mag m else m + min mag m

def ofOrdKey (k : FKind) (key : Nat) : UInt64 :=
  let s := signMask k; let m := maxFinMag k
  if key < m then UInt64.ofNat (s + (m - key)) else UInt64.ofNat (min (key - m) m)

def stepDown (k : FKind) (bits : UInt64) (u : Nat) : UInt64 := ofOrdKey k (ordKey k bits - u)
def stepUp (k : FKind) (bits : UInt64) (u : Nat) : UInt64 := ofOrdKey k (min (2 * maxFinMag k) (ordKey k bits + u))

structure Interval where
  k : FKind
  lo : UInt64
  hi : UInt64
  deriving Repr, BEq, Inhabited

def mem (iv : Interval) (x : UInt64) : Prop :=
  ordKey iv.k iv.lo ≤ ordKey iv.k x ∧ ordKey iv.k x ≤ ordKey iv.k iv.hi

def enclose (k : FKind) (center : UInt64) (u : Nat) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k center then none
  else
    let cKey := ordKey k center
    if cKey < u || cKey + u > 2 * maxFinMag k then none
    else some { k, lo := stepDown k center u, hi := stepUp k center u }

def point (k : FKind) (x : UInt64) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k x then none else some { k, lo := x, hi := x }

/-! ## MSL §7.4 ULP error bounds -/

def parseMathName (name : String) : Option (String × Bool) :=
  match name.splitOn "." with
  | pfx :: body :: _ =>
    if pfx != "air" && pfx != "llvm" then none
    else if body.startsWith "fast_" then some ((body.drop 5).toString, true)
    else if body.startsWith "precise_" then some ((body.drop 8).toString, false)
    else some (body, false)
  | _ => none

def specUlp (name : String) (k : FKind) (fastMath : Bool := false) : Option Nat :=
  match k, parseMathName name with
  | .float, some (fn, fast0) =>
    match fn, fast0 || fastMath with
    | "log", false | "log2", false | "log10", false | "exp", false | "exp2", false | "exp10", false => some 4
    | "exp2", true => some 6
    | "exp", true | "exp10", true => some 128
    | "sin", false | "cos", false | "asin", false | "acos", false | "atan", false
    | "sinh", false | "cosh", false | "tanh", false => some 5
    | "tan", false | "atan2", false | "sinpi", false | "cospi", false => some 6
    | "asinh", false | "acosh", false | "atanh", false | "tanpi", false => some 8
    | "asin", true | "acos", true | "atan", true | "atan2", true | "pow", false | "powr", false => some 16
    | "pow", true | "powr", true => some 64
    | "sqrt", false | "rsqrt", false => some 2
    | "sqrt", true | "rsqrt", true => some 4
    | _, _ => none
  | .half, some (fn, fast0) =>
    match fn with
    | "log" | "log2" | "log10" | "exp" | "exp2" | "exp10" | "sin" | "cos" | "tan"
    | "asin" | "acos" | "atan" | "atan2" | "sinh" | "cosh" | "tanh"
    | "asinh" | "acosh" | "atanh" | "sinpi" | "cospi" | "tanpi"
    | "pow" | "powr" | "sqrt" | "rsqrt" => some (if fast0 || fastMath then 8 else 4)
    | _ => none
  | _, _ => none

/-! ## Certified rational interval oracle (no host `libm`) -/

def fmtParams : FKind → Option (Nat × Nat × Int × Int)
  | .half => some (5, 10, -14, 15)
  | .bfloat => some (8, 7, -126, 127)
  | .float => some (8, 23, -126, 127)
  | .double => none

def magRat (mb : Nat) (bias : Int) (mag : Nat) : Rat :=
  let e := mag / 2 ^ mb; let m := mag % 2 ^ mb
  if e == 0 then (m : Rat) * pow2 (1 - bias - mb)
  else ((m + 2 ^ mb : Nat) : Rat) * pow2 ((e : Int) - bias - mb)

def decodeRat (k : FKind) (bits : UInt64) : Option Rat :=
  if !isFiniteBits k bits then none
  else match fmtParams k with
  | none => none
  | some (eb, mb, _, _) =>
    let s := signMask k
    let v := magRat mb (2 ^ (eb - 1) - 1) (bits.toNat % s)
    some (if (bits.toNat / s) % 2 != 0 then -v else v)

def flushInputBits (k : FKind) (ftz : Bool) (b : UInt64) : UInt64 :=
  if ftz && k == .float && (b.toNat &&& 0x7F800000) == 0 then b &&& 0x80000000 else b

private def ratRoundPosBits (roundUp : Bool) (k : FKind) (q : Rat) : Option UInt64 := do
  let (eb, mb, emin, emax) ← fmtParams k
  let e := flog2 q
  if e > emax then none
  else if e < emin then
    let step := pow2 (emin - mb)
    let m0 := (q / step).floor.toNat
    let m := if roundUp && (m0 : Rat) * step != q then m0 + 1 else m0
    if m > maxFinMag k then none else some (UInt64.ofNat m)
  else
    let step := pow2 (e - mb)
    let m0 := (q / step).floor.toNat
    let twoMb := 2 ^ mb
    if m0 < twoMb then none
    else
      let raw := ((e + (2 ^ (eb - 1) - 1)).toNat <<< mb) + (m0 - twoMb) +
        (if roundUp && (m0 : Rat) * step != q then 1 else 0)
      if raw > maxFinMag k then none else some (UInt64.ofNat raw)

def ratFloorPosBits (k : FKind) (q : Rat) : Option UInt64 := ratRoundPosBits false k q
def ratCeilPosBits (k : FKind) (q : Rat) : Option UInt64 := ratRoundPosBits true k q

def ratFloorBits (k : FKind) (q : Rat) : Option UInt64 :=
  if (widthBits k).isNone then none
  else if q == 0 then some 0
  else if 0 < q then ratFloorPosBits k q
  else (ratCeilPosBits k (-q)).map (· ^^^ UInt64.ofNat (signMask k))

def ratCeilBits (k : FKind) (q : Rat) : Option UInt64 :=
  if (widthBits k).isNone then none
  else if q == 0 then some 0
  else if 0 < q then ratCeilPosBits k q
  else (ratFloorPosBits k (-q)).map (· ^^^ UInt64.ofNat (signMask k))

def encloseRat (k : FKind) (lo hi : Rat) (u : Nat) : Option Interval := do
  if (widthBits k).isNone || decide (hi < lo) then none
  let bLo ← ratFloorBits k lo
  let bHi ← ratCeilBits k hi
  if !isFiniteBits k bLo || !isFiniteBits k bHi then none
  let qLo ← decodeRat k bLo
  let qHi ← decodeRat k bHi
  if decide (lo < qLo) || decide (qHi < hi) then none
  let loK := ordKey k bLo; let hiK := ordKey k bHi
  if loK > hiK || loK < u || hiK + u > 2 * maxFinMag k then none
  some { k, lo := ofOrdKey k (loK - u), hi := ofOrdKey k (hiK + u) }

def nearZero (iv : Fuzz.Iv) : Bool :=
  decide (iv.lo ≤ (1 : Rat) / 8 ∧ -(1 : Rat) / 8 ≤ iv.hi)

def trigPiIv (isSin : Bool) (x : Rat) : Option Fuzz.Iv := do
  let theta : Fuzz.Iv := Fuzz.piIv.cmul (x - 2 * (((x + 1) / 2).floor : Rat))
  Fuzz.trigAt isSin theta.lo theta.hi

private def safeNonZero (o : Option Fuzz.Iv) : Option Fuzz.Iv := do
  let iv ← o; if nearZero iv then none else some iv

def evalRatIv (fn : String) (fast : Bool) (k : FKind) (xs : List Rat) : Option Fuzz.Iv :=
  match xs with
  | [x] =>
    if fast && (fn == "sin" || fn == "cos" || fn == "tan") && decide (Fuzz.piIv.lo < ab x) then none
    else if !fast && (fn == "sin" || fn == "cos" || fn == "tan") && decide (100 < ab x) then none
    else if (fn == "sinpi" || fn == "cospi" || fn == "tanpi") && decide (1000000 < ab x) then none
    else if fast && fn == "exp" && decide ((if k == .half then (19 : Rat) / 2 else 87) < ab x) then none
    else if fast && fn == "exp10" && decide ((if k == .half then (41 : Rat) / 10 else (375 : Rat) / 10) < ab x) then none
    else match fn with
    | "sqrt" => if x < 0 then none else Fuzz.sqrtEncl 64 x
    | "rsqrt" => if x ≤ 0 then none else (Fuzz.sqrtEncl 64 x).bind Fuzz.ivInv
    | "exp" => if 90 < x then none else Fuzz.expFast 64 x
    | "exp2" => if 130 < x then none else if x < -160 then some ⟨0, pow2 (-155)⟩ else Fuzz.exp2Iv x
    | "exp10" => if 40 < ab x then none else (Fuzz.logIv 10).bind fun l10 => Fuzz.expIvI (l10.cmul x)
    | "log" => Fuzz.logIv x | "log2" => Fuzz.log2Iv x | "log10" => Fuzz.log10Iv x
    | "sin" => safeNonZero (Fuzz.trigReduced true x)
    | "cos" => safeNonZero (Fuzz.trigReduced false x)
    | "tan" => do let s ← safeNonZero (Fuzz.trigReduced true x); let c ← safeNonZero (Fuzz.trigReduced false x); Fuzz.ivDiv s c
    | "asin" => Fuzz.asinIv x | "acos" => Fuzz.acosIv x | "atan" => Fuzz.atanIv x
    | "sinh" => if 90 < ab x then none else Fuzz.sinhIv x
    | "cosh" => if 90 < ab x then none else Fuzz.coshIv x
    | "tanh" => Fuzz.tanhIv x
    | "asinh" => if pow2 120 < ab x then none else Fuzz.asinhIv x
    | "acosh" => if x < 1 ∨ pow2 120 < x then none else Fuzz.acoshIv x
    | "atanh" => if 1 ≤ ab x then none else Fuzz.atanhIv x
    | "sinpi" => safeNonZero (trigPiIv true x)
    | "cospi" => safeNonZero (trigPiIv false x)
    | "tanpi" => do let s ← safeNonZero (trigPiIv true x); let c ← safeNonZero (trigPiIv false x); Fuzz.ivDiv s c
    | _ => none
  | [x, y] =>
    let powSafe := if fast then
      if x ≤ 0 then none else do let l2 ← Fuzz.log2Iv x; if (l2.cmul y).mag > 32 then none else Fuzz.powIv x y
      else Fuzz.powIv x y
    match fn with
    | "atan2" => if x == 0 && y < 0 then none else Fuzz.atan2Iv x y
    | "pow" => powSafe
    | "powr" => if x < 0 || (x == 0 && y ≤ 0) then none else powSafe
    | _ => none
  | _ => none

def evalCall (name : String) (ftz : Bool) (rty : Ty) (args : Array Val)
    (fastMath : Bool := false) : Option Interval := do
  let .float k := rty | none
  let ulps ← specUlp name k fastMath
  let (fn, fast0) ← parseMathName name
  let xs ← args.toList.mapM fun
    | .flt k' b => if k' != k || !isFiniteBits k b then none else decodeRat k (flushInputBits k ftz b)
    | _ => none
  let rIv ← evalRatIv fn (fast0 || fastMath) k xs
  let iv ← encloseRat k rIv.lo rIv.hi (ulps + 1)
  if ftz && (isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

/-! ## Sound interval arithmetic -/

def fnegIv (a : Interval) : Option Interval :=
  if (widthBits a.k).isNone then none
  else
    let sb := UInt64.ofNat (signMask a.k)
    let lo := a.hi ^^^ sb; let hi := a.lo ^^^ sb
    if isFiniteBits a.k lo && isFiniteBits a.k hi then some { k := a.k, lo, hi } else none

def combineCorners (k : FKind) (cs : List UInt64) : Option Interval := do
  if (widthBits k).isNone || cs.isEmpty || !cs.all (isFiniteBits k) then none
  let keys := cs.map (ordKey k)
  let loK := keys.foldl min keys.head!; let hiK := keys.foldl max keys.head!
  if loK < 2 || hiK + 2 > 2 * maxFinMag k then none
  some { k, lo := ofOrdKey k (loK - 2), hi := ofOrdKey k (hiK + 2) }

def fbinIv (op : BinOp) (ftz : Bool) (a b : Interval) (fl : Flags := []) : Option Interval := do
  if a.k != b.k || (widthBits a.k).isNone then none
  if fl.contains "reassoc" || fl.contains "afn" || fl.contains "fast" then none
  if op == .fdiv && fl.contains "arcp" then none
  let k := a.k
  if ftz && (isSubnormalBits k a.lo || isSubnormalBits k a.hi ||
      isSubnormalBits k b.lo || isSubnormalBits k b.hi) then none
  let fop : Float.FBin ← match op with
    | .fadd => some .add | .fsub => some .sub | .fmul => some .mul
    | .fdiv => let z := maxFinMag k; if ordKey k b.lo ≤ z && z ≤ ordKey k b.hi then none else some .div
    | _ => none
  let iv ← combineCorners k [
    (Float.binop fop k ftz a.lo b.lo).bits, (Float.binop fop k ftz a.lo b.hi).bits,
    (Float.binop fop k ftz a.hi b.lo).bits, (Float.binop fop k ftz a.hi b.hi).bits]
  if ftz && (isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

def fmaIv (ftz : Bool) (a b c : Interval) : Option Interval := do
  fbinIv .fadd ftz (← fbinIv .fmul ftz a b) c

def airConvertInt? (name : String) : Option (Bool × Nat) :=
  match name.splitOn "." with
  | ["air", "convert", su, it, "f", ft] =>
    if (su == "s" || su == "u") && it.startsWith "i" && (ft == "f32" || ft == "f16") then
      (it.drop 1).toString.toNat?.bind fun w => if w < 2 then none else some (su == "s", w)
    else none
  | _ => none

def isFmaName (name : String) : Bool :=
  name.startsWith "llvm.fmuladd." || name.startsWith "llvm.fma." ||
    name.startsWith "air.fma." || name.startsWith "air.fast_fma."

/-! ## Interval collapse: comparisons and integer conversions -/

def fcmpIv (p : FCmp) (a b : Interval) : Option Bool :=
  if a.k != b.k then none else
  let k := a.k
  let alo := ordKey k a.lo; let ahi := ordKey k a.hi
  let blo := ordKey k b.lo; let bhi := ordKey k b.hi
  match p with
  | .olt | .ult => if ahi < blo then some true else if bhi ≤ alo then some false else none
  | .ole | .ule => if ahi ≤ blo then some true else if bhi < alo then some false else none
  | .ogt | .ugt => if bhi < alo then some true else if ahi ≤ blo then some false else none
  | .oge | .uge => if bhi ≤ alo then some true else if ahi < blo then some false else none
  | .oeq | .ueq =>
    if ahi < blo || bhi < alo then some false
    else if alo == ahi && blo == bhi && alo == blo then some true else none
  | .one | .une =>
    if ahi < blo || bhi < alo then some true
    else if alo == ahi && blo == bhi && alo == blo then some false else none
  | .ord | .true => some true
  | .uno | .false => some false

def fptoiIv (signed : Bool) (w : Nat) (a : Interval) : Option UInt64 :=
  if w == 0 || w > 64 || (widthBits a.k).isNone || !isFiniteBits a.k a.lo || !isFiniteBits a.k a.hi ||
      ordKey a.k a.lo > ordKey a.k a.hi then none else
  match Float.fptoi signed w a.k a.lo, Float.fptoi signed w a.k a.hi with
  | some v1, some v2 => if v1 == v2 then some v1 else none
  | _, _ => none

end AIRLean.Sem.SpecUlp
