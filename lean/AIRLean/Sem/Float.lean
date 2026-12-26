import AIRLean.Sem.FloatSpec
import AIRLean.Sem.Value

/-!
# Bit-exact float operations

Executable float semantics on IEEE bit patterns in the low bits of `UInt64` (`Val.flt k bits`):
1. **IEEE core** (`addR`, `mulR`, `divR`, `sqrtR`, `fmaR`, `remR`, `cvtR`, `ofIntR`, `truncI`):
   RNE on binary16/bfloat16/binary32 via `UInt64` arithmetic; binary64 uses `Sem.FloatSpec`.
2. **Apple layer** (`binop`, `fcmp`, `fma`, conversions, min/max, rounding, ...): M4-measured GPU
   semantics (fp32 FTZ, bfloat via fp32, canonical arithmetic NaN, saturating `air.convert`).
3. **Approximate libm** (`exactAir`, `exactLlvm`, `math1`, `math2`): host `Float` with `approx := true`.
-/

namespace AIRLean.Sem.Float
open AIRLean.IR (FKind FCmp)

/-! ## Formats -/

@[inline] def prec : FKind → Nat | .half => 11 | .bfloat => 8 | .float => 24 | .double => 53
@[inline] def emin : FKind → Int | .half => -24 | .bfloat => -133 | .float => -149 | .double => -1074
@[inline] def signBit : FKind → UInt64
  | .half | .bfloat => 0x8000 | .float => 0x80000000 | .double => 0x8000000000000000
@[inline] def infBits : FKind → UInt64
  | .half => 0x7C00 | .bfloat => 0x7F80 | .float => 0x7F800000 | .double => 0x7FF0000000000000
@[inline] def absMask : FKind → UInt64
  | .half | .bfloat => 0x7FFF | .float => 0x7FFFFFFF | .double => 0x7FFFFFFFFFFFFFFF
@[inline] def fracMask : FKind → UInt64
  | .half => 0x3FF | .bfloat => 0x7F | .float => 0x7FFFFF | .double => 0xFFFFFFFFFFFFF
@[inline] def qnan : FKind → UInt64
  | .half => 0x7E00 | .bfloat => 0x7FC0 | .float => 0x7FC00000 | .double => 0x7FF8000000000000
@[inline] def one : FKind → UInt64
  | .half => 0x3C00 | .bfloat => 0x3F80 | .float => 0x3F800000 | .double => 0x3FF0000000000000

@[inline] def isNaN (k : FKind) (b : UInt64) : Bool := b &&& absMask k > infBits k
@[inline] def isInf (k : FKind) (b : UInt64) : Bool := b &&& absMask k == infBits k
@[inline] def isZero (k : FKind) (b : UInt64) : Bool := b &&& absMask k == 0
@[inline] def isSub (k : FKind) (b : UInt64) : Bool := b &&& infBits k == 0 && b &&& fracMask k != 0
@[inline] def neg (k : FKind) (b : UInt64) : Bool := b &&& signBit k != 0
@[inline] def mant (k : FKind) (b : UInt64) : UInt64 :=
  if b &&& infBits k == 0 then b &&& fracMask k else (b &&& fracMask k) + fracMask k + 1
@[inline] def expo (k : FKind) (b : UInt64) : Int :=
  let f := ((b &&& infBits k) >>> (prec k - 1).toUInt64).toNat
  (if f == 0 then emin k else f - 1 + emin k)
@[inline] def infOf (k : FKind) (ng : Bool) : UInt64 := if ng then signBit k + infBits k else infBits k
@[inline] def zeroOf (k : FKind) (ng : Bool) : UInt64 := if ng then signBit k else 0

/-- Total order on non-NaN values in which `-0 = +0`. -/
@[inline] def key (k : FKind) (b : UInt64) : UInt64 :=
  let m := b &&& absMask k
  if neg k b then 0x8000000000000000 - m else 0x8000000000000000 + m

/-! ## Rounding -/

abbrev Rnd := Bool → UInt64 → Int → Bool → UInt64

/-- Significand of `(m + δ) * 2^e` at exponent `q`, rounded to nearest, ties to even. -/
@[inline] def roundSig (m : UInt64) (e q : Int) (st : Bool) : UInt64 :=
  if q ≤ e then m <<< (e - q).toNat.toUInt64
  else
    let n := (q - e).toNat
    if n ≥ 64 then 0
    else
      let n := n.toUInt64
      let r0 := m >>> n
      let rest := m &&& ((1 <<< n) - 1)
      let half : UInt64 := 1 <<< (n - 1)
      if rest > half || (rest == half && (st || r0 &&& 1 == 1)) then r0 + 1 else r0

/-- Round to nearest, ties to even, with `p` significand bits, least exponent `em`, `inf`, `sb`. -/
@[inline] def roundG (p : Nat) (em : Int) (inf sb : UInt64) : Rnd := fun ng m e st =>
  let sgn : UInt64 := if ng then sb else 0
  if m == 0 then sgn else
  let t : Int := m.log2.toNat + 1
  let q := max (t + e - p) em
  let r := roundSig m e q st
  if r == 0 then sgn else
  let qq := (q - em).toNat
  if qq ≥ 2048 then sgn + inf else
  let bits := (qq.toUInt64 <<< (p - 1).toUInt64) + r
  if bits ≥ inf then sgn + inf else sgn + bits

def roundE (k : FKind) : Rnd := roundG (prec k) (emin k) (infBits k) (signBit k)

/-- bfloat on Apple GPUs: through fp32, flushing fp32 denormals/zeros (`fp.rbf16`). -/
def roundBf : Rnd := fun ng m e st =>
  if roundE .float ng m e st &&& 0x7F800000 == 0 then zeroOf .bfloat ng else roundE .bfloat ng m e st

@[inline] def rndFor : FKind → Rnd | .bfloat => roundBf | k => roundE k

/-! ## IEEE core (binary16, bfloat16, binary32) -/

def addFin (rnd : Rnd) (sa : Bool) (ma : UInt64) (ea : Int) (sb : Bool) (mb : UInt64) (eb : Int) : UInt64 :=
  if ma == 0 then (if mb == 0 then rnd (sa && sb) 0 0 false else rnd sb mb eb false)
  else if mb == 0 then rnd sa ma ea false
  else
    let sw := ea < eb
    let sA := if sw then sb else sa; let A := if sw then mb else ma; let eA := if sw then eb else ea
    let sB := if sw then sa else sb; let B := if sw then ma else mb; let eB := if sw then ea else eb
    let d := (eA - eB).toNat
    let la := A.log2.toNat + 1
    if la + d ≤ 62 then
      let X := A <<< d.toUInt64
      if sA == sB then rnd sA (X + B) eB false
      else if X > B then rnd sA (X - B) eB false
      else if B > X then rnd sB (B - X) eB false
      else rnd false 0 0 false
    else
      let s := 62 - la
      let X := A <<< s.toUInt64; let eX := eA - s; let d' := d - s
      let Y := if d' ≥ 64 then 0 else B >>> d'.toUInt64
      let st := if d' ≥ 64 then true else B &&& ((1 <<< d'.toUInt64) - 1) != 0
      if sA == sB then rnd sA (X + Y) eX st
      else rnd sA (X - Y - (if st then 1 else 0)) eX st

def addR (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b then qnan k
  else if isInf k a then (if isInf k b && neg k a != neg k b then qnan k else a)
  else if isInf k b then b
  else addFin rnd (neg k a) (mant k a) (expo k a) (neg k b) (mant k b) (expo k b)

def mulR (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b then qnan k else
  let s := neg k a != neg k b
  if isInf k a || isInf k b then (if isZero k a || isZero k b then qnan k else infOf k s)
  else rnd s (mant k a * mant k b) (expo k a + expo k b) false

def divR (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b then qnan k else
  let s := neg k a != neg k b
  if isInf k a then (if isInf k b then qnan k else infOf k s)
  else if isInf k b then rnd s 0 0 false
  else if isZero k b then (if isZero k a then qnan k else infOf k s)
  else if isZero k a then rnd s 0 0 false
  else
    let ma := mant k a; let mb := mant k b
    let sh := 62 - (ma.log2.toNat + 1)
    let A := ma <<< sh.toUInt64
    rnd s (A / mb) (expo k a - sh - expo k b) (A % mb != 0)

/-- `⌊√n⌋` for `n < 2^62`: checked Newton iteration with `Nat.sqrt` fallback. -/
def isqrt (n : UInt64) : UInt64 :=
  let r := if n < 2 then n else go 64 ((1 : UInt64) <<< ((n.log2 >>> 1) + 1))
  if r < 0x80000000 && r * r ≤ n && n < (r + 1) * (r + 1) then r else n.toNat.sqrt.toUInt64
where
  go : Nat → UInt64 → UInt64
    | 0, x => x
    | f + 1, x => let y := (x + n / x) >>> 1; if y ≥ x then x else go f y

def sqrtR (k : FKind) (rnd : Rnd) (a : UInt64) : UInt64 :=
  if isNaN k a then qnan k
  else if isZero k a then rnd (neg k a) 0 0 false
  else if neg k a then qnan k
  else if isInf k a then a
  else
    let m := mant k a; let e := expo k a
    let s0 : Int := 62 - (m.log2.toNat + 1)
    let s := if (e - s0) % 2 == 0 then s0 else s0 - 1
    let M := m <<< s.toNat.toUInt64
    let r := isqrt M
    rnd false r ((e - s) / 2) (r * r != M)

def fmaR (k : FKind) (rnd : Rnd) (a b c : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b || isNaN k c then qnan k else
  let sp := neg k a != neg k b
  if isInf k a || isInf k b then
    if isZero k a || isZero k b || (isInf k c && neg k c != sp) then qnan k else infOf k sp
  else if isInf k c then c
  else addFin rnd sp (mant k a * mant k b) (expo k a + expo k b) (neg k c) (mant k c) (expo k c)

def remShift (m : UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | d + 1, r => let c := min (d + 1) 32; remShift m (d + 1 - c) ((r <<< c.toUInt64) % m)
termination_by d => d
decreasing_by omega

def remR (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b || isInf k a || isZero k b then qnan k
  else if isInf k b || isZero k a then rnd (neg k a) (mant k a) (expo k a) false
  else
    let ma := mant k a; let mb := mant k b; let ea := expo k a; let eb := expo k b
    if eb ≤ ea then rnd (neg k a) (remShift mb (ea - eb).toNat (ma % mb)) eb false
    else
      let d := (eb - ea).toNat
      if d ≥ 40 then rnd (neg k a) ma ea false else rnd (neg k a) (ma % (mb <<< d.toUInt64)) ea false

def cvtR (k ko : FKind) (rnd : Rnd) (a : UInt64) : UInt64 :=
  if isNaN k a then qnan ko else if isInf k a then infOf ko (neg k a)
  else rnd (neg k a) (mant k a) (expo k a) false

def ofIntR (rnd : Rnd) (ng : Bool) (mag : UInt64) : UInt64 :=
  if mag ≥ 0x8000000000000000 then rnd ng (mag >>> 1) 1 (mag &&& 1 != 0)
  else rnd (ng && mag != 0) mag 0 false

/-- Truncation toward zero; `none` for NaN and infinities. -/
def truncI (k : FKind) (a : UInt64) : Option Int :=
  if isNaN k a || isInf k a then none else
  let m := (mant k a).toNat; let e := expo k a
  let v : Nat := if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat
  some (if neg k a then -(v : Int) else v)

/-! ## Binary64 dispatch & Apple layer -/

inductive FBin where | add | sub | mul | div | rem deriving Repr, BEq, DecidableEq, Inhabited

def ieeeBin (op : FBin) (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  match op with
  | .add => addR k rnd a b | .sub => addR k rnd a (b ^^^ signBit k)
  | .mul => mulR k rnd a b | .div => divR k rnd a b | .rem => remR k rnd a b

def specBin (op : FBin) (k : FKind) (a b : UInt64) : UInt64 :=
  match op with
  | .add => FloatSpec.add k a b | .sub => FloatSpec.sub k a b
  | .mul => FloatSpec.mul k a b | .div => FloatSpec.div k a b | .rem => FloatSpec.rem k a b

structure FRes where
  bits : UInt64
  approx : Bool := false
  deriving Repr, BEq, Inhabited

@[inline] def flush (k : FKind) (b : UInt64) : UInt64 := if isSub k b then b &&& signBit k else b
@[inline] def fz32 (k : FKind) (ftz : Bool) (b : UInt64) : UInt64 := if ftz && k == .float then flush k b else b

/-- `m * 2^e < 2^-126`. -/
def belowMin (m : Nat) (e : Int) : Bool :=
  if 0 ≤ e + 126 then m == 0 else m < 2 ^ (-(e + 126)).toNat

def tinyBin (op : FBin) (k : FKind) (a b : UInt64) : Bool :=
  let ma := (mant k a).toNat; let mb := (mant k b).toNat
  match op with
  | .mul => belowMin (ma * mb) (expo k a + expo k b)
  | .div =>
    let s := expo k a - expo k b + 126
    if 0 ≤ s then ma * 2 ^ s.toNat < mb else ma < mb * 2 ^ (-s).toNat
  | _ => false

def tinyFma (k : FKind) (a b c : UInt64) : Bool :=
  let ep := expo k a + expo k b; let ec := expo k c; let e0 := min ep ec
  let p : Int := ((mant k a).toNat * (mant k b).toNat * 2 ^ (ep - e0).toNat : Nat)
  let q : Int := ((mant k c).toNat * 2 ^ (ec - e0).toNat : Nat)
  belowMin ((if neg k a != neg k b then -p else p) + (if neg k c then -q else q)).natAbs e0

@[inline] def tinyFix (k : FKind) (r : UInt64) (tiny : Unit → Bool) : UInt64 :=
  if r &&& absMask k == fracMask k + 1 && tiny () then r &&& signBit k else r

def binop (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .half => ⟨ieeeBin op .half (roundE .half) a b, false⟩
  | .float =>
    if ftz then ⟨tinyFix .float (flush .float (ieeeBin op .float (roundE .float) (flush .float a)
      (flush .float b))) fun _ => tinyBin op .float (flush .float a) (flush .float b), false⟩
    else ⟨ieeeBin op .float (roundE .float) a b, false⟩
  | .bfloat =>
    let a := if ftz then flush .bfloat a else a; let b := if ftz then flush .bfloat b else b
    ⟨ieeeBin op .bfloat roundBf a b, false⟩
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩

def wrapBin (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩
  | _ => ⟨fz32 k ftz (ieeeBin op k (rndFor k) (fz32 k ftz a) (fz32 k ftz b)), false⟩

def fcmp (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) : Bool :=
  let a := fz32 k ftz a; let b := fz32 k ftz b
  let un := isNaN k a || isNaN k b
  let x := key k a; let y := key k b
  match p with
  | .false => false | .true => true
  | .oeq => !un && x == y | .ogt => !un && x > y | .oge => !un && x ≥ y
  | .olt => !un && x < y | .ole => !un && x ≤ y | .one => !un && x != y | .ord => !un
  | .ueq => un || x == y | .ugt => un || x > y | .uge => un || x ≥ y
  | .ult => un || x < y | .ule => un || x ≤ y | .une => un || x != y | .uno => un

@[inline] def fneg (k : FKind) (a : UInt64) : UInt64 := a ^^^ signBit k
@[inline] def fabs (k : FKind) (a : UInt64) : UInt64 := a &&& absMask k
@[inline] def copysign (k : FKind) (a b : UInt64) : UInt64 := (a &&& absMask k) ||| (b &&& signBit k)

def copysignR (k : FKind) (a b : UInt64) : FRes :=
  ⟨copysign k a b, isNaN k b && (k == .double || b &&& absMask k == qnan k)⟩

def minmax (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  if isNaN k a then b else if isNaN k b then a else
  let x := key k (fz32 k ftz a); let y := key k (fz32 k ftz b)
  if tieFirst && x == y then a
  else if isMax then (if x > y then a else b) else (if x < y then a else b)

def fmax3 (isMax : Bool) (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmax isMax false k ftz (minmax isMax false k ftz a b) c

def fmedian3 (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmax false true k ftz (minmax true false k ftz a b) (minmax true true k ftz (minmax false false k ftz a b) c)

def clamp (k : FKind) (ftz : Bool) (x lo hi : UInt64) : UInt64 :=
  minmax false false k ftz (minmax true false k ftz x lo) hi

def saturate (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  if isNaN k x then 0 else
  let z := fz32 k ftz x
  if neg k z || isZero k z then 0 else if key k (one k) < key k z then one k else z

def fcvt (k ko : FKind) (fzi fzo : Bool) (a : UInt64) : UInt64 :=
  let a := if fzi then flush k a else a
  let r := cvtR k ko (rndFor ko) a
  if fzo then flush ko r else r

def fpext (k ko : FKind) (ftz : Bool) (a : UInt64) : UInt64 := fcvt k ko (ftz && k == .float) false a
def fptrunc (k ko : FKind) (ftz : Bool) (a : UInt64) : UInt64 := fcvt k ko (ftz && k == .float) (ftz && ko == .float) a
def convertF (k ko : FKind) (ftz : Bool) (a : UInt64) : FRes := ⟨fptrunc k ko ftz a, ko == .double && isNaN k a⟩

def itof (signed : Bool) (w : Nat) (ko : FKind) (x : UInt64) : FRes :=
  let ng := signed && (x >>> (w - 1).toUInt64) &&& 1 == 1
  let mag := if ng then (0 - x) &&& mask w else x
  if signed && w == 64 && ko == .half && 65504 < mag && mag < 65520 then ⟨infOf .half ng, true⟩
  else ⟨ofIntR (rndFor ko) ng mag, false⟩

@[inline] def intBits (w : Nat) (v : Int) : UInt64 := (v % (2 ^ w : Int)).toNat.toUInt64

def fptoi (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) : Option UInt64 :=
  match truncI k a with
  | none => none
  | some v =>
    let ok := if signed then -(2 ^ (w - 1) : Int) ≤ v && v < 2 ^ (w - 1) else 0 ≤ v && v < 2 ^ w
    if ok then some (intBits w v) else none

def itofWide (signed : Bool) (w : Nat) (ko : FKind) (lo hi : UInt64) : FRes :=
  let (ng, mag) : Bool × Nat :=
    if signed then let sv := wideToInt w lo hi; (decide (sv < 0), sv.natAbs) else (false, wideToNat w lo hi)
  if mag == 0 then ⟨0, false⟩
  else if mag < 2 ^ 63 then ⟨rndFor ko ng (UInt64.ofNat mag) 0 false, false⟩
  else
    let sh := mag.log2 - 62
    ⟨rndFor ko ng (UInt64.ofNat (mag >>> sh)) sh ((mag &&& ((1 <<< sh) - 1)) != 0), false⟩

def fptoiWide (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) : Option Val :=
  match truncI k a with
  | none => none
  | some v =>
    let ok := if signed then -(2 ^ (w - 1) : Int) ≤ v && v < 2 ^ (w - 1) else 0 ≤ v && v < 2 ^ w
    if ok then some (wideOfInt w v) else none

def fsat (signed : Bool) (w : Nat) (k : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  let a := fz32 k ftz a
  if w == 1 then (if isZero k a then 0 else 1) else
  let lo : Int := if signed then -(2 ^ (w - 1) : Int) else 0
  let hi : Int := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  let v : Int := match truncI k a with
    | none => if isNaN k a then 0 else if neg k a then lo else hi
    | some v => max lo (min hi v)
  intBits w v

inductive RMode where | floor | ceil | trunc | rint | away deriving Repr, BEq, DecidableEq, Inhabited

def rmodeOf : String → RMode
  | "floor" => .floor | "ceil" => .ceil | "trunc" => .trunc | "rint" => .rint | _ => .away

def roundInt (mode : RMode) (k : FKind) (a : UInt64) : UInt64 :=
  let m := mant k a; let e := expo k a; let ng := neg k a
  if e ≥ 0 then a else
  let n := (-e).toNat
  let I := if n ≥ 64 then 0 else m >>> n.toUInt64
  let rest := if n ≥ 64 then m else m &&& ((1 <<< n.toUInt64) - 1)
  let half : UInt64 := if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else 1 <<< (n - 1).toUInt64
  let up := match mode with
    | .trunc => false | .floor => ng && rest != 0 | .ceil => !ng && rest != 0
    | .rint => rest > half || (rest == half && I &&& 1 == 1) | .away => rest ≥ half
  let R := if up then I + 1 else I
  if R == 0 then (if mode == .away then 0 else zeroOf k ng) else roundE k ng R 0 false

def roundOp (mode : RMode) (keepNaN : Bool) (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  if isNaN k a then ⟨if keepNaN then a else qnan k, k == .double && !keepNaN⟩ else
  let a := fz32 k ftz a
  if isInf k a then ⟨a, false⟩ else ⟨roundInt mode k a, false⟩

def sqrt (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  match k with
  | .double => let r := FloatSpec.sqrt .double a; ⟨r, isNaN .double r⟩
  | _ => ⟨fz32 k ftz (sqrtR k (rndFor k) (fz32 k ftz a)), false⟩

def rsqrt (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  let x := fz32 k ftz a
  if isNaN k x || (neg k x && !isZero k x) then ⟨qnan k, k == .double⟩
  else if isZero k x then ⟨infOf k (neg k x), false⟩
  else if isInf k x then ⟨0, false⟩
  else
    let d := if k == .double then x else cvtR k .double (roundE .double) x
    let q := FloatSpec.div .double (one .double) (FloatSpec.sqrt .double d)
    ⟨fz32 k ftz (if k == .double then q else cvtR .double k (rndFor k) q), false⟩

def fma (k : FKind) (ftz : Bool) (a b c : UInt64) : FRes :=
  let fl := fun x => if ftz && (k == .float || k == .bfloat) then flush k x else x
  match k with
  | .double => let r := FloatSpec.fma .double a b c; ⟨r, isNaN .double r⟩
  | .half => ⟨fmaR .half (roundE .half) a b c, false⟩
  | .float => ⟨tinyFix .float (fl (fmaR .float (roundE .float) (fl a) (fl b) (fl c)))
      fun _ => ftz && tinyFma .float (fl a) (fl b) (fl c), false⟩
  | .bfloat =>
    let viaF32 : Rnd := fun ng m e st =>
      let r := roundE .float ng m e st
      if r &&& 0x7F800000 == 0 then zeroOf .bfloat ng else cvtR .float .bfloat (roundE .bfloat) r
    ⟨tinyFix .bfloat (fmaR .bfloat viaF32 (fl a) (fl b) (fl c))
      fun _ => tinyFma .bfloat (fl a) (fl b) (fl c), false⟩

def fdim (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  let x := fz32 k ftz a; let y := fz32 k ftz b
  if isNaN k x || isNaN k y then ⟨qnan k, k == .double⟩
  else if key k x > key k y then wrapBin .sub k ftz a b else ⟨0, false⟩

def fmod (k : FKind) (ftz : Bool) (x y : UInt64) : FRes :=
  let r := wrapBin .rem k ftz x y
  match k with
  | .half => if isZero .half r.bits && !isZero .half x then ⟨0, false⟩ else r
  | .float => if ftz && isSub .float x && !isNaN .float y && (y &&& 0x7F800000 != 0) then ⟨x, false⟩ else r
  | _ => r

def ldexp (k : FKind) (ftz : Bool) (x e32 : UInt64) : FRes :=
  let e : Int := if e32 &&& 0x80000000 != 0 then (e32 &&& 0xFFFFFFFF).toNat - (2 ^ 32 : Int)
    else (e32 &&& 0xFFFFFFFF).toNat
  if ftz && k == .float then
    if isNaN k x then ⟨x, false⟩ else
    let x := flush k x
    if isZero k x || isInf k x then ⟨x, false⟩ else
    let m := mant k x; let ex := expo k x + e
    if (m.log2.toNat : Int) + 1 + ex ≤ -126 then ⟨zeroOf k (neg k x), false⟩
    else ⟨roundE k (neg k x) m ex false, false⟩
  else if isNaN k x then ⟨qnan k, k == .double⟩
  else if isZero k x || isInf k x then ⟨x, false⟩
  else ⟨rndFor k (neg k x) (mant k x) (expo k x + e) false, false⟩

def nextafter (k : FKind) (x y : UInt64) : UInt64 :=
  if isNaN k y then y else if isNaN k x then x
  else if key k x == key k y then y
  else if isZero k x then (y &&& signBit k) ||| 1
  else if (key k x < key k y) == !neg k x then x + 1 else x - 1

def sign (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  let z := fz32 k ftz x
  if isNaN k z || isZero k z then 0 else if neg k z then one k ||| signBit k else one k

def step (k : FKind) (ftz : Bool) (edge x : UInt64) : UInt64 := if fcmp .olt k ftz x edge then 0 else one k

/-! ## Exact or approximate classification -/

def exact12 : List String :=
  ["fabs", "floor", "ceil", "trunc", "rint", "round", "sqrt", "sign",
   "fmax", "fmin", "fmod", "copysign", "fdim"]

def exactAirNames : List String :=
  exact12 ++ ["fma", "ldexp", "fmax3", "fmin3", "fmedian3", "clamp", "saturate",
    "step", "rsqrt", "divide", "frexp", "nextafter", "fract", "mix"]

def stripPrec (fam : String) : String :=
  ((fam.dropPrefix? "fast_").map (·.toString)).getD (((fam.dropPrefix? "precise_").map (·.toString)).getD fam)

def exactAir (fam : String) (k : FKind) : Bool :=
  let nm := stripPrec fam
  exactAirNames.contains nm &&
    !(fam.startsWith "fast_" && ["sqrt", "rsqrt", "divide", "fmod", "fract"].contains nm && k != .half)

def minmaxNaN (mx : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  let a := fz32 k ftz a; let b := fz32 k ftz b
  if isNaN k a || isNaN k b then qnan k
  else if isZero k a && isZero k b then
    zeroOf k (if mx then neg k a && neg k b else neg k a || neg k b)
  else if (if mx then fcmp .ogt k false a b else fcmp .olt k false a b) then a else b

def fpowi (x : _root_.Float) (n : Int) : _root_.Float :=
  if n == 0 then 1.0 else
  let k := n.natAbs
  let res : _root_.Float :=
    if k > 100000 then
      if x == 1.0 then 1.0
      else if x == -1.0 then if k % 2 == 0 then 1.0 else -1.0
      else
        let r := x.abs ^ (_root_.Float.ofNat k)
        if k % 2 == 1 && !x.isNaN && (x.toBits &&& 0x8000000000000000 != 0) then
          _root_.Float.ofBits (r.toBits ||| 0x8000000000000000)
        else r
    else Id.run do
      let mut (base, acc, e) := (x, (1.0 : _root_.Float), k)
      while e > 0 do
        if e % 2 == 1 then acc := acc * base
        e := e / 2
        if e > 0 then base := base * base
      return acc
  if n < 0 then 1.0 / res else res

def exactLlvm (base : String) : Bool :=
  let nm := match base with
    | "minnum" => "fmin" | "maxnum" => "fmax" | "nearbyint" | "roundeven" => "rint" | _ => base
  (exact12.contains nm && nm != "sqrt") || base == "fma" || base == "fmuladd"

def rcpDivision (op : FBin) (flags : List String) (k : FKind) : Bool :=
  (op == .div || op == .rem) && (k == .float || k == .bfloat) &&
    flags.any (fun f => f == "fast" || f == "arcp" || f == "afn")

/-! ## Approximate functions (host libm through `Float`, never exact) -/

section approx

def toF64 (k : FKind) (x : UInt64) : _root_.Float :=
  _root_.Float.ofBits (if k == .double then x else cvtR k .double (roundE .double) x)

def ofF64 (k : FKind) (ftz : Bool) (r : _root_.Float) : UInt64 :=
  let b := r.toBits
  fz32 k ftz (if k == .double then b else cvtR .double k (rndFor k) b)

def fnan : _root_.Float := (0 : _root_.Float) / 0
def finf : _root_.Float := (1 : _root_.Float) / 0

def math1 (nm : String) (x : _root_.Float) : Option _root_.Float :=
  let fin (f : _root_.Float → _root_.Float) (y : _root_.Float) := if x != x || x.abs == finf then fnan else f y
  let px := 3.141592653589793 * x
  match nm with
  | "exp" => some x.exp | "exp2" => some (_root_.Float.pow 2 x) | "exp10" => some (_root_.Float.pow 10 x)
  | "log" => some x.log | "log2" => some x.log2 | "log10" => some x.log10
  | "sin" => some (fin _root_.Float.sin x) | "cos" => some (fin _root_.Float.cos x) | "tan" => some (fin _root_.Float.tan x)
  | "asin" => some x.asin | "acos" => some x.acos | "atan" => some x.atan
  | "sinh" => some x.sinh | "cosh" => some x.cosh | "tanh" => some x.tanh
  | "asinh" => some x.asinh | "acosh" => some x.acosh | "atanh" => some (if x.abs == 1 then fnan else x.atanh)
  | "sinpi" => some (fin _root_.Float.sin px) | "cospi" => some (fin _root_.Float.cos px) | "tanpi" => some (fin _root_.Float.tan px)
  | _ => none

def math2 (nm : String) (x y : _root_.Float) : Option _root_.Float :=
  match nm with
  | "pow" => some (x.pow y)
  | "powr" => some (if x < 0 then fnan else x.pow y)
  | "atan2" => some (if x != x || y != y then fnan else _root_.Float.atan2 x y)
  | _ => none

def fract (k : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  let x := toF64 k (fz32 k ftz a)
  if x != x then ofF64 k ftz x
  else if x.abs == finf then ofF64 k ftz 0
  else
    let top : _root_.Float := match k with
      | .float => 0.99999994039535522 | .half => 0.99951171875
      | .bfloat => 0.99609375 | .double => 0.99999999999999989
    let d := ofF64 k ftz (x - x.floor)
    if toF64 k d < top then ofF64 k ftz (toF64 k d + 0) else ofF64 k ftz top

def fractR (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  ⟨fract k ftz a, k == .double || k == .bfloat || (k == .half && (isInf k a || isNaN k a))⟩

def mix (k : FKind) (ftz : Bool) (x y a : UInt64) : FRes :=
  if k == .double then
    let f := fun u => toF64 k (fz32 k ftz u)
    ⟨ofF64 k ftz (f x + (f y - f x) * f a), true⟩
  else
    let r1 := fma k ftz (a ^^^ signBit k) x x
    let r2 := fma k ftz a y r1.bits
    ⟨r2.bits, r1.approx || r2.approx⟩

end approx

/-! ## The intrinsic families -/

private abbrev liftM1 (k : FKind) (ftz : Bool) (nm : String) (a : UInt64) : Option FRes :=
  (math1 nm (toF64 k (fz32 k ftz a))).map fun r => ⟨ofF64 k ftz r, true⟩

private abbrev liftM2 (k : FKind) (ftz : Bool) (nm : String) (a b : UInt64) : Option FRes :=
  (math2 nm (toF64 k (fz32 k ftz a)) (toF64 k (fz32 k ftz b))).map fun r => ⟨ofF64 k ftz r, true⟩

/-- `air.<fam>` on scalar floats of kind `k`. -/
def airFloat (fam : String) (k : FKind) (ftz : Bool) (args : Array UInt64) : Option FRes :=
  let nm := stripPrec fam
  let a := args.getD 0 0; let b := args.getD 1 0; let c := args.getD 2 0
  let r : Option FRes := match nm, args.size with
    | "fmax", 2 | "fmin", 2 => some ⟨minmax (nm == "fmax") false k ftz a b, false⟩
    | "fabs", 1 => some ⟨fabs k a, false⟩
    | "copysign", 2 => some (copysignR k a b)
    | "round", 1 => some (roundOp .away true k ftz a)
    | "fmod", 2 => some (fmod k ftz a b)
    | "floor", 1 | "ceil", 1 | "trunc", 1 | "rint", 1 => some (roundOp (rmodeOf nm) false k ftz a)
    | "sqrt", 1 => some (sqrt k ftz a)
    | "rsqrt", 1 => some (rsqrt k ftz a)
    | "sign", 1 => some ⟨sign k ftz a, k == .double⟩
    | "fdim", 2 => some (fdim k ftz a b)
    | "fract", 1 => some (fractR k ftz a)
    | "fma", n => if n ≥ 3 then some (fma k ftz a b c) else none
    | "nextafter", 2 => if k == .float || k == .half then some ⟨nextafter k a b, false⟩ else none
    | "divide", 2 => some (if k == .float then binop .div k ftz a b else wrapBin .div k ftz a b)
    | "ldexp", 2 => some (ldexp k ftz a b)
    | "fmax3", 3 | "fmin3", 3 => some ⟨fmax3 (nm == "fmax3") k ftz a b c, false⟩
    | "fmedian3", 3 => some ⟨fmedian3 k ftz a b c, false⟩
    | "saturate", 1 => some ⟨saturate k ftz a, false⟩
    | "clamp", 3 => some ⟨clamp k ftz a b c, false⟩
    | "step", 2 => some ⟨step k ftz a b, false⟩
    | "mix", 3 => some (mix k ftz a b c)
    | _, 1 => liftM1 k ftz nm a
    | _, 2 => liftM2 k ftz nm a b
    | _, _ => none
  r.map fun r => { r with approx := r.approx || !exactAir fam k }

/-- `llvm.<base>` float intrinsics. -/
def llvmFloat (base : String) (k : FKind) (ftz : Bool) (args : Array UInt64) : Option FRes :=
  let a := args.getD 0 0; let b := args.getD 1 0
  let r : Option FRes := match base with
    | "fma" | "fmuladd" => some (fma k ftz a b (args.getD 2 0))
    | "minnum" | "maxnum" => some ⟨minmax (base == "maxnum") false k ftz a b, false⟩
    | "minimum" | "maximum" => if args.size == 2 then some ⟨minmaxNaN (base == "maximum") k ftz a b, true⟩ else none
    | "fabs" => some ⟨fabs k a, false⟩
    | "copysign" => some (copysignR k a b)
    | "sqrt" => some (sqrt k ftz a)
    | "floor" | "ceil" | "trunc" | "rint" | "round" => some (roundOp (rmodeOf base) false k ftz a)
    | "nearbyint" | "roundeven" => some (roundOp .rint false k ftz a)
    | "exp" | "exp2" | "log" | "log2" | "log10" | "sin" | "cos" => liftM1 k ftz base a
    | "pow" => liftM2 k ftz base a b
    | _ => none
  r.map fun r => { r with approx := r.approx || !exactLlvm base }

end AIRLean.Sem.Float
