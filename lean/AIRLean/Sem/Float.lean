import AIRLean.Sem.FloatSpec
import AIRLean.Sem.Value

/-!
# Bit-exact float operations

The executable float semantics of the Lean evaluator, on IEEE bit patterns held in the low bits
of a `UInt64` (`Val.flt k bits`). Two layers:

1. **IEEE core** (`addR`, `mulR`, `divR`, `sqrtR`, `fmaR`, `remR`, `cvtR`, `ofIntR`, `truncI`):
   round-to-nearest-even of the exact result, computed with `UInt64` integer arithmetic. Each
   operation computes the exact result, or a mantissa with enough bits and a sticky bit, and
   hands it to one rounding function (`roundE`). They cover the formats with at most 24
   significand bits (binary16, bfloat16, binary32); binary64 arithmetic uses the specification
   (`Sem.FloatSpec`) directly, which is slower but needs no proof. `lake exe airlean-test floatcheck --self`
   compares the core with the specification (exhaustively for 16-bit inputs of unary operations,
   on random and edge operands otherwise); `Sem.FloatProof` and the files after it prove every
   core operation equal to it on every input bit pattern.
2. **Apple layer** (`binop`, `fcmp`, `fma`, conversions, min/max, rounding functions, ...): the
   interpreter's model (`tests/sem_ref/fp.py`, `compile.py`, `intrinsics.py`) of what Apple GPUs
   compute, measured on M4 (docs/apple-gpu.md 4): fp32 denormal inputs and outputs flushed to
   zero when `ftz` (the module's `air.compile.denorms_disable`; always set by Apple's compiler),
   bfloat arithmetic computed in fp32 and rounded through fp32 with flushing (`roundBf`), half
   never flushed, every arithmetic NaN the canonical positive NaN, sign-bit operations and moves
   keeping NaN payloads, fmin/fmax returning the second operand on ties, saturating
   `air.convert` to integers, and so on. `Sem.FloatProofApple` and `Sem.FloatProofLayer` restate
   this layer with IEEE operations and flushes; `tests/lean/test_lean_float.py` compares it with the
   Python interpreter bit for bit.

What depends on the instruction's context (fast-math contraction, a constant the back end
folds, a half operand converted to float, which fmin operand is a constant, `clamp` with
constant bounds 0 and 1 being a saturate) is the evaluator's business: the functions here take
the operands in hardware order and the evaluator marks such results approximate as
`intrinsics.py` does.

Approximate operations (`exactAir`, `exactLlvm`, `rcpDivision`: transcendentals, fast-math
division, ...) return a value with `approx := true`. Their value comes from the host libm through
Lean's native `Float` (binary64, as the Python interpreter computes it) and is never exact: the
taint monitor treats it as not exact, so it can never make an address, divisor or branch exact.
These are the only uses of native floats; no exact result depends on them.
-/

namespace AIRLean.Sem.Float
open AIRLean.IR (FKind FCmp)

/-! ## Formats -/

/-- Significand bits including the implicit bit. -/
@[inline] def prec : FKind → Nat
  | .half => 11 | .bfloat => 8 | .float => 24 | .double => 53
/-- Exponent of the least significant bit of a subnormal (`emin - p + 1`). -/
@[inline] def emin : FKind → Int
  | .half => -24 | .bfloat => -133 | .float => -149 | .double => -1074
@[inline] def signBit : FKind → UInt64
  | .half => 0x8000 | .bfloat => 0x8000 | .float => 0x80000000 | .double => 0x8000000000000000
/-- The exponent field mask, which is also the bit pattern of `+inf`. -/
@[inline] def infBits : FKind → UInt64
  | .half => 0x7C00 | .bfloat => 0x7F80 | .float => 0x7F800000 | .double => 0x7FF0000000000000
/-- All bits but the sign. -/
@[inline] def absMask : FKind → UInt64
  | .half => 0x7FFF | .bfloat => 0x7FFF | .float => 0x7FFFFFFF | .double => 0x7FFFFFFFFFFFFFFF
@[inline] def fracMask : FKind → UInt64
  | .half => 0x3FF | .bfloat => 0x7F | .float => 0x7FFFFF | .double => 0xFFFFFFFFFFFFF
/-- The canonical NaN: positive, quiet, no payload. -/
@[inline] def qnan : FKind → UInt64
  | .half => 0x7E00 | .bfloat => 0x7FC0 | .float => 0x7FC00000 | .double => 0x7FF8000000000000
@[inline] def one : FKind → UInt64
  | .half => 0x3C00 | .bfloat => 0x3F80 | .float => 0x3F800000 | .double => 0x3FF0000000000000

@[inline] def isNaN (k : FKind) (b : UInt64) : Bool := b &&& absMask k > infBits k
@[inline] def isInf (k : FKind) (b : UInt64) : Bool := b &&& absMask k == infBits k
@[inline] def isZero (k : FKind) (b : UInt64) : Bool := b &&& absMask k == 0
@[inline] def isSub (k : FKind) (b : UInt64) : Bool := b &&& infBits k == 0 && b &&& fracMask k != 0
@[inline] def neg (k : FKind) (b : UInt64) : Bool := b &&& signBit k != 0
/-- The significand of a finite value, implicit bit included (0 for a zero). -/
@[inline] def mant (k : FKind) (b : UInt64) : UInt64 :=
  if b &&& infBits k == 0 then b &&& fracMask k else (b &&& fracMask k) + fracMask k + 1
/-- The exponent of the least significant bit of a finite value: `|b| = mant b * 2 ^ expo b`. -/
@[inline] def expo (k : FKind) (b : UInt64) : Int :=
  let f := ((b &&& infBits k) >>> (prec k - 1).toUInt64).toNat
  (if f == 0 then emin k else f - 1 + emin k)
@[inline] def infOf (k : FKind) (ng : Bool) : UInt64 := if ng then signBit k + infBits k else infBits k
@[inline] def zeroOf (k : FKind) (ng : Bool) : UInt64 := if ng then signBit k else 0

/-- A total order on non-NaN values in which `-0 = +0`. -/
@[inline] def key (k : FKind) (b : UInt64) : UInt64 :=
  let m := b &&& absMask k
  if neg k b then 0x8000000000000000 - m else 0x8000000000000000 + m

/-! ## Rounding -/

/-- A rounding function: `rnd neg m e st` rounds `(-1)^neg * (m + δ) * 2^e`, where `δ = 0` when
`st` is false and `0 < δ < 1` when it is true, and returns a bit pattern. -/
abbrev Rnd := Bool → UInt64 → Int → Bool → UInt64

/-- The significand of `(m + δ) * 2^e` at exponent `q`, rounded to nearest, ties to even. -/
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

/-- Round to nearest, ties to even, with `p` significand bits, least exponent `em`, infinity
pattern `inf` and sign bit `sb` (IEEE gradual underflow, overflow to infinity). Needs `m < 2^63`,
and when `st` the rounding must drop at least one bit of `m` (the callers keep at least 30
significant bits). -/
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

/-- Round to nearest, ties to even, into format `k` (`roundG` with the format's constants). -/
def roundE (k : FKind) : Rnd := roundG (prec k) (emin k) (infBits k) (signBit k)

/-- bfloat as Apple GPUs produce it: through fp32, a result whose fp32 rounding is a denormal or
zero becomes a zero of its sign (fp.rbf16). -/
def roundBf : Rnd := fun ng m e st =>
  if roundE .float ng m e st &&& 0x7F800000 == 0 then zeroOf .bfloat ng
  else roundE .bfloat ng m e st

@[inline] def rndFor : FKind → Rnd
  | .bfloat => roundBf
  | k => roundE k

/-! ## IEEE core (binary16, bfloat16, binary32) -/

/-- The sum of two finite values given as sign, significand (`< 2^50`) and exponent. -/
def addFin (rnd : Rnd) (sa : Bool) (ma : UInt64) (ea : Int) (sb : Bool) (mb : UInt64)
    (eb : Int) : UInt64 :=
  if ma == 0 then (if mb == 0 then rnd (sa && sb) 0 0 false else rnd sb mb eb false)
  else if mb == 0 then rnd sa ma ea false
  else
    -- A has the larger exponent
    let sw := ea < eb
    let sA := if sw then sb else sa
    let A := if sw then mb else ma
    let eA := if sw then eb else ea
    let sB := if sw then sa else sb
    let B := if sw then ma else mb
    let eB := if sw then ea else eb
    let d := (eA - eB).toNat
    let la := A.log2.toNat + 1
    if la + d ≤ 62 then
      -- exact: both at exponent eB
      let X := A <<< d.toUInt64
      if sA == sB then rnd sA (X + B) eB false
      else if X > B then rnd sA (X - B) eB false
      else if B > X then rnd sB (B - X) eB false
      else rnd false 0 0 false
    else
      -- B lies far below A's last bit: keep A with 62 bits, B's lost bits as the sticky bit
      let s := 62 - la
      let X := A <<< s.toUInt64
      let eX := eA - s
      let d' := d - s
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
    let ma := mant k a
    let mb := mant k b
    let sh := 62 - (ma.log2.toNat + 1)
    let A := ma <<< sh.toUInt64
    rnd s (A / mb) (expo k a - sh - expo k b) (A % mb != 0)

/-- `⌊√n⌋` for `n < 2^62`: Newton's iteration from above, checked; the check never fails, and
the fallback `Nat.sqrt` makes `isqrt n = Nat.sqrt n` evident (`FloatProofDiv.isqrt_eq`). -/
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
    let m := mant k a
    let e := expo k a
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

/-- `(r << 32·…) mod m` over `d` more bits: the remainder of `r * 2^d` by `m` (`r, m < 2^24`). -/
def remShift (m : UInt64) : Nat → UInt64 → UInt64
  | 0, r => r
  | d + 1, r =>
    let c := min (d + 1) 32
    remShift m (d + 1 - c) ((r <<< c.toUInt64) % m)
termination_by d => d
decreasing_by omega

/-- `fmod`: `a - trunc(a / b) * b`, exact; a zero result has the sign of `a`. -/
def remR (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  if isNaN k a || isNaN k b || isInf k a || isZero k b then qnan k
  else if isInf k b || isZero k a then rnd (neg k a) (mant k a) (expo k a) false
  else
    let ma := mant k a
    let mb := mant k b
    let ea := expo k a
    let eb := expo k b
    if eb ≤ ea then rnd (neg k a) (remShift mb (ea - eb).toNat (ma % mb)) eb false
    else
      let d := (eb - ea).toNat
      if d ≥ 40 then rnd (neg k a) ma ea false
      else rnd (neg k a) (ma % (mb <<< d.toUInt64)) ea false

/-- Conversion from format `k` to format `ko` with rounding `rnd` (any formats). -/
def cvtR (k ko : FKind) (rnd : Rnd) (a : UInt64) : UInt64 :=
  if isNaN k a then qnan ko
  else if isInf k a then infOf ko (neg k a)
  else rnd (neg k a) (mant k a) (expo k a) false

/-- An integer of magnitude `mag` (any `UInt64`), rounded. Zero is `+0`. -/
def ofIntR (rnd : Rnd) (ng : Bool) (mag : UInt64) : UInt64 :=
  if mag ≥ 0x8000000000000000 then rnd ng (mag >>> 1) 1 (mag &&& 1 != 0)
  else rnd (ng && mag != 0) mag 0 false

/-- Truncation toward zero; `none` for NaN and infinities. -/
def truncI (k : FKind) (a : UInt64) : Option Int :=
  if isNaN k a || isInf k a then none else
  let m := (mant k a).toNat
  let e := expo k a
  let v : Nat := if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat
  some (if neg k a then -(v : Int) else v)

/-! ## Binary64 arithmetic: the specification itself

binary64 significands do not fit the `UInt64` shortcuts above (a product has 106 bits); AIR on
Apple GPUs uses `double` only in code the compiler folds, so the slow specification is used. The
Python interpreter computes binary64 on the host CPU, which keeps NaN payloads: a binary64 NaN
result is therefore marked approximate by the Apple layer. -/

/-- Which IEEE binary operation. -/
inductive FBin where
  | add | sub | mul | div | rem
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The IEEE core operation `op` on format `k`, rounded with `rnd` (`k` ≠ double). -/
def ieeeBin (op : FBin) (k : FKind) (rnd : Rnd) (a b : UInt64) : UInt64 :=
  match op with
  | .add => addR k rnd a b
  | .sub => addR k rnd a (b ^^^ signBit k)
  | .mul => mulR k rnd a b
  | .div => divR k rnd a b
  | .rem => remR k rnd a b

def specBin (op : FBin) (k : FKind) (a b : UInt64) : UInt64 :=
  match op with
  | .add => FloatSpec.add k a b
  | .sub => FloatSpec.sub k a b
  | .mul => FloatSpec.mul k a b
  | .div => FloatSpec.div k a b
  | .rem => FloatSpec.rem k a b

/-! ## Apple layer -/

/-- A result and whether its value is only approximate (not modelled bit for bit). -/
structure FRes where
  bits : UInt64
  approx : Bool := false
  deriving Repr, BEq, Inhabited

/-- Flush a denormal to a zero of its sign (fp.ftz32; also used for bfloat, whose exponent
range is fp32's). -/
@[inline] def flush (k : FKind) (b : UInt64) : UInt64 := if isSub k b then b &&& signBit k else b

/-- Flush when the module flushes fp32 denormals and `k` is float (`_ftz_needed`). -/
@[inline] def fz32 (k : FKind) (ftz : Bool) (b : UInt64) : UInt64 :=
  if ftz && k == .float then flush k b else b

/-! ### Flushing on the exact value

Apple GPUs flush an fp32 result on its exact value, before rounding: one below `2^-126` in
magnitude is a zero of its sign also where it rounds to `2^-126` (MEASURED on M4 Pro, safe and
fast math, for fmul, fdiv, fma, dot, simd_product, fast division and bfloat fma; docs/apple-gpu.md
4.3; `fp.rz32`). Rounding is monotone and `2^-126` is representable, so the IEEE result flushed
differs only where it is `±2^-126` and the exact value is below it: `tinyFix` replaces such a
result by a zero of its sign, checking the exact value (`tinyBin`, `tinyFma`, exact integer
arithmetic on the operands' significands and exponents) only then. A sum or difference of fp32
values below `2^-126` is exact, so only products, quotients and fmas need it. -/

/-- `m * 2^e < 2^-126`. -/
def belowMin (m : Nat) (e : Int) : Bool :=
  if 0 ≤ e + 126 then m == 0 else m < 2 ^ (-(e + 126)).toNat

/-- The exact `a * b` or `a / b` (finite values of format `k`) is below `2^-126` in magnitude;
`false` for the other operations, whose results there are exact. -/
def tinyBin (op : FBin) (k : FKind) (a b : UInt64) : Bool :=
  let ma := (mant k a).toNat
  let mb := (mant k b).toNat
  match op with
  | .mul => belowMin (ma * mb) (expo k a + expo k b)
  | .div =>
    -- ma / mb * 2^(ea - eb) < 2^-126 iff ma * 2^(ea - eb + 126) < mb
    let s := expo k a - expo k b + 126
    if 0 ≤ s then ma * 2 ^ s.toNat < mb else ma < mb * 2 ^ (-s).toNat
  | _ => false

/-- The exact `a * b + c` (finite values of format `k`) is below `2^-126` in magnitude. -/
def tinyFma (k : FKind) (a b c : UInt64) : Bool :=
  let ep := expo k a + expo k b
  let ec := expo k c
  let e0 := min ep ec
  let p : Int := ((mant k a).toNat * (mant k b).toNat * 2 ^ (ep - e0).toNat : Nat)
  let q : Int := ((mant k c).toNat * 2 ^ (ec - e0).toNat : Nat)
  belowMin ((if neg k a != neg k b then -p else p) + (if neg k c then -q else q)).natAbs e0

/-- `r`, or a zero of its sign when `r` is `±2^-126` (the least normal of float or bfloat) and
the exact value is below it (`tiny ()`, evaluated only then). -/
@[inline] def tinyFix (k : FKind) (r : UInt64) (tiny : Unit → Bool) : UInt64 :=
  if r &&& absMask k == fracMask k + 1 && tiny () then r &&& signBit k else r

/-- `fadd`, `fsub`, `fmul`, `fdiv`, `frem` (compile.make_float_scalar_fn): float flushes its
inputs and its result, the result on its exact value (`tinyFix`); bfloat is fp32 arithmetic, so
its inputs are flushed too and its result is rounded through fp32 (`roundBf`; a bfloat product or
quotient is never in `tinyFix`'s gap); half never flushes. -/
def binop (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .half => ⟨ieeeBin op .half (roundE .half) a b, false⟩
  | .float =>
    if ftz then ⟨tinyFix .float (flush .float (ieeeBin op .float (roundE .float) (flush .float a)
      (flush .float b))) fun _ => tinyBin op .float (flush .float a) (flush .float b), false⟩
    else ⟨ieeeBin op .float (roundE .float) a b, false⟩
  | .bfloat =>
    let a := if ftz then flush .bfloat a else a
    let b := if ftz then flush .bfloat b else b
    ⟨ieeeBin op .bfloat roundBf a b, false⟩
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩

/-- `intrinsics._float_wrap` for a binary IEEE operation: only float flushes (inputs and result), bfloat
rounds through fp32 without flushing its inputs. (`air.divide` on float is `binop`.) -/
def wrapBin (op : FBin) (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  match k with
  | .double => let r := specBin op .double a b; ⟨r, isNaN .double r⟩
  | _ => ⟨fz32 k ftz (ieeeBin op k (rndFor k) (fz32 k ftz a) (fz32 k ftz b)), false⟩

/-- `fcmp` (compile.make_fcmp_fn): float operands are compared after flushing. -/
def fcmp (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) : Bool :=
  let a := fz32 k ftz a
  let b := fz32 k ftz b
  let un := isNaN k a || isNaN k b
  let x := key k a
  let y := key k b
  match p with
  | .false => false
  | .true => true
  | .oeq => !un && x == y
  | .ogt => !un && x > y
  | .oge => !un && x ≥ y
  | .olt => !un && x < y
  | .ole => !un && x ≤ y
  | .one => !un && x != y
  | .ord => !un
  | .ueq => un || x == y
  | .ugt => un || x > y
  | .uge => un || x ≥ y
  | .ult => un || x < y
  | .ule => un || x ≤ y
  | .une => un || x != y
  | .uno => un

/-- Sign-bit operations: never flushed, NaN payloads kept (MEASURED for fp32; the half NaN case
depends on the back end and is not modelled by the interpreter either). -/
@[inline] def fneg (k : FKind) (a : UInt64) : UInt64 := a ^^^ signBit k
@[inline] def fabs (k : FKind) (a : UInt64) : UInt64 := a &&& absMask k
@[inline] def copysign (k : FKind) (a b : UInt64) : UInt64 :=
  (a &&& absMask k) ||| (b &&& signBit k)

/-- `copysign(x, y)` as the interpreter models it (intrinsics._copysign): the sign of an
arithmetic NaN `y` is not known (the compiler keeps the sign and payload of a NaN it folds), so
the result is approximate when `y` is a NaN an operation can produce: the canonical pattern of
either sign (fp.arith_nan; a loaded canonical NaN looks the same), or any binary64 NaN. -/
def copysignR (k : FKind) (a b : UInt64) : FRes :=
  ⟨copysign k a b, isNaN k b && (k == .double || b &&& absMask k == qnan k)⟩

/-- fmin / fmax as Apple GPUs compute them (intrinsics._hw_minmax, _hw_minmax2): a NaN operand
loses (both NaN: the second, payload kept); float operands are compared after flushing but the
chosen operand is returned unflushed; a tie returns the second operand (`tieFirst`: the first).
The evaluator passes the operands in hardware order (a constant first operand moved second). -/
def minmax (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  if isNaN k a then b else if isNaN k b then a else
  let x := key k (fz32 k ftz a)
  let y := key k (fz32 k ftz b)
  if tieFirst && x == y then a
  else if isMax then (if x > y then a else b) else (if x < y then a else b)

def fmax3 (isMax : Bool) (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmax isMax false k ftz (minmax isMax false k ftz a b) c

/-- `fmedian3`: `fmin(fmax(a, b), fmax(fmin(a, b), c))`, the inner min/max returning the second
operand on a tie and the outer ones the first (MEASURED, docs/apple-gpu.md 4.4). -/
def fmedian3 (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmax false true k ftz (minmax true false k ftz a b)
    (minmax true true k ftz (minmax false false k ftz a b) c)

/-- `clamp(x, lo, hi)` with bounds that do not make it a saturate: `fmin(fmax(x, lo), hi)`. -/
def clamp (k : FKind) (ftz : Bool) (x lo hi : UInt64) : UInt64 :=
  minmax false false k ftz (minmax true false k ftz x lo) hi

/-- `saturate` (and `clamp(x, 0, 1)` with constant bounds): NaN and anything `≤ 0` give `+0`,
float flushed. -/
def saturate (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  if isNaN k x then 0 else
  let z := fz32 k ftz x
  if neg k z || isZero k z then 0
  else if key k (one k) < key k z then one k else z

/-- Float to float conversion; `fzi` / `fzo` flush the input / the result. -/
def fcvt (k ko : FKind) (fzi fzo : Bool) (a : UInt64) : UInt64 :=
  let a := if fzi then flush k a else a
  let r := cvtR k ko (rndFor ko) a
  if fzo then flush ko r else r

/-- `fpext` (compile.c_fpext): float flushes its input; the result is not flushed. -/
def fpext (k ko : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  fcvt k ko (ftz && k == .float) false a

/-- `fptrunc` (c_fptrunc): float flushes input and result. -/
def fptrunc (k ko : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  fcvt k ko (ftz && k == .float) (ftz && ko == .float) a

/-- `air.convert.f.*.f.*` (intrinsics._convert): as `fptrunc`, in either direction. A NaN
converted to binary64 keeps the host's sign there (fp.r64), so it is approximate. -/
def convertF (k ko : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  ⟨fptrunc k ko ftz a, ko == .double && isNaN k a⟩

/-- A `w`-bit integer (`signed` or not) to float (`sitofp`, `uitofp`, `air.convert.f.*.[su]*`):
RNE (fp.int_to_float). Apple GPUs give ±inf for a signed 64-bit `65504 < |v| < 65520` converted
to half, where RNE gives ±65504 (MEASURED, docs/apple-gpu.md 4.7): that result is approximate. -/
def itof (signed : Bool) (w : Nat) (ko : FKind) (x : UInt64) : FRes :=
  let ng := signed && (x >>> (w - 1).toUInt64) &&& 1 == 1
  let mag := if ng then (0 - x) &&& mask w else x
  if signed && w == 64 && ko == .half && 65504 < mag && mag < 65520 then ⟨infOf .half ng, true⟩
  else ⟨ofIntR (rndFor ko) ng mag, false⟩

/-- The low `w` bits of `v` in two's complement. -/
@[inline] def intBits (w : Nat) (v : Int) : UInt64 := (v % (2 ^ w : Int)).toNat.toUInt64

/-- `fptosi` / `fptoui` to `w` bits: truncation; NaN, infinities and out-of-range values are
poison (`none`), as in LangRef and compile.c_fptosi. -/
def fptoi (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) : Option UInt64 :=
  match truncI k a with
  | none => none
  | some v =>
    let ok := if signed then -(2 ^ (w - 1) : Int) ≤ v && v < 2 ^ (w - 1) else 0 ≤ v && v < 2 ^ w
    if ok then some (intBits w v) else none

/-- Wide integer (`64 < w ≤ 128`) to float (`sitofp`, `uitofp`): exact IEEE RNE rounding. -/
def itofWide (signed : Bool) (w : Nat) (ko : FKind) (lo hi : UInt64) : FRes :=
  let (ng, mag) : Bool × Nat :=
    if signed then
      let sv := wideToInt w lo hi
      (decide (sv < 0), sv.natAbs)
    else (false, wideToNat w lo hi)
  if mag == 0 then ⟨0, false⟩
  else if mag < 2 ^ 63 then ⟨rndFor ko ng (UInt64.ofNat mag) 0 false, false⟩
  else
    let sh := mag.log2 - 62
    let m := mag >>> sh
    let sticky := (mag &&& ((1 <<< sh) - 1)) != 0
    ⟨rndFor ko ng (UInt64.ofNat m) sh sticky, false⟩

/-- `fptosi` / `fptoui` to a wide integer (`64 < w ≤ 128`): truncation, poison on NaN/inf/OOB. -/
def fptoiWide (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) : Option Val :=
  match truncI k a with
  | none => none
  | some v =>
    let ok := if signed then -(2 ^ (w - 1) : Int) ≤ v && v < 2 ^ (w - 1) else 0 ≤ v && v < 2 ^ w
    if ok then some (wideOfInt w v) else none

/-- `air.convert.[su].*.f.*` (fp.air_float_to_int): truncation saturating at the destination
range, NaN to 0, float flushed; to `bool` (w = 1): `x != 0`. -/
def fsat (signed : Bool) (w : Nat) (k : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  let a := fz32 k ftz a
  if w == 1 then (if isZero k a then 0 else 1) else
  let lo : Int := if signed then -(2 ^ (w - 1) : Int) else 0
  let hi : Int := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  let v : Int := match truncI k a with
    | none => if isNaN k a then 0 else if neg k a then lo else hi
    | some v => max lo (min hi v)
  intBits w v

/-- Rounding to an integral value. -/
inductive RMode where
  | floor | ceil | trunc | rint
  /-- Halfway cases away from zero; a zero result is `+0` (MEASURED, fp.\_round_away). -/
  | away
  deriving Repr, BEq, DecidableEq, Inhabited

def rmodeOf : String → RMode
  | "floor" => .floor | "ceil" => .ceil | "trunc" => .trunc | "rint" => .rint | _ => .away

/-- The integral value of a finite `a` in format `k` (exact). -/
def roundInt (mode : RMode) (k : FKind) (a : UInt64) : UInt64 :=
  let m := mant k a
  let e := expo k a
  let ng := neg k a
  if e ≥ 0 then a else
  let n := (-e).toNat
  let I := if n ≥ 64 then 0 else m >>> n.toUInt64
  let rest := if n ≥ 64 then m else m &&& ((1 <<< n.toUInt64) - 1)
  let half : UInt64 := if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else 1 <<< (n - 1).toUInt64
  let up := match mode with
    | .trunc => false
    | .floor => ng && rest != 0
    | .ceil => !ng && rest != 0
    | .rint => rest > half || (rest == half && I &&& 1 == 1)
    | .away => rest ≥ half
  let R := if up then I + 1 else I
  if R == 0 then (if mode == .away then 0 else zeroOf k ng) else roundE k ng R 0 false

/-- floor, ceil, trunc, rint, round (`intrinsics._float_wrap` of fp.\_floor ...): float flushed; a NaN
is canonical, except that `air.round` returns it as it is (`keepNaN`, MEASURED). -/
def roundOp (mode : RMode) (keepNaN : Bool) (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  if isNaN k a then ⟨if keepNaN then a else qnan k, k == .double && !keepNaN⟩ else
  let a := fz32 k ftz a
  if isInf k a then ⟨a, false⟩ else ⟨roundInt mode k a, false⟩

/-- `sqrt` (`air.sqrt`, `llvm.sqrt`; fp.fsqrt64 wrapped): float flushed. -/
def sqrt (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  match k with
  | .double => let r := FloatSpec.sqrt .double a; ⟨r, isNaN .double r⟩
  | _ => ⟨fz32 k ftz (sqrtR k (rndFor k) (fz32 k ftz a)), false⟩

/-- `rsqrt` (fp.\_rsqrt): `1 / sqrt(x)` in binary64, rounded twice, then to format `k`. -/
def rsqrt (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  let x := fz32 k ftz a
  if isNaN k x || (neg k x && !isZero k x) then ⟨qnan k, k == .double⟩
  else if isZero k x then ⟨infOf k (neg k x), false⟩
  else if isInf k x then ⟨0, false⟩
  else
    let d := if k == .double then x else cvtR k .double (roundE .double) x
    let q := FloatSpec.div .double (one .double) (FloatSpec.sqrt .double d)
    ⟨fz32 k ftz (if k == .double then q else cvtR .double k (rndFor k) q), false⟩

/-- `fma`, `llvm.fma`, `llvm.fmuladd` (intrinsics._fma, fp.fma_round): one rounding; float and
bfloat flush inputs and result, the result on its exact value (`tinyFix`); bfloat is an fp32 fma
converted to bfloat (two roundings, MEASURED), always flushed. -/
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

/-- `fdim(a, b)`: `a - b` when `a > b`, else `+0`; NaN gives NaN. -/
def fdim (k : FKind) (ftz : Bool) (a b : UInt64) : FRes :=
  let x := fz32 k ftz a
  let y := fz32 k ftz b
  if isNaN k x || isNaN k y then ⟨qnan k, k == .double⟩
  else if key k x > key k y then wrapBin .sub k ftz a b
  else ⟨0, false⟩

/-- `air.fmod` (intrinsics._fmod, MEASURED): float flushes except that a denormal `x` with a
normal or infinite `y` is returned as it is; a half zero result is `+0` unless `x` is zero. -/
def fmod (k : FKind) (ftz : Bool) (x y : UInt64) : FRes :=
  let r := wrapBin .rem k ftz x y
  match k with
  | .half => if isZero .half r.bits && !isZero .half x then ⟨0, false⟩ else r
  | .float =>
    if ftz && isSub .float x && !isNaN .float y && (y &&& 0x7F800000 != 0) then ⟨x, false⟩ else r
  | _ => r

/-- `ldexp(x, e)` with `e` a 32-bit integer (intrinsics._ldexp, MEASURED): float with flushing
flushes a denormal `x` and any result below `FLT_MIN` before rounding, and returns a NaN `x` as
it is; otherwise one rounding of `x * 2^e`, NaN canonical. -/
def ldexp (k : FKind) (ftz : Bool) (x e32 : UInt64) : FRes :=
  let e : Int := if e32 &&& 0x80000000 != 0 then (e32 &&& 0xFFFFFFFF).toNat - (2 ^ 32 : Int)
    else (e32 &&& 0xFFFFFFFF).toNat
  if ftz && k == .float then
    if isNaN k x then ⟨x, false⟩ else
    let x := flush k x
    if isZero k x || isInf k x then ⟨x, false⟩ else
    let m := mant k x
    let ex := expo k x + e
    if (m.log2.toNat : Int) + 1 + ex ≤ -126 then ⟨zeroOf k (neg k x), false⟩
    else ⟨roundE k (neg k x) m ex false, false⟩
  else if isNaN k x then ⟨qnan k, k == .double⟩
  else if isZero k x || isInf k x then ⟨x, false⟩
  else ⟨rndFor k (neg k x) (mant k x) (expo k x + e) false, false⟩

/-- `nextafter(x, y)` on the bit pattern, never flushed (intrinsics._nextafter, MEASURED for
float and half). -/
def nextafter (k : FKind) (x y : UInt64) : UInt64 :=
  if isNaN k y then y else if isNaN k x then x
  else if key k x == key k y then y
  else if isZero k x then (y &&& signBit k) ||| 1
  else if (key k x < key k y) == !neg k x then x + 1 else x - 1

/-- `sign(x)`: ±1, and `+0` for zeros and NaN (MEASURED). -/
def sign (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  let z := fz32 k ftz x
  if isNaN k z || isZero k z then 0 else if neg k z then one k ||| signBit k else one k

/-- `step(edge, x)`: `0` when `x < edge`, else `1` (NaN: `1`). -/
def step (k : FKind) (ftz : Bool) (edge x : UInt64) : UInt64 :=
  if fcmp .olt k ftz x edge then 0 else one k

/-! ## Exact or approximate (intrinsics.exact_air_float, exact_llvm_float, rcp_division) -/

/-- `fp.EXACT1 ∪ fp.EXACT2`. -/
def exact12 : List String :=
  ["fabs", "floor", "ceil", "trunc", "rint", "round", "sqrt", "sign",
   "fmax", "fmin", "fmod", "copysign", "fdim"]

/-- `intrinsics._EXACT_AIR`. -/
def exactAirNames : List String :=
  exact12 ++ ["fabs", "copysign", "fmax", "fmin", "fma", "ldexp", "fmax3", "fmin3", "fmedian3",
    "clamp", "saturate", "step", "sqrt", "rsqrt", "divide", "frexp", "nextafter", "fract", "mix"]

def stripPrec (fam : String) : String :=
  ((fam.dropPrefix? "fast_").map (·.toString)).getD
    (((fam.dropPrefix? "precise_").map (·.toString)).getD fam)

/-- The interpreter's result of `air.<fam>` on `k` is the GPU's (exact_air_float): the functions
of `exactAirNames`, except the fast variants of sqrt, rsqrt, divide, fmod and fract on float and
bfloat (fast sqrt 1.76 ulp, fast rsqrt 0.65 ulp, division `a * rcp(b)`, fast_fract omits clamp). -/
def exactAir (fam : String) (k : FKind) : Bool :=
  let nm := stripPrec fam
  exactAirNames.contains nm &&
    !(fam.startsWith "fast_" && ["sqrt", "rsqrt", "divide", "fmod", "fract"].contains nm && k != .half)

/-- IEEE 754-2019 `llvm.minimum` / `llvm.maximum`: propagates NaN (returns canonical qNaN if
either operand is NaN) and orders `-0.0 < +0.0`. -/
def minmaxNaN (mx : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  let a := fz32 k ftz a
  let b := fz32 k ftz b
  if isNaN k a || isNaN k b then qnan k
  else if isZero k a && isZero k b then
    if mx then (if neg k a && neg k b then zeroOf k true else zeroOf k false)
    else (if neg k a || neg k b then zeroOf k true else zeroOf k false)
  else if (if mx then fcmp .ogt k false a b else fcmp .olt k false a b) then a else b

/-- `x^n` for signed integer exponent `n` (`llvm.powi`), using binary exponentiation. -/
def fpowi (x : _root_.Float) (n : Int) : _root_.Float :=
  if n == 0 then 1.0
  else
    let negExp := n < 0
    let k : Nat := n.natAbs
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
        let mut base := x
        let mut acc : _root_.Float := 1.0
        let mut e := k
        while e > 0 do
          if e % 2 == 1 then acc := acc * base
          e := e / 2
          if e > 0 then base := base * base
        return acc
    if negExp then 1.0 / res else res

/-- `exact_llvm_float`: `llvm.<base>` among the float intrinsics the interpreter models
(`llvm.sqrt` is not: the back end may not round it correctly). `llvm.fma` and `llvm.fmuladd` are
exact and handled before this classification in the interpreter. -/
def exactLlvm (base : String) : Bool :=
  let nm := match base with
    | "minnum" => "fmin"
    | "maxnum" => "fmax"
    | "nearbyint" | "roundeven" => "rint"
    | _ => base
  (exact12.contains nm && nm != "sqrt") || base == "fma" || base == "fmuladd"

/-- compile.rcp_division: an fp32 or bfloat `fdiv`/`frem` with `fast`, `arcp` or `afn` is
`a * rcp(b)` on the GPU, an approximate result. -/
def rcpDivision (op : FBin) (flags : List String) (k : FKind) : Bool :=
  (op == .div || op == .rem) && (k == .float || k == .bfloat) &&
    flags.any (fun f => f == "fast" || f == "arcp" || f == "afn")

/-! ## Approximate functions (host libm through `Float`, never exact) -/

section approx

/-- binary64 value of `x` in format `k` (exact). -/
def toF64 (k : FKind) (x : UInt64) : _root_.Float :=
  _root_.Float.ofBits (if k == .double then x else cvtR k .double (roundE .double) x)

/-- `intrinsics._float_wrap` of a binary64 function: flush float, round the binary64 result to `k`
(NaN canonical). -/
def ofF64 (k : FKind) (ftz : Bool) (r : _root_.Float) : UInt64 :=
  let b := r.toBits
  fz32 k ftz (if k == .double then b else cvtR .double k (rndFor k) b)

def fnan : _root_.Float := (0 : _root_.Float) / 0
def finf : _root_.Float := (1 : _root_.Float) / 0

/-- The binary64 functions of fp.MATH1 that are not exact, with fp.py's special cases. -/
def math1 (nm : String) (x : _root_.Float) : Option _root_.Float :=
  let isnan := x != x
  let isinf := x.abs == finf
  match nm with
  | "exp" => some x.exp
  | "exp2" => some (_root_.Float.pow 2 x)
  | "exp10" => some (_root_.Float.pow 10 x)
  | "log" => some x.log
  | "log2" => some x.log2
  | "log10" => some x.log10
  | "sin" => some (if isnan || isinf then fnan else x.sin)
  | "cos" => some (if isnan || isinf then fnan else x.cos)
  | "tan" => some (if isnan || isinf then fnan else x.tan)
  | "asin" => some x.asin
  | "acos" => some x.acos
  | "atan" => some x.atan
  | "sinh" => some x.sinh
  | "cosh" => some x.cosh
  | "tanh" => some x.tanh
  | "asinh" => some x.asinh
  | "acosh" => some x.acosh
  | "atanh" => some (if x.abs == 1 then fnan else x.atanh)
  | "sinpi" => some (if isnan || isinf then fnan else (3.141592653589793 * x).sin)
  | "cospi" => some (if isnan || isinf then fnan else (3.141592653589793 * x).cos)
  | "tanpi" => some (if isnan || isinf then fnan else (3.141592653589793 * x).tan)
  | _ => none

def math2 (nm : String) (x y : _root_.Float) : Option _root_.Float :=
  match nm with
  | "pow" => some (x.pow y)
  | "powr" => some (if x < 0 then fnan else x.pow y)
  | "atan2" => some (if x != x || y != y then fnan else _root_.Float.atan2 x y)
  | _ => none

/-- `fp.fract`: `fmin(x - floor(x), the largest value below 1)` in format `k`, the difference
rounded to `k` before the `fmin`, a zero result `+0`.
MEASURED on M4 Pro (`eval/research/probes/fp.py` `fract_mix_sign`): bit-exact for `air.fract.f32` on
all inputs (with fp32 FTZ) and for `air.fract.f16` on all 63,486 finite half values; `air.fract.f16`
on inf/NaN differs between safe and fast math (`call fast half @air.fract.f16` returns `0x3bff`)
and `air.fast_fract.f32` omits the `0x3f7fffff` clamp, so those stay approximate. -/
def fract (k : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  let x := toF64 k (fz32 k ftz a)
  if x != x then ofF64 k ftz x
  else if x.abs == finf then ofF64 k ftz 0
  else
    let top : _root_.Float := match k with
      | .float => 0.99999994039535522 | .half => 0.99951171875 | .bfloat => 0.99609375
      | .double => 0.99999999999999989
    let d := ofF64 k ftz (x - x.floor)
    if toF64 k d < top then ofF64 k ftz (toF64 k d + 0) else ofF64 k ftz top

def fractR (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  let approx := k == .double || k == .bfloat || (k == .half && (isInf k a || isNaN k a))
  ⟨fract k ftz a, approx⟩

/-- `mix(x, y, a)` as the GPU computes it (MEASURED on M4 Pro, `eval/research/probes/fp.py`
`fract_mix_sign`): two FMAs `fma(a, y, fma(-a, x, x))` for float, half and bfloat (0 mismatches
across 20k edge+random triples in safe and fast math). `double` stays approximate. -/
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

/-- `air.<fam>` on scalar floats of kind `k` (`fam` with its `fast_`/`precise_` prefix, without
the type suffix), as intrinsics._air_float models it; `none` when the interpreter has no model.
The approximate flag combines `exactAir` with the value-dependent cases. -/
def airFloat (fam : String) (k : FKind) (ftz : Bool) (args : Array UInt64) : Option FRes :=
  let nm := stripPrec fam
  let a := args.getD 0 0
  let b := args.getD 1 0
  let c := args.getD 2 0
  let n := args.size
  let r : Option FRes :=
    if (nm == "fmax" || nm == "fmin") && n == 2 then some ⟨minmax (nm == "fmax") false k ftz a b, false⟩
    else if nm == "fabs" && n == 1 then some ⟨fabs k a, false⟩
    else if nm == "copysign" && n == 2 then some (copysignR k a b)
    else if nm == "round" && n == 1 then some (roundOp .away true k ftz a)
    else if nm == "fmod" && n == 2 then some (fmod k ftz a b)
    else if n == 1 && ["floor", "ceil", "trunc", "rint"].contains nm then
      some (roundOp (rmodeOf nm) false k ftz a)
    else if nm == "sqrt" && n == 1 then some (sqrt k ftz a)
    else if nm == "rsqrt" && n == 1 then some (rsqrt k ftz a)
    else if nm == "sign" && n == 1 then some ⟨sign k ftz a, k == .double⟩
    else if nm == "fdim" && n == 2 then some (fdim k ftz a b)
    else if nm == "fract" && n == 1 then some (fractR k ftz a)
    else if n == 1 && (math1 nm 0).isSome then
      (math1 nm (toF64 k (fz32 k ftz a))).map fun r => ⟨ofF64 k ftz r, true⟩
    else if n == 2 && (math2 nm 0 0).isSome then
      (math2 nm (toF64 k (fz32 k ftz a)) (toF64 k (fz32 k ftz b))).map fun r => ⟨ofF64 k ftz r, true⟩
    else if nm == "fma" && n ≥ 3 then some (fma k ftz a b c)
    else if nm == "nextafter" && n == 2 && (k == .float || k == .half) then some ⟨nextafter k a b, false⟩
    else if nm == "divide" && n == 2 then
      some (if k == .float then binop .div k ftz a b else wrapBin .div k ftz a b)
    else if nm == "ldexp" && n == 2 then some (ldexp k ftz a b)
    else if (nm == "fmax3" || nm == "fmin3") && n == 3 then some ⟨fmax3 (nm == "fmax3") k ftz a b c, false⟩
    else if nm == "fmedian3" && n == 3 then some ⟨fmedian3 k ftz a b c, false⟩
    else if nm == "saturate" && n == 1 then some ⟨saturate k ftz a, false⟩
    else if nm == "clamp" && n == 3 then
      -- clamp(x, 0, 1) with constant bounds is a saturate: the evaluator calls `saturate`
      some ⟨clamp k ftz a b c, false⟩
    else if nm == "step" && n == 2 then some ⟨step k ftz a b, false⟩
    else if nm == "mix" && n == 3 then some (mix k ftz a b c)
    else none
  r.map fun r => { r with approx := r.approx || !exactAir fam k }

/-- `llvm.<base>` float intrinsics (intrinsics._llvm): minnum/maxnum, minimum/maximum, fabs,
copysign, fma, fmuladd, rounding (floor/ceil/trunc/rint/round/nearbyint/roundeven), and libm. -/
def llvmFloat (base : String) (k : FKind) (ftz : Bool) (args : Array UInt64) : Option FRes :=
  let a := args.getD 0 0
  let b := args.getD 1 0
  let r : Option FRes :=
    if base == "fma" || base == "fmuladd" then some (fma k ftz a b (args.getD 2 0))
    else if base == "minnum" || base == "maxnum" then
      some ⟨minmax (base == "maxnum") false k ftz a b, false⟩
    else if (base == "minimum" || base == "maximum") && args.size == 2 then
      some ⟨minmaxNaN (base == "maximum") k ftz a b, true⟩
    else if base == "fabs" then some ⟨fabs k a, false⟩
    else if base == "copysign" then some (copysignR k a b)
    else if base == "sqrt" then some (sqrt k ftz a)
    else if ["floor", "ceil", "trunc", "rint", "round"].contains base then
      some (roundOp (rmodeOf base) false k ftz a)
    else if base == "nearbyint" || base == "roundeven" then
      some (roundOp .rint false k ftz a)
    else if ["exp", "exp2", "log", "log2", "log10", "sin", "cos"].contains base then
      (math1 base (toF64 k (fz32 k ftz a))).map fun r => ⟨ofF64 k ftz r, true⟩
    else if base == "pow" then
      (math2 base (toF64 k (fz32 k ftz a)) (toF64 k (fz32 k ftz b))).map fun r => ⟨ofF64 k ftz r, true⟩
    else none
  r.map fun r => { r with approx := r.approx || !exactLlvm base }

end AIRLean.Sem.Float
