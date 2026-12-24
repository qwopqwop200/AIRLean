import AIRLean.IR.Syntax

namespace AIRLean.Prove
open AIRLean.IR

/-- Exact GCD-free dyadic rational representing `m * 2^e`. -/
structure Dy where
  m : Int
  e : Int
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

/-- Exact rational denotation `m * 2^e`. -/
def toRat (d : Dy) : Rat := (d.m : Rat) * (2 : Rat) ^ d.e


/-- Constant zero (`0 * 2^0`). -/
def zero : Dy := ⟨0, 0⟩


/-- Constant one (`1 * 2^0`). -/
def one : Dy := ⟨1, 0⟩


/-- Exact power of two (`1 * 2^k`). -/
def pow2 (k : Int) : Dy := ⟨1, k⟩


/-- Integer as a dyadic (`n * 2^0`). -/
def ofInt (n : Int) : Dy := ⟨n, 0⟩


/-- Exact negation (`(-m) * 2^e`). -/
def neg (d : Dy) : Dy := ⟨-d.m, d.e⟩


/-- Exact absolute value (`|m| * 2^e`). -/
def abs (d : Dy) : Dy := ⟨(d.m.natAbs : Int), d.e⟩


/-- Exact multiplication (`(m₁ * m₂) * 2^(e₁ + e₂)`), O(1), zero GCD. -/
def mul (a b : Dy) : Dy :=
  if a.m == 0 || b.m == 0 then zero else ⟨a.m * b.m, a.e + b.e⟩


/-- Exact addition, aligning exponents to `min a.e b.e`, zero GCD. -/
def add (a b : Dy) : Dy :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then
    ⟨a.m + b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int), a.e⟩
  else
    ⟨a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) + b.m, b.e⟩


/-- Exact subtraction (`a + (-b)`). -/
def sub (a b : Dy) : Dy := a.add b.neg


/-- Exact `≤` comparison, zero GCD. -/
def leB (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 ≤ b.m)
  else if b.m == 0 then decide (a.m ≤ 0)
  else if a.e ≤ b.e then
    decide (a.m ≤ b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) ≤ b.m)


/-- Exact `<` comparison (`¬ (b ≤ a)`), zero GCD. -/
def ltB (a b : Dy) : Bool := !(b.leB a)


/-- Non-negativity check (`0 ≤ m`). -/
def nonnegB (a : Dy) : Bool := decide (0 ≤ a.m)


/-- Maximum of two dyadics. -/
def max (a b : Dy) : Dy := if a.leB b then b else a


/-- Minimum of two dyadics. -/
def min (a b : Dy) : Dy := if a.leB b then a else b


/-- Sound upward right-shift by `k` bits (`⌈m / 2^k⌉ * 2^(e + k) ≥ m * 2^e`), keeping mantissas
compact over long error chains without GCD normalization. -/
def shiftRightRoundUp (d : Dy) (k : Nat) : Dy :=
  if k == 0 || d.m == 0 then d
  else
    let s : Int := ((2 : Nat) ^ k : Int)
    let q := d.m.ediv s
    let r := d.m.emod s
    ⟨if r == 0 then q else q + 1, d.e + (k : Int)⟩


/-- Round-to-nearest unit roundoff `u = 2^(-p)` for IEEE-754 format `fk`. -/
def unitRoundoff : FKind → Dy
  | .half => pow2 (-11)
  | .bfloat => pow2 (-8)
  | .float => pow2 (-24)
  | .double => pow2 (-53)


/-- Half the smallest subnormal `η = 2^(emin - p)` for IEEE-754 format `fk`. -/
def subnormalEta : FKind → Dy
  | .half => pow2 (-25)
  | .bfloat => pow2 (-134)
  | .float => pow2 (-150)
  | .double => pow2 (-1075)


/-- Flush-to-zero threshold `τ = 2^emin` (smallest positive normal) for Apple Silicon FTZ mode. -/
def ftzTau : FKind → Dy
  | .half => pow2 (-14)
  | .bfloat => pow2 (-126)
  | .float => pow2 (-126)
  | .double => pow2 (-1022)


/-- Combined additive underflow/FTZ margin (`τ` under FTZ, `η` under IEEE subnormals) for pure
IEEE-754 formats. For Apple Silicon hardware semantics (where `.bfloat` always flushes via fp32 and
`.half` never flushes), see `Dy.appleRoundEta`. -/
def roundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  if ftz then ftzTau fk else subnormalEta fk


/-- Apple Silicon GPU additive underflow/FTZ margin matching `Sem/Float.lean`:
* `.bfloat` ALWAYS flushes subnormals to zero via fp32 (`roundBf`, `Sem/Float.lean:130-132,373-376`),
  regardless of the `ftz` flag, so it always returns `ftzTau .bfloat` (`2^-126`).
* `.half` NEVER flushes subnormals (`Sem/Float.lean:368`), so it always returns `subnormalEta .half` (`2^-25`).
* `.float` and `.double` follow the `ftz` flag (`ftzTau` if `ftz`, `subnormalEta` otherwise). -/
def appleRoundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  match fk with
  | .bfloat => ftzTau .bfloat
  | .half => subnormalEta .half
  | .float => roundEta .float ftz
  | .double => roundEta .double ftz


/-- Maximum finite representable magnitude `(2^p - 1) * 2^(emax - (p - 1))` for IEEE-754 format `fk`. -/
def maxFinite : FKind → Dy
  | .half => ⟨2047, 5⟩
  | .bfloat => ⟨255, 120⟩
  | .float => ⟨16777215, 104⟩
  | .double => ⟨9007199254740991, 971⟩


/-- Exact IEEE-754 round-to-nearest-even (RNE) overflow threshold `2^(emax + 1) - 2^(emax - p)`:
any real magnitude strictly below `rneOverflow fk` rounds to a finite value in format `fk`,
whereas `≥ rneOverflow fk` overflows to `±∞`.
* `.half`: `65520 = 4095 * 2^4`
* `.bfloat`: `2^128 - 2^119 = 511 * 2^119`
* `.float`: `2^128 - 2^103 = 33554431 * 2^103`
* `.double`: `2^1024 - 2^970 = 18014398509481983 * 2^970` -/
def rneOverflow : FKind → Dy
  | .half => ⟨4095, 4⟩
  | .bfloat => ⟨511, 119⟩
  | .float => ⟨33554431, 103⟩
  | .double => ⟨18014398509481983, 970⟩


/-- Maximum unbiased exponent `emax` of IEEE-754 format `fk`. -/
def emaxBits : FKind → Nat
  | .half => 15
  | .bfloat => 127
  | .float => 127
  | .double => 1023


/-- True when converting an integer whose unsigned magnitude takes `magnitudeBits` bits
(i.e. values up to `2^magnitudeBits - 1`) to format `fk` can overflow to `±∞`
(`magnitudeBits > emax`, e.g., `u16` → `half` where `65535 ≥ 65520`). -/
def intToFloatCanOverflow (magnitudeBits : Nat) (fk : FKind) : Bool :=
  decide (magnitudeBits > emaxBits fk)

end Dy

/-- Sound interval + affine round-off envelope `[lo, hi]` with additive error `absErr` and
multiplicative relative error `relErr`, denoting:
`lo ≤ exact ≤ hi ∧ 0 ≤ absErr ∧ 0 ≤ relErr ∧ |impl - exact| ≤ absErr + relErr * |exact|`. -/
structure DyEst where
  lo : Dy
  hi : Dy
  absErr : Dy
  relErr : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyEst

/-- Upper bound on `|exact|` over the interval `[lo, hi]`. -/
def maxAbs (e : DyEst) : Dy := e.lo.abs.max e.hi.abs


/-- Sound worst-case total error bound `absErr + relErr * maxAbs` over `[lo, hi]`. -/
def totalErr (e : DyEst) : Dy := e.absErr.add (e.relErr.mul e.maxAbs)


/-- Sound upper bound on `|impl|` (`maxAbs + absErr + relErr * maxAbs`) used for IEEE RNE
overflow gating (`roundFmtChecked?`). -/
def implMaxAbs (e : DyEst) : Dy := e.maxAbs.add (e.absErr.add (e.relErr.mul e.maxAbs))


/-- Sound lower bound on the implemented value `impl` (`actualRange` lower endpoint `lo - totalErr`). -/
def implLo (e : DyEst) : Dy := e.lo.sub e.totalErr


/-- Sound upper bound on the implemented value `impl` (`actualRange` upper endpoint `hi + totalErr`). -/
def implHi (e : DyEst) : Dy := e.hi.add e.totalErr


/-- Exact dyadic constant (zero error). -/
def const (c : Dy) : DyEst :=
  { lo := c, hi := c, absErr := .zero, relErr := .zero }


/-- Exact input variable bounded in `[lo, hi]` (zero initial error). -/
def var (lo hi : Dy) : DyEst :=
  { lo, hi, absErr := .zero, relErr := .zero }


/-- Exact negation (preserves both absolute and relative error). -/
def neg (a : DyEst) : DyEst :=
  { lo := a.hi.neg, hi := a.lo.neg, absErr := a.absErr, relErr := a.relErr }


/-- Exact addition of two noisy envelopes. Preserves pure relative error when both operands share
the same sign (no cancellation); otherwise folds relative-error contributions into `absErr` using
`maxAbs`. -/
def add (a b : DyEst) : DyEst :=
  let lo := a.lo.add b.lo
  let hi := a.hi.add b.hi
  let sameSign :=
    (a.lo.nonnegB && b.lo.nonnegB) || (a.hi.leB .zero && b.hi.leB .zero)
  if sameSign then
    { lo, hi, absErr := a.absErr.add b.absErr, relErr := a.relErr.max b.relErr }
  else
    let absErr :=
      (a.absErr.add b.absErr).add
        ((a.relErr.mul a.maxAbs).add (b.relErr.mul b.maxAbs))
    { lo, hi, absErr, relErr := .zero }


/-- Exact subtraction (`a + (-b)`). -/
def sub (a b : DyEst) : DyEst := a.add b.neg


/-- Exact multiplication of two noisy envelopes. -/
def mul (a b : DyEst) : DyEst :=
  let p1 := a.lo.mul b.lo
  let p2 := a.lo.mul b.hi
  let p3 := a.hi.mul b.lo
  let p4 := a.hi.mul b.hi
  let lo := (p1.min p2).min (p3.min p4)
  let hi := (p1.max p2).max (p3.max p4)
  let relErr := (a.relErr.add b.relErr).add (a.relErr.mul b.relErr)
  let termA := (a.absErr.mul (Dy.one.add b.relErr)).mul b.maxAbs
  let termB := (b.absErr.mul (Dy.one.add a.relErr)).mul a.maxAbs
  let termAB := a.absErr.mul b.absErr
  let absErr := termA.add (termB.add termAB)
  { lo, hi, absErr, relErr }


/-- Unrounded fused multiply-add (`a * b + c`); follow with one `DyEst.round` for hardware FMA. -/
def fma (a b c : DyEst) : DyEst := (a.mul b).add c


/-- Propagate one floating-point rounding step satisfying `|impl' - impl| ≤ u * |impl| + eta`
(covering IEEE-754 `f16`/`bf16`/`f32`/`f64` and Apple Silicon FTZ with `eta = tau`). -/
def round (e : DyEst) (u eta : Dy) : DyEst :=
  let scale := Dy.one.add u
  { lo := e.lo
    hi := e.hi
    absErr := (scale.mul e.absErr).add eta
    relErr := (scale.mul e.relErr).add u }


/-- Convenience rounding combinator for pure IEEE-754 float format `fk` with optional FTZ (`ftz`). -/
def roundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.roundEta fk ftz)


/-- Apple Silicon rounding combinator using `Dy.appleRoundEta` (`.bfloat` always flushes via fp32,
`.half` never flushes, `.float`/`.double` follow `ftz`). -/
def appleRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)


/-- Overflow-checked Apple Silicon rounding combinator: returns `none` (fails closed) unless
`e.implMaxAbs < Dy.rneOverflow fk`, guaranteeing the rounded result cannot overflow to `±∞`. -/
def roundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then
    some (e.appleRoundFmt fk ftz)
  else
    none


/-- Apple Silicon FMA rounding combinator:
* For `.bfloat`, Apple GPUs execute `viaF32` double-rounding (round to `.float` with FTZ, then
  round to `.bfloat` with FTZ), so this composes `(e.roundFmt .float true).roundFmt .bfloat true`.
* For `.half`/`.float`/`.double`, performs a single `appleRoundFmt`. -/
def fmaRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  match fk with
  | .bfloat => (e.roundFmt .float true).roundFmt .bfloat true
  | _ => e.appleRoundFmt fk ftz


/-- Overflow-checked Apple Silicon FMA rounding combinator (checking both the intermediate `.float`
stage and the final `.bfloat` stage for `.bfloat` `viaF32`). -/
def fmaRoundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  match fk with
  | .bfloat =>
    if e.implMaxAbs.ltB (Dy.rneOverflow .float) then
      let e32 := e.roundFmt .float true
      if e32.implMaxAbs.ltB (Dy.rneOverflow .bfloat) then
        some (e32.roundFmt .bfloat true)
      else none
    else none
  | _ => e.roundFmtChecked? fk ftz


/-- True when `e`'s implemented value `impl` is guaranteed subnormal-free in format `fk`
(`impl ≥ τ`, `impl ≤ -τ`, or `impl = 0` over `[implLo, implHi]`), so FTZ input flushing is a no-op. -/
def subnormalFreeB (e : DyEst) (fk : FKind) : Bool :=
  (Dy.ftzTau fk).leB e.implLo ||
  e.implHi.leB (Dy.ftzTau fk).neg ||
  (e.implLo.nonnegB && e.implHi.leB .zero)


/-- Soundly model Apple Silicon FTZ input flushing on an operand of `mul`/`div`/`fma`:
when `ftz = true` and `fk` flushes inputs (`.float` or `.bfloat`, never `.half` or `.double`),
if `e` is not proved `subnormalFreeB`, add `Dy.ftzTau fk` to `absErr` to cover flushing subnormal
inputs to `±0`. -/
def flushInput (e : DyEst) (fk : FKind) (ftz : Bool) : DyEst :=
  if !ftz || fk == .half || fk == .double || e.subnormalFreeB fk then e
  else { e with absErr := e.absErr.add (Dy.ftzTau fk) }


/-- Rounding combinator for floating-point addition/subtraction:
under IEEE-754 without FTZ (`ftz = false`, and not `.bfloat` which always flushes via fp32 on
Apple GPUs; `.half` never flushes), addition/subtraction in the subnormal range is exact
(zero additive underflow margin `eta = 0`). Under FTZ or `.bfloat`, uses `Dy.appleRoundEta`. -/
def roundAddFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  let eta := if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz
  e.round (Dy.unitRoundoff fk) eta


/-- Overflow-checked addition/subtraction rounding combinator. -/
def roundAddFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then
    some (e.roundAddFmt fk ftz)
  else
    none


/-- Branch-selection combinator avoiding Daisy's unstable-test `IfExpr` bug:
* When `condStable = true`, both the implemented and exact programs are proved to take the same
  branch, so the hull takes pointwise `min`/`max` of intervals and error bounds.
* When `condStable = false` (unstable test: implemented and exact programs may diverge across
  branches), adds the full cross-branch discontinuity bound `max(iHi - eLo, eHi - iLo)` into
  `absErr` with `relErr = 0`. -/
def select (a b : DyEst) (condStable : Bool) : DyEst :=
  let eLo := a.lo.min b.lo
  let eHi := a.hi.max b.hi
  if condStable then
    { lo := eLo, hi := eHi, absErr := a.absErr.max b.absErr, relErr := a.relErr.max b.relErr }
  else
    let iLo := a.implLo.min b.implLo
    let iHi := a.implHi.max b.implHi
    let disc := (iHi.sub eLo).max (eHi.sub iLo)
    { lo := eLo, hi := eHi, absErr := disc, relErr := .zero }


/-- Guarded Sterbenz exact-subtraction test over `actualRange` (`[implLo, implHi]`):
requires no-FTZ (`fk = .half` or `ftz = false ∧ fk ≠ .bfloat`) AND both implemented operands
strictly on the same side of `0` with `y/2 ≤ x ≤ 2*y` (positive) or `2*y ≤ x ≤ y/2` (negative). -/
def sterbenzExactB (a b : DyEst) (fk : FKind) (ftz : Bool) : Bool :=
  let noFtz := fk == .half || (!ftz && fk != .bfloat)
  let two := Dy.ofInt 2
  let posCase :=
    a.implLo.nonnegB && b.implLo.nonnegB &&
    b.implHi.leB (two.mul a.implLo) && a.implHi.leB (two.mul b.implLo)
  let negCase :=
    a.implHi.leB .zero && b.implHi.leB .zero &&
    (two.mul a.implHi).leB b.implLo && (two.mul b.implHi).leB a.implLo
  noFtz && (posCase || negCase)


/-- Guarded floating-point subtraction: skips rounding error when `sterbenzExactB` certifies
exact Sterbenz cancellation over `actualRange` with no FTZ; otherwise applies `roundAddFmt`. -/
def subRoundFmt (a b : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  if sterbenzExactB a b fk ftz then a.sub b
  else (a.sub b).roundAddFmt fk ftz


/-- Soundly compress `absErr` and `relErr` mantissas by rounding up `shiftBits` bits. -/
def compressErr (e : DyEst) (shiftBits : Nat) : DyEst :=
  { e with
    absErr := e.absErr.shiftRightRoundUp shiftBits
    relErr := e.relErr.shiftRightRoundUp shiftBits }


/-- GCD-free check certifying that `e` implies `|impl - exact| ≤ atol + rtol * |exact|` for
every `(impl, exact)` satisfying `e.Holds impl exact`. -/
def withinTolB (e : DyEst) (atol rtol : Dy) : Bool :=
  (e.absErr.leB atol && e.relErr.leB rtol) ||
  (rtol.leB e.relErr && (e.absErr.add ((e.relErr.sub rtol).mul e.maxAbs)).leB atol) ||
  (rtol.nonnegB && (e.absErr.add (e.relErr.mul e.maxAbs)).leB atol)

end DyEst

/-- Explicit equivalence tier separating:
* `bitExact`: bit-for-bit IEEE-754 / `BitVec` equivalence (`Prove/Equiv.lean`),
* `boundedError atol rtol`: bounded numerical round-off equivalence (`|impl - exact| ≤ atol + rtol * |exact|`),
* `idealReal`: unrounded algebraic equivalence over `Q`/`R` (`Prove/IdealReal.lean`). -/
inductive BoundedEquivTier where
  | bitExact
  | boundedError (atol rtol : Rat)
  | idealReal
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Human-readable label explicitly stating the semantics and guarantees of each tier. -/
def BoundedEquivTier.label : BoundedEquivTier → String
  | .bitExact => "bit-exact"
  | .boundedError _ _ => "bounded-error (|impl - exact| <= atol + rtol * |exact|)"
  | .idealReal => "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"

end AIRLean.Prove
