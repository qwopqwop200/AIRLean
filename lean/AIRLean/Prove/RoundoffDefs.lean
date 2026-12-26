import AIRLean.IR.Syntax

namespace AIRLean.Prove
open AIRLean.IR

/-- Exact GCD-free dyadic rational representing `m * 2^e`. -/
structure Dy where
  m : Int
  e : Int
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

def toRat (d : Dy) : Rat := (d.m : Rat) * (2 : Rat) ^ d.e
def zero : Dy := ⟨0, 0⟩
def one : Dy := ⟨1, 0⟩
def pow2 (k : Int) : Dy := ⟨1, k⟩
def ofInt (n : Int) : Dy := ⟨n, 0⟩
def neg (d : Dy) : Dy := ⟨-d.m, d.e⟩
def abs (d : Dy) : Dy := ⟨(d.m.natAbs : Int), d.e⟩

def mul (a b : Dy) : Dy :=
  if a.m == 0 || b.m == 0 then zero else ⟨a.m * b.m, a.e + b.e⟩

def add (a b : Dy) : Dy :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then ⟨a.m + b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int), a.e⟩
  else ⟨a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) + b.m, b.e⟩

def sub (a b : Dy) : Dy := a.add b.neg

def leB (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 ≤ b.m)
  else if b.m == 0 then decide (a.m ≤ 0)
  else if a.e ≤ b.e then decide (a.m ≤ b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) ≤ b.m)

def ltB (a b : Dy) : Bool := !(b.leB a)
def nonnegB (a : Dy) : Bool := decide (0 ≤ a.m)
def max (a b : Dy) : Dy := if a.leB b then b else a
def min (a b : Dy) : Dy := if a.leB b then a else b

def shiftRightRoundUp (d : Dy) (k : Nat) : Dy :=
  if k == 0 || d.m == 0 then d
  else
    let s : Int := ((2 : Nat) ^ k : Int)
    let q := d.m.ediv s; let r := d.m.emod s
    ⟨if r == 0 then q else q + 1, d.e + (k : Int)⟩

def unitRoundoff : FKind → Dy
  | .half => pow2 (-11) | .bfloat => pow2 (-8) | .float => pow2 (-24) | .double => pow2 (-53)

def subnormalEta : FKind → Dy
  | .half => pow2 (-25) | .bfloat => pow2 (-134) | .float => pow2 (-150) | .double => pow2 (-1075)

def ftzTau : FKind → Dy
  | .half => pow2 (-14) | .bfloat => pow2 (-126) | .float => pow2 (-126) | .double => pow2 (-1022)

def roundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  if ftz then ftzTau fk else subnormalEta fk

def appleRoundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  match fk with
  | .bfloat => ftzTau .bfloat | .half => subnormalEta .half
  | .float => roundEta .float ftz | .double => roundEta .double ftz

def maxFinite : FKind → Dy
  | .half => ⟨2047, 5⟩ | .bfloat => ⟨255, 120⟩ | .float => ⟨16777215, 104⟩ | .double => ⟨9007199254740991, 971⟩

def rneOverflow : FKind → Dy
  | .half => ⟨4095, 4⟩ | .bfloat => ⟨511, 119⟩ | .float => ⟨33554431, 103⟩ | .double => ⟨18014398509481983, 970⟩

def emaxBits : FKind → Nat
  | .half => 15 | .bfloat => 127 | .float => 127 | .double => 1023

def intToFloatCanOverflow (magnitudeBits : Nat) (fk : FKind) : Bool :=
  decide (magnitudeBits > emaxBits fk)

end Dy

/-- Sound interval + affine round-off envelope `[lo, hi]` with additive `absErr` and relative `relErr`. -/
structure DyEst where
  lo : Dy
  hi : Dy
  absErr : Dy
  relErr : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyEst

def maxAbs (e : DyEst) : Dy := e.lo.abs.max e.hi.abs
def totalErr (e : DyEst) : Dy := e.absErr.add (e.relErr.mul e.maxAbs)
def implMaxAbs (e : DyEst) : Dy := e.maxAbs.add (e.absErr.add (e.relErr.mul e.maxAbs))
def implLo (e : DyEst) : Dy := e.lo.sub e.totalErr
def implHi (e : DyEst) : Dy := e.hi.add e.totalErr
def const (c : Dy) : DyEst := { lo := c, hi := c, absErr := .zero, relErr := .zero }
def var (lo hi : Dy) : DyEst := { lo, hi, absErr := .zero, relErr := .zero }
def neg (a : DyEst) : DyEst := { lo := a.hi.neg, hi := a.lo.neg, absErr := a.absErr, relErr := a.relErr }

def add (a b : DyEst) : DyEst :=
  let lo := a.lo.add b.lo; let hi := a.hi.add b.hi
  let sameSign := (a.lo.nonnegB && b.lo.nonnegB) || (a.hi.leB .zero && b.hi.leB .zero)
  if sameSign then { lo, hi, absErr := a.absErr.add b.absErr, relErr := a.relErr.max b.relErr }
  else
    let absErr := (a.absErr.add b.absErr).add ((a.relErr.mul a.maxAbs).add (b.relErr.mul b.maxAbs))
    { lo, hi, absErr, relErr := .zero }

def sub (a b : DyEst) : DyEst := a.add b.neg

def mul (a b : DyEst) : DyEst :=
  let p1 := a.lo.mul b.lo; let p2 := a.lo.mul b.hi; let p3 := a.hi.mul b.lo; let p4 := a.hi.mul b.hi
  let lo := (p1.min p2).min (p3.min p4); let hi := (p1.max p2).max (p3.max p4)
  let relErr := (a.relErr.add b.relErr).add (a.relErr.mul b.relErr)
  let termA := (a.absErr.mul (Dy.one.add b.relErr)).mul b.maxAbs
  let termB := (b.absErr.mul (Dy.one.add a.relErr)).mul a.maxAbs
  { lo, hi, absErr := termA.add (termB.add (a.absErr.mul b.absErr)), relErr }

def fma (a b c : DyEst) : DyEst := (a.mul b).add c

def round (e : DyEst) (u eta : Dy) : DyEst :=
  let scale := Dy.one.add u
  { lo := e.lo, hi := e.hi, absErr := (scale.mul e.absErr).add eta, relErr := (scale.mul e.relErr).add u }

def roundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.roundEta fk ftz)

def appleRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

def roundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then some (e.appleRoundFmt fk ftz) else none

def fmaRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  match fk with | .bfloat => (e.roundFmt .float true).roundFmt .bfloat true | _ => e.appleRoundFmt fk ftz

def fmaRoundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  match fk with
  | .bfloat =>
    if e.implMaxAbs.ltB (Dy.rneOverflow .float) then
      let e32 := e.roundFmt .float true
      if e32.implMaxAbs.ltB (Dy.rneOverflow .bfloat) then some (e32.roundFmt .bfloat true) else none
    else none
  | _ => e.roundFmtChecked? fk ftz

def subnormalFreeB (e : DyEst) (fk : FKind) : Bool :=
  (Dy.ftzTau fk).leB e.implLo || e.implHi.leB (Dy.ftzTau fk).neg || (e.implLo.nonnegB && e.implHi.leB .zero)

def flushInput (e : DyEst) (fk : FKind) (ftz : Bool) : DyEst :=
  if !ftz || fk == .half || fk == .double || e.subnormalFreeB fk then e
  else { e with absErr := e.absErr.add (Dy.ftzTau fk) }

def roundAddFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  let eta := if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz
  e.round (Dy.unitRoundoff fk) eta

def roundAddFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then some (e.roundAddFmt fk ftz) else none

def select (a b : DyEst) (condStable : Bool) : DyEst :=
  let eLo := a.lo.min b.lo; let eHi := a.hi.max b.hi
  if condStable then { lo := eLo, hi := eHi, absErr := a.absErr.max b.absErr, relErr := a.relErr.max b.relErr }
  else
    let iLo := a.implLo.min b.implLo; let iHi := a.implHi.max b.implHi
    { lo := eLo, hi := eHi, absErr := (iHi.sub eLo).max (eHi.sub iLo), relErr := .zero }

def sterbenzExactB (a b : DyEst) (fk : FKind) (ftz : Bool) : Bool :=
  let noFtz := fk == .half || (!ftz && fk != .bfloat)
  let two := Dy.ofInt 2
  let posCase := a.implLo.nonnegB && b.implLo.nonnegB &&
    b.implHi.leB (two.mul a.implLo) && a.implHi.leB (two.mul b.implLo)
  let negCase := a.implHi.leB .zero && b.implHi.leB .zero &&
    (two.mul a.implHi).leB b.implLo && (two.mul b.implHi).leB a.implLo
  noFtz && (posCase || negCase)

def subRoundFmt (a b : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  if sterbenzExactB a b fk ftz then a.sub b else (a.sub b).roundAddFmt fk ftz

def compressErr (e : DyEst) (shiftBits : Nat) : DyEst :=
  { e with absErr := e.absErr.shiftRightRoundUp shiftBits, relErr := e.relErr.shiftRightRoundUp shiftBits }

def withinTolB (e : DyEst) (atol rtol : Dy) : Bool :=
  (e.absErr.leB atol && e.relErr.leB rtol) ||
  (rtol.leB e.relErr && (e.absErr.add ((e.relErr.sub rtol).mul e.maxAbs)).leB atol) ||
  (rtol.nonnegB && (e.absErr.add (e.relErr.mul e.maxAbs)).leB atol)

end DyEst

inductive BoundedEquivTier where
  | bitExact | boundedError (atol rtol : Rat) | idealReal
  deriving BEq, DecidableEq, Repr, Inhabited

def BoundedEquivTier.label : BoundedEquivTier → String
  | .bitExact => "bit-exact"
  | .boundedError _ _ => "bounded-error (|impl - exact| <= atol + rtol * |exact|)"
  | .idealReal => "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"

end AIRLean.Prove
