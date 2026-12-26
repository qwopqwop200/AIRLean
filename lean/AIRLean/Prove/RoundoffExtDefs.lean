import AIRLean.Prove.RoundoffDefs

namespace AIRLean.Prove
open AIRLean.IR

namespace Dy

def half (d : Dy) : Dy := if d.m == 0 then zero else ⟨d.m, d.e - 1⟩

def invLo (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    ⟨(((2 : Nat) ^ k : Int)).ediv d.m, -d.e - (k : Int)⟩

def invHi (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    let num : Int := ((2 : Nat) ^ k : Int)
    let q := num.ediv d.m; let r := num.emod d.m
    ⟨if r == 0 then q else q + 1, -d.e - (k : Int)⟩

def sqrtLo (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let shift : Nat := if d.e % 2 != 0 then 2 * prec + 1 else 2 * prec
    ⟨(Nat.sqrt (d.m.natAbs * (2 : Nat) ^ shift) : Int), (d.e - (shift : Int)) / 2⟩

def sqrtHi (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let shift : Nat := if d.e % 2 != 0 then 2 * prec + 1 else 2 * prec
    let M : Nat := d.m.natAbs * (2 : Nat) ^ shift
    let s : Nat := Nat.sqrt M
    ⟨(if s * s == M then s else s + 1 : Int), (d.e - (shift : Int)) / 2⟩

end Dy

structure DyAffine where
  x0 : Dy
  noise : List (Nat × Dy)
  rem : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyAffine

def evalNoise : List (Nat × Dy) → (Nat → Rat) → Rat
  | [], _ => 0
  | (i, c) :: rest, ε => c.toRat * ε i + evalNoise rest ε

def noiseRad : List (Nat × Dy) → Dy
  | [] => Dy.zero
  | (_, c) :: rest => c.abs.add (noiseRad rest)

def addTerm (i : Nat) (c : Dy) : List (Nat × Dy) → List (Nat × Dy)
  | [] => if c.m == 0 then [] else [(i, c)]
  | (j, d) :: rest =>
    if i == j then let s := d.add c; if s.m == 0 then rest else (j, s) :: rest
    else (j, d) :: addTerm i c rest

def addNoise (xs ys : List (Nat × Dy)) : List (Nat × Dy) :=
  ys.foldl (fun acc p => addTerm p.1 p.2 acc) xs

def negNoise (xs : List (Nat × Dy)) : List (Nat × Dy) := xs.map fun (i, c) => (i, c.neg)

def scaleNoise (k : Dy) (xs : List (Nat × Dy)) : List (Nat × Dy) :=
  if k.m == 0 then [] else xs.foldr (fun (i, c) acc => addTerm i (k.mul c) acc) []

def const (c : Dy) : DyAffine := { x0 := c, noise := [], rem := Dy.zero }

def var (idx : Nat) (lo hi : Dy) : DyAffine :=
  let rad := (hi.sub lo).half
  { x0 := (lo.add hi).half, noise := if rad.m == 0 then [] else [(idx, rad)], rem := Dy.zero }

def neg (a : DyAffine) : DyAffine := { x0 := a.x0.neg, noise := negNoise a.noise, rem := a.rem }
def add (a b : DyAffine) : DyAffine := { x0 := a.x0.add b.x0, noise := addNoise a.noise b.noise, rem := a.rem.add b.rem }
def sub (a b : DyAffine) : DyAffine := a.add b.neg

def quadPairAux (i : Nat) (ca : Dy) : List (Nat × Dy) → Dy × Dy
  | [] => (Dy.zero, Dy.zero)
  | (j, cb) :: rest =>
    let (sh, rm) := quadPairAux i ca rest
    let p := ca.mul cb
    if i == j then let h := p.half; (h.add sh, h.abs.add rm) else (sh, p.abs.add rm)

def quadAccum : List (Nat × Dy) → List (Nat × Dy) → Dy × Dy
  | [], _ => (Dy.zero, Dy.zero)
  | (i, ca) :: rest, ys =>
    let (sh1, rm1) := quadPairAux i ca ys; let (sh2, rm2) := quadAccum rest ys
    (sh1.add sh2, rm1.add rm2)

def mul (a b : DyAffine) : DyAffine :=
  let (diagShift, quadRem) := quadAccum a.noise b.noise
  let magA := a.x0.abs.add (noiseRad a.noise); let magB := b.x0.abs.add (noiseRad b.noise)
  { x0 := (a.x0.mul b.x0).add diagShift,
    noise := addNoise (scaleNoise b.x0 a.noise) (scaleNoise a.x0 b.noise),
    rem := quadRem.add ((a.rem.mul magB).add ((b.rem.mul magA).add (a.rem.mul b.rem))) }

def toInterval (a : DyAffine) : Dy × Dy :=
  let r := (noiseRad a.noise).add a.rem; (a.x0.sub r, a.x0.add r)

end DyAffine

inductive RoundDir where
  | rne | rtz | rtp | rtn
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

def dirUnitRoundoff (mode : RoundDir) (fk : FKind) : Dy :=
  match mode with | .rne => unitRoundoff fk | .rtz | .rtp | .rtn => (ofInt 2).mul (unitRoundoff fk)

def dirRoundEta (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : Dy :=
  match mode with
  | .rne => appleRoundEta fk ftz
  | .rtz | .rtp | .rtn =>
    if (ftz && fk != .half) || fk == .bfloat then appleRoundEta fk ftz
    else (ofInt 2).mul (appleRoundEta fk ftz)

end Dy

namespace DyEst

def inv? (a : DyEst) (prec : Nat := 64) : Option DyEst :=
  if Dy.zero.ltB a.implLo && Dy.zero.ltB a.lo && a.lo.leB a.hi then
    let invLo := Dy.invLo a.hi prec; let invHi := Dy.invHi a.lo prec; let invMinImpl := Dy.invHi a.implLo prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul a.hi).leB Dy.one && Dy.one.leB (invHi.mul a.lo) && Dy.one.leB (invMinImpl.mul a.implLo) then
      some { lo := invLo, hi := invHi, absErr := a.relErr.mul invMinImpl, relErr := a.absErr.mul invMinImpl }
    else none
  else if a.implHi.ltB Dy.zero && a.hi.ltB Dy.zero && a.lo.leB a.hi then
    let posLo := a.hi.neg; let posHi := a.lo.neg; let posImplMin := a.implHi.neg
    let invLo := Dy.invLo posHi prec; let invHi := Dy.invHi posLo prec; let invMinImpl := Dy.invHi posImplMin prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul posHi).leB Dy.one && Dy.one.leB (invHi.mul posLo) && Dy.one.leB (invMinImpl.mul posImplMin) then
      some { lo := invHi.neg, hi := invLo.neg, absErr := a.relErr.mul invMinImpl, relErr := a.absErr.mul invMinImpl }
    else none
  else none

def div? (a b : DyEst) (prec : Nat := 64) : Option DyEst :=
  match b.inv? prec with | some bi => some (a.mul bi) | none => none

def sqrt? (a : DyEst) (prec : Nat := 32) : Option DyEst :=
  if a.implLo.nonnegB && a.lo.nonnegB && a.lo.leB a.hi then
    let sLo := Dy.sqrtLo a.lo prec; let sHi := Dy.sqrtHi a.hi prec
    if sLo.nonnegB && sHi.nonnegB && (sLo.mul sLo).leB a.lo && a.hi.leB (sHi.mul sHi) then
      if Dy.zero.ltB a.implLo then
        let iLo := Dy.sqrtLo a.implLo prec; let denom := iLo.add sLo
        if Dy.zero.ltB iLo && (iLo.mul iLo).leB a.implLo && Dy.zero.ltB denom then
          let invSum := Dy.invHi denom prec
          if invSum.nonnegB && Dy.one.leB (invSum.mul denom) then
            some { lo := sLo, hi := sHi, absErr := a.absErr.mul invSum, relErr := a.relErr.mul (Dy.one.min (sHi.mul invSum)) }
          else none
        else
          let errHi := Dy.sqrtHi a.totalErr prec
          if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero } else none
      else
        let errHi := Dy.sqrtHi a.totalErr prec
        if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero } else none
    else none
  else none

def approxUlp (e : DyEst) (k : Nat) (u eta : Dy) : DyEst :=
  e.round ((Dy.ofInt k).mul u) ((Dy.ofInt k).mul eta)

def approxUlpFmt (e : DyEst) (k : Nat) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.approxUlp k (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

def minExpList : List Dy → Int
  | [] => 0
  | d :: rest => min d.e (minExpList rest)

def sumDyCanonical (xs : List Dy) : Dy :=
  let e0 := minExpList xs
  ⟨xs.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0, e0⟩

def scalePow (u : Dy) : Nat → Dy
  | 0 => Dy.one
  | n + 1 => (Dy.one.add u).mul (scalePow u n)

def gammaDy (u : Dy) (n : Nat) : Dy := (scalePow u n).sub Dy.one

def etaFactor (u : Dy) : Nat → Dy
  | 0 => Dy.zero
  | n + 1 => Dy.one.add ((Dy.one.add u).mul (etaFactor u n))

def permInvariantSum (es : List DyEst) (u eta : Dy) : DyEst :=
  let n := es.length - 1
  let lo := sumDyCanonical (es.map (·.lo)); let hi := sumDyCanonical (es.map (·.hi))
  let sumErr := sumDyCanonical (es.map (·.totalErr)); let sumImpl := sumDyCanonical (es.map (·.implMaxAbs))
  { lo, hi, absErr := sumErr.add (((gammaDy u n).mul sumImpl).add (eta.mul (etaFactor u n))), relErr := Dy.zero }

inductive SumTree where
  | leaf (impl exact : Rat)
  | node (l r : SumTree) (implOut : Rat)
  deriving Repr, Inhabited

namespace SumTree
def leaves : SumTree → List (Rat × Rat) | .leaf impl exact => [(impl, exact)] | .node l r _ => l.leaves ++ r.leaves
def val : SumTree → Rat | .leaf impl _ => impl | .node _ _ out => out
def exactSum : SumTree → Rat | .leaf _ exact => exact | .node l r _ => l.exactSum + r.exactSum
def implSum : SumTree → Rat | .leaf impl _ => impl | .node l r _ => l.implSum + r.implSum
def implAbsSum : SumTree → Rat | .leaf impl _ => impl.abs | .node l r _ => l.implAbsSum + r.implAbsSum
def Rounded (u eta : Rat) : SumTree → Prop
  | .leaf _ _ => True
  | .node l r out => l.Rounded u eta ∧ r.Rounded u eta ∧ (out - (l.val + r.val)).abs ≤ u * (l.val + r.val).abs + eta
end SumTree

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

def minAbs (e : DyEst) : Dy :=
  if e.lo.nonnegB then e.lo else if e.hi.leB Dy.zero then e.hi.neg else Dy.zero

def tighten (e : DyEst) (preferRel : Bool := true) (prec : Nat := 64) : DyEst :=
  if preferRel then
    let m := e.minAbs
    if Dy.zero.ltB m && !(e.absErr.m == 0) then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then
        { e with absErr := Dy.zero, relErr := e.relErr.add (e.absErr.mul invM) }
      else e
    else e
  else { e with absErr := e.totalErr, relErr := Dy.zero }

def tightenDual (e : DyEst) (absCap relCap : Dy) (prec : Nat := 64) : Dy × Dy :=
  let abs1 := (e.totalErr.min absCap).min (relCap.mul e.maxAbs)
  let m := e.minAbs
  let rel1 :=
    if Dy.zero.ltB m then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then relCap.min (abs1.mul invM) else relCap
    else relCap
  (abs1, rel1)

def roundDir (e : DyEst) (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.dirUnitRoundoff mode fk) (Dy.dirRoundEta mode fk ftz)

end DyEst

def checkDichotomyChain (prevHi hi : Dy) (pred : Dy → Dy → Bool) : List (Dy × Dy) → Bool
  | [] => hi.leB prevHi
  | (a, b) :: rest => a.leB prevHi && a.leB b && pred a b && checkDichotomyChain b hi pred rest

def checkDichotomyB (lo hi : Dy) (splits : List (Dy × Dy)) (pred : Dy → Dy → Bool) : Bool :=
  match splits with
  | [] => false
  | (a, b) :: rest => a.leB lo && a.leB b && pred a b && checkDichotomyChain b hi pred rest

end AIRLean.Prove
