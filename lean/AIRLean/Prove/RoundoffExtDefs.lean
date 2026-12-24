import AIRLean.Prove.RoundoffDefs

namespace AIRLean.Prove
open AIRLean.IR
namespace Dy

/-- Exact division by 2 (`m * 2^(e - 1)`), O(1), zero GCD. -/
def half (d : Dy) : Dy :=
  if d.m == 0 then zero else ⟨d.m, d.e - 1⟩


/-- GCD-free outward lower-bound reciprocal `invLo d prec ≤ 1 / d` for `d > 0` (`d.m > 0`). -/
def invLo (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    let num : Int := ((2 : Nat) ^ k : Int)
    ⟨num.ediv d.m, -d.e - (k : Int)⟩


/-- GCD-free outward upper-bound reciprocal `1 / d ≤ invHi d prec` for `d > 0` (`d.m > 0`). -/
def invHi (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    let num : Int := ((2 : Nat) ^ k : Int)
    let q := num.ediv d.m
    let r := num.emod d.m
    ⟨if r == 0 then q else q + 1, -d.e - (k : Int)⟩


/-- GCD-free outward lower-bound square root `sqrtLo d prec ≤ √d` for `d ≥ 0`. -/
def sqrtLo (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let odd := d.e % 2 != 0
    let shift : Nat := if odd then 2 * prec + 1 else 2 * prec
    let f : Int := (d.e - (shift : Int)) / 2
    let M : Nat := d.m.natAbs * (2 : Nat) ^ shift
    ⟨(Nat.sqrt M : Int), f⟩


/-- GCD-free outward upper-bound square root `√d ≤ sqrtHi d prec` for `d ≥ 0`. -/
def sqrtHi (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let odd := d.e % 2 != 0
    let shift : Nat := if odd then 2 * prec + 1 else 2 * prec
    let f : Int := (d.e - (shift : Int)) / 2
    let M : Nat := d.m.natAbs * (2 : Nat) ^ shift
    let s : Nat := Nat.sqrt M
    ⟨(if s * s == M then s else s + 1 : Int), f⟩

end Dy

/-- Correlated noise-symbol affine form representing
`∃ ε : Nat → Rat, (∀ i, |ε i| ≤ 1) ∧ |v - (x0 + Σ_{(i, c) ∈ noise} c * ε i)| ≤ rem`
with `0 ≤ rem`. -/
structure DyAffine where
  x0 : Dy
  noise : List (Nat × Dy)
  rem : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyAffine

/-- Linear evaluation of the noise terms `Σ_{(i, c) ∈ noise} c * ε i`. -/
def evalNoise : List (Nat × Dy) → (Nat → Rat) → Rat
  | [], _ => 0
  | (i, c) :: rest, ε => c.toRat * ε i + evalNoise rest ε


/-- Sum of absolute values of noise coefficients `Σ |c_i|`. -/
def noiseRad : List (Nat × Dy) → Dy
  | [] => Dy.zero
  | (_, c) :: rest => c.abs.add (noiseRad rest)


/-- Add one noise term `(i, c)` into an association list, coalescing and cancelling matching
indices (`c + (-c) = 0` drops the term completely). -/
def addTerm (i : Nat) (c : Dy) : List (Nat × Dy) → List (Nat × Dy)
  | [] => if c.m == 0 then [] else [(i, c)]
  | (j, d) :: rest =>
    if i == j then
      let s := d.add c
      if s.m == 0 then rest else (j, s) :: rest
    else
      (j, d) :: addTerm i c rest


/-- Combine two noise lists by coalescing matching indices. -/
def addNoise (xs ys : List (Nat × Dy)) : List (Nat × Dy) :=
  ys.foldl (fun acc p => addTerm p.1 p.2 acc) xs


/-- Negate all noise coefficients. -/
def negNoise (xs : List (Nat × Dy)) : List (Nat × Dy) :=
  xs.map fun (i, c) => (i, c.neg)


/-- Scale all noise coefficients by a constant `k`. -/
def scaleNoise (k : Dy) (xs : List (Nat × Dy)) : List (Nat × Dy) :=
  if k.m == 0 then []
  else xs.foldr (fun (i, c) acc => addTerm i (k.mul c) acc) []


/-- Exact dyadic constant affine form. -/
def const (c : Dy) : DyAffine :=
  { x0 := c, noise := [], rem := Dy.zero }


/-- Input variable on `[lo, hi]` with fresh noise symbol `idx`:
midpoint `x0 = (lo + hi)/2`, linear radius `r = (hi - lo)/2`, zero remainder. -/
def var (idx : Nat) (lo hi : Dy) : DyAffine :=
  let mid := (lo.add hi).half
  let rad := (hi.sub lo).half
  { x0 := mid
    noise := if rad.m == 0 then [] else [(idx, rad)]
    rem := Dy.zero }


/-- Exact negation of an affine form (preserves correlation across noise symbols). -/
def neg (a : DyAffine) : DyAffine :=
  { x0 := a.x0.neg, noise := negNoise a.noise, rem := a.rem }


/-- Exact correlated addition of two affine forms. -/
def add (a b : DyAffine) : DyAffine :=
  { x0 := a.x0.add b.x0
    noise := addNoise a.noise b.noise
    rem := a.rem.add b.rem }


/-- Exact correlated subtraction (`a + (-b)`): matching noise indices cancel identically! -/
def sub (a b : DyAffine) : DyAffine :=
  a.add b.neg


/-- Inner quadratic accumulator for one term `(i, ca)` against `ys`:
returns `(diagShift, quadRem)` where diagonal pairs (`i == j`) apply Daisy's O(1) midpoint shift
`(ca * cb).half` (since `ε_i^2 ∈ [0, 1] ⇒ |ε_i^2 - 1/2| ≤ 1/2`) and off-diagonal pairs (`i ≠ j`)
contribute `|(ca * cb)|` to `quadRem`. -/
def quadPairAux (i : Nat) (ca : Dy) : List (Nat × Dy) → Dy × Dy
  | [] => (Dy.zero, Dy.zero)
  | (j, cb) :: rest =>
    let (sh, rm) := quadPairAux i ca rest
    let p := ca.mul cb
    if i == j then
      let h := p.half
      (h.add sh, h.abs.add rm)
    else
      (sh, p.abs.add rm)


/-- Quadratic accumulator for `xs × ys` returning `(diagShift, quadRem)`. -/
def quadAccum : List (Nat × Dy) → List (Nat × Dy) → Dy × Dy
  | [], _ => (Dy.zero, Dy.zero)
  | (i, ca) :: rest, ys =>
    let (sh1, rm1) := quadPairAux i ca ys
    let (sh2, rm2) := quadAccum rest ys
    (sh1.add sh2, rm1.add rm2)


/-- Correlated affine multiplication with Daisy's O(1) diagonal quadratic midpoint shift
(`ε_i^2 ∈ [0, 1]` shifted by `⟨m, e - 1⟩`). -/
def mul (a b : DyAffine) : DyAffine :=
  let (diagShift, quadRem) := quadAccum a.noise b.noise
  let x0' := (a.x0.mul b.x0).add diagShift
  let linA := scaleNoise b.x0 a.noise
  let linB := scaleNoise a.x0 b.noise
  let noise' := addNoise linA linB
  let magA := a.x0.abs.add (noiseRad a.noise)
  let magB := b.x0.abs.add (noiseRad b.noise)
  let rem' := quadRem.add ((a.rem.mul magB).add ((b.rem.mul magA).add (a.rem.mul b.rem)))
  { x0 := x0', noise := noise', rem := rem' }


/-- Convert an affine form to a sound interval enclosure `(lo, hi)`. -/
def toInterval (a : DyAffine) : Dy × Dy :=
  let r := (noiseRad a.noise).add a.rem
  (a.x0.sub r, a.x0.add r)

end DyAffine

/-- IEEE-754 rounding direction modes. -/
inductive RoundDir where
  | rne
  | rtz
  | rtp
  | rtn
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

/-- Unit roundoff for directed rounding modes (`u` for `rne`, `2 * u` for `rtz`/`rtp`/`rtn`). -/
def dirUnitRoundoff (mode : RoundDir) (fk : FKind) : Dy :=
  match mode with
  | .rne => unitRoundoff fk
  | .rtz | .rtp | .rtn => (ofInt 2).mul (unitRoundoff fk)


/-- Additive underflow/FTZ margin for directed rounding modes:
* `rne`: `appleRoundEta fk ftz`
* directed (`rtz`/`rtp`/`rtn`): `appleRoundEta fk ftz` under FTZ / `.bfloat`, `2 * appleRoundEta`
  under IEEE subnormals (where 1 full subnormal ULP is `2 * subnormalEta`). -/
def dirRoundEta (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : Dy :=
  match mode with
  | .rne => appleRoundEta fk ftz
  | .rtz | .rtp | .rtn =>
    if (ftz && fk != .half) || fk == .bfloat then appleRoundEta fk ftz
    else (ofInt 2).mul (appleRoundEta fk ftz)

end Dy
namespace DyEst

/-- Outward-rounded GCD-free dyadic reciprocal `1 / a`: returns `none` unless `0 ∉ [implLo, implHi]`
and every outward-rounded dyadic reciprocal bound is verified by dyadic multiplication. -/
def inv? (a : DyEst) (prec : Nat := 64) : Option DyEst :=
  if Dy.zero.ltB a.implLo && Dy.zero.ltB a.lo && a.lo.leB a.hi then
    let invLo := Dy.invLo a.hi prec
    let invHi := Dy.invHi a.lo prec
    let invMinImpl := Dy.invHi a.implLo prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul a.hi).leB Dy.one &&
       Dy.one.leB (invHi.mul a.lo) &&
       Dy.one.leB (invMinImpl.mul a.implLo) then
      some { lo := invLo
             hi := invHi
             absErr := a.relErr.mul invMinImpl
             relErr := a.absErr.mul invMinImpl }
    else none
  else if a.implHi.ltB Dy.zero && a.hi.ltB Dy.zero && a.lo.leB a.hi then
    let posLo := a.hi.neg
    let posHi := a.lo.neg
    let posImplMin := a.implHi.neg
    let invLo := Dy.invLo posHi prec
    let invHi := Dy.invHi posLo prec
    let invMinImpl := Dy.invHi posImplMin prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul posHi).leB Dy.one &&
       Dy.one.leB (invHi.mul posLo) &&
       Dy.one.leB (invMinImpl.mul posImplMin) then
      some { lo := invHi.neg
             hi := invLo.neg
             absErr := a.relErr.mul invMinImpl
             relErr := a.absErr.mul invMinImpl }
    else none
  else none


/-- Outward-rounded GCD-free division `a / b = a * inv?(b)`. -/
def div? (a b : DyEst) (prec : Nat := 64) : Option DyEst :=
  match b.inv? prec with
  | some bi => some (a.mul bi)
  | none => none


/-- Guarded square-root combinator (`implLo ≥ 0`) with a verified dyadic square-root enclosure
witness:
* When `0 < implLo`: uses the tight Lipschitz/conjugate derivative bound
  `|√impl - √exact| = |impl - exact| / (√impl + √exact)`, halving `relErr` on narrow intervals.
* When `implLo = 0` (`0 ≤ implLo`): falls back to the sound Hölder-1/2 bound
  `|√impl - √exact| ≤ √(totalErr)` verified via `totalErr ≤ errHi^2`. -/
def sqrt? (a : DyEst) (prec : Nat := 32) : Option DyEst :=
  if a.implLo.nonnegB && a.lo.nonnegB && a.lo.leB a.hi then
    let sLo := Dy.sqrtLo a.lo prec
    let sHi := Dy.sqrtHi a.hi prec
    if sLo.nonnegB && sHi.nonnegB &&
       (sLo.mul sLo).leB a.lo && a.hi.leB (sHi.mul sHi) then
      if Dy.zero.ltB a.implLo then
        let iLo := Dy.sqrtLo a.implLo prec
        let denom := iLo.add sLo
        if Dy.zero.ltB iLo && (iLo.mul iLo).leB a.implLo && Dy.zero.ltB denom then
          let invSum := Dy.invHi denom prec
          if invSum.nonnegB && Dy.one.leB (invSum.mul denom) then
            let rScale := Dy.one.min (sHi.mul invSum)
            some { lo := sLo
                   hi := sHi
                   absErr := a.absErr.mul invSum
                   relErr := a.relErr.mul rScale }
          else none
        else
          -- Fallback to Hölder-1/2 bound if `iLo = 0` due to very low `prec`
          let errHi := Dy.sqrtHi a.totalErr prec
          if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then
            some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero }
          else none
      else
        let errHi := Dy.sqrtHi a.totalErr prec
        if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then
          some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero }
        else none
    else none
  else none


/-- `k`-ULP approximate operation bound (`u_k = k * u`, `eta_k = k * eta`), modelling Metal
fast-math intrinsics (`fast_sqrt`, `fast_rsqrt`, `exp2`, `sin`, `cos`, etc.). -/
def approxUlp (e : DyEst) (k : Nat) (u eta : Dy) : DyEst :=
  e.round ((Dy.ofInt k).mul u) ((Dy.ofInt k).mul eta)


/-- Format-specialized `k`-ULP approximate operation bound. -/
def approxUlpFmt (e : DyEst) (k : Nat) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.approxUlp k (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)


/-- Minimum exponent of a list of dyadics (invariant under `List.Perm`). -/
def minExpList : List Dy → Int
  | [] => 0
  | d :: rest => min d.e (minExpList rest)


/-- Exact canonical dyadic sum of a list of dyadics aligned at `minExpList xs`:
syntactically invariant under ANY `List.Perm` reordering! -/
def sumDyCanonical (xs : List Dy) : Dy :=
  let e0 := minExpList xs
  let m := xs.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0
  ⟨m, e0⟩


/-- `(1 + u)^n` in GCD-free dyadic arithmetic. -/
def scalePow (u : Dy) : Nat → Dy
  | 0 => Dy.one
  | n + 1 => (Dy.one.add u).mul (scalePow u n)


/-- Higham's `γ_n = (1 + u)^n - 1` in GCD-free dyadic arithmetic. -/
def gammaDy (u : Dy) (n : Nat) : Dy :=
  (scalePow u n).sub Dy.one


/-- Cumulative additive underflow factor `Σ_{j=0}^{n-1} (1 + u)^j` for `n` additions. -/
def etaFactor (u : Dy) : Nat → Dy
  | 0 => Dy.zero
  | n + 1 => Dy.one.add ((Dy.one.add u).mul (etaFactor u n))


/-- `m`-way unordered sum envelope syntactically invariant under `List.Perm` reorderings and
sound for EVERY permutation and EVERY binary reduction tree parenthesization (TensorLean §4.4). -/
def permInvariantSum (es : List DyEst) (u eta : Dy) : DyEst :=
  let n := es.length - 1
  let lo := sumDyCanonical (es.map (·.lo))
  let hi := sumDyCanonical (es.map (·.hi))
  let sumErr := sumDyCanonical (es.map (·.totalErr))
  let sumImpl := sumDyCanonical (es.map (·.implMaxAbs))
  let absErr := sumErr.add (((gammaDy u n).mul sumImpl).add (eta.mul (etaFactor u n)))
  { lo, hi, absErr, relErr := Dy.zero }


/-- Arbitrary binary reduction tree over `(impl, exact)` leaves. -/
inductive SumTree where
  | leaf (impl exact : Rat)
  | node (l r : SumTree) (implOut : Rat)
  deriving Repr, Inhabited

namespace SumTree

/-- Leaves of the reduction tree in left-to-right order. -/
def leaves : SumTree → List (Rat × Rat)
  | .leaf impl exact => [(impl, exact)]
  | .node l r _ => l.leaves ++ r.leaves


/-- Implemented output value at the root of the reduction tree. -/
def val : SumTree → Rat
  | .leaf impl _ => impl
  | .node _ _ out => out


/-- Exact mathematical sum of all leaves. -/
def exactSum : SumTree → Rat
  | .leaf _ exact => exact
  | .node l r _ => l.exactSum + r.exactSum


/-- Unrounded sum of implemented leaf values. -/
def implSum : SumTree → Rat
  | .leaf impl _ => impl
  | .node l r _ => l.implSum + r.implSum


/-- Sum of magnitudes of implemented leaf values (`Σ |impl_i|`). -/
def implAbsSum : SumTree → Rat
  | .leaf impl _ => impl.abs
  | .node l r _ => l.implAbsSum + r.implAbsSum


/-- Every internal addition node satisfies the rounding error model `|out - (l + r)| ≤ u*|l+r| + eta`. -/
def Rounded (u eta : Rat) : SumTree → Prop
  | .leaf _ _ => True
  | .node l r out =>
    l.Rounded u eta ∧ r.Rounded u eta ∧
    (out - (l.val + r.val)).abs ≤ u * (l.val + r.val).abs + eta

end SumTree

/-- Pointwise relation between two equal-length lists (pure Lean 4 core). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)


/-- Lower bound on `|exact|` over `[e.lo, e.hi]` (positive when `0 ∉ [lo, hi]`, else `0`). -/
def minAbs (e : DyEst) : Dy :=
  if e.lo.nonnegB then e.lo
  else if e.hi.leB Dy.zero then e.hi.neg
  else Dy.zero


/-- Bidirectional `absErr ↔ relErr` conversion/narrowing (Frama-C Numerors):
* When `preferRel = true` and `minAbs > 0`, folds `absErr` into `relErr` using a verified
  outward upper bound on `1 / minAbs` (`absErr → 0`, `relErr' = relErr + absErr / minAbs`),
  preserving pure relative-error propagation through subsequent multiplications.
* When `preferRel = false`, folds `relErr` into `absErr` using `maxAbs`
  (`absErr' = absErr + relErr * maxAbs`, `relErr → 0`). -/
def tighten (e : DyEst) (preferRel : Bool := true) (prec : Nat := 64) : DyEst :=
  if preferRel then
    let m := e.minAbs
    if Dy.zero.ltB m && !(e.absErr.m == 0) then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then
        { e with absErr := Dy.zero, relErr := e.relErr.add (e.absErr.mul invM) }
      else e
    else e
  else
    { e with absErr := e.totalErr, relErr := Dy.zero }


/-- Frama-C Numerors dual `(absCap, relCap)` bidirectional narrowing step: given valid bounds
`|impl - exact| ≤ absCap` and `|impl - exact| ≤ relCap * |exact|` on `e`, returns the narrowed
pair `(min(absCap, relCap * maxAbs), min(relCap, absCap / minAbs))`. -/
def tightenDual (e : DyEst) (absCap relCap : Dy) (prec : Nat := 64) : Dy × Dy :=
  let abs1 := (e.totalErr.min absCap).min (relCap.mul e.maxAbs)
  let m := e.minAbs
  let rel1 :=
    if Dy.zero.ltB m then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then
        relCap.min (abs1.mul invM)
      else relCap
    else relCap
  (abs1, rel1)


/-- Rounding combinator supporting IEEE-754 directed rounding modes (`rne`, `rtz`, `rtp`, `rtn`). -/
def roundDir (e : DyEst) (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.dirUnitRoundoff mode fk) (Dy.dirRoundEta mode fk ftz)

end DyEst

/-- Check that a suffix `splits` covers `[prevHi, hi]` continuously (`a_{i+1} ≤ prevHi`,
`a_i ≤ b_i`, `pred a_i b_i = true`, and final `b_last ≥ hi`). -/
def checkDichotomyChain (prevHi hi : Dy) (pred : Dy → Dy → Bool) : List (Dy × Dy) → Bool
  | [] => hi.leB prevHi
  | (a, b) :: rest =>
    a.leB prevHi && a.leB b && pred a b && checkDichotomyChain b hi pred rest


/-- Gappa-style certified interval dichotomy cover checker:
verifies that `splits` is non-empty, starts at `≤ lo`, ends at `≥ hi`, consecutive intervals
overlap or touch (`a_{i+1} ≤ b_i`), every sub-box is non-empty (`a_i ≤ b_i`), and every sub-box
satisfies `pred a_i b_i = true`. -/
def checkDichotomyB (lo hi : Dy) (splits : List (Dy × Dy)) (pred : Dy → Dy → Bool) : Bool :=
  match splits with
  | [] => false
  | (a, b) :: rest =>
    a.leB lo && a.leB b && pred a b && checkDichotomyChain b hi pred rest

end AIRLean.Prove
