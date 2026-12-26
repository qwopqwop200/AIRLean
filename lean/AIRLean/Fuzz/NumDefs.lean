import AIRLean.Bounds.ErrorBoundsDefs

/-!
# Runtime exact-number definitions for the fuzz check (`Fuzz/NumDefs.lean`)

Executable definitions (`FV`, `pow2`, `decode`, `dn`, `up`, `Iv`, `term`, `psum`, `expRun`,
`expEncl`, `sqrtCheck`, `sqrtEncl`) decoupled from the series/enclosure soundness proofs in
`AIRLean.Fuzz.Num`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Floats -/

/-- A float value: a finite number (`-0` is `0`), NaN or an infinity. -/
inductive FV where
  | num (q : Rat)
  | nan
  | inf (neg : Bool)
  deriving Inhabited

/-- `2 ^ e` for an integer `e`. -/
def pow2 (e : Int) : Rat :=
  if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-e).toNat)

/-- The value of a binary64 bit pattern. -/
def decode (b : UInt64) : FV :=
  let e := ((b >>> 52) &&& 0x7ff).toNat
  let m := (b &&& 0xfffffffffffff).toNat
  let neg := b >>> 63 == 1
  if e == 0x7ff then (if m == 0 then .inf neg else .nan)
  else
    let v : Rat := if e == 0 then (m : Rat) * pow2 (-1074) else ((m + 2 ^ 52 : Nat) : Rat) * pow2 ((e : Int) - 1075)
    .num (if neg then -v else v)

/-! ## Rounding to a grid -/

/-- `q` rounded down to a multiple of `2^-p`. -/
def dn (p : Nat) (q : Rat) : Rat := (q.toDyadic p).toRat

/-- `q` rounded up to a multiple of `2^-p`. -/
def up (p : Nat) (q : Rat) : Rat := -dn p (-q)

/-- A closed interval `[lo, hi]`. -/
structure Iv where
  lo : Rat
  hi : Rat
  deriving Inhabited

/-- `q ∈ I`. -/
def Iv.Mem (I : Iv) (q : Rat) : Prop := I.lo ≤ q ∧ q ≤ I.hi

/-- The interval of the exact `q`. -/
def Iv.pt (q : Rat) : Iv := ⟨q, q⟩

/-- An upper bound of `|q|` over the interval. -/
def Iv.mag (I : Iv) : Rat := max (ab I.lo) (ab I.hi)

/-! ## The exponential series -/

/-- The Taylor terms of `exp` at `x`: `x^k / k!`. -/
def term (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => term x k * (x / (k + 1))

/-- The partial sums `Σ_{j ≤ k} x^j / j!`. -/
def psum (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => psum x k + term x (k + 1)

/-! ## Interval evaluation of the series -/

/-- `[lo, hi] * c` for a constant `c`, rounded outward to the `2^-p` grid. -/
def Iv.scale (p : Nat) (I : Iv) (c : Rat) : Iv :=
  let a := I.lo * c
  let b := I.hi * c
  ⟨dn p (min a b), up p (max a b)⟩

/-- `I + J`, rounded outward. -/
def Iv.add (p : Nat) (I J : Iv) : Iv := ⟨dn p (I.lo + J.lo), up p (I.hi + J.hi)⟩

/-- Walk the series from `k` (enclosures `t ∋ term x k`, `s ∋ psum x k`) until `2 |x| ≤ k + 2`
and the next term is below `tol`, at most `fuel` steps. Returns `k`, the enclosure of
`psum x k` and that of `term x (k + 1)`. -/
def expRun (p : Nat) (x tol : Rat) : Nat → Nat → Iv → Iv → Option (Nat × Iv × Iv)
  | fuel, k, t, s =>
    let t' := t.scale p (x / (k + 1))
    if 2 * ab x ≤ k + 2 ∧ 2 * t'.mag ≤ tol then some (k, s, t')
    else match fuel with
      | 0 => none
      | f + 1 => expRun p x tol f (k + 1) t' (s.add p t')

/-- An enclosure of `exp x`: computed at grid `2^-p` until the tail is below `tol`. -/
def expEncl (p : Nat) (x tol : Rat) (fuel : Nat) : Option Iv :=
  match expRun p x tol fuel 0 (Iv.pt 1) (Iv.pt 1) with
  | some (_, s, t) => some ⟨s.lo - 2 * t.mag, s.hi + 2 * t.mag⟩
  | none => none

/-! ## Square roots -/

/-- `[lo, hi]` if `0 ≤ lo ≤ hi`, `lo² ≤ q ≤ hi²`: then `sqrt q ∈ [lo, hi]`. -/
def sqrtCheck (q lo hi : Rat) : Option Iv :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ lo * lo ≤ q ∧ q ≤ hi * hi then some ⟨lo, hi⟩ else none

/-- An enclosure of `sqrt q` on the `2^-p` grid (from the integer square root, then checked). -/
def sqrtEncl (p : Nat) (q : Rat) : Option Iv :=
  let s := Nat.sqrt (q * ((4 ^ p : Nat) : Rat)).floor.toNat
  sqrtCheck q (mkRat s (2 ^ p)) (mkRat (s + 1) (2 ^ p))

end AIRLean.Fuzz
