import AIRLean.Sem.Value

/-!
# Integer semantics: the specification

LLVM 14 LangRef integer semantics on `BitVec w` with poison. `AIRLean.Sem.Int` computes the same
operations on `UInt64` and proves each one equal to the definition here.

`PoisonOr` and the shape of the arithmetic, shift, comparison and cast definitions are adapted from
lean-mlir (https://github.com/opencompl/lean-mlir, files `LeanMLIR/Util/Poison.lean` and
`LeanMLIR/Dialects/LLVM/Semantics.lean`, main branch of 2026-12), released under the Apache License
2.0 ("Released under Apache 2.0 license as described in the file LICENSE."; full text at
https://www.apache.org/licenses/LICENSE-2.0). Changes from lean-mlir:
* immediate undefined behaviour is a `Fault`, not poison: division or remainder by zero
  (`Fault.divByZero`) and `sdiv`/`srem` of the minimum value by -1 (`Fault.divOverflow`, at every
  width, also i1 where lean-mlir returns a value), and a poison divisor (`Fault.poisonUse`);
* `sdiv exact` tests `srem ≠ 0` (equivalent to lean-mlir's `smod ≠ 0`);
* LLVM 14 has no flags on `trunc`/`zext` and no `or disjoint`: not modelled;
* `freeze` of poison takes the chosen value as a parameter instead of 0;
* the LLVM and AIR integer intrinsics AIRLean's interpreter models (`tests/sem_ref/intrinsics.py`
  `_llvm`, `_bitop`, `_air_int`) are added.
-/

namespace AIRLean.Sem

/-! ## `PoisonOr` (vendored from lean-mlir `LeanMLIR/Util/Poison.lean`, Apache-2.0) -/

/-- Either `poison` or a value of type `α`; a wrapper around `Option α`. -/
structure PoisonOr (α : Type) where
  ofOption :: toOption : Option α
  deriving DecidableEq, Repr

namespace PoisonOr

@[match_pattern] def poison {α : Type} : PoisonOr α := ⟨none⟩
@[match_pattern] def value {α : Type} : α → PoisonOr α := (⟨some ·⟩)

/-- Case analysis in terms of `poison` and `value` (lean-mlir's `casesOn'`). -/
@[elab_as_elim, cases_eliminator]
def casesOn'.{u} {α : Type} {motive : PoisonOr α → Sort u} (a? : PoisonOr α)
    (poison : motive poison) (value : (a : α) → motive (value a)) : motive a? :=
  match a? with
  | .poison => poison
  | .value a => value a

instance : Monad PoisonOr where
  pure := value
  bind := fun a f => match a with
    | poison => poison
    | value a => f a

@[simp] theorem poison_bind {α β : Type} {f : α → PoisonOr β} : (poison >>= f) = poison := rfl
@[simp] theorem value_bind {α β : Type} {a : α} {f : α → PoisonOr β} : (value a >>= f) = f a := rfl
@[simp] theorem pure_def {α : Type} : (pure : α → PoisonOr α) = value := rfl

end PoisonOr

namespace IntSpec
open PoisonOr (poison value)
open IR (ICmp)

/-- An LLVM integer of width `w`: a bit vector or poison. -/
abbrev IntW (w : Nat) := PoisonOr (BitVec w)

/-- The `nsw`, `nuw` and `exact` flags of an integer instruction. -/
structure IntFlags where
  nsw : Bool := false
  nuw : Bool := false
  exact : Bool := false
  deriving Repr, DecidableEq, Inhabited

variable {w : Nat}

/-! ## Binary operations on values

Arithmetic wraps modulo `2^w`; `nsw`/`nuw` give poison on signed/unsigned overflow. -/

def add (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.saddOverflow y || f.nuw && x.uaddOverflow y then poison else value (x + y)

def sub (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.ssubOverflow y || f.nuw && x.usubOverflow y then poison else value (x - y)

def mul (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.smulOverflow y || f.nuw && x.umulOverflow y then poison else value (x * y)

def and (x y : BitVec w) : IntW w := value (x &&& y)
def or (x y : BitVec w) : IntW w := value (x ||| y)
def xor (x y : BitVec w) : IntW w := value (x ^^^ y)

/-- A shift by `w` or more is poison. `shl nuw` is poison if it shifts out a non-zero bit,
`shl nsw` if it shifts out a bit that differs from the result's sign bit. -/
def shl (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.nsw && (x <<< y).sshiftRight y.toNat != x || f.nuw && (x <<< y) >>> y != x then poison
  else value (x <<< y)

/-- `exact`: poison if a non-zero bit is shifted out. -/
def lshr (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.exact && (x >>> y) <<< y != x then poison
  else value (x >>> y)

def ashr (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.exact && (x >>> y) <<< y != x then poison
  else value (x.sshiftRight y.toNat)

/-- Division by zero is immediate undefined behaviour; `exact` gives poison when the division
has a remainder. -/
def udiv (f : IntFlags) (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero
  else pure (if f.exact && x % y != 0 then poison else value (x / y))

def urem (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero else pure (value (x % y))

/-- Signed division rounds towards zero; the minimum value divided by -1 overflows, which is
immediate undefined behaviour (LangRef), at every width. -/
def sdiv (f : IntFlags) (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero
  else if x = BitVec.intMin w ∧ y = BitVec.allOnes w then throw .divOverflow
  else pure (if f.exact && x.srem y != 0 then poison else value (x.sdiv y))

/-- The remainder has the sign of the dividend. -/
def srem (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero
  else if x = BitVec.intMin w ∧ y = BitVec.allOnes w then throw .divOverflow
  else pure (value (x.srem y))

/-! ## Comparisons, select, casts, freeze -/

def icmp (p : ICmp) (x y : BitVec w) : Bool :=
  match p with
  | .eq => x == y
  | .ne => x != y
  | .ugt => y.ult x
  | .uge => y.ule x
  | .ult => x.ult y
  | .ule => x.ule y
  | .sgt => y.slt x
  | .sge => y.sle x
  | .slt => x.slt y
  | .sle => x.sle y

/-- Poison condition: poison. Otherwise the chosen operand, poison or not. -/
def select {α : Type} (c : IntW 1) (x y : PoisonOr α) : PoisonOr α :=
  match c with
  | poison => poison
  | value c => if c = 1#1 then x else y

/-- `trunc` (`v < w`) and `zext` (`w < v`). -/
def resize (v : Nat) (x : BitVec w) : BitVec v := x.setWidth v

def sext (v : Nat) (x : BitVec w) : BitVec v := x.signExtend v

/-- `freeze`: poison becomes an arbitrary but fixed value, here the parameter `c`. -/
def freeze (c : BitVec w) (x : IntW w) : BitVec w :=
  match x with
  | poison => c
  | value a => a

/-! ## Lifting to poison operands -/

/-- Operations that cannot fault: poison in, poison out. -/
def lift2 (f : BitVec w → BitVec w → IntW w) (x y : IntW w) : IntW w := do
  let a ← x
  let b ← y
  f a b

/-- Division and remainder: a poison divisor is immediate undefined behaviour (it may be zero).
A poison dividend gives poison once the divisor is a valid non-zero value; LangRef names only
the divisor, so `sdiv poison, -1` is poison here, not undefined behaviour. -/
def liftDiv (f : BitVec w → BitVec w → Except Fault (IntW w)) (x y : IntW w) :
    Except Fault (IntW w) :=
  match y with
  | poison => throw (.poisonUse "divisor")
  | value b =>
    if b = 0 then throw .divByZero
    else match x with
      | poison => pure poison
      | value a => f a b

/-! ## LLVM intrinsics (`llvm.*`) -/

def umax (x y : BitVec w) : BitVec w := if y.ule x then x else y
def umin (x y : BitVec w) : BitVec w := if x.ule y then x else y
def smax (x y : BitVec w) : BitVec w := if y.sle x then x else y
def smin (x y : BitVec w) : BitVec w := if x.sle y then x else y

/-- `llvm.abs(x, p)`: the minimum value is returned unchanged, or poison when `p`. -/
def abs (p : Bool) (x : BitVec w) : IntW w :=
  if p && x == BitVec.intMin w then poison else value x.abs

def ctpop (x : BitVec w) : BitVec w := x.cpop

/-- The number of leading zeros; `ctlz(0, true)` is poison. -/
def ctlz (p : Bool) (x : BitVec w) : IntW w :=
  if p && x == 0 then poison else value x.clz

/-- The number of trailing zeros (`w` for 0); `cttz(0, true)` is poison. -/
def cttz (p : Bool) (x : BitVec w) : IntW w :=
  if p && x == 0 then poison else value x.ctz

def bitreverse (x : BitVec w) : BitVec w := x.reverse

/-- The low `k` bytes of `x` in reverse order. -/
def bswapNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 256) * 2 ^ (8 * k) + bswapNat k (x / 256)

/-- `llvm.bswap` (LLVM requires `w` to be a multiple of 16). -/
def bswap (x : BitVec w) : BitVec w := .ofNat w (bswapNat (w / 8) x.toNat)

/-- `llvm.{s,u}{add,sub,mul}.with.overflow`: the wrapped result and the overflow bit. -/
def saddo (x y : BitVec w) : BitVec w × Bool := (x + y, x.saddOverflow y)
def uaddo (x y : BitVec w) : BitVec w × Bool := (x + y, x.uaddOverflow y)
def ssubo (x y : BitVec w) : BitVec w × Bool := (x - y, x.ssubOverflow y)
def usubo (x y : BitVec w) : BitVec w × Bool := (x - y, x.usubOverflow y)
def smulo (x y : BitVec w) : BitVec w × Bool := (x * y, x.smulOverflow y)
def umulo (x y : BitVec w) : BitVec w × Bool := (x * y, x.umulOverflow y)

/-- Funnel shifts: the high (`fshl`) or low (`fshr`) half of `x ++ y` shifted by `z mod w`. -/
def fshl (x y z : BitVec w) : BitVec w :=
  let s := z.toNat % w
  if s = 0 then x else (x <<< s) ||| (y >>> (w - s))

def fshr (x y z : BitVec w) : BitVec w :=
  let s := z.toNat % w
  if s = 0 then y else (x <<< (w - s)) ||| (y >>> s)

/-- `i` clamped to the range of `w`-bit signed (`s`) or unsigned integers. -/
def clampI (s : Bool) (w : Nat) (i : Int) : Int :=
  let lo : Int := if s then -2 ^ (w - 1) else 0
  let hi : Int := if s then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  Max.max lo (Min.min hi i)

def sat (s : Bool) (w : Nat) (i : Int) : BitVec w := .ofInt w (clampI s w i)

/-- The value of `x` as a signed (`s`) or unsigned integer. -/
def ival (s : Bool) (x : BitVec w) : Int := if s then x.toInt else x.toNat

/-- `llvm.{s,u}{add,sub}.sat` and AIR `add_sat`/`sub_sat`. -/
def addSat (s : Bool) (x y : BitVec w) : BitVec w := sat s w (ival s x + ival s y)
def subSat (s : Bool) (x y : BitVec w) : BitVec w := sat s w (ival s x - ival s y)

/-! ## AIR intrinsics (`air.*`, Metal Shading Language integer functions)

`s` is the signedness of the overload (`.s.` or `.u.` in the name). -/

def max (s : Bool) (x y : BitVec w) : BitVec w := if s then smax x y else umax x y
def min (s : Bool) (x y : BitVec w) : BitVec w := if s then smin x y else umin x y
def max3 (s : Bool) (x y z : BitVec w) : BitVec w := max s (max s x y) z
def min3 (s : Bool) (x y z : BitVec w) : BitVec w := min s (min s x y) z
def median3 (s : Bool) (x y z : BitVec w) : BitVec w := max s (min s x y) (min s (max s x y) z)

/-- `clamp(x, lo, hi) = min(max(x, lo), hi)`, also when `lo > hi`. -/
def clamp (s : Bool) (x lo hi : BitVec w) : BitVec w := min s (max s x lo) hi

/-- `abs` of a signed value wraps for the minimum value; of an unsigned value it is the value. -/
def airAbs (s : Bool) (x : BitVec w) : BitVec w := if s then x.abs else x

/-- `|x - y|`, computed exactly, modulo `2^w`. -/
def absDiff (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w (ival s x - ival s y).natAbs

/-- The high half of the `2w`-bit product. -/
def mulHi (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x * ival s y) >>> w)
def madHi (s : Bool) (x y z : BitVec w) : BitVec w := mulHi s x y + z
def madSat (s : Bool) (x y z : BitVec w) : BitVec w := sat s w (ival s x * ival s y + ival s z)

/-- `(x + y) >> 1` and `(x + y + 1) >> 1` without overflow. -/
def hadd (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x + ival s y) >>> 1)
def rhadd (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x + ival s y + 1) >>> 1)

/-- Rotate left by `y mod w` (the bits of `y` read as unsigned). -/
def rotate (x y : BitVec w) : BitVec w := fshl x x y

/-- `mul24`/`mad24`: the low 24 bits of each factor, signed or unsigned. -/
def low24 (s : Bool) (x : BitVec w) : Int :=
  let v : Nat := x.toNat % 2 ^ 24
  if s && 2 ^ 23 ≤ v then (v : Int) - 2 ^ 24 else v
def mul24 (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w (low24 s x * low24 s y)
def mad24 (s : Bool) (x y z : BitVec w) : BitVec w := .ofInt w (low24 s x * low24 s y) + z

/-- `extract_bits(x, off, bits)`: `bits` bits of `x` from bit `off`, sign-extended when `s`.
Metal leaves `off + bits > w` undefined; the executable answers `unsupported` there. -/
def extractBits (s : Bool) (x : BitVec w) (off bits : Nat) : BitVec w :=
  if bits = 0 then 0
  else
    let v : Nat := (x >>> off).toNat % 2 ^ bits
    if s && 2 ^ (bits - 1) ≤ v then .ofInt w ((v : Int) - 2 ^ bits) else .ofNat w v

/-- `insert_bits(base, ins, off, bits)`: `bits` bits of `ins` placed at bit `off` of `base`. -/
def insertBits (base ins : BitVec w) (off bits : Nat) : BitVec w :=
  let m : BitVec w := .ofNat w ((2 ^ bits - 1) * 2 ^ off)
  (base &&& ~~~m) ||| ((ins <<< off) &&& m)

end IntSpec
end AIRLean.Sem
