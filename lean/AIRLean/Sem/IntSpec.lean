import AIRLean.Sem.Value

/-!
# Integer semantics: the specification

LLVM 14 LangRef integer semantics on `BitVec w` with poison. `PoisonOr` and the core arithmetic,
shift, comparison, and cast shapes are adapted from lean-mlir (https://github.com/opencompl/lean-mlir,
Apache-2.0, `LeanMLIR/Util/Poison.lean` and `LeanMLIR/Dialects/LLVM/Semantics.lean`, 2026-12),
with immediate UB modelled as `Fault`, `sdiv exact` testing `srem ≠ 0`, `freeze` parameterized by
the chosen value, and LLVM/AIR integer intrinsics added.
-/

namespace AIRLean.Sem

/-! ## `PoisonOr` (Apache-2.0, adapted from lean-mlir) -/

structure PoisonOr (α : Type) where
  ofOption :: toOption : Option α
  deriving DecidableEq, Repr

namespace PoisonOr

@[match_pattern] def poison {α : Type} : PoisonOr α := ⟨none⟩
@[match_pattern] def value {α : Type} : α → PoisonOr α := (⟨some ·⟩)

@[elab_as_elim, cases_eliminator]
def casesOn'.{u} {α : Type} {motive : PoisonOr α → Sort u} (a? : PoisonOr α)
    (poison : motive poison) (value : (a : α) → motive (value a)) : motive a? :=
  match a? with | .poison => poison | .value a => value a

instance : Monad PoisonOr where
  pure := value
  bind a f := match a with | poison => poison | value a => f a

@[simp] theorem poison_bind {α β : Type} {f : α → PoisonOr β} : (poison >>= f) = poison := rfl
@[simp] theorem value_bind {α β : Type} {a : α} {f : α → PoisonOr β} : (value a >>= f) = f a := rfl
@[simp] theorem pure_def {α : Type} : (pure : α → PoisonOr α) = value := rfl

end PoisonOr

namespace IntSpec
open PoisonOr (poison value)
open IR (ICmp)

abbrev IntW (w : Nat) := PoisonOr (BitVec w)

structure IntFlags where
  nsw : Bool := false
  nuw : Bool := false
  exact : Bool := false
  deriving Repr, DecidableEq, Inhabited

variable {w : Nat}

/-! ## Binary operations on values -/

def add (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.saddOverflow y || f.nuw && x.uaddOverflow y then poison else value (x + y)
def sub (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.ssubOverflow y || f.nuw && x.usubOverflow y then poison else value (x - y)
def mul (f : IntFlags) (x y : BitVec w) : IntW w :=
  if f.nsw && x.smulOverflow y || f.nuw && x.umulOverflow y then poison else value (x * y)
def and (x y : BitVec w) : IntW w := value (x &&& y)
def or (x y : BitVec w) : IntW w := value (x ||| y)
def xor (x y : BitVec w) : IntW w := value (x ^^^ y)

def shl (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.nsw && (x <<< y).sshiftRight y.toNat != x || f.nuw && (x <<< y) >>> y != x then poison
  else value (x <<< y)
def lshr (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.exact && (x >>> y) <<< y != x then poison
  else value (x >>> y)
def ashr (f : IntFlags) (x y : BitVec w) : IntW w :=
  if w ≤ y.toNat then poison
  else if f.exact && (x >>> y) <<< y != x then poison
  else value (x.sshiftRight y.toNat)

def udiv (f : IntFlags) (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero else pure (if f.exact && x % y != 0 then poison else value (x / y))
def urem (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero else pure (value (x % y))
def sdiv (f : IntFlags) (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero
  else if x = BitVec.intMin w ∧ y = BitVec.allOnes w then throw .divOverflow
  else pure (if f.exact && x.srem y != 0 then poison else value (x.sdiv y))
def srem (x y : BitVec w) : Except Fault (IntW w) :=
  if y = 0 then throw .divByZero
  else if x = BitVec.intMin w ∧ y = BitVec.allOnes w then throw .divOverflow
  else pure (value (x.srem y))

/-! ## Comparisons, select, casts, freeze, lifting -/

def icmp (p : ICmp) (x y : BitVec w) : Bool :=
  match p with
  | .eq => x == y | .ne => x != y
  | .ugt => y.ult x | .uge => y.ule x | .ult => x.ult y | .ule => x.ule y
  | .sgt => y.slt x | .sge => y.sle x | .slt => x.slt y | .sle => x.sle y

def select {α : Type} (c : IntW 1) (x y : PoisonOr α) : PoisonOr α :=
  match c with | poison => poison | value c => if c = 1#1 then x else y
def resize (v : Nat) (x : BitVec w) : BitVec v := x.setWidth v
def sext (v : Nat) (x : BitVec w) : BitVec v := x.signExtend v
def freeze (c : BitVec w) (x : IntW w) : BitVec w := match x with | poison => c | value a => a

def lift2 (f : BitVec w → BitVec w → IntW w) (x y : IntW w) : IntW w := do f (← x) (← y)
def liftDiv (f : BitVec w → BitVec w → Except Fault (IntW w)) (x y : IntW w) : Except Fault (IntW w) :=
  match y with
  | poison => throw (.poisonUse "divisor")
  | value b => if b = 0 then throw .divByZero else match x with | poison => pure poison | value a => f a b

/-! ## LLVM intrinsics (`llvm.*`) -/

def umax (x y : BitVec w) : BitVec w := if y.ule x then x else y
def umin (x y : BitVec w) : BitVec w := if x.ule y then x else y
def smax (x y : BitVec w) : BitVec w := if y.sle x then x else y
def smin (x y : BitVec w) : BitVec w := if x.sle y then x else y
def abs (p : Bool) (x : BitVec w) : IntW w := if p && x == BitVec.intMin w then poison else value x.abs
def ctpop (x : BitVec w) : BitVec w := x.cpop
def ctlz (p : Bool) (x : BitVec w) : IntW w := if p && x == 0 then poison else value x.clz
def cttz (p : Bool) (x : BitVec w) : IntW w := if p && x == 0 then poison else value x.ctz
def bitreverse (x : BitVec w) : BitVec w := x.reverse
def bswapNat : Nat → Nat → Nat
  | 0, _ => 0 | k + 1, x => (x % 256) * 2 ^ (8 * k) + bswapNat k (x / 256)
def bswap (x : BitVec w) : BitVec w := .ofNat w (bswapNat (w / 8) x.toNat)

def saddo (x y : BitVec w) : BitVec w × Bool := (x + y, x.saddOverflow y)
def uaddo (x y : BitVec w) : BitVec w × Bool := (x + y, x.uaddOverflow y)
def ssubo (x y : BitVec w) : BitVec w × Bool := (x - y, x.ssubOverflow y)
def usubo (x y : BitVec w) : BitVec w × Bool := (x - y, x.usubOverflow y)
def smulo (x y : BitVec w) : BitVec w × Bool := (x * y, x.smulOverflow y)
def umulo (x y : BitVec w) : BitVec w × Bool := (x * y, x.umulOverflow y)

def fshl (x y z : BitVec w) : BitVec w := let s := z.toNat % w; if s = 0 then x else (x <<< s) ||| (y >>> (w - s))
def fshr (x y z : BitVec w) : BitVec w := let s := z.toNat % w; if s = 0 then y else (x <<< (w - s)) ||| (y >>> s)

def clampI (s : Bool) (w : Nat) (i : Int) : Int :=
  Max.max (if s then (-2 ^ (w - 1) : Int) else 0) (Min.min (if s then (2 ^ (w - 1) - 1 : Int) else 2 ^ w - 1) i)
def sat (s : Bool) (w : Nat) (i : Int) : BitVec w := .ofInt w (clampI s w i)
def ival (s : Bool) (x : BitVec w) : Int := if s then x.toInt else x.toNat
def addSat (s : Bool) (x y : BitVec w) : BitVec w := sat s w (ival s x + ival s y)
def subSat (s : Bool) (x y : BitVec w) : BitVec w := sat s w (ival s x - ival s y)

/-! ## AIR intrinsics (`air.*`) -/

def max (s : Bool) (x y : BitVec w) : BitVec w := if s then smax x y else umax x y
def min (s : Bool) (x y : BitVec w) : BitVec w := if s then smin x y else umin x y
def max3 (s : Bool) (x y z : BitVec w) : BitVec w := max s (max s x y) z
def min3 (s : Bool) (x y z : BitVec w) : BitVec w := min s (min s x y) z
def median3 (s : Bool) (x y z : BitVec w) : BitVec w := max s (min s x y) (min s (max s x y) z)
def clamp (s : Bool) (x lo hi : BitVec w) : BitVec w := min s (max s x lo) hi
def airAbs (s : Bool) (x : BitVec w) : BitVec w := if s then x.abs else x
def absDiff (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w (ival s x - ival s y).natAbs
def mulHi (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x * ival s y) >>> w)
def madHi (s : Bool) (x y z : BitVec w) : BitVec w := mulHi s x y + z
def madSat (s : Bool) (x y z : BitVec w) : BitVec w := sat s w (ival s x * ival s y + ival s z)
def hadd (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x + ival s y) >>> 1)
def rhadd (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w ((ival s x + ival s y + 1) >>> 1)
def rotate (x y : BitVec w) : BitVec w := fshl x x y
def low24 (s : Bool) (x : BitVec w) : Int :=
  let v : Nat := x.toNat % 2 ^ 24; if s && 2 ^ 23 ≤ v then (v : Int) - 2 ^ 24 else v
def mul24 (s : Bool) (x y : BitVec w) : BitVec w := .ofInt w (low24 s x * low24 s y)
def mad24 (s : Bool) (x y z : BitVec w) : BitVec w := .ofInt w (low24 s x * low24 s y) + z
def extractBits (s : Bool) (x : BitVec w) (off bits : Nat) : BitVec w :=
  if bits = 0 then 0
  else let v : Nat := (x >>> off).toNat % 2 ^ bits
       if s && 2 ^ (bits - 1) ≤ v then .ofInt w ((v : Int) - 2 ^ bits) else .ofNat w v
def insertBits (base ins : BitVec w) (off bits : Nat) : BitVec w :=
  let m : BitVec w := .ofNat w ((2 ^ bits - 1) * 2 ^ off); (base &&& ~~~m) ||| ((ins <<< off) &&& m)

end IntSpec
end AIRLean.Sem
