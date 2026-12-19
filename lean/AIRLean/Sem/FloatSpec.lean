import AIRLean.IR.Syntax

/-!
# IEEE 754 specification of the float operations

The specification layer of `Sem.Float`: round-to-nearest-even of the exact result, on bit
patterns of binary16, bfloat16, binary32 and binary64 held in the low bits of a `UInt64`.

It is built on Lean core's logical float model (`Init/Data/Float/Model`, Lean FRO, Apache-2.0,
part of the toolchain, so nothing is copied): `UnpackedFloat` holds a finite value as a sign, a
`Nat` mantissa and an `Int` exponent, the operations compute the exact result in `Nat`/`Int`
arithmetic and round it once (`roundWithAccuracy`), and `pack` / `unpack` convert to and from
the IEEE bit layout of any `Format` (mantissa and exponent widths). Core instantiates it for
binary32 and binary64 only; `binary16` and `bfloat16` below are the same model at other widths.
Core has no fused multiply-add, remainder or float-to-integer truncation with poison; they are
defined here in the same style (exact `Nat` arithmetic, one rounding).

Every NaN result is the canonical positive quiet NaN (`packedNaN`: 0x7e00, 0x7fc0, 0x7fc00000,
0x7ff8000000000000), which is also what Apple GPUs return from arithmetic (docs/apple-gpu.md
4.5). Flush to zero and the other Apple-specific behaviour are not IEEE and live in `Sem.Float`
on top of these operations.

This layer is slow (`Nat` arithmetic, bit-by-bit shifts): it is the reference that the fast
executable operations of `Sem.Float` are proved or tested equal to (`lake exe airlean-test floatcheck`).
-/

namespace AIRLean.Sem.FloatSpec
open Float.Model (Format)
open Float.Model.UnpackedFloat (Sign)
open AIRLean.IR (FKind)

abbrev UF := Float.Model.UnpackedFloat

/-- IEEE binary16 (half): 10 stored mantissa bits, 5 exponent bits. -/
abbrev binary16 : Format where
  mantissaBitsWithoutImplicit := 10
  exponentBits := 5

/-- bfloat16: the upper half of a binary32, 7 stored mantissa bits, 8 exponent bits. -/
abbrev bfloat16 : Format where
  mantissaBitsWithoutImplicit := 7
  exponentBits := 8

def fmt : FKind → Format
  | .half => binary16
  | .bfloat => bfloat16
  | .float => Format.binary32
  | .double => Format.binary64

/-- The value encoded by the low `k.bits` bits of `b`. -/
def unpack (k : FKind) (b : UInt64) : UF :=
  Float.Model.UnpackedFloat.unpack (fmt k) (BitVec.ofNat _ b.toNat)

/-- The bit pattern of an already rounded value. -/
def pack (k : FKind) (u : UF) : UInt64 :=
  (Float.Model.UnpackedFloat.pack (fmt k) u).toNat.toUInt64

/-- Round a value given exactly (any mantissa and exponent) to format `f`. -/
def roundTo (f : Format) : UF → UF
  | .finite s m e _ => Float.Model.UnpackedFloat.round f s m e
  | u => u

/-- The exact product, not rounded (a finite result is in general not canonical). -/
def exactMul : UF → UF → UF
  | .notANumber, _ => .notANumber
  | _, .notANumber => .notANumber
  | .infinity s₁, .infinity s₂ => .infinity (s₁ * s₂)
  | .infinity s₁, .finite s₂ .. => .infinity (s₁ * s₂)
  | .finite s₁ .., .infinity s₂ => .infinity (s₁ * s₂)
  | .infinity _, .zero _ => .notANumber
  | .zero _, .infinity _ => .notANumber
  | .finite s₁ .., .zero s₂ => .zero (s₁ * s₂)
  | .zero s₁, .finite s₂ .. => .zero (s₁ * s₂)
  | .zero s₁, .zero s₂ => .zero (s₁ * s₂)
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂ => .finite (s₁ * s₂) (m₁ * m₂) (e₁ + e₂)
      (Nat.mul_pos h₁ h₂)

/-- Fused multiply-add `a * b + c` with one rounding. `UF.add` computes the exact sum of finite
operands whatever their exponents and rounds once; only a zero `c` needs the product rounded
separately, because `UF.add` returns a non-zero operand of a zero sum unchanged. -/
def fmaU (f : Format) (a b c : UF) : UF :=
  match exactMul a b, c with
  | .finite s m e _, .zero _ => Float.Model.UnpackedFloat.round f s m e
  | p, c => Float.Model.UnpackedFloat.add f p c

/-- `fmod` (LLVM `frem`, C `fmod`): `a - trunc(a / b) * b`, always exact; a zero result has the
sign of `a`. -/
def remU (f : Format) : UF → UF → UF
  | .notANumber, _ => .notANumber
  | _, .notANumber => .notANumber
  | .infinity _, _ => .notANumber
  | _, .zero _ => .notANumber
  | a, .infinity _ => a
  | .zero s, _ => .zero s
  | .finite s₁ m₁ e₁ _, .finite _ m₂ e₂ _ =>
    let e := min e₁ e₂
    let r := (m₁ <<< (e₁ - e).toNat) % (m₂ <<< (e₂ - e).toNat)
    if r = 0 then .zero s₁ else Float.Model.UnpackedFloat.round f s₁ r e

/-- Truncation toward zero to an integer; `none` for NaN and infinities. -/
def truncU : UF → Option Int
  | .notANumber => none
  | .infinity _ => none
  | .zero _ => some 0
  | .finite s m e _ => some (Float.Model.UnpackedFloat.roundToInt s m e)

section ops
variable (k : FKind)

def add (a b : UInt64) : UInt64 := pack k (Float.Model.UnpackedFloat.add (fmt k) (unpack k a) (unpack k b))
def sub (a b : UInt64) : UInt64 := pack k (Float.Model.UnpackedFloat.sub (fmt k) (unpack k a) (unpack k b))
def mul (a b : UInt64) : UInt64 := pack k (Float.Model.UnpackedFloat.mul (fmt k) (unpack k a) (unpack k b))
def div (a b : UInt64) : UInt64 := pack k (Float.Model.UnpackedFloat.div (fmt k) (unpack k a) (unpack k b))
def rem (a b : UInt64) : UInt64 := pack k (remU (fmt k) (unpack k a) (unpack k b))
def sqrt (a : UInt64) : UInt64 := pack k (Float.Model.UnpackedFloat.sqrt (fmt k) (unpack k a))
def fma (a b c : UInt64) : UInt64 :=
  pack k (fmaU (fmt k) (unpack k a) (unpack k b) (unpack k c))

/-- Conversion from format `k` to format `k'`: exact for a wider format, one rounding for a
narrower one. -/
def cvt (k' : FKind) (a : UInt64) : UInt64 := pack k' (roundTo (fmt k') (unpack k a))

/-- An integer rounded to format `k`; zero is `+0`. -/
def ofInt (n : Int) : UInt64 := pack k (Float.Model.UnpackedFloat.ofInt (fmt k) n)

/-- Truncation toward zero; `none` for NaN and infinities. -/
def trunc (a : UInt64) : Option Int := truncU (unpack k a)

end ops

end AIRLean.Sem.FloatSpec
