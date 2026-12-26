import AIRLean.IR.Syntax

/-!
# IEEE 754 specification of the float operations

Reference round-to-nearest-even specification on binary16, bfloat16, binary32, and binary64 built
on Lean core's `Float.Model.UnpackedFloat`.
-/

namespace AIRLean.Sem.FloatSpec
open Float.Model (Format)
open Float.Model.UnpackedFloat (Sign)
open AIRLean.IR (FKind)

abbrev UF := Float.Model.UnpackedFloat
abbrev binary16 : Format where mantissaBitsWithoutImplicit := 10; exponentBits := 5
abbrev bfloat16 : Format where mantissaBitsWithoutImplicit := 7; exponentBits := 8

def fmt : FKind → Format
  | .half => binary16 | .bfloat => bfloat16 | .float => Format.binary32 | .double => Format.binary64

def unpack (k : FKind) (b : UInt64) : UF := Float.Model.UnpackedFloat.unpack (fmt k) (BitVec.ofNat _ b.toNat)
def pack (k : FKind) (u : UF) : UInt64 := (Float.Model.UnpackedFloat.pack (fmt k) u).toNat.toUInt64

def roundTo (f : Format) : UF → UF
  | .finite s m e _ => Float.Model.UnpackedFloat.round f s m e | u => u

def exactMul : UF → UF → UF
  | .notANumber, _ | _, .notANumber | .infinity _, .zero _ | .zero _, .infinity _ => .notANumber
  | .infinity s₁, .infinity s₂ | .infinity s₁, .finite s₂ .. | .finite s₁ .., .infinity s₂ => .infinity (s₁ * s₂)
  | .finite s₁ .., .zero s₂ | .zero s₁, .finite s₂ .. | .zero s₁, .zero s₂ => .zero (s₁ * s₂)
  | .finite s₁ m₁ e₁ h₁, .finite s₂ m₂ e₂ h₂ => .finite (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) (Nat.mul_pos h₁ h₂)

def fmaU (f : Format) (a b c : UF) : UF :=
  match exactMul a b, c with
  | .finite s m e _, .zero _ => Float.Model.UnpackedFloat.round f s m e
  | p, c => Float.Model.UnpackedFloat.add f p c

def remU (f : Format) : UF → UF → UF
  | .notANumber, _ | _, .notANumber | .infinity _, _ | _, .zero _ => .notANumber
  | a, .infinity _ => a
  | .zero s, _ => .zero s
  | .finite s₁ m₁ e₁ _, .finite _ m₂ e₂ _ =>
    let e := min e₁ e₂
    let r := (m₁ <<< (e₁ - e).toNat) % (m₂ <<< (e₂ - e).toNat)
    if r = 0 then .zero s₁ else Float.Model.UnpackedFloat.round f s₁ r e

def truncU : UF → Option Int
  | .notANumber | .infinity _ => none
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
def fma (a b c : UInt64) : UInt64 := pack k (fmaU (fmt k) (unpack k a) (unpack k b) (unpack k c))
def cvt (k' : FKind) (a : UInt64) : UInt64 := pack k' (roundTo (fmt k') (unpack k a))
def ofInt (n : Int) : UInt64 := pack k (Float.Model.UnpackedFloat.ofInt (fmt k) n)
def trunc (a : UInt64) : Option Int := truncU (unpack k a)
end ops

end AIRLean.Sem.FloatSpec
