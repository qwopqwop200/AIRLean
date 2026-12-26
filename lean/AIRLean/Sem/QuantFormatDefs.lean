import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat

/-!
# Unified Quantized Format Specification (`QuantFormat`, runtime definitions)

Runtime definitions for `AIRLean.Sem.QuantFormat` (proof-free for `airlean-bin`).
-/

namespace AIRLean.Sem.QuantFormat
open AIRLean.IR AIRLean.Sem AIRLean.Sem.PackedFloat

@[inline] private def decodeFinite (sign : UInt64) (exp mant mbits subBase bias : Nat) : UInt64 :=
  if exp == 0 then
    if mant == 0 then sign
    else
      let shift := if mbits == 3 then clz3 mant + 1 else if mant ≥ 2 then 1 else 2
      let m := (1 <<< mbits) - 1
      sign ||| (UInt64.ofNat (subBase - shift) <<< 23) ||| (UInt64.ofNat ((mant <<< shift) &&& m) <<< (23 - mbits).toUInt64)
  else
    sign ||| (UInt64.ofNat (exp + (127 - bias)) <<< 23) ||| (UInt64.ofNat mant <<< (23 - mbits).toUInt64)

def fp8UE4M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x7F
  decodeFinite 0 ((v >>> 3) &&& 0xF) (v &&& 0x7) 3 121 7

def f32ToFp8UE4M3 (bits : UInt64) (rm : Nat := 0) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := u >>> 31
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if (exp == 0xFF && mant != 0) || sign != 0 then 0x00
  else if exp == 0xFF then 0x7F
  else if exp == 0 && mant == 0 then 0x00
  else
    let sig := if exp == 0 then mant else (1 <<< 23) ||| mant
    let effExp : Int := if exp == 0 then -126 else (exp : Int) - 127
    if effExp > 8 then 0x7F
    else if effExp ≥ -6 then
      let q := (sig >>> 20) &&& 0x7
      let raw := ((effExp + 7).toNat <<< 3) + q + roundInc rm q (sig &&& ((1 <<< 20) - 1)) (1 <<< 19)
      if raw ≥ 0x7F then 0x7F else UInt8.ofNat raw
    else if effExp ≥ -10 then
      let sh := (14 - effExp).toNat
      let q := sig >>> sh
      UInt8.ofNat (q + roundInc rm q (sig &&& ((1 <<< sh) - 1)) (1 <<< (sh - 1)))
    else 0x00

def fp6E2M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x3F
  decodeFinite (UInt64.ofNat ((v >>> 5) <<< 31)) ((v >>> 3) &&& 0x3) (v &&& 0x7) 3 127 1

def fp6E3M2ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x3F
  decodeFinite (UInt64.ofNat ((v >>> 5) <<< 31)) ((v >>> 2) &&& 0x7) (v &&& 0x3) 2 125 3

inductive ScaleEncoding where | ue4m3 | ue8m0 | fp8e4m3 | f16 | f32
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ElemEncoding where
  | fp4E2M1 | fp6E2M3 | fp6E3M2
  | intSigned (bits : Nat) | uintUnsigned (bits : Nat) | lutIndex (bits : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DequantMode where
  | nvfp4TwoTier | nvfp4ThreeTier | affineSubZp | affineAddMin | codebookLut
  deriving Repr, BEq, DecidableEq, Inhabited

structure QuantBlockSpec where
  name : String
  groupSize : Nat
  elemBits : Nat
  elemEnc : ElemEncoding
  blockScaleEnc : ScaleEncoding
  globalScaleEnc : Option ScaleEncoding := none
  mode : DequantMode
  codebook : Array UInt64 := #[]
  deriving Repr, BEq, Inhabited

def nvfp4Spec : QuantBlockSpec :=
  { name := "NVFP4", groupSize := 16, elemBits := 4, elemEnc := .fp4E2M1,
    blockScaleEnc := .ue4m3, globalScaleEnc := some .f32, mode := .nvfp4TwoTier }
def mxfp6E2M3Spec : QuantBlockSpec :=
  { name := "MXFP6_E2M3", groupSize := 32, elemBits := 6, elemEnc := .fp6E2M3,
    blockScaleEnc := .ue8m0, mode := .affineAddMin }
def mxfp6E3M2Spec : QuantBlockSpec :=
  { name := "MXFP6_E3M2", groupSize := 32, elemBits := 6, elemEnc := .fp6E3M2,
    blockScaleEnc := .ue8m0, mode := .affineAddMin }
def affineSubZpQ4Spec : QuantBlockSpec :=
  { name := "AFFINE_Q4_ZP", groupSize := 64, elemBits := 4, elemEnc := .uintUnsigned 4,
    blockScaleEnc := .f16, mode := .affineSubZp }

def iq4nlCodebookF32 : Array UInt64 :=
  #[0xc2fe0000, 0xc2d00000, 0xc2a60000, 0xc2820000, 0xc2440000, 0xc20c0000, 0xc1b00000, 0xc1200000,
    0x3f800000, 0x41500000, 0x41c80000, 0x42180000, 0x42540000, 0x428a0000, 0x42b20000, 0x42e20000]

def iq4xsSpec : QuantBlockSpec :=
  { name := "IQ4_XS", groupSize := 32, elemBits := 4, elemEnc := .lutIndex 4,
    blockScaleEnc := .f16, mode := .codebookLut, codebook := iq4nlCodebookF32 }
def iq2xxsSpec : QuantBlockSpec :=
  { name := "IQ2_XXS", groupSize := 32, elemBits := 2, elemEnc := .lutIndex 8,
    blockScaleEnc := .f16, mode := .codebookLut }

@[inline] def mulF32 (a b : UInt64) : UInt64 := Float.mulR .float (Float.roundE .float) a b
@[inline] def addF32 (a b : UInt64) : UInt64 := Float.addR .float (Float.roundE .float) a b
@[inline] def subF32 (a b : UInt64) : UInt64 := Float.addR .float (Float.roundE .float) a (b ^^^ Float.signBit .float)
@[inline] def isFiniteF32 (x : UInt64) : Bool := !Float.isNaN .float x && !Float.isInf .float x

def dequantF32 (spec : QuantBlockSpec)
    (qBits blockScaleBits superScaleBits globalScaleBits zpOrMinBits : UInt64) : UInt64 :=
  match spec.mode with
  | .nvfp4TwoTier => mulF32 (mulF32 qBits blockScaleBits) globalScaleBits
  | .nvfp4ThreeTier => mulF32 (mulF32 (mulF32 qBits blockScaleBits) superScaleBits) globalScaleBits
  | .affineSubZp => mulF32 (subF32 qBits zpOrMinBits) blockScaleBits
  | .affineAddMin => addF32 (mulF32 qBits blockScaleBits) zpOrMinBits
  | .codebookLut => mulF32 qBits blockScaleBits

end AIRLean.Sem.QuantFormat
