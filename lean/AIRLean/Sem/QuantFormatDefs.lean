import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat

/-!
# Unified Quantized Format Specification (`QuantFormat`, runtime definitions)

Runtime definitions for `AIRLean.Sem.QuantFormat`, decoupled from the exhaustive proofs in
`AIRLean.Sem.QuantFormat` so `airlean-bin` does not import proof-heavy modules.
-/

namespace AIRLean.Sem.QuantFormat

open AIRLean.IR
open AIRLean.Sem
open AIRLean.Sem.PackedFloat

/-! ## NVFP4 Unsigned `UE4M3` block scale format -/

/-- Decode one unsigned `UE4M3` scale byte to an IEEE 754 binary32 bit pattern (`UInt64`, low 32
bits). 4 exponent bits (bias 7), 3 mantissa bits, unsigned, no NaN/Inf (`0x7F` decodes to `480.0`,
and bit 7 is masked off so high-bit bytes remain non-negative and finite). -/
def fp8UE4M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x7F
  let exp := (v >>> 3) &&& 0xF
  let mant := v &&& 0x7
  if exp == 0 then
    if mant == 0 then
      0x00000000 -- +0.0
    else
      -- Subnormal: mant * 2^-9, normalize so implicit 1 sits at bit 3
      let shift := clz3 mant + 1
      let normExp := 127 - 9 + (3 - shift)
      let normMant := (mant <<< shift) &&& 0x7
      (UInt64.ofNat normExp <<< 23) ||| (UInt64.ofNat normMant <<< 20)
  else
    -- Normal: (1 + mant/8) * 2^(exp - 7); exp=15, mant=7 -> 480.0 (finite, no NaN)
    let f32Exp := exp + (127 - 7)
    (UInt64.ofNat f32Exp <<< 23) ||| (UInt64.ofNat mant <<< 20)

/-- Encode an IEEE 754 binary32 bit pattern into unsigned `UE4M3` (`0x00..0x7F`, `rm`: 0=RNE,
1=RTZ). Negative inputs and NaNs clamp to `0x00`; `+Inf` and values `> 480.0` saturate to `0x7F`. -/
def f32ToFp8UE4M3 (bits : UInt64) (rm : Nat := 0) : UInt8 :=
  let u := bits.toNat &&& 0xFFFFFFFF
  let sign := u >>> 31
  let exp := (u >>> 23) &&& 0xFF
  let mant := u &&& 0x7FFFFF
  if exp == 0xFF && mant != 0 then
    0x00 -- NaN clamps to 0 in unsigned scale
  else if sign != 0 then
    0x00 -- negative clamps to 0 in unsigned scale
  else if exp == 0xFF then
    0x7F -- +Inf saturates to 480.0
  else if exp == 0 && mant == 0 then
    0x00
  else
    let sig := if exp == 0 then mant else (1 <<< 23) ||| mant
    let effExp : Int := if exp == 0 then -126 else (exp : Int) - 127
    if effExp > 8 then
      0x7F -- > 480.0 saturates to 0x7F
    else if effExp ≥ -6 then
      let e4 := (effExp + 7).toNat
      let q := (sig >>> 20) &&& 0x7
      let rem := sig &&& ((1 <<< 20) - 1)
      let inc := roundInc rm q rem (1 <<< 19)
      let raw := (e4 <<< 3) + q + inc
      if raw ≥ 0x7F then 0x7F else UInt8.ofNat raw
    else if effExp ≥ -10 then
      let sh := (14 - effExp).toNat
      let q := sig >>> sh
      let rem := sig &&& ((1 <<< sh) - 1)
      let inc := roundInc rm q rem (1 <<< (sh - 1))
      UInt8.ofNat (q + inc)
    else
      0x00

/-! ## OCP FP6 `E2M3` and `E3M2` decoders (64 entries each, no NaN/Inf) -/

/-- Decode one 6-bit OCP FP6 `E2M3` code (`0..63`) to an IEEE 754 binary32 bit pattern.
Format: 1 sign bit, 2 exponent bits (bias 1), 3 mantissa bits; no NaN, no Inf; max `±7.5`. -/
def fp6E2M3ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x3F
  let sign : UInt64 := UInt64.ofNat ((v >>> 5) <<< 31)
  let exp := (v >>> 3) &&& 0x3
  let mant := v &&& 0x7
  if exp == 0 then
    if mant == 0 then
      sign
    else
      -- Subnormal: mant * 2^-3, normalize so implicit 1 sits at bit 3
      let shift := clz3 mant + 1
      let normExp := 127 - shift
      let normMant := (mant <<< shift) &&& 0x7
      sign ||| (UInt64.ofNat normExp <<< 23) ||| (UInt64.ofNat normMant <<< 20)
  else
    -- Normal: (1 + mant/8) * 2^(exp - 1)
    let f32Exp := exp + (127 - 1)
    sign ||| (UInt64.ofNat f32Exp <<< 23) ||| (UInt64.ofNat mant <<< 20)

/-- Decode one 6-bit OCP FP6 `E3M2` code (`0..63`) to an IEEE 754 binary32 bit pattern.
Format: 1 sign bit, 3 exponent bits (bias 3), 2 mantissa bits; no NaN, no Inf; max `±28.0`. -/
def fp6E3M2ToF32 (b : UInt8) : UInt64 :=
  let v := b.toNat &&& 0x3F
  let sign : UInt64 := UInt64.ofNat ((v >>> 5) <<< 31)
  let exp := (v >>> 2) &&& 0x7
  let mant := v &&& 0x3
  if exp == 0 then
    if mant == 0 then
      sign
    else
      -- Subnormal: mant * 2^-4
      let shift := if mant ≥ 2 then 1 else 2
      let normExp := 127 - 4 + (2 - shift)
      let normMant := (mant <<< shift) &&& 0x3
      sign ||| (UInt64.ofNat normExp <<< 23) ||| (UInt64.ofNat normMant <<< 21)
  else
    -- Normal: (1 + mant/4) * 2^(exp - 3)
    let f32Exp := exp + (127 - 3)
    sign ||| (UInt64.ofNat f32Exp <<< 23) ||| (UInt64.ofNat mant <<< 21)

/-! ## Declarative `QuantBlockSpec` (NVFP4 2/3-tier, Affine Group, Codebook/LUT) -/

/-- Scale representation used by a quantized block format. -/
inductive ScaleEncoding where
  | ue4m3
  | ue8m0
  | fp8e4m3
  | f16
  | f32
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Payload element representation inside a quantized block. -/
inductive ElemEncoding where
  | fp4E2M1
  | fp6E2M3
  | fp6E3M2
  | intSigned (bits : Nat)
  | uintUnsigned (bits : Nat)
  | lutIndex (bits : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Dequantization algebra family for a quantized block. -/
inductive DequantMode where
  /-- NVFP4 2-tier: `q * blockScale * globalScale`. -/
  | nvfp4TwoTier
  /-- NVFP4 3-tier: `q * blockScale * superScale * globalScale`. -/
  | nvfp4ThreeTier
  /-- Affine zero-point: `(q - zp) * scale`. -/
  | affineSubZp
  /-- Affine min-offset (GGML K-quant / MLX affine): `q * scale + min`. -/
  | affineAddMin
  /-- Non-linear codebook / LUT (GGML `IQ2` / `IQ4`): `lut[q] * scale`. -/
  | codebookLut
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Declarative specification of a quantized block format. -/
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

/-- Standard NVFP4 2-tier block spec (16-element FP4 E2M1 group, UE4M3 block scale, f32 tensor
scale). -/
def nvfp4Spec : QuantBlockSpec :=
  { name := "NVFP4"
    groupSize := 16
    elemBits := 4
    elemEnc := .fp4E2M1
    blockScaleEnc := .ue4m3
    globalScaleEnc := some .f32
    mode := .nvfp4TwoTier }

/-- OCP MXFP6 E2M3 block spec (32-element group, UE8M0 scale). -/
def mxfp6E2M3Spec : QuantBlockSpec :=
  { name := "MXFP6_E2M3"
    groupSize := 32
    elemBits := 6
    elemEnc := .fp6E2M3
    blockScaleEnc := .ue8m0
    globalScaleEnc := none
    mode := .affineAddMin }

/-- OCP MXFP6 E3M2 block spec (32-element group, UE8M0 scale). -/
def mxfp6E3M2Spec : QuantBlockSpec :=
  { name := "MXFP6_E3M2"
    groupSize := 32
    elemBits := 6
    elemEnc := .fp6E3M2
    blockScaleEnc := .ue8m0
    globalScaleEnc := none
    mode := .affineAddMin }

/-- Affine 4-bit group quantization `(q - zp) * scale` (e.g. MLX / AWQ / GPTQ group-64). -/
def affineSubZpQ4Spec : QuantBlockSpec :=
  { name := "AFFINE_Q4_ZP"
    groupSize := 64
    elemBits := 4
    elemEnc := .uintUnsigned 4
    blockScaleEnc := .f16
    mode := .affineSubZp }

/-- GGML `IQ4_NL` / `IQ4_XS` 16-entry non-linear LUT codebook (`kvalues_iq4nl` as exact f32 bit
patterns). -/
def iq4nlCodebookF32 : Array UInt64 :=
  #[0xc2fe0000, -- -127.0
    0xc2d00000, -- -104.0
    0xc2a60000, --  -83.0
    0xc2820000, --  -65.0
    0xc2440000, --  -49.0
    0xc20c0000, --  -35.0
    0xc1b00000, --  -22.0
    0xc1200000, --  -10.0
    0x3f800000, --    1.0
    0x41500000, --   13.0
    0x41c80000, --   25.0
    0x42180000, --   38.0
    0x42540000, --   53.0
    0x428a0000, --   69.0
    0x42b20000, --   89.0
    0x42e20000] --  113.0

/-- GGML `IQ4_XS` codebook LUT spec (32-element sub-blocks, 6-bit scale + f16 super-scale). -/
def iq4xsSpec : QuantBlockSpec :=
  { name := "IQ4_XS"
    groupSize := 32
    elemBits := 4
    elemEnc := .lutIndex 4
    blockScaleEnc := .f16
    mode := .codebookLut
    codebook := iq4nlCodebookF32 }

/-- GGML `IQ2_XXS` codebook LUT spec (8-element grid lookup, 4-bit scale + f16 super-scale). -/
def iq2xxsSpec : QuantBlockSpec :=
  { name := "IQ2_XXS"
    groupSize := 32
    elemBits := 2
    elemEnc := .lutIndex 8
    blockScaleEnc := .f16
    mode := .codebookLut }

/-! ## Binary32 dequantization semantics -/

/-- IEEE 754 binary32 RNE multiply (`Float.mulR`). -/
@[inline] def mulF32 (a b : UInt64) : UInt64 :=
  Float.mulR .float (Float.roundE .float) a b

/-- IEEE 754 binary32 RNE add (`Float.addR`). -/
@[inline] def addF32 (a b : UInt64) : UInt64 :=
  Float.addR .float (Float.roundE .float) a b

/-- IEEE 754 binary32 RNE subtract (`a + (-b)`). -/
@[inline] def subF32 (a b : UInt64) : UInt64 :=
  Float.addR .float (Float.roundE .float) a (b ^^^ Float.signBit .float)

/-- True when a binary32 bit pattern is finite (neither NaN nor ±Inf). -/
@[inline] def isFiniteF32 (x : UInt64) : Bool :=
  !Float.isNaN .float x && !Float.isInf .float x

/-- Evaluate the block dequantization formula of `spec` in binary32 given already-decoded binary32
operands `(qBits, blockScaleBits, superScaleBits, globalScaleBits, zpOrMinBits)`. -/
def dequantF32 (spec : QuantBlockSpec)
    (qBits blockScaleBits superScaleBits globalScaleBits zpOrMinBits : UInt64) : UInt64 :=
  match spec.mode with
  | .nvfp4TwoTier => mulF32 (mulF32 qBits blockScaleBits) globalScaleBits
  | .nvfp4ThreeTier => mulF32 (mulF32 (mulF32 qBits blockScaleBits) superScaleBits) globalScaleBits
  | .affineSubZp => mulF32 (subF32 qBits zpOrMinBits) blockScaleBits
  | .affineAddMin => addF32 (mulF32 qBits blockScaleBits) zpOrMinBits
  | .codebookLut => mulF32 qBits blockScaleBits

end AIRLean.Sem.QuantFormat
