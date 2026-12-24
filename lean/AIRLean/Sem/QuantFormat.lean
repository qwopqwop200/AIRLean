import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat

/-!
# Unified Quantized Format Specification (`QuantFormat`)

Exact bit-level decoders, encoders, and block-dequantization specifications for modern GPU
quantization formats used in MLX, PyTorch MPS, and llama.cpp/ggml:

1. **NVFP4 Unsigned `UE4M3` block scale** (`fp8UE4M3ToF32` / `f32ToFp8UE4M3`):
   * 4 exponent bits (bias 7) and 3 mantissa bits, unsigned (no sign bit, no NaN/Inf).
   * Low 7 bits (`0x00..0x7E`) match positive finite OCP `FP8 E4M3FN` bit-for-bit; `0x7F` encodes
     finite `480.0` (`0x43F00000`) instead of NaN; bytes with bit 7 set (`0x80..0xFF`) never become
     negative or NaN — directly exposing the signed-`E4M3` vs unsigned-`UE4M3` scale bug class.
2. **OCP FP6 `E2M3` and `E3M2`** (`fp6E2M3ToF32`, `fp6E3M2ToF32`):
   * 6-bit floating-point formats per OCP Microscaling (MX) v1.0 (no NaN, no Inf).
   * `E2M3`: 1 sign + 2 exp (bias 1) + 3 mant, max finite `±7.5`.
   * `E3M2`: 1 sign + 3 exp (bias 3) + 2 mant, max finite `±28.0`.
3. **Declarative `QuantBlockSpec`**:
   * Covers NVFP4 2-tier and 3-tier scaling (`blockScale` + `globalScale` / `superScale`),
     affine `(q - zp) * scale` and `q * scale + min`, and codebook/LUT (`IQ2` / `IQ4`) schemes.

## Headline theorems
* `fp8UE4M3_nonnan` — exhaustive 256-entry proof that `fp8UE4M3ToF32` never produces NaN.
* `fp8UE4M3_nonneg` — exhaustive 256-entry proof that `fp8UE4M3ToF32` is always non-negative.
* `fp8UE4M3_roundtrip` — exact 128-entry decode-encode roundtrip for `0x00..0x7F`.
* `fp6E2M3_nonnan`, `fp6E3M2_nonnan` — exhaustive 64-entry non-NaN proofs for OCP FP6.
* `ue4m3_vs_e4m3_differs_on_high_bit` — proves signed `E4M3` and unsigned `UE4M3` disagree on
  every byte with bit 7 set (`b ≥ 128`).
* `quantFormat_scale_zero_preserves_zero` — proves zero block scale preserves zero output across
  all `QuantBlockSpec` modes for finite payloads.
-/

namespace AIRLean.Sem.QuantFormat

open AIRLean.IR
open AIRLean.Sem
open AIRLean.Sem.PackedFloat

/-! ## Binary-tree exhaustive checker helper (kernel-checked `decide`, no `native_decide`) -/

private def checkTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkTree d base p && checkTree d (base + 2 ^ d) p

private theorem checkTree_spec : ∀ {d base : Nat} {p : Nat → Bool},
    checkTree d base p = true → ∀ k, base ≤ k → k < base + 2 ^ d → p k = true
  | 0, base, p, h, k, hlo, hhi => by
    have hk : k = base := by omega
    subst hk; exact h
  | d + 1, base, p, h, k, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : k < base + 2 ^ d
    · exact checkTree_spec h.1 k hlo hlt
    · have hhi' : k < (base + 2 ^ d) + 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
        omega
      exact checkTree_spec h.2 k (by omega) hhi'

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

/-! ## Exhaustive 256-entry (`UE4M3`) and 64-entry (`FP6`) proofs -/

/-- **Exhaustive 256-entry `UE4M3` non-NaN theorem**: every byte `0..255` decodes to a non-NaN
binary32 value. -/
theorem fp8UE4M3_nonnan :
    ∀ b : Fin 256, Float.isNaN .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false := by
  have hall : checkTree 8 0 (fun k =>
      !Float.isNaN .float (fp8UE4M3ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.not_eq_true'] at h
  exact h

/-- **Exhaustive 256-entry `UE4M3` non-negativity theorem**: every byte `0..255` decodes to a
non-negative (`sign = 0`) binary32 value. -/
theorem fp8UE4M3_nonneg :
    ∀ b : Fin 256, Float.neg .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false := by
  have hall : checkTree 8 0 (fun k =>
      !Float.neg .float (fp8UE4M3ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.not_eq_true'] at h
  exact h

/-- **Exhaustive 256-entry `UE4M3` finiteness theorem**: no byte decodes to `±Inf`. -/
theorem fp8UE4M3_finite :
    ∀ b : Fin 256, Float.isInf .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false := by
  have hall : checkTree 8 0 (fun k =>
      !Float.isInf .float (fp8UE4M3ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.not_eq_true'] at h
  exact h

/-- Every canonical 7-bit `UE4M3` scale code (`0x00..0x7F`) round-trips exactly through f32 decode
and RNE encode. -/
theorem fp8UE4M3_roundtrip :
    ∀ b : Fin 128, f32ToFp8UE4M3 (fp8UE4M3ToF32 (UInt8.ofNat b.val)) 0 = UInt8.ofNat b.val := by
  have hall : checkTree 7 0 (fun k =>
      f32ToFp8UE4M3 (fp8UE4M3ToF32 (UInt8.ofNat k)) 0 == UInt8.ofNat k) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simpa [beq_iff_eq] using h

/-- **Signed-vs-unsigned scale bug theorem**: on every byte with bit 7 set (`b ≥ 128`), unsigned
`UE4M3` and signed `E4M3FN` disagree (`fp8UE4M3ToF32 b ≠ fp8E4M3ToF32 b`), because signed `E4M3FN`
interprets bit 7 as a negative sign (or NaN at `0xFF`), whereas `UE4M3` is strictly non-negative
and finite. -/
theorem ue4m3_vs_e4m3_differs_on_high_bit :
    ∀ b : Fin 256, 128 ≤ b.val →
      fp8UE4M3ToF32 (UInt8.ofNat b.val) ≠ PackedFloat.fp8E4M3ToF32 (UInt8.ofNat b.val) := by
  have hall : checkTree 8 0 (fun k =>
      decide (k < 128) ||
        (fp8UE4M3ToF32 (UInt8.ofNat k) != PackedFloat.fp8E4M3ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b hb
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by simp [b.isLt])
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact h.resolve_left (by omega)

/-- On every low-bit finite byte (`0x00..0x7E`), `UE4M3` and signed `E4M3FN` agree bit-for-bit. -/
theorem ue4m3_agrees_e4m3_low_finite :
    ∀ b : Fin 127,
      fp8UE4M3ToF32 (UInt8.ofNat b.val) = PackedFloat.fp8E4M3ToF32 (UInt8.ofNat b.val) := by
  have hall : checkTree 7 0 (fun k =>
      decide (k ≥ 127) ||
        (fp8UE4M3ToF32 (UInt8.ofNat k) == PackedFloat.fp8E4M3ToF32 (UInt8.ofNat k))) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by have := b.isLt; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.resolve_left (by have := b.isLt; omega)

/-- **Exhaustive 64-entry OCP FP6 `E2M3` non-NaN theorem**. -/
theorem fp6E2M3_nonnan :
    ∀ b : Fin 64, Float.isNaN .float (fp6E2M3ToF32 (UInt8.ofNat b.val)) = false := by
  decide

/-- **Exhaustive 64-entry OCP FP6 `E3M2` non-NaN theorem**. -/
theorem fp6E3M2_nonnan :
    ∀ b : Fin 64, Float.isNaN .float (fp6E3M2ToF32 (UInt8.ofNat b.val)) = false := by
  decide

/-- **Exhaustive 64-entry OCP FP6 `E2M3` finiteness theorem**. -/
theorem fp6E2M3_finite :
    ∀ b : Fin 64, Float.isInf .float (fp6E2M3ToF32 (UInt8.ofNat b.val)) = false := by
  decide

/-- **Exhaustive 64-entry OCP FP6 `E3M2` finiteness theorem**. -/
theorem fp6E3M2_finite :
    ∀ b : Fin 64, Float.isInf .float (fp6E3M2ToF32 (UInt8.ofNat b.val)) = false := by
  decide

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

/-! ## Binary32 dequantization semantics & scale-zero theorem -/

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

private theorem isNaN_zero_f32 : Float.isNaN .float 0 = false := by decide
private theorem isInf_zero_f32 : Float.isInf .float 0 = false := by decide
private theorem mant_zero_f32 : Float.mant .float 0 = 0 := by decide

private theorem roundE_f32_zero_isZero (s : Bool) (e : Int) :
    Float.isZero .float (Float.roundE .float s 0 e false) = true := by
  simp only [Float.roundE, Float.roundG, beq_self_eq_true, ↓reduceIte]
  cases s <;> decide

private theorem roundE_f32_zero_isFinite (s : Bool) (e : Int) :
    isFiniteF32 (Float.roundE .float s 0 e false) = true := by
  simp only [Float.roundE, Float.roundG, beq_self_eq_true, ↓reduceIte]
  cases s <;> decide

private theorem mask_abs_inf_f32 : ((0x7FFFFFFF : UInt64) &&& 0x7F800000) = 0x7F800000 := by decide
private theorem mask_abs_frac_f32 : ((0x7FFFFFFF : UInt64) &&& 0x7FFFFF) = 0x7FFFFF := by decide

private theorem isZero_f32_props {x : UInt64} (hx : Float.isZero .float x = true) :
    Float.isNaN .float x = false ∧ Float.isInf .float x = false ∧ Float.mant .float x = 0 := by
  simp only [Float.isZero, Float.absMask, beq_iff_eq] at hx
  have hlo : x &&& 0x7FFFFFFF = 0 := hx
  have hinf : x &&& 0x7F800000 = 0 := by
    have h1 : (x &&& 0x7FFFFFFF) &&& 0x7F800000 = 0 := by rw [hlo]; rfl
    rw [UInt64.and_assoc, mask_abs_inf_f32] at h1
    exact h1
  have hfrac : x &&& 0x7FFFFF = 0 := by
    have h1 : (x &&& 0x7FFFFFFF) &&& 0x7FFFFF = 0 := by rw [hlo]; rfl
    rw [UInt64.and_assoc, mask_abs_frac_f32] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Float.isNaN, Float.absMask, Float.infBits, hlo]; decide
  · simp only [Float.isInf, Float.absMask, Float.infBits, hlo]; decide
  · simp only [Float.mant, Float.infBits, Float.fracMask, hinf, hfrac]; decide

/-- Multiplying any finite binary32 value by `+0.0` produces a zero (`±0.0`). -/
theorem mulF32_zero_right {x : UInt64} (hx : isFiniteF32 x = true) :
    Float.isZero .float (mulF32 x 0) = true := by
  simp only [isFiniteF32, Bool.and_eq_true, Bool.not_eq_true'] at hx
  unfold mulF32 Float.mulR
  simp only [hx.1, hx.2, isNaN_zero_f32, isInf_zero_f32, mant_zero_f32,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, UInt64.mul_zero]
  exact roundE_f32_zero_isZero _ _

/-- Multiplying any zero (`±0.0`) by a finite binary32 value produces a zero (`±0.0`). -/
theorem mulF32_zero_left {x y : UInt64} (hx : Float.isZero .float x = true)
    (hy : isFiniteF32 y = true) :
    Float.isZero .float (mulF32 x y) = true := by
  have hxFin := isZero_f32_props hx
  simp only [isFiniteF32, Bool.and_eq_true, Bool.not_eq_true'] at hy
  unfold mulF32 Float.mulR
  simp only [hxFin.1, hxFin.2.1, hxFin.2.2, hy.1, hy.2,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, UInt64.zero_mul]
  exact roundE_f32_zero_isZero _ _

/-- Adding `+0.0` to any binary32 zero (`±0.0`) produces a zero (`±0.0`). -/
theorem addF32_zero_right {x : UInt64} (hx : Float.isZero .float x = true) :
    Float.isZero .float (addF32 x 0) = true := by
  have hxFin := isZero_f32_props hx
  unfold addF32 Float.addR
  simp only [hxFin.1, hxFin.2.1, isNaN_zero_f32, isInf_zero_f32,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, Float.addFin, hxFin.2.2, mant_zero_f32,
    beq_self_eq_true]
  exact roundE_f32_zero_isZero _ _

/-- **Zero-scale preservation theorem**: across every `QuantBlockSpec` mode (`nvfp4TwoTier`,
`nvfp4ThreeTier`, `affineSubZp`, `affineAddMin`, `codebookLut`), when `blockScaleBits = 0` (`+0.0`),
`zpOrMinBits = 0`, the payload `qBits` (and `q - zp` for `affineSubZp`) is finite, and the
higher-tier scales are finite, `dequantF32` always produces a binary32 zero (`±0.0`). -/
theorem quantFormat_scale_zero_preserves_zero (spec : QuantBlockSpec)
    (qBits superScaleBits globalScaleBits : UInt64)
    (hq : isFiniteF32 qBits = true)
    (hsub : isFiniteF32 (subF32 qBits 0) = true)
    (hsup : isFiniteF32 superScaleBits = true)
    (hglob : isFiniteF32 globalScaleBits = true) :
    Float.isZero .float (dequantF32 spec qBits 0 superScaleBits globalScaleBits 0) = true := by
  unfold dequantF32
  cases spec.mode with
  | nvfp4TwoTier =>
    exact mulF32_zero_left (mulF32_zero_right hq) hglob
  | nvfp4ThreeTier =>
    exact mulF32_zero_left (mulF32_zero_left (mulF32_zero_right hq) hsup) hglob
  | affineSubZp =>
    exact mulF32_zero_right hsub
  | affineAddMin =>
    exact addF32_zero_right (mulF32_zero_right hq)
  | codebookLut =>
    exact mulF32_zero_right hq

end AIRLean.Sem.QuantFormat
