import AIRLean.Sem.QuantFormatDefs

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

/-! ## Binary32 dequantization scale-zero theorem -/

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
