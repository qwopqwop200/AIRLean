import AIRLean.Sem.QuantFormatDefs

/-!
# Unified Quantized Format Specification (`QuantFormat`)

Exhaustive bit-level theorems for unsigned `UE4M3`, OCP FP6 `E2M3`/`E3M2`, and zero-scale
preservation across all `QuantBlockSpec` modes.
-/

namespace AIRLean.Sem.QuantFormat
open AIRLean.IR AIRLean.Sem AIRLean.Sem.PackedFloat

private def checkTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkTree d base p && checkTree d (base + 2 ^ d) p

private theorem checkTree_spec : ∀ {d base : Nat} {p : Nat → Bool},
    checkTree d base p = true → ∀ k, base ≤ k → k < base + 2 ^ d → p k = true
  | 0, base, _, h, k, hlo, hhi => by simp only [show k = base by omega]; exact h
  | d + 1, base, p, h, k, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : k < base + 2 ^ d
    · exact checkTree_spec h.1 k hlo hlt
    · exact checkTree_spec h.2 k (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem checkTree_fin {d n : Nat} (p : Nat → Bool) (b : Fin n) (hn : n ≤ 2 ^ d)
    (h : checkTree d 0 p = true) : p b.val = true :=
  checkTree_spec h b.val (Nat.zero_le _) (by have := b.isLt; omega)

theorem fp8UE4M3_nonnan :
    ∀ b : Fin 256, Float.isNaN .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false :=
  fun b => (Bool.not_eq_true' _).mp (checkTree_fin (d := 8)
    (fun k => !Float.isNaN .float (fp8UE4M3ToF32 (UInt8.ofNat k))) b (by omega) (by decide))

theorem fp8UE4M3_nonneg :
    ∀ b : Fin 256, Float.neg .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false :=
  fun b => (Bool.not_eq_true' _).mp (checkTree_fin (d := 8)
    (fun k => !Float.neg .float (fp8UE4M3ToF32 (UInt8.ofNat k))) b (by omega) (by decide))

theorem fp8UE4M3_finite :
    ∀ b : Fin 256, Float.isInf .float (fp8UE4M3ToF32 (UInt8.ofNat b.val)) = false :=
  fun b => (Bool.not_eq_true' _).mp (checkTree_fin (d := 8)
    (fun k => !Float.isInf .float (fp8UE4M3ToF32 (UInt8.ofNat k))) b (by omega) (by decide))

theorem fp8UE4M3_roundtrip :
    ∀ b : Fin 128, f32ToFp8UE4M3 (fp8UE4M3ToF32 (UInt8.ofNat b.val)) 0 = UInt8.ofNat b.val :=
  fun b => beq_iff_eq.1 (checkTree_fin (d := 7)
    (fun k => f32ToFp8UE4M3 (fp8UE4M3ToF32 (UInt8.ofNat k)) 0 == UInt8.ofNat k) b (by omega) (by decide))

theorem ue4m3_vs_e4m3_differs_on_high_bit :
    ∀ b : Fin 256, 128 ≤ b.val →
      fp8UE4M3ToF32 (UInt8.ofNat b.val) ≠ PackedFloat.fp8E4M3ToF32 (UInt8.ofNat b.val) := fun b hb => by
  have h := checkTree_fin (d := 8) (fun k =>
      decide (k < 128) || (fp8UE4M3ToF32 (UInt8.ofNat k) != PackedFloat.fp8E4M3ToF32 (UInt8.ofNat k)))
    b (by omega) (by decide)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h; exact h.resolve_left (by omega)

theorem ue4m3_agrees_e4m3_low_finite :
    ∀ b : Fin 127,
      fp8UE4M3ToF32 (UInt8.ofNat b.val) = PackedFloat.fp8E4M3ToF32 (UInt8.ofNat b.val) := fun b => by
  have h := checkTree_fin (d := 7) (fun k =>
      decide (k ≥ 127) || (fp8UE4M3ToF32 (UInt8.ofNat k) == PackedFloat.fp8E4M3ToF32 (UInt8.ofNat k)))
    b (by omega) (by decide)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h.resolve_left (by have := b.isLt; omega)

theorem fp6E2M3_nonnan : ∀ b : Fin 64, Float.isNaN .float (fp6E2M3ToF32 (UInt8.ofNat b.val)) = false := by decide
theorem fp6E3M2_nonnan : ∀ b : Fin 64, Float.isNaN .float (fp6E3M2ToF32 (UInt8.ofNat b.val)) = false := by decide
theorem fp6E2M3_finite : ∀ b : Fin 64, Float.isInf .float (fp6E2M3ToF32 (UInt8.ofNat b.val)) = false := by decide
theorem fp6E3M2_finite : ∀ b : Fin 64, Float.isInf .float (fp6E3M2ToF32 (UInt8.ofNat b.val)) = false := by decide

private theorem roundE_f32_zero_isZero (s : Bool) (e : Int) :
    Float.isZero .float (Float.roundE .float s 0 e false) = true := by
  simp only [Float.roundE, Float.roundG, beq_self_eq_true, ↓reduceIte]; cases s <;> decide

private theorem and_submask_eq_zero {x m k : UInt64} (hx : x &&& m = 0) (hmk : m &&& k = k) :
    x &&& k = 0 := by rw [← hmk, ← UInt64.and_assoc, hx, UInt64.zero_and]

private theorem isZero_f32_props {x : UInt64} (hx : Float.isZero .float x = true) :
    Float.isNaN .float x = false ∧ Float.isInf .float x = false ∧ Float.mant .float x = 0 := by
  simp only [Float.isZero, Float.absMask, beq_iff_eq] at hx
  exact ⟨by simp only [Float.isNaN, Float.absMask, Float.infBits, hx]; decide,
    by simp only [Float.isInf, Float.absMask, Float.infBits, hx]; decide,
    by simp only [Float.mant, Float.infBits, Float.fracMask,
        and_submask_eq_zero hx (k := 0x7F800000) (by decide),
        and_submask_eq_zero hx (k := 0x7FFFFF) (by decide)]; decide⟩

theorem mulF32_zero_right {x : UInt64} (hx : isFiniteF32 x = true) :
    Float.isZero .float (mulF32 x 0) = true := by
  simp only [isFiniteF32, Bool.and_eq_true, Bool.not_eq_true'] at hx
  have hz := isZero_f32_props (x := 0) (by decide)
  unfold mulF32 Float.mulR
  simp only [hx.1, hx.2, hz.1, hz.2.1, hz.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, UInt64.mul_zero]
  exact roundE_f32_zero_isZero _ _

theorem mulF32_zero_left {x y : UInt64} (hx : Float.isZero .float x = true) (hy : isFiniteF32 y = true) :
    Float.isZero .float (mulF32 x y) = true := by
  have hxFin := isZero_f32_props hx
  simp only [isFiniteF32, Bool.and_eq_true, Bool.not_eq_true'] at hy
  unfold mulF32 Float.mulR
  simp only [hxFin.1, hxFin.2.1, hxFin.2.2, hy.1, hy.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, UInt64.zero_mul]
  exact roundE_f32_zero_isZero _ _

theorem addF32_zero_right {x : UInt64} (hx : Float.isZero .float x = true) :
    Float.isZero .float (addF32 x 0) = true := by
  have hxFin := isZero_f32_props hx; have hz := isZero_f32_props (x := 0) (by decide)
  unfold addF32 Float.addR
  simp only [hxFin.1, hxFin.2.1, hz.1, hz.2.1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Float.addFin, hxFin.2.2, hz.2.2, beq_self_eq_true]
  exact roundE_f32_zero_isZero _ _

theorem quantFormat_scale_zero_preserves_zero (spec : QuantBlockSpec)
    (qBits superScaleBits globalScaleBits : UInt64)
    (hq : isFiniteF32 qBits = true) (hsub : isFiniteF32 (subF32 qBits 0) = true)
    (hsup : isFiniteF32 superScaleBits = true) (hglob : isFiniteF32 globalScaleBits = true) :
    Float.isZero .float (dequantF32 spec qBits 0 superScaleBits globalScaleBits 0) = true := by
  unfold dequantF32; cases spec.mode with
  | nvfp4TwoTier => exact mulF32_zero_left (mulF32_zero_right hq) hglob
  | nvfp4ThreeTier => exact mulF32_zero_left (mulF32_zero_left (mulF32_zero_right hq) hsup) hglob
  | affineSubZp => exact mulF32_zero_right hsub
  | affineAddMin => exact addF32_zero_right (mulF32_zero_right hq)
  | codebookLut => exact mulF32_zero_right hq

end AIRLean.Sem.QuantFormat
