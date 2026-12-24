import AIRLean.Overflow.KnownBits

/-!
# Exact `bitReverse` Known-Bits & Range Transfer (`AIRLean.Overflow.BitRevKnownBits`)

Proves bit-exact `KnownBits` soundness and logical-right-shift range upper bounds for
`BitVec.reverse` (`air.reverse_bits.*` / Metal `reverse_bits`), enabling formal verification
of large-N radix-2/4 FFT bit-reversal permutation indices and twiddle-table lookups:

* `bitrev_knownBits_sound`: reversing `zeroMask` and `oneMask` is sound for `BitVec.reverse`.
* `bitrev_involutive`: `bitReverse (bitReverse x) = x`.
* `bitrev_lshr_lt_pow2`: for any `x : BitVec w` and `k ≤ w`,
  `((bitReverse x) >>> k).toNat < 2 ^ (w - k)`.
* `bitrev_fft_index_bound`: for any 32-bit index `idx : BitVec 32` and `log2N ≤ 32`,
  `(bitReverse idx >>> (32 - log2N)).toNat < 2 ^ log2N`.
-/

namespace AIRLean.Overflow.BitRevKnownBits

open AIRLean

/-- Bit-reversal on a `w`-bit bitvector (matches MSL `reverse_bits` / `llvm.bitreverse`). -/
def bitReverse {w : Nat} (x : BitVec w) : BitVec w :=
  x.reverse

/-- `KnownBits` transfer function for `bitReverse`: reverse both `zeroMask` and `oneMask`. -/
def knownBitsBitReverse {w : Nat} (kb : KnownBits w) : KnownBits w :=
  ⟨bitReverse kb.zeroMask, bitReverse kb.oneMask⟩

/-- Bit-reversal maps LSB index `i < w` to LSB index `w - 1 - i`. -/
theorem getLsbD_bitReverse {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) :
    (bitReverse x).getLsbD i = x.getLsbD (w - 1 - i) := by
  unfold bitReverse
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
  simp [hi]

/-- `bitReverse` is an involution (`bitReverse (bitReverse x) = x`). -/
theorem bitrev_involutive {w : Nat} (x : BitVec w) :
    bitReverse (bitReverse x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : w - 1 - i < w := by omega
  rw [getLsbD_bitReverse _ i hi, getLsbD_bitReverse _ (w - 1 - i) h1]
  have h2 : w - 1 - (w - 1 - i) = i := by omega
  rw [h2]

/-- **Known-bits soundness for `bitReverse`**: reversing `zeroMask` and `oneMask` preserves
`KnownBits.Sound` exactly. -/
theorem bitrev_knownBits_sound {w : Nat} {kb : KnownBits w} {x : BitVec w}
    (h : KnownBits.Sound kb x) :
    KnownBits.Sound (knownBitsBitReverse kb) (bitReverse x) := by
  rw [KnownBits.sound_iff_bits] at h ⊢
  refine ⟨fun i hi hz => ?_, fun i hi ho => ?_⟩
  · have hj : w - 1 - i < w := by omega
    simp only [knownBitsBitReverse] at hz
    rw [getLsbD_bitReverse kb.zeroMask i hi] at hz
    rw [getLsbD_bitReverse x i hi]
    exact h.1 (w - 1 - i) hj hz
  · have hj : w - 1 - i < w := by omega
    simp only [knownBitsBitReverse] at ho
    rw [getLsbD_bitReverse kb.oneMask i hi] at ho
    rw [getLsbD_bitReverse x i hi]
    exact h.2 (w - 1 - i) hj ho

/-- Combined `KnownBits` transfer for `bitReverse(x) >>> k` (FFT bit-reversal permutation index). -/
theorem bitrev_lshr_knownBits_sound {w : Nat} {kb : KnownBits w} {x : BitVec w} (k : Nat)
    (h : KnownBits.Sound kb x) :
    KnownBits.Sound (KnownBits.lshr (knownBitsBitReverse kb) k) (bitReverse x >>> k) :=
  KnownBits.sound_lshr k (bitrev_knownBits_sound h)

/-- **FFT bit-reversal shift upper bound**: for any `x : BitVec w` and `k ≤ w`,
`(bitReverse x >>> k).toNat < 2 ^ (w - k)`. -/
theorem bitrev_lshr_lt_pow2 {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (bitReverse x >>> k).toNat < 2 ^ (w - k) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt : (bitReverse x).toNat < 2 ^ w := (bitReverse x).isLt
  have hpow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at hlt
  exact Nat.div_lt_of_lt_mul hlt

/-- **32-bit FFT index safety corollary**: for any `log2N ≤ 32`,
`(bitReverse idx >>> (32 - log2N)).toNat < 2 ^ log2N`. -/
theorem bitrev_fft_index_bound (idx : BitVec 32) (log2N : Nat) (hlog : log2N ≤ 32) :
    (bitReverse idx >>> (32 - log2N)).toNat < 2 ^ log2N := by
  have h := bitrev_lshr_lt_pow2 idx (32 - log2N) (by omega)
  have heq : 32 - (32 - log2N) = log2N := by omega
  rw [heq] at h
  exact h

/-- `uMax` upper bound via `KnownBits.lshr (knownBitsBitReverse (KnownBits.top w)) k`. -/
theorem bitrev_lshr_uMax_bound {w : Nat} (x : BitVec w) (k : Nat) :
    (bitReverse x >>> k).toNat ≤ (KnownBits.lshr (knownBitsBitReverse (KnownBits.top w)) k).uMax :=
  KnownBits.sound_uMax (bitrev_lshr_knownBits_sound k (KnownBits.sound_top x))

end AIRLean.Overflow.BitRevKnownBits
