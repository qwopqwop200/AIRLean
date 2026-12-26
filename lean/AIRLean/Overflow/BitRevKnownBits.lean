import AIRLean.Overflow.KnownBits

namespace AIRLean.Overflow.BitRevKnownBits
open AIRLean

def bitReverse {w : Nat} (x : BitVec w) : BitVec w := x.reverse
def knownBitsBitReverse {w : Nat} (kb : KnownBits w) : KnownBits w := ⟨bitReverse kb.zeroMask, bitReverse kb.oneMask⟩

theorem getLsbD_bitReverse {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) :
    (bitReverse x).getLsbD i = x.getLsbD (w - 1 - i) := by
  unfold bitReverse; rw [BitVec.getLsbD_reverse, BitVec.getMsbD]; simp [hi]

theorem bitrev_involutive {w : Nat} (x : BitVec w) : bitReverse (bitReverse x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bitReverse _ i hi, getLsbD_bitReverse _ (w - 1 - i) (by omega), show w - 1 - (w - 1 - i) = i by omega]

theorem bitrev_knownBits_sound {w : Nat} {kb : KnownBits w} {x : BitVec w}
    (h : KnownBits.Sound kb x) : KnownBits.Sound (knownBitsBitReverse kb) (bitReverse x) := by
  rw [KnownBits.sound_iff_bits] at h ⊢
  refine ⟨fun i hi hz => ?_, fun i hi ho => ?_⟩ <;> simp only [knownBitsBitReverse, getLsbD_bitReverse _ i hi] at *
  · exact h.1 (w - 1 - i) (by omega) hz
  · exact h.2 (w - 1 - i) (by omega) ho

theorem bitrev_lshr_knownBits_sound {w : Nat} {kb : KnownBits w} {x : BitVec w} (k : Nat)
    (h : KnownBits.Sound kb x) : KnownBits.Sound (KnownBits.lshr (knownBitsBitReverse kb) k) (bitReverse x >>> k) :=
  KnownBits.sound_lshr k (bitrev_knownBits_sound h)

theorem bitrev_lshr_lt_pow2 {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (bitReverse x >>> k).toNat < 2 ^ (w - k) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]; exact (bitReverse x).isLt)

theorem bitrev_fft_index_bound (idx : BitVec 32) (log2N : Nat) (hlog : log2N ≤ 32) :
    (bitReverse idx >>> (32 - log2N)).toNat < 2 ^ log2N := by
  simpa [show 32 - (32 - log2N) = log2N by omega] using bitrev_lshr_lt_pow2 idx (32 - log2N) (by omega)

theorem bitrev_lshr_uMax_bound {w : Nat} (x : BitVec w) (k : Nat) :
    (bitReverse x >>> k).toNat ≤ (KnownBits.lshr (knownBitsBitReverse (KnownBits.top w)) k).uMax :=
  KnownBits.sound_uMax (bitrev_lshr_knownBits_sound k (KnownBits.sound_top x))

end AIRLean.Overflow.BitRevKnownBits
