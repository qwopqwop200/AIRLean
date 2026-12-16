import AIRLean.Rec.Sha256

/-!
# Verification of `AIRLean.Rec.Sha256` (`#76 D11`)

Proves:
- FIPS 180-4 bit-level round identities (`ch_eq`, `maj_eq`, `rotr_spec`),
- big-endian word packing (`word_big_endian`),
- digest length and hex-digit invariants (`finish_size`, `hash_size`, `hexDigit_valid`),
- kernel-checked NIST FIPS 180-4 compression vectors on `Sha256.rounds` / `Sha256.block`
  (`block_eq_compressWords`, `nist_empty_block`, `nist_abc_block`, `nist_448bit_blocks`,
  `nist_896bit_blocks`),
using only Lean's kernel and the three standard axioms (no `native_decide` or `bv_decide`).
-/

namespace AIRLean.Rec.Sha256Proof
open AIRLean.Rec.Sha256

/-! ## FIPS 180-4 round identities -/

/-- The optimised choice expression `g ^^^ (e &&& (f ^^^ g))` used in `Sha256.rounds` equals
FIPS 180-4 `Ch(e, f, g) = (e &&& f) ^^^ (~~~e &&& g)` for every 32-bit triple. -/
theorem ch_eq (e f g : UInt32) :
    (g ^^^ (e &&& (f ^^^ g))) = ((e &&& f) ^^^ (~~~e &&& g)) := by
  apply UInt32.eq_of_toBitVec_eq
  ext i
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases e.toBitVec[i] <;> cases f.toBitVec[i] <;> cases g.toBitVec[i] <;> rfl

/-- The optimised majority expression `(a &&& b) ||| (c &&& (a ||| b))` used in `Sha256.rounds`
equals FIPS 180-4 `Maj(a, b, c) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)` for every 32-bit triple. -/
theorem maj_eq (a b c : UInt32) :
    ((a &&& b) ||| (c &&& (a ||| b))) = (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c)) := by
  apply UInt32.eq_of_toBitVec_eq
  ext i
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_xor,
    BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

/-- `rotr x n` equals the 32-bit right rotation for every shift `0 < n < 32` used by SHA-256
(`2, 6, 7, 11, 13, 17, 18, 19, 22, 25`). -/
theorem rotr_spec (x : UInt32) (n : UInt32) (hlo : 0 < n.toNat) (hhi : n.toNat < 32) :
    (rotr x n).toBitVec = x.toBitVec.rotateRight n.toNat := by
  unfold rotr
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hle : n ≤ (32 : UInt32) := by change n.toNat ≤ 32; omega
  have hsub : ((32 : UInt32) - n).toNat = 32 - n.toNat := by
    simpa using UInt32.toNat_sub_of_le (32 : UInt32) n hle
  have hn : n.toNat % 32 = n.toNat := Nat.mod_eq_of_lt hhi
  have hsm : ((32 : UInt32) - n).toNat % 32 = 32 - n.toNat := by
    rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getLsbD_or, BitVec.getLsbD_rotateRight,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.toNat_umod,
    UInt32.toNat_toBitVec, h32, hn, hsm]
  by_cases hi : i < 32
  · by_cases hlt : i < 32 - n.toNat
    · simp [hi, hlt, Nat.add_comm]
    · simp [hi, hlt, BitVec.getLsbD_of_ge _ _ (show 32 ≤ n.toNat + i by omega)]
  · simp [hi]

/-- `word b i h` packs four bytes in big-endian order: byte `b[i]` in bits 24..31,
`b[i+1]` in bits 16..23, `b[i+2]` in bits 8..15, and `b[i+3]` in bits 0..7. -/
theorem word_big_endian (b : ByteArray) (i : Nat) (h : i + 4 ≤ b.size) :
    ((word b i h >>> 24).toUInt8 = b[i] ∧
     (word b i h >>> 16).toUInt8 = b[i + 1] ∧
     (word b i h >>> 8).toUInt8 = b[i + 2] ∧
     (word b i h).toUInt8 = b[i + 3]) := by
  unfold word
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k
    simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.ushiftRight_eq',
      BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.toNat_umod]
    by_cases hk : k < 8
    · simp [hk, show ¬ (24 + k < 24) by omega, show ¬ (16 + k < 16) by omega,
        show ¬ (8 + k < 8) by omega, show 16 + k < 24 by omega, show 8 + k < 16 by omega,
        show 8 + k < 24 by omega, show k < 16 by omega, show k < 24 by omega,
        show k < 32 by omega, show 8 + k < 32 by omega, show 16 + k < 32 by omega,
        show 24 + k < 32 by omega,
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 8 + k by omega),
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 16 + k by omega),
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 24 + k by omega),
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 24 + k - 16 by omega),
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 24 + k - 8 by omega),
        BitVec.getLsbD_of_ge _ _ (show 8 ≤ 16 + k - 8 by omega)]
    · simp [hk, BitVec.getLsbD_of_ge _ _ (show 8 ≤ k by omega)]
  }

/-! ## Output length and hex-digit invariants -/

/-- `H8.toBytes` always produces 32 bytes. -/
theorem toBytes_size (h : H8) : h.toBytes.size = 32 := by
  unfold H8.toBytes pushWord
  have hempty : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  simp [ByteArray.size_push, hempty]

/-- `State.finish` always emits a 32-byte (256-bit) digest. -/
theorem finish_size (s : State) : s.finish.size = 32 := by
  unfold State.finish
  dsimp only [Id.run]
  exact toBytes_size _

/-- `Sha256.hash` always emits a 32-byte (256-bit) digest. -/
theorem hash_size (b : ByteArray) : (Sha256.hash b).size = 32 :=
  finish_size (init.update b)

/-- Every nibble `< 16` maps to a lowercase ASCII hexadecimal digit (`'0'..'9'` or `'a'..'f'`). -/
theorem hexDigit_valid (n : UInt8) (h : n.toNat < 16) :
    ('0' ≤ hexDigit n ∧ hexDigit n ≤ '9') ∨ ('a' ≤ hexDigit n ∧ hexDigit n ≤ 'f') := by
  have heq : n = UInt8.ofNat n.toNat := (UInt8.ofNat_toNat).symm
  rw [heq]
  match hm : n.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

/-! ## Kernel-checked NIST FIPS 180-4 compression vectors -/

/-- One SHA-256 block compression from 16 big-endian 32-bit words, identical to `Sha256.block`. -/
def compressWords (s : H8) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : H8 :=
  let r := rounds 0 s.a s.b s.c s.d s.e s.f s.g s.h
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  ⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩

/-- `Sha256.block` equals `compressWords` applied to the 16 big-endian words of the 64-byte slice. -/
theorem block_eq_compressWords (s : H8) (b : ByteArray) (off : Nat) (h : off + 64 ≤ b.size) :
    block s b off h = compressWords s
      (word b off (by omega)) (word b (off + 4) (by omega))
      (word b (off + 8) (by omega)) (word b (off + 12) (by omega))
      (word b (off + 16) (by omega)) (word b (off + 20) (by omega))
      (word b (off + 24) (by omega)) (word b (off + 28) (by omega))
      (word b (off + 32) (by omega)) (word b (off + 36) (by omega))
      (word b (off + 40) (by omega)) (word b (off + 44) (by omega))
      (word b (off + 48) (by omega)) (word b (off + 52) (by omega))
      (word b (off + 56) (by omega)) (word b (off + 60) (by omega)) :=
  rfl

set_option maxRecDepth 8192 in
/-- NIST FIPS 180-4 vector: empty message `""` (1 padded block). -/
theorem nist_empty_block :
    compressWords H0 0x80000000 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      ⟨0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924,
       0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855⟩ := rfl

set_option maxRecDepth 8192 in
/-- NIST FIPS 180-4 vector: `"abc"` (1 padded block, 24 bits). -/
theorem nist_abc_block :
    compressWords H0 0x61626380 0 0 0 0 0 0 0 0 0 0 0 0 0 0 24 =
      ⟨0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
       0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad⟩ := rfl

set_option maxRecDepth 16384 in
/-- NIST FIPS 180-4 448-bit vector (`"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`,
2 padded blocks across the 56-byte boundary). -/
theorem nist_448bit_blocks :
    let h1 := compressWords H0
      0x61626364 0x62636465 0x63646566 0x64656667
      0x65666768 0x66676869 0x6768696a 0x68696a6b
      0x696a6b6c 0x6a6b6c6d 0x6b6c6d6e 0x6c6d6e6f
      0x6d6e6f70 0x6e6f7071 0x80000000 0x00000000
    compressWords h1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 448 =
      ⟨0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039,
       0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1⟩ := rfl

set_option maxRecDepth 16384 in
/-- NIST FIPS 180-4 896-bit vector (`"abcdefghbcdefghicdefghij...nopqrstnopqrstu"`, 2 blocks). -/
theorem nist_896bit_blocks :
    let h1 := compressWords H0
      0x61626364 0x65666768 0x62636465 0x66676869
      0x63646566 0x6768696a 0x64656667 0x68696a6b
      0x65666768 0x696a6b6c 0x66676869 0x6a6b6c6d
      0x6768696a 0x6b6c6d6e 0x68696a6b 0x6c6d6e6f
    let h2 := compressWords h1
      0x696a6b6c 0x6d6e6f70 0x6a6b6c6d 0x6e6f7071
      0x6b6c6d6e 0x6f707172 0x6c6d6e6f 0x70717273
      0x6d6e6f70 0x71727374 0x6e6f7071 0x72737475
      0x80000000 0x00000000 0x00000000 0x00000380
    h2 =
      ⟨0xcf5b16a7, 0x78af8380, 0x036ce59e, 0x7b049237,
       0x0b249b11, 0xe8f07a51, 0xafac4503, 0x7afee9d1⟩ := rfl

end AIRLean.Rec.Sha256Proof
