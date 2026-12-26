import AIRLean.Prove.FloatBV
import AIRLean.Prove.DagSem
import AIRLean.Prove.ProofUtil

/-!
# Soundness proofs for `Prove.FloatBV` (`V40c` / Wave 2C)

Proves that every `QF_BV` lowering in `AIRLean.Prove.FloatBV` (`fneg`, `fabs`, `fflush`, `fcmp`,
`fminmax`, `fsat`, `fclamp`, `fmax3`, `fmedian3`, `fpick`, `fstep`, `bf16ToF32`, `f32ToBf16`, and
the unified dispatcher `opq`) matches `Sem.Float` / `Sem.Group.fpick` bit for bit under every
consistent assignment (`Dag.Cons`), preserving `Dag.Sub`.
-/

namespace AIRLean.Prove.FloatBV
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Prove.ProofUtil

/-! ## Format constants and bit-vector helpers -/

private theorem signBit_lt (k : FKind) : (Sem.Float.signBit k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem absMask_lt (k : FKind) : (Sem.Float.absMask k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem infBits_lt (k : FKind) : (Sem.Float.infBits k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem one_lt (k : FKind) : (Sem.Float.one k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem qnan_lt (k : FKind) : (Sem.Float.qnan k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem inf_or_frac_eq_abs (k : FKind) :
    (Sem.Float.infBits k).toNat ||| (Sem.Float.fracMask k).toNat = (Sem.Float.absMask k).toNat := by cases k <;> decide
private theorem sgn_or_abs_eq_mask (k : FKind) :
    (Sem.Float.signBit k).toNat ||| (Sem.Float.absMask k).toNat = 2 ^ k.bits - 1 := by cases k <;> decide
private theorem half_pow (k : FKind) : (Sem.Float.signBit k).toNat = 2 ^ (k.bits - 1) := by cases k <;> decide
private theorem absMask_eq (k : FKind) : (Sem.Float.absMask k).toNat = 2 ^ (k.bits - 1) - 1 := by cases k <;> decide
private theorem signBit_add_absMask (k : FKind) :
    (Sem.Float.signBit k).toNat + (Sem.Float.absMask k).toNat + 1 = 2 ^ k.bits := by cases k <;> decide

private theorem bv_ofNat_u64 {w : Nat} (hw : w ≤ 64) {n : Nat} (hn : n < 2 ^ w) :
    (UInt64.ofNat n).toNat = n := u64_ofNat_toNat_of_lt hw hn

private theorem u64_and_absMask_lt (k : FKind) (x : UInt64) :
    (x &&& Sem.Float.absMask k).toNat < (Sem.Float.signBit k).toNat := by
  rw [u64_and_toNat, absMask_eq k, half_pow k, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

local instance (V : Nat → PBV) (a : Arg) : Decidable (holds V a) :=
  inferInstanceAs (Decidable ((a.val V 1).getLsbD 0 = true))

private theorem neg_iff_ge_signBit (k : FKind) {x : Nat} (hx : x < 2 ^ k.bits) :
    Sem.Float.neg k (UInt64.ofNat x) = decide ((Sem.Float.signBit k).toNat ≤ x) := by
  have hx64 := bv_ofNat_u64 (fkind_bits_le k) hx
  have h2k : 2 ^ k.bits = 2 * 2 ^ (k.bits - 1) := by cases k <;> decide
  unfold Sem.Float.neg
  rw [bne, u64_beq_eq_decide, u64_and_toNat, hx64, half_pow k]
  have hband : x &&& 2 ^ (k.bits - 1) = (x / 2 ^ (k.bits - 1) % 2) * 2 ^ (k.bits - 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hi : k.bits - 1 = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq]
    · by_cases hle : k.bits - 1 ≤ i
      · have hgt : i - (k.bits - 1) ≥ 1 := by omega
        have hlt2 : x / 2 ^ (k.bits - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
        simp [hi, hle, Nat.testBit_lt_two_pow (show x / 2 ^ (k.bits - 1) % 2 < 2 ^ (i - (k.bits - 1)) by
          have : 2 ≤ 2 ^ (i - (k.bits - 1)) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) hgt); omega)]
      · simp [hi, hle]
  rw [hband]; change (!decide _) = _
  by_cases hle : 2 ^ (k.bits - 1) ≤ x
  · have hdiv : x / 2 ^ (k.bits - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hle, hdiv]
  · have hdiv : x / 2 ^ (k.bits - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hle, hdiv]

private theorem ite_val_toNat {d d' : Dag} {w : Nat} {c a b r : Arg} (h : d.ite w c a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V w).toNat = if holds V c then (a.val V w).toNat else (b.val V w).toNat := by
  obtain ⟨hs, hv⟩ := ite_val h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  rw [hv V m0 mf hc]
  by_cases hb : holds V c
  · simp [show (c.val V 1).getLsbD 0 = true from hb, hb]
  · rw [Bool.eq_false_iff.mpr hb]; simp [hb]

private theorem cmp_eq_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .eq w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat = (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  simp only [holds, v V m0 mf hc, Node.sem]
  by_cases he : (a.val V w).toNat = (b.val V w).toNat
  · simp [BitVec.eq_of_toNat_eq he]
  · have hbv : a.val V w ≠ b.val V w := fun e => he (congrArg BitVec.toNat e)
    simp [hbv, he]

private theorem cmp_ult_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ult w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat < (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  simp only [holds, v V m0 mf hc, Node.sem, BitVec.ult]
  by_cases hlt : (a.val V w).toNat < (b.val V w).toNat <;> simp [hlt]

private theorem cmp_ule_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ule w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat ≤ (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  simp only [holds, v V m0 mf hc, Node.sem, BitVec.ule]
  by_cases hle : (a.val V w).toNat ≤ (b.val V w).toNat <;> simp [hle]

private theorem holds_iff_bit1 {V : Nat → PBV} {r : Arg} {b : Bool} (h : holds V r ↔ b = true) :
    (r.val V 1).toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  have hlt : (r.val V 1).toNat < 2 := BitVec.isLt _
  have htb : (r.val V 1).getLsbD 0 = decide ((r.val V 1).toNat = 1) := by
    rw [BitVec.getLsbD]; rcases (by omega : (r.val V 1).toNat = 0 ∨ (r.val V 1).toNat = 1) with h' | h' <;> rw [h'] <;> decide
  cases b
  · have hh : ¬ holds V r := fun h' => by cases h.mp h'
    unfold holds at hh; rw [htb] at hh; simp only [decide_eq_true_eq] at hh
    rw [show (r.val V 1).toNat = 0 by omega]; rfl
  · have hh : holds V r := h.mpr rfl
    unfold holds at hh; rw [htb] at hh; rw [decide_eq_true_eq.mp hh]; rfl

/-! ## `fneg` and `fabs` soundness -/

theorem fneg_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fneg d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fneg k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  obtain ⟨hs, hv⟩ := bin_val (by decide) h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  have hr := congrArg BitVec.toNat (hv V m0 mf hc)
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_xor, BitVec.toNat_ofNat] at hr
  rw [hr, Nat.mod_eq_of_lt (signBit_lt k), Sem.Float.fneg, u64_xor_toNat,
    bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _), Nat.mod_eq_of_lt (xor_lt_two_pow (BitVec.isLt _) (signBit_lt k))]

theorem fabs_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fabs d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fabs k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  obtain ⟨hs, hv⟩ := bin_val (by decide) h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  have hr := congrArg BitVec.toNat (hv V m0 mf hc)
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hr
  rw [hr, Nat.mod_eq_of_lt (absMask_lt k), Sem.Float.fabs, u64_and_toNat,
    bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (absMask_lt k))]

/-! ## `fflush`, `fz32`, `isNaN`, and `keyBV` soundness -/

private theorem flush_eq (k : FKind) (x : UInt64) (hx : x.toNat < 2 ^ k.bits) :
    Sem.Float.flush k x =
      if (x &&& Sem.Float.infBits k) == 0 then x &&& Sem.Float.signBit k else x := by
  unfold Sem.Float.flush Sem.Float.isSub
  by_cases h1 : (x &&& Sem.Float.infBits k == 0) = true
  · simp only [h1, Bool.true_and, ↓reduceIte]
    by_cases h2 : (x &&& Sem.Float.fracMask k != 0) = true
    · simp [h2]
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have he : x.toNat &&& (Sem.Float.infBits k).toNat = 0 := by
        simpa [u64_and_toNat] using congrArg UInt64.toNat (beq_iff_eq.mp h1)
      have hf : x.toNat &&& (Sem.Float.fracMask k).toNat = 0 := by
        simpa [u64_and_toNat] using congrArg UInt64.toNat (bne_eq_false_iff_eq.mp h2)
      have habs : x.toNat &&& (Sem.Float.absMask k).toNat = 0 := by
        rw [← inf_or_frac_eq_abs k, Nat.and_or_distrib_left, he, hf]; rfl
      apply u64_eq_of_toNat_eq; rw [u64_and_toNat]
      have hmask : x.toNat &&& (2 ^ k.bits - 1) = x.toNat := by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
      rw [← hmask, ← sgn_or_abs_eq_mask k, Nat.and_or_distrib_left, habs, Nat.or_zero, Nat.and_assoc, Nat.and_self]
  · simp only [Bool.not_eq_true] at h1; simp [h1]

private theorem flush_lt_two_pow (k : FKind) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (Sem.Float.flush k x).toNat < 2 ^ k.bits := by
  unfold Sem.Float.flush; split
  · rw [u64_and_toNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (signBit_lt k)
  · exact hx

private theorem fflush_val_raw {d d' : Dag} {k : FKind} {a r : Arg} (h : fflush d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)).toNat := by
  unfold fflush at h; dsimp only at h
  rcases h1 : d.bin .and k.bits a (.imm (Sem.Float.infBits k).toNat) with ⟨d1, exp⟩; rw [h1] at h; dsimp only at h
  rcases h2 : d1.cmp .eq k.bits exp (.imm 0) with ⟨d2, exp0⟩; rw [h2] at h; dsimp only at h
  rcases h3 : d2.bin .and k.bits a (.imm (Sem.Float.signBit k).toNat) with ⟨d3, sgn⟩; rw [h3] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bin_val (by decide) h1; obtain ⟨s2, v2⟩ := cmp_eq_holds h2
  obtain ⟨s3, v3⟩ := bin_val (by decide) h3; obtain ⟨s4, v4⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans s4)), fun V m0 mf hc => ?_⟩
  have hc3 := hc.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  have hv4 := v4 V m0 mf hc; have hv3 := congrArg BitVec.toNat (v3 V m0 mf hc3)
  have hv2 := v2 V m0 mf hc2; have hv1 := congrArg BitVec.toNat (v1 V m0 mf hc1)
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt
  rw [flush_eq k _ (by rw [hau]; exact ha_lt)]
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (infBits_lt k),
    Nat.mod_eq_of_lt (signBit_lt k)] at hv1 hv3
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, hv1] at hv2
  have hcond : ((UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.infBits k == 0) : Bool) =
      decide ((a.val V k.bits).toNat &&& (Sem.Float.infBits k).toNat = 0) := by
    rw [u64_beq_eq_decide, u64_and_toNat, hau]; rfl
  rw [hv4, hcond, iff_ite_eq hv2]
  by_cases hz : (a.val V k.bits).toNat &&& (Sem.Float.infBits k).toNat = 0 <;> simp [hz, hv3, hau]

theorem fflush_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fflush d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  obtain ⟨hs, hv⟩ := fflush_val_raw h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  rw [hv V m0 mf hc]
  have hau : (UInt64.ofNat (a.val V k.bits).toNat).toNat < 2 ^ k.bits := by
    rw [bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]; exact BitVec.isLt _
  exact (Nat.mod_eq_of_lt (flush_lt_two_pow k hau)).symm

theorem fz32_val {d d' : Dag} {k : FKind} {ftz : Bool} {a r : Arg} (h : fz32 d k ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)).toNat := by
  unfold fz32 at h
  by_cases hfz : (ftz && k == .float) = true
  · simp only [hfz, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ : ftz = true ∧ k = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hfz
    obtain ⟨hs, hv⟩ := fflush_val_raw h
    exact ⟨hs, fun V m0 mf hc => by simpa [Sem.Float.fz32] using hv V m0 mf hc⟩
  · simp only [Bool.not_eq_true] at hfz
    simp only [hfz, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    simp only [Sem.Float.fz32, hfz, Bool.false_eq_true, ↓reduceIte]
    exact (bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)).symm

private theorem fz32_u64_eq {k : FKind} {ftz : Bool} {a : UInt64} {n : Nat}
    (h : n = (Sem.Float.fz32 k ftz a).toNat) : UInt64.ofNat n = Sem.Float.fz32 k ftz a := by
  rw [h]; exact UInt64.ofNat_toNat

theorem isNaN_val {d d' : Dag} {k : FKind} {a r : Arg} (h : isNaN d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V r ↔ Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true) := by
  unfold isNaN at h
  rcases h1 : d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) with ⟨d1, mag⟩; rw [h1] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bin_val (by decide) h1; obtain ⟨s2, v2⟩ := cmp_ult_holds h
  refine ⟨s1.trans s2, fun V m0 mf hc => ?_⟩
  have hv2 := v2 V m0 mf hc
  have hv1 := congrArg BitVec.toNat (v1 V m0 mf (hc.mono s2))
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (infBits_lt k), hv1] at hv2
  rw [hv2, Sem.Float.isNaN, decide_eq_true_iff]
  change (Sem.Float.infBits k).toNat < (a.val V k.bits).toNat &&& (Sem.Float.absMask k).toNat ↔
    Sem.Float.infBits k < UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.absMask k
  rw [UInt64.lt_iff_toNat_lt, u64_and_toNat, bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]

/-- Mathematical value of `keyBV` at width `k.bits` (shifted by `2^63 - 2^(k.bits-1)` from `Sem.Float.key`). -/
def keyNat (k : FKind) (b : UInt64) : Nat :=
  let m := (b &&& Sem.Float.absMask k).toNat
  if Sem.Float.neg k b then (Sem.Float.signBit k).toNat - m else (Sem.Float.signBit k).toNat + m

private theorem keyNat_shift (k : FKind) (b : UInt64) :
    (Sem.Float.key k b).toNat = (2 ^ 63 - (Sem.Float.signBit k).toNat) + keyNat k b := by
  have hm := u64_and_absMask_lt k b
  have hsb : (Sem.Float.signBit k).toNat ≤ 2 ^ 63 := by cases k <;> decide
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  unfold Sem.Float.key keyNat
  cases Sem.Float.neg k b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [h63]; omega), h63]; omega
  · simp only [↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h63]; omega

private theorem key_lt_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a < Sem.Float.key k b) ↔ keyNat k a < keyNat k b := by
  rw [UInt64.lt_iff_toNat_lt, keyNat_shift k a, keyNat_shift k b]; omega

private theorem key_le_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a ≤ Sem.Float.key k b) ↔ keyNat k a ≤ keyNat k b := by
  rw [UInt64.le_iff_toNat_le, keyNat_shift k a, keyNat_shift k b]; omega

private theorem key_eq_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a == Sem.Float.key k b) = decide (keyNat k a = keyNat k b) := by
  rw [u64_beq_eq_decide, keyNat_shift k a, keyNat_shift k b]
  by_cases h : keyNat k a = keyNat k b <;> simp [h] <;> omega

theorem keyBV_val {d d' : Dag} {k : FKind} {a r : Arg} (h : keyBV d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = keyNat k (UInt64.ofNat (a.val V k.bits).toNat) := by
  unfold keyBV at h; dsimp only at h
  rcases h1 : d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) with ⟨d1, mag⟩; rw [h1] at h; dsimp only at h
  rcases h2 : d1.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) a with ⟨d2, isNeg⟩; rw [h2] at h; dsimp only at h
  rcases h3 : d2.bin .sub k.bits (.imm (Sem.Float.signBit k).toNat) mag with ⟨d3, negK⟩; rw [h3] at h; dsimp only at h
  rcases h4 : d3.bin .add k.bits (.imm (Sem.Float.signBit k).toNat) mag with ⟨d4, posK⟩; rw [h4] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bin_val (by decide) h1; obtain ⟨s2, v2⟩ := cmp_ule_holds h2
  obtain ⟨s3, v3⟩ := bin_val (by decide) h3; obtain ⟨s4, v4⟩ := bin_val (by decide) h4
  obtain ⟨s5, v5⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans s5))), fun V m0 mf hc => ?_⟩
  have hc4 := hc.mono s5; have hc3 := hc4.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  have hv5 := v5 V m0 mf hc; have hv4 := congrArg BitVec.toNat (v4 V m0 mf hc4)
  have hv3 := congrArg BitVec.toNat (v3 V m0 mf hc3); have hv2 := v2 V m0 mf hc2
  have hv1 := congrArg BitVec.toNat (v1 V m0 mf hc1)
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hv1 hv3 hv4
  rw [Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  have hm_eq : (UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.absMask k).toNat = (mag.val V k.bits).toNat := by
    rw [u64_and_toNat, hau, hv1]
  have hm_lt : (mag.val V k.bits).toNat < (Sem.Float.signBit k).toNat := hm_eq ▸ u64_and_absMask_lt k _
  have hsb_lt := signBit_lt k
  have h2k : (Sem.Float.signBit k).toNat + (Sem.Float.signBit k).toNat = 2 ^ k.bits := by
    have := signBit_add_absMask k; have := half_pow k; have := absMask_eq k; omega
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt] at hv2
  have hneg_iff : holds V isNeg ↔ Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true := by
    rw [hv2, neg_iff_ge_signBit k ha_lt, decide_eq_true_iff]
  rw [hv5, iff_ite_eq hneg_iff]; unfold keyNat; rw [hm_eq]
  by_cases hn : Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp only [hn, ↓reduceIte, hv3, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
    rw [show 2 ^ k.bits - (mag.val V k.bits).toNat + (Sem.Float.signBit k).toNat =
      2 ^ k.bits + ((Sem.Float.signBit k).toNat - (mag.val V k.bits).toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, hv4, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## `fcmp` soundness -/

private def fcmpCore (p : FCmp) (un : Bool) (x y : UInt64) : Bool :=
  match p with
  | .false => false | .true => true
  | .oeq => !un && x == y | .ogt => !un && x > y | .oge => !un && x ≥ y
  | .olt => !un && x < y  | .ole => !un && x ≤ y | .one => !un && x != y | .ord => !un
  | .ueq => un || x == y  | .ugt => un || x > y  | .uge => un || x ≥ y
  | .ult => un || x < y   | .ule => un || x ≤ y  | .une => un || x != y  | .uno => un

private theorem fcmp_eq_core (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) :
    Sem.Float.fcmp p k ftz a b =
      let af := Sem.Float.fz32 k ftz a
      let bf := Sem.Float.fz32 k ftz b
      fcmpCore p (Sem.Float.isNaN k af || Sem.Float.isNaN k bf) (Sem.Float.key k af) (Sem.Float.key k bf) := rfl

private theorem fcmpRel_val {d d' : Dag} {p : FCmp} {k : FKind} {un ka kb r : Arg}
    (hp : p ≠ .false ∧ p ≠ .true ∧ p ≠ .uno ∧ p ≠ .ord)
    (h : fcmpRel d p k.bits un ka kb = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ (a b : UInt64),
      (holds V un ↔ (Sem.Float.isNaN k a || Sem.Float.isNaN k b) = true) →
      (ka.val V k.bits).toNat = keyNat k a →
      (kb.val V k.bits).toNat = keyNat k b →
      (holds V r ↔ fcmpCore p (Sem.Float.isNaN k a || Sem.Float.isNaN k b) (Sem.Float.key k a) (Sem.Float.key k b) = true) := by
  cases p with
  | «false» => exact (hp.1 rfl).elim
  | «true» => exact (hp.2.1 rfl).elim
  | uno => exact (hp.2.2.1 rfl).elim
  | ord => exact (hp.2.2.2 rfl).elim
  | oeq | ogt | oge | olt | ole =>
    unfold fcmpRel at h; dsimp only at h
    first
      | (rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_eq_holds h1)
      | (rcases h1 : d.cmp .ult k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ult_holds h1)
      | (rcases h1 : d.cmp .ule k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ule_holds h1)
      | (rcases h1 : d.cmp .ult k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ult_holds h1)
      | (rcases h1 : d.cmp .ule k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ule_holds h1)
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, gt_iff_lt, ge_iff_le, key_eq_iff, key_lt_iff, key_le_iff]
  | one =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, eq⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 eq with ⟨d2, rel⟩; rw [h2] at h; dsimp only at h
    rcases h3 : d2.not1 un with ⟨d3, nu⟩; rw [h3] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_eq_holds h1; obtain ⟨s2, v2⟩ := not1_val h2
    obtain ⟨s3, v3⟩ := not1_val h3; obtain ⟨s4, v4⟩ := and1_val h
    refine ⟨s1.trans (s2.trans (s3.trans s4)), fun V m0 mf hc a b hun hka hkb => ?_⟩
    have hc3 := hc.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
    rw [v4 V m0 mf hc, v3 V m0 mf hc3, v2 V m0 mf hc2, v1 V m0 mf hc1, hun, hka, hkb]
    simp [fcmpCore, bne, key_eq_iff]
  | ueq | ugt | uge | ult | ule =>
    unfold fcmpRel at h; dsimp only at h
    first
      | (rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_eq_holds h1)
      | (rcases h1 : d.cmp .ult k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ult_holds h1)
      | (rcases h1 : d.cmp .ule k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ule_holds h1)
      | (rcases h1 : d.cmp .ult k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ult_holds h1)
      | (rcases h1 : d.cmp .ule k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h; obtain ⟨s1, v1⟩ := cmp_ule_holds h1)
    obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, gt_iff_lt, ge_iff_le, key_eq_iff, key_lt_iff, key_le_iff]
  | une =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, eq⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 eq with ⟨d2, rel⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_eq_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := or1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, hun, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hka, hkb]
    simp [fcmpCore, bne, key_eq_iff]

private theorem fcmp_rel_branch {d d5 d6 d7 d' : Dag} {p : FCmp} {k : FKind} {ftz : Bool}
    {a b af bf un ka kb r : Arg}
    (hp : p ≠ .false ∧ p ≠ .true ∧ p ≠ .uno ∧ p ≠ .ord)
    (s15 : d.Sub d5)
    (haf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (af.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat))
    (hbf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (bf.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))
    (hun : ∀ V m0 mf, d5.Cons V m0 mf →
      (holds V un ↔ (Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) ||
        Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))) = true))
    (h6 : keyBV d5 k af = (d6, ka)) (h7 : keyBV d6 k bf = (d7, kb))
    (h : fcmpRel d7 p k.bits un ka kb = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 1).toNat =
        (if Sem.Float.fcmp p k ftz (UInt64.ofNat (a.val V k.bits).toNat)
            (UInt64.ofNat (b.val V k.bits).toNat) then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  obtain ⟨s6, v6⟩ := keyBV_val h6; obtain ⟨s7, v7⟩ := keyBV_val h7; obtain ⟨s8, v8⟩ := fcmpRel_val hp h
  refine ⟨s15.trans (s6.trans (s7.trans s8)), fun V m0 mf hc => holds_iff_bit1 ?_⟩
  have h7c := hc.mono s8; have h6c := h7c.mono s7; have h5c := h6c.mono s6
  have hka : (ka.val V k.bits).toNat = keyNat k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) := by
    rw [v6 V m0 mf h6c, haf_fn V m0 mf h5c]
  have hkb : (kb.val V k.bits).toNat = keyNat k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat)) := by
    rw [v7 V m0 mf h7c, hbf_fn V m0 mf h5c]
  rw [fcmp_eq_core]; exact v8 V m0 mf hc _ _ (hun V m0 mf h5c) hka hkb

theorem fcmp_val {d d' : Dag} {p : FCmp} {k : FKind} {ftz : Bool} {a b r : Arg}
    (h : fcmp d p k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 1).toNat =
        (if Sem.Float.fcmp p k ftz (UInt64.ofNat (a.val V k.bits).toNat)
            (UInt64.ofNat (b.val V k.bits).toNat) then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  unfold fcmp at h
  by_cases hpf : p = .false
  · subst hpf; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [Sem.Float.fcmp]⟩
  simp only [beq_false_of_ne hpf, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hpt : p = .true
  · subst hpt; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [Sem.Float.fcmp]⟩
  simp only [beq_false_of_ne hpt, Bool.false_eq_true, ↓reduceIte] at h
  rcases h1 : fz32 d k ftz a with ⟨d1, af⟩; rw [h1] at h; dsimp only at h
  rcases h2 : fz32 d1 k ftz b with ⟨d2, bf⟩; rw [h2] at h; dsimp only at h
  rcases h3 : isNaN d2 k af with ⟨d3, na⟩; rw [h3] at h; dsimp only at h
  rcases h4 : isNaN d3 k bf with ⟨d4, nb⟩; rw [h4] at h; dsimp only at h
  rcases h5 : d4.or1 na nb with ⟨d5, un⟩; rw [h5] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := fz32_val h1; obtain ⟨s2, v2⟩ := fz32_val h2
  obtain ⟨s3, v3⟩ := isNaN_val h3; obtain ⟨s4, v4⟩ := isNaN_val h4; obtain ⟨s5, v5⟩ := or1_val h5
  have s15 : d.Sub d5 := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have haf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (af.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat) :=
    fun V m0 mf hc => fz32_u64_eq (v1 V m0 mf ((((hc.mono s5).mono s4).mono s3).mono s2))
  have hbf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (bf.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat) :=
    fun V m0 mf hc => fz32_u64_eq (v2 V m0 mf (((hc.mono s5).mono s4).mono s3))
  have hun : ∀ V m0 mf, d5.Cons V m0 mf →
      (holds V un ↔ (Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) ||
        Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))) = true) := fun V m0 mf hc => by
    rw [v5 V m0 mf hc, v3 V m0 mf ((hc.mono s5).mono s4), v4 V m0 mf (hc.mono s5),
      haf_fn V m0 mf hc, hbf_fn V m0 mf hc, Bool.or_eq_true]
  by_cases huno : p = .uno
  · subst huno; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨s15, fun V m0 mf hc => holds_iff_bit1 (by simpa [Sem.Float.fcmp] using hun V m0 mf hc)⟩
  simp only [beq_false_of_ne huno, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hord : p = .ord
  · subst hord; simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨s6, v6⟩ := not1_val h
    refine ⟨s15.trans s6, fun V m0 mf hc => holds_iff_bit1 ?_⟩
    rw [v6 V m0 mf hc, hun V m0 mf (hc.mono s6)]; simp [Sem.Float.fcmp]
  simp only [beq_false_of_ne hord, Bool.false_eq_true, ↓reduceIte] at h
  rcases h6 : keyBV d5 k af with ⟨d6, ka⟩; rw [h6] at h; dsimp only at h
  rcases h7 : keyBV d6 k bf with ⟨d7, kb⟩; rw [h7] at h; dsimp only at h
  exact fcmp_rel_branch ⟨hpf, hpt, huno, hord⟩ s15 haf_fn hbf_fn hun h6 h7 h

/-! ## `fminmaxAux` / `fminmax` soundness -/

private theorem minmax_lt_two_pow (isMax tieFirst : Bool) (k : FKind) (ftz : Bool)
    {a b : UInt64} (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (Sem.Float.minmax isMax tieFirst k ftz a b).toNat < 2 ^ k.bits := by
  unfold Sem.Float.minmax
  split
  · exact hb
  · split
    · exact ha
    · dsimp only; split
      · exact ha
      · cases isMax <;> (simp only [↓reduceIte, Bool.false_eq_true]; split <;> assumption)

private theorem ite_tie_eq_ite_le {α : Type} (x y : UInt64) (a b : α) :
    (if (x == y) = true then a else if y < x then a else b) = (if y ≤ x then a else b) := by
  by_cases heq : x = y
  · subst heq; simp
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    have hiff : (y < x) ↔ (y ≤ x) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      have hne : x.toNat ≠ y.toNat := fun h => heq (u64_eq_of_toNat_eq h)
      omega
    exact iff_ite_eq hiff a b

private theorem fminmaxAux_val_raw {d d' : Dag} {isMax tieFirst : Bool} {k : FKind} {ftz : Bool}
    {a b r : Arg} (h : fminmaxAux d isMax tieFirst k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.minmax isMax tieFirst k ftz (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)).toNat := by
  unfold fminmaxAux at h; dsimp only at h
  rcases h1 : isNaN d k a with ⟨d1, na⟩; rw [h1] at h; dsimp only at h
  rcases h2 : isNaN d1 k b with ⟨d2, nb⟩; rw [h2] at h; dsimp only at h
  rcases h3 : fz32 d2 k ftz a with ⟨d3, af⟩; rw [h3] at h; dsimp only at h
  rcases h4 : fz32 d3 k ftz b with ⟨d4, bf⟩; rw [h4] at h; dsimp only at h
  rcases h5 : keyBV d4 k af with ⟨d5, ka⟩; rw [h5] at h; dsimp only at h
  rcases h6 : keyBV d5 k bf with ⟨d6, kb⟩; rw [h6] at h; dsimp only at h
  rcases h7 : (if isMax then d6.cmp (if tieFirst then .ule else .ult) k.bits kb ka
               else d6.cmp (if tieFirst then .ule else .ult) k.bits ka kb) with ⟨d7, pickA⟩
  rw [h7] at h; dsimp only at h
  rcases h8 : d7.ite k.bits pickA a b with ⟨d8, cmpRes⟩; rw [h8] at h; dsimp only at h
  rcases h9 : d8.ite k.bits nb a cmpRes with ⟨d9, noNa⟩; rw [h9] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1; obtain ⟨s2, v2⟩ := isNaN_val h2
  obtain ⟨s3, v3⟩ := fz32_val h3; obtain ⟨s4, v4⟩ := fz32_val h4
  obtain ⟨s5, v5⟩ := keyBV_val h5; obtain ⟨s6, v6⟩ := keyBV_val h6
  have ⟨s7, v7⟩ : d6.Sub d7 ∧ ∀ V m0 mf, d7.Cons V m0 mf →
      (holds V pickA ↔
        match tieFirst, isMax with
        | true, true => (kb.val V k.bits).toNat ≤ (ka.val V k.bits).toNat
        | true, false => (ka.val V k.bits).toNat ≤ (kb.val V k.bits).toNat
        | false, true => (kb.val V k.bits).toNat < (ka.val V k.bits).toNat
        | false, false => (ka.val V k.bits).toNat < (kb.val V k.bits).toNat) := by
    cases tieFirst <;> cases isMax <;> simp only [↓reduceIte, Bool.false_eq_true] at h7 ⊢
    · exact cmp_ult_holds h7
    · exact cmp_ult_holds h7
    · exact cmp_ule_holds h7
    · exact cmp_ule_holds h7
  obtain ⟨s8, v8⟩ := ite_val_toNat h8; obtain ⟨s9, v9⟩ := ite_val_toNat h9; obtain ⟨s10, v10⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10)))))))),
    fun V m0 mf hc => ?_⟩
  have hau := bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt (a.val V k.bits))
  have hbu := bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt (b.val V k.bits))
  have hc9 := hc.mono s10; have hc8 := hc9.mono s9; have hc7 := hc8.mono s8; have hc6 := hc7.mono s7
  have hc5 := hc6.mono s6; have hc4 := hc5.mono s5; have hc3 := hc4.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  have hv10 := v10 V m0 mf hc; have hv9 := v9 V m0 mf hc9; have hv8 := v8 V m0 mf hc8
  have hv7 := v7 V m0 mf hc7; have hv6 := v6 V m0 mf hc6; have hv5 := v5 V m0 mf hc5
  have haf := fz32_u64_eq (v3 V m0 mf hc3); have hbf := fz32_u64_eq (v4 V m0 mf hc4)
  rw [hv10, iff_ite_eq (v1 V m0 mf hc1)]; unfold Sem.Float.minmax
  by_cases hna : Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp [hna, hbu]
  · simp only [Bool.not_eq_true] at hna
    simp only [hna, Bool.false_eq_true, ↓reduceIte, hv9, iff_ite_eq (v2 V m0 mf hc2)]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, hau]
    · simp only [Bool.not_eq_true] at hnb
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, hv8]
      rw [hv5, hv6, haf, hbf] at hv7
      let kx := Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat))
      let ky := Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))
      cases tieFirst <;> cases isMax <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, gt_iff_lt] at hv7 ⊢
      · rw [← key_lt_iff] at hv7; rw [iff_ite_eq hv7]; split <;> simp [hau, hbu]
      · rw [← key_lt_iff] at hv7; rw [iff_ite_eq hv7]; split <;> simp [hau, hbu]
      · rw [← key_le_iff] at hv7
        have ht := ite_tie_eq_ite_le ky kx (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat)
        rw [show (kx == ky) = (ky == kx) by rw [u64_beq_eq_decide, u64_beq_eq_decide]; simp [eq_comm], ht]
        rw [iff_ite_eq hv7]; split <;> simp [hau, hbu]
      · rw [← key_le_iff] at hv7
        rw [ite_tie_eq_ite_le kx ky, iff_ite_eq hv7]; split <;> simp [hau, hbu]

theorem fminmax_val {d d' : Dag} {isMax : Bool} {k : FKind} {ftz : Bool} {a b r : Arg}
    (h : fminmax d isMax k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.minmax isMax false k ftz (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  obtain ⟨hs, hv⟩ := fminmaxAux_val_raw h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  rw [hv V m0 mf hc]
  have hau : (UInt64.ofNat (a.val V k.bits).toNat).toNat < 2 ^ k.bits := by
    rw [bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]; exact BitVec.isLt _
  have hbu : (UInt64.ofNat (b.val V k.bits).toNat).toNat < 2 ^ k.bits := by
    rw [bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]; exact BitVec.isLt _
  exact (Nat.mod_eq_of_lt (minmax_lt_two_pow isMax false k ftz hau hbu)).symm

/-! ## `fsat` (`Sem.Float.saturate`) soundness -/

private theorem fz32_lt_two_pow (k : FKind) (ftz : Bool) {x : Nat} (hx : x < 2 ^ k.bits) :
    (Sem.Float.fz32 k ftz (UInt64.ofNat x)).toNat < 2 ^ k.bits := by
  unfold Sem.Float.fz32; split
  · rename_i hfz
    obtain rfl : k = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true _ _ |>.mp hfz).2
    exact flush_lt_two_pow .float (by rw [bv_ofNat_u64 (fkind_bits_le .float) hx]; exact hx)
  · rw [bv_ofNat_u64 (fkind_bits_le k) hx]; exact hx

private theorem pos_key_lt_iff (k : FKind) {z : UInt64} (hz_lt : z.toNat < 2 ^ k.bits)
    (hnn : Sem.Float.neg k z = false) :
    (Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k z) ↔ (Sem.Float.one k).toNat < z.toNat := by
  have hz_le : z.toNat < (Sem.Float.signBit k).toNat := by
    have h1 := neg_iff_ge_signBit k hz_lt; rw [UInt64.ofNat_toNat, hnn] at h1
    exact Nat.lt_of_not_le fun hge => by rw [decide_eq_true hge] at h1; cases h1
  have hm_z : (z &&& Sem.Float.absMask k).toNat = z.toNat := by
    rw [u64_and_toNat, absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k, Nat.mod_eq_of_lt hz_le]
  have hone_neg : Sem.Float.neg k (Sem.Float.one k) = false := by cases k <;> decide
  have hone_m : (Sem.Float.one k &&& Sem.Float.absMask k).toNat = (Sem.Float.one k).toNat := by cases k <;> decide
  rw [key_lt_iff]; unfold keyNat
  simp only [hone_neg, hnn, Bool.false_eq_true, ↓reduceIte, hm_z, hone_m]; omega

theorem fsat_val {d d' : Dag} {k : FKind} {ftz : Bool} {x r : Arg} (h : fsat d k ftz x = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.saturate k ftz (UInt64.ofNat (x.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fsat at h; dsimp only at h
  rcases h1 : isNaN d k x with ⟨d1, nx⟩; rw [h1] at h; dsimp only at h
  rcases h2 : fz32 d1 k ftz x with ⟨d2, z⟩; rw [h2] at h; dsimp only at h
  rcases h3 : d2.cmp .eq k.bits z (.imm 0) with ⟨d3, isZ⟩; rw [h3] at h; dsimp only at h
  rcases h4 : d3.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) z with ⟨d4, isNeg⟩; rw [h4] at h; dsimp only at h
  rcases h5 : d4.or1 isZ isNeg with ⟨d5, le0⟩; rw [h5] at h; dsimp only at h
  rcases h6 : d5.cmp .ult k.bits (.imm (Sem.Float.one k).toNat) z with ⟨d6, gt1⟩; rw [h6] at h; dsimp only at h
  rcases h7 : d6.ite k.bits gt1 (.imm (Sem.Float.one k).toNat) z with ⟨d7, clamped⟩; rw [h7] at h; dsimp only at h
  rcases h8 : d7.ite k.bits le0 (.imm 0) clamped with ⟨d8, nonNaN⟩; rw [h8] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1; obtain ⟨s2, v2⟩ := fz32_val h2; obtain ⟨s3, v3⟩ := cmp_eq_holds h3
  obtain ⟨s4, v4⟩ := cmp_ule_holds h4; obtain ⟨s5, v5⟩ := or1_val h5; obtain ⟨s6, v6⟩ := cmp_ult_holds h6
  obtain ⟨s7, v7⟩ := ite_val_toNat h7; obtain ⟨s8, v8⟩ := ite_val_toNat h8; obtain ⟨s9, v9⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))),
    fun V m0 mf hc => ?_⟩
  have hc8 := hc.mono s9; have hc7 := hc8.mono s8; have hc6 := hc7.mono s7; have hc5 := hc6.mono s6
  have hc4 := hc5.mono s5; have hc3 := hc4.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  have hv9 := v9 V m0 mf hc; have hv8 := v8 V m0 mf hc8; have hv7 := v7 V m0 mf hc7
  have hv6 := v6 V m0 mf hc6; have hv5 := v5 V m0 mf hc5; have hv4 := v4 V m0 mf hc4
  have hv3 := v3 V m0 mf hc3; have hv2 := v2 V m0 mf hc2; have hv1 := v1 V m0 mf hc1
  let zu := Sem.Float.fz32 k ftz (UInt64.ofNat (x.val V k.bits).toNat)
  have hz_lt : zu.toNat < 2 ^ k.bits := fz32_lt_two_pow k ftz (BitVec.isLt _)
  rw [hv9, iff_ite_eq hv1]; unfold Sem.Float.saturate
  by_cases hnx : Sem.Float.isNaN k (UInt64.ofNat (x.val V k.bits).toNat) = true
  · simp [hnx]
  · simp only [Bool.not_eq_true] at hnx
    simp only [hnx, Bool.false_eq_true, ↓reduceIte, hv8]
    change (if holds V le0 then ((Arg.imm 0).val V k.bits).toNat else (clamped.val V k.bits).toNat) =
      (if Sem.Float.neg k zu || Sem.Float.isZero k zu then (0 : UInt64)
       else if Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu then Sem.Float.one k else zu).toNat % 2 ^ k.bits
    have hle0_iff : holds V le0 ↔ (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true := by
      rw [hv5, hv3, hv4]
      simp only [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (signBit_lt k), hv2]
      have hneg : Sem.Float.neg k zu = decide ((Sem.Float.signBit k).toNat ≤ zu.toNat) := by
        simpa [UInt64.ofNat_toNat] using neg_iff_ge_signBit k hz_lt
      rw [Bool.or_eq_true, hneg, decide_eq_true_iff, Sem.Float.isZero, u64_beq_eq_decide, u64_and_toNat,
        decide_eq_true_iff, absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k]
      change (zu.toNat = 0 ∨ (Sem.Float.signBit k).toNat ≤ zu.toNat) ↔
        ((Sem.Float.signBit k).toNat ≤ zu.toNat ∨ zu.toNat % (Sem.Float.signBit k).toNat = 0)
      constructor
      · rintro (hz0 | hge)
        · right; simp [hz0]
        · left; exact hge
      · rintro (hge | hmod)
        · right; exact hge
        · by_cases hge : (Sem.Float.signBit k).toNat ≤ zu.toNat
          · right; exact hge
          · left; rwa [Nat.mod_eq_of_lt (by omega)] at hmod
    rw [iff_ite_eq hle0_iff]
    by_cases hle0 : (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true
    · simp [hle0]
    · have hnn : Sem.Float.neg k zu = false := by cases h' : Sem.Float.neg k zu <;> simp_all
      simp only [Bool.not_eq_true] at hle0
      simp only [hle0, Bool.false_eq_true, ↓reduceIte, hv7]
      have hgt1_iff : holds V gt1 ↔ Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu := by
        rw [hv6, Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (one_lt k), hv2]
        exact (pos_key_lt_iff k hz_lt hnn).symm
      rw [iff_ite_eq hgt1_iff]
      by_cases hgt : Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu
      · simp [hgt, Nat.mod_eq_of_lt (one_lt k)]
      · simp [hgt, Nat.mod_eq_of_lt hz_lt, hv2]; rfl

/-! ## `fclamp`, `fmax3`, and `fmedian3` soundness -/

private theorem fminmax2_val {d d' : Dag} {isMax1 isMax2 : Bool} {k : FKind} {ftz : Bool} {a b c r : Arg}
    (h : (let (d1, m) := fminmax d isMax1 k ftz a b; fminmax d1 isMax2 k ftz m c) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.minmax isMax2 false k ftz
          (Sem.Float.minmax isMax1 false k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat))
          (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  dsimp only at h
  rcases h1 : fminmax d isMax1 k ftz a b with ⟨d1, m⟩; rw [h1] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := fminmaxAux_val_raw h1; obtain ⟨s2, v2⟩ := fminmax_val h
  exact ⟨s1.trans s2, fun V m0 mf hc => by rw [v2 V m0 mf hc, v1 V m0 mf (hc.mono s2), UInt64.ofNat_toNat]⟩

theorem fclamp_val {d d' : Dag} {k : FKind} {ftz : Bool} {x lo hi r : Arg}
    (h : fclamp d k ftz x lo hi = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.clamp k ftz (UInt64.ofNat (x.val V k.bits).toNat)
          (UInt64.ofNat (lo.val V k.bits).toNat)
          (UInt64.ofNat (hi.val V k.bits).toNat)).toNat % 2 ^ k.bits := fminmax2_val h

theorem fmax3_val {d d' : Dag} {isMax : Bool} {k : FKind} {ftz : Bool} {a b c r : Arg}
    (h : fmax3 d isMax k ftz a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.fmax3 isMax k ftz (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)
          (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := fminmax2_val h

theorem fmedian3_val {d d' : Dag} {k : FKind} {ftz : Bool} {a b c r : Arg}
    (h : fmedian3 d k ftz a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.fmedian3 k ftz (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)
          (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fmedian3 at h; dsimp only at h
  rcases h1 : fminmaxAux d true false k ftz a b with ⟨d1, hiAB⟩; rw [h1] at h; dsimp only at h
  rcases h2 : fminmaxAux d1 false false k ftz a b with ⟨d2, loAB⟩; rw [h2] at h; dsimp only at h
  rcases h3 : fminmaxAux d2 true true k ftz loAB c with ⟨d3, mid⟩; rw [h3] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := fminmaxAux_val_raw h1; obtain ⟨s2, v2⟩ := fminmaxAux_val_raw h2
  obtain ⟨s3, v3⟩ := fminmaxAux_val_raw h3; obtain ⟨s4, v4⟩ := fminmaxAux_val_raw h
  refine ⟨s1.trans (s2.trans (s3.trans s4)), fun V m0 mf hc => ?_⟩
  have hc3 := hc.mono s4; have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  rw [v4 V m0 mf hc, v1 V m0 mf hc1, v3 V m0 mf hc3, v2 V m0 mf hc2,
    UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  have hlt : ∀ x : Arg, (UInt64.ofNat (x.val V k.bits).toNat).toNat < 2 ^ k.bits := fun x => by
    rw [bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]; exact BitVec.isLt _
  exact (Nat.mod_eq_of_lt (minmax_lt_two_pow false true k ftz
    (minmax_lt_two_pow true false k ftz (hlt a) (hlt b))
    (minmax_lt_two_pow true true k ftz (minmax_lt_two_pow false false k ftz (hlt a) (hlt b)) (hlt c)))).symm

/-! ## `fpick` (`Sem.Group.fpick`) soundness -/

theorem fpick_val {d d' : Dag} {isMax fz : Bool} {k : FKind} {a b r : Arg}
    (h : fpick d isMax fz k a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Group.fpick isMax fz k (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fpick at h; dsimp only at h
  rcases h1 : isNaN d k a with ⟨d1, na⟩; rw [h1] at h; dsimp only at h
  rcases h2 : isNaN d1 k b with ⟨d2, nb⟩; rw [h2] at h; dsimp only at h
  rcases h3 : (if fz then fflush d2 k a else (d2, a)) with ⟨d3, af⟩; rw [h3] at h; dsimp only at h
  rcases h4 : (if fz then fflush d3 k b else (d3, b)) with ⟨d4, bf⟩; rw [h4] at h; dsimp only at h
  rcases h5 : keyBV d4 k af with ⟨d5, ka⟩; rw [h5] at h; dsimp only at h
  rcases h6 : keyBV d5 k bf with ⟨d6, kb⟩; rw [h6] at h; dsimp only at h
  rcases h7 : (if isMax then d6.cmp .ult k.bits ka kb else d6.cmp .ult k.bits kb ka) with ⟨d7, pickB⟩
  rw [h7] at h; dsimp only at h
  rcases h8 : d7.ite k.bits pickB b a with ⟨d8, cmpRes⟩; rw [h8] at h; dsimp only at h
  rcases h9 : d8.ite k.bits nb a cmpRes with ⟨d9, noNa⟩; rw [h9] at h; dsimp only at h
  rcases h10 : d9.ite k.bits nb (.imm (Sem.Float.qnan k).toNat) b with ⟨d10, aNa⟩; rw [h10] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1; obtain ⟨s2, v2⟩ := isNaN_val h2
  have hfl : ∀ {da db : Dag} {x y : Arg}, (if fz then fflush da k x else (da, x)) = (db, y) →
      da.Sub db ∧ ∀ V m0 mf, db.Cons V m0 mf →
        UInt64.ofNat (y.val V k.bits).toNat =
          if fz then Sem.Float.flush k (UInt64.ofNat (x.val V k.bits).toNat) else UInt64.ofNat (x.val V k.bits).toNat := by
    intro da db x y hf; cases fz
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hf ⊢; obtain ⟨rfl, rfl⟩ := hf
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ => rfl⟩
    · simp only [↓reduceIte] at hf ⊢; obtain ⟨sf, vf⟩ := fflush_val_raw hf
      exact ⟨sf, fun V m0 mf hc => by rw [vf V m0 mf hc, UInt64.ofNat_toNat]⟩
  obtain ⟨s3, v3⟩ := hfl h3; obtain ⟨s4, v4⟩ := hfl h4
  obtain ⟨s5, v5⟩ := keyBV_val h5; obtain ⟨s6, v6⟩ := keyBV_val h6
  have ⟨s7, v7⟩ : d6.Sub d7 ∧ ∀ V m0 mf, d7.Cons V m0 mf →
      (holds V pickB ↔ if isMax then (ka.val V k.bits).toNat < (kb.val V k.bits).toNat
                       else (kb.val V k.bits).toNat < (ka.val V k.bits).toNat) := by
    cases isMax <;> simp only [↓reduceIte, Bool.false_eq_true] at h7 ⊢ <;> exact cmp_ult_holds h7
  obtain ⟨s8, v8⟩ := ite_val_toNat h8; obtain ⟨s9, v9⟩ := ite_val_toNat h9
  obtain ⟨s10, v10⟩ := ite_val_toNat h10; obtain ⟨s11, v11⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans s11))))))))),
    fun V m0 mf hc => ?_⟩
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hb_lt : (b.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt
  have hbu := bv_ofNat_u64 (fkind_bits_le k) hb_lt
  have hc10 := hc.mono s11; have hc9 := hc10.mono s10; have hc8 := hc9.mono s9; have hc7 := hc8.mono s8
  have hc6 := hc7.mono s7; have hc5 := hc6.mono s6; have hc4 := hc5.mono s5; have hc3 := hc4.mono s4
  have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  rw [v11 V m0 mf hc, iff_ite_eq (v1 V m0 mf hc1)]; unfold Sem.Group.fpick
  by_cases hna : Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp only [hna, ↓reduceIte, v10 V m0 mf hc10, iff_ite_eq (v2 V m0 mf hc2)]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, Nat.mod_eq_of_lt (qnan_lt k)]
    · simp [hnb, hbu, Nat.mod_eq_of_lt hb_lt]
  · simp only [Bool.not_eq_true] at hna
    simp only [hna, Bool.false_eq_true, ↓reduceIte, v9 V m0 mf hc9, iff_ite_eq (v2 V m0 mf hc2)]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, hau, Nat.mod_eq_of_lt ha_lt]
    · simp only [Bool.not_eq_true] at hnb
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, v8 V m0 mf hc8]
      have hv7 := v7 V m0 mf hc7
      rw [v5 V m0 mf hc5, v6 V m0 mf hc6, v3 V m0 mf hc3, v4 V m0 mf hc4] at hv7
      cases isMax <;> simp only [↓reduceIte, Bool.false_eq_true] at hv7 ⊢ <;>
        rw [← key_lt_iff] at hv7 <;> rw [iff_ite_eq hv7]
      · by_cases hlt : Sem.Float.key k (if fz then Sem.Float.flush k (UInt64.ofNat (b.val V k.bits).toNat)
            else UInt64.ofNat (b.val V k.bits).toNat) <
            Sem.Float.key k (if fz then Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)
            else UInt64.ofNat (a.val V k.bits).toNat) <;>
          simp [hlt, hau, hbu, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
      · by_cases hlt : Sem.Float.key k (if fz then Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)
            else UInt64.ofNat (a.val V k.bits).toNat) <
            Sem.Float.key k (if fz then Sem.Float.flush k (UInt64.ofNat (b.val V k.bits).toNat)
            else UInt64.ofNat (b.val V k.bits).toNat) <;>
          simp [hlt, hau, hbu, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]

/-! ## `fstep` (`Sem.Float.step`) soundness -/

theorem fstep_val {d d' : Dag} {k : FKind} {ftz : Bool} {edge x r : Arg}
    (h : fstep d k ftz edge x = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.step k ftz (UInt64.ofNat (edge.val V k.bits).toNat)
          (UInt64.ofNat (x.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fstep at h; dsimp only at h
  rcases h1 : fcmp d .olt k ftz x edge with ⟨d1, lt⟩; rw [h1] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := fcmp_val h1; obtain ⟨s2, v2⟩ := ite_val_toNat h
  refine ⟨s1.trans s2, fun V m0 mf hc => ?_⟩
  have hv1 := v1 V m0 mf (hc.mono s2)
  rw [v2 V m0 mf hc]; unfold Sem.Float.step
  have hholds : holds V lt ↔
      Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat)
        (UInt64.ofNat (edge.val V k.bits).toNat) = true := by
    have hlt_lt : (lt.val V 1).toNat < 2 := BitVec.isLt _
    have htb : (lt.val V 1).getLsbD 0 = decide ((lt.val V 1).toNat = 1) := by
      rw [BitVec.getLsbD]; rcases (by omega : (lt.val V 1).toNat = 0 ∨ (lt.val V 1).toNat = 1) with h' | h' <;> rw [h'] <;> decide
    unfold holds; rw [htb, hv1]
    cases Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat)
        (UInt64.ofNat (edge.val V k.bits).toNat) <;> decide
  rw [iff_ite_eq hholds]
  cases Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat)
      (UInt64.ofNat (edge.val V k.bits).toNat) <;> simp [Nat.mod_eq_of_lt (one_lt k)]

/-! ## `bf16ToF32` and `f32ToBf16` soundness -/

private theorem and_band_mask (n lo w : Nat) :
    n &&& ((2 ^ w - 1) * 2 ^ lo) = ((n / 2 ^ lo) % 2 ^ w) * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h : lo ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
      Nat.testBit_div_two_pow, show i - lo + lo = i by omega]
    exact Bool.and_comm _ _
  · simp [h]

private theorem roundG_zero (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (e : Int) (st : Bool) :
    Sem.Float.roundG p em inf sb ng 0 e st = if ng then sb else 0 := by
  unfold Sem.Float.roundG; simp

private theorem roundG_eval (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (m : UInt64)
    (e : Int) (st : Bool) (q : Int) (r : UInt64) (qq : Nat) (bits : UInt64)
    (hm : m ≠ 0) (hq : max ((m.log2.toNat : Int) + 1 + e - p) em = q)
    (hr : Sem.Float.roundSig m e q st = r) (hr0 : r ≠ 0)
    (hqq : (q - em).toNat = qq) (hqq_lt : qq < 2048)
    (hbits : (qq.toUInt64 <<< (p - 1).toUInt64) + r = bits) :
    Sem.Float.roundG p em inf sb ng m e st =
      (if ng then sb else 0) + (if bits ≥ inf then inf else bits) := by
  unfold Sem.Float.roundG
  simp only [beq_false_of_ne hm, beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hq, hr, hqq,
    show ¬ (qq ≥ 2048) by omega, hbits]
  split <;> rfl

/-- Shared 8-bit-exponent IEEE field extraction for `.bfloat` (`p=7, s=15`) and `.float` (`p=23, s=31`). -/
private theorem ieee8_fields (k : FKind) (p s : Nat)
    (hk : (k = .bfloat ∧ p = 7 ∧ s = 15) ∨ (k = .float ∧ p = 23 ∧ s = 31))
    (x : UInt64) (hx : x.toNat < 2 ^ k.bits) :
    let sg := x.toNat / 2 ^ s
    let exp := (x.toNat / 2 ^ p) % 2 ^ 8
    let fr := x.toNat % 2 ^ p
    x.toNat = sg * 2 ^ s + exp * 2 ^ p + fr ∧
    sg < 2 ∧ exp < 256 ∧ fr < 2 ^ p ∧
    (x &&& Sem.Float.signBit k).toNat = sg * 2 ^ s ∧
    (x &&& Sem.Float.infBits k).toNat = exp * 2 ^ p ∧
    (x &&& Sem.Float.fracMask k).toNat = fr ∧
    (x &&& Sem.Float.absMask k).toNat = x.toNat % 2 ^ s ∧
    Sem.Float.neg k x = decide (sg = 1) ∧
    ((x &&& Sem.Float.infBits k) == 0) = decide (exp = 0) ∧
    (((x &&& Sem.Float.infBits k) >>> (Sem.Float.prec k - 1).toUInt64)).toNat = exp := by
  have h2p : 0 < 2 ^ p := Nat.two_pow_pos p
  have hsg_lt : x.toNat / 2 ^ s < 2 := by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (dsimp only [FKind.bits] at hx; omega)
  have hexp_and : (x &&& Sem.Float.infBits k).toNat = ((x.toNat / 2 ^ p) % 2 ^ 8) * 2 ^ p := by
    rw [u64_and_toNat, show (Sem.Float.infBits k).toNat = (2 ^ 8 - 1) * 2 ^ p by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, and_band_mask]
  have hsg_and : (x &&& Sem.Float.signBit k).toNat = (x.toNat / 2 ^ s) * 2 ^ s := by
    rw [u64_and_toNat, show (Sem.Float.signBit k).toNat = (2 ^ 1 - 1) * 2 ^ s by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide,
      and_band_mask, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega, hsg_lt, Nat.mod_lt _ (by decide), Nat.mod_lt _ h2p, hsg_and, hexp_and, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u64_and_toNat, show (Sem.Float.fracMask k).toNat = 2 ^ p - 1 by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, Nat.and_two_pow_sub_one_eq_mod]
  · rw [u64_and_toNat, show (Sem.Float.absMask k).toNat = 2 ^ s - 1 by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, Nat.and_two_pow_sub_one_eq_mod]
  · unfold Sem.Float.neg; rw [bne, u64_beq_eq_decide, hsg_and]
    change (!decide ((x.toNat / 2 ^ s) * 2 ^ s = 0)) = decide (x.toNat / 2 ^ s = 1)
    by_cases h : x.toNat / 2 ^ s = 1
    · simp [h]
    · have h0 : x.toNat / 2 ^ s = 0 := Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hsg_lt) h)
      simp [h0]
  · rw [u64_beq_eq_decide, hexp_and]
    by_cases h0 : (x.toNat / 2 ^ p) % 2 ^ 8 = 0
    · simp [h0]
    · simp [h0]; rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · rw [UInt64.toNat_shiftRight, hexp_and,
      show (Sem.Float.prec k - 1).toUInt64.toNat % 64 = p by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide,
      Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ h2p]

private theorem cvtR_bf16_f32_eq (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    Sem.Float.cvtR .bfloat .float (Sem.Float.roundE .float) x =
      if Sem.Float.isNaN .bfloat x then Sem.Float.qnan .float else x <<< 16 := by
  unfold Sem.Float.cvtR
  by_cases hna : Sem.Float.isNaN .bfloat x = true
  · simp [hna]
  simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
  let sg := x.toNat / 2 ^ 15; let exp := (x.toNat / 2 ^ 7) % 2 ^ 8; let fr := x.toNat % 2 ^ 7
  obtain ⟨hdecomp, hsg_lt, hexp_lt, hfr_lt, hsg_and, hexp_and, hfr_and, habs_and, hneg, hm_cond, hf_val⟩ :=
    ieee8_fields .bfloat 7 15 (Or.inl ⟨rfl, rfl, rfl⟩) x hx
  dsimp only [Sem.Float.prec, Sem.Float.signBit, Sem.Float.infBits, Sem.Float.fracMask, Sem.Float.absMask] at hsg_and hexp_and hfr_and habs_and hm_cond hf_val
  change Sem.Float.neg .bfloat x = decide (sg = 1) at hneg
  change (x &&& 0x7F80 == 0) = decide (exp = 0) at hm_cond
  change (((x &&& 0x7F80) >>> (8 - 1 : Nat).toUInt64)).toNat = exp at hf_val
  have hna_le : x.toNat % 2 ^ 15 ≤ 0x7F80 := by
    unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits at hna; dsimp only at hna
    have : ¬ (0x7F80 : UInt64) < (x &&& 0x7FFF) := by simpa using hna
    rw [UInt64.lt_iff_toNat_lt, habs_and] at this; exact Nat.le_of_not_lt this
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  by_cases hinf : Sem.Float.isInf .bfloat x = true
  · simp only [hinf, ↓reduceIte]
    unfold Sem.Float.isInf Sem.Float.absMask Sem.Float.infBits at hinf; dsimp only at hinf
    rw [u64_beq_eq_decide, habs_and] at hinf; have hmod : x.toNat % 2 ^ 15 = 0x7F80 := by simpa using hinf
    by_cases hs : sg = 1
    · have hxeq : x = 0xFF80 := u64_eq_of_toNat_eq (by change x.toNat = 0xFF80; omega); subst hxeq; rfl
    · have hxeq : x = 0x7F80 := u64_eq_of_toNat_eq (by change x.toNat = 0x7F80; omega); subst hxeq; rfl
  · simp only [Bool.not_eq_true] at hinf; simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    have hinf_ne : x.toNat % 2 ^ 15 ≠ 0x7F80 := by
      unfold Sem.Float.isInf Sem.Float.absMask Sem.Float.infBits at hinf; dsimp only at hinf
      rw [u64_beq_eq_decide, habs_and] at hinf; simpa using hinf
    have hexp_le : exp ≤ 254 := by omega
    have hsgn_toNat : (if Sem.Float.neg .bfloat x then (0x80000000 : UInt64) else 0).toNat = sg * 2 ^ 31 := by
      rw [hneg]; by_cases hs : sg = 1 <;> (simp [hs]; try omega)
    by_cases he0 : exp = 0
    · by_cases hfr0 : fr = 0
      · have hmant0 : Sem.Float.mant .bfloat x = 0 := by
          unfold Sem.Float.mant Sem.Float.infBits Sem.Float.fracMask; dsimp only
          rw [hm_cond]; simp only [he0, decide_true, ↓reduceIte]; exact u64_eq_of_toNat_eq (by rw [hfr_and]; exact hfr0)
        apply u64_eq_of_toNat_eq; rw [hshl]
        unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
        rw [hmant0, roundG_zero, hsgn_toNat]; omega
      · have hmant_eq : (Sem.Float.mant .bfloat x).toNat = fr := by
          unfold Sem.Float.mant Sem.Float.infBits Sem.Float.fracMask; dsimp only
          rw [hm_cond]; simp only [he0, decide_true, ↓reduceIte]; exact hfr_and
        have hexpo_eq : Sem.Float.expo .bfloat x = -133 := by
          unfold Sem.Float.expo Sem.Float.infBits Sem.Float.prec Sem.Float.emin; dsimp only
          rw [hf_val, he0]; rfl
        have hm_ne0 : Sem.Float.mant .bfloat x ≠ 0 := fun h => hfr0 (by simpa [hmant_eq] using congrArg UInt64.toNat h)
        have hlog_lt : (Sem.Float.mant .bfloat x).log2.toNat < 7 := by
          change (Sem.Float.mant .bfloat x).toNat.log2 < 7; rw [hmant_eq, Nat.log2_lt hfr0]; omega
        have hr_eq : Sem.Float.roundSig (Sem.Float.mant .bfloat x) (-133) (-149) false = Sem.Float.mant .bfloat x <<< 16 := by
          unfold Sem.Float.roundSig; simp only [show (-149 : Int) ≤ -133 by omega, ↓reduceIte]; rfl
        have hr_toNat : (Sem.Float.mant .bfloat x <<< 16).toNat = fr * 2 ^ 16 := by
          rw [UInt64.toNat_shiftLeft, hmant_eq, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        have hr_ne0 : Sem.Float.mant .bfloat x <<< 16 ≠ 0 := fun h => by
          have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change fr * 2 ^ 16 = 0 at this; omega
        have hbits_eq : ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + (Sem.Float.mant .bfloat x <<< 16) =
            Sem.Float.mant .bfloat x <<< 16 := u64_eq_of_toNat_eq (by
          rw [UInt64.toNat_add, hr_toNat, show ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64).toNat = 0 from rfl,
            Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
        have hge : ¬ (Sem.Float.mant .bfloat x <<< 16 ≥ 0x7F800000) := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le, hr_toNat]; change ¬ 0x7F800000 ≤ fr * 2 ^ 16; omega
        apply u64_eq_of_toNat_eq; rw [hshl]
        unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
        rw [hexpo_eq, roundG_eval 24 (-149) 0x7F800000 0x80000000 _ _ _ _ (-149)
          (Sem.Float.mant .bfloat x <<< 16) 0 (Sem.Float.mant .bfloat x <<< 16)
          hm_ne0 (by omega) hr_eq hr_ne0 rfl (by omega) hbits_eq]
        simp only [hge, ↓reduceIte]; rw [UInt64.toNat_add, hsgn_toNat, hr_toNat, Nat.mod_eq_of_lt (by omega)]; omega
    · have hmant_eq : (Sem.Float.mant .bfloat x).toNat = fr + 128 := by
        unfold Sem.Float.mant Sem.Float.infBits Sem.Float.fracMask; dsimp only
        rw [hm_cond]; simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [UInt64.toNat_add, UInt64.toNat_add, hfr_and, show (0x7F : UInt64).toNat = 127 from rfl,
          show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hexpo_eq : Sem.Float.expo .bfloat x = (exp : Int) - 134 := by
        unfold Sem.Float.expo Sem.Float.infBits Sem.Float.prec Sem.Float.emin; dsimp only
        rw [hf_val]; simp only [he0, beq_iff_eq, ↓reduceIte]; omega
      have hm_ne0 : Sem.Float.mant .bfloat x ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h; rw [hmant_eq] at this; change fr + 128 = 0 at this; omega
      have hlog_eq : (Sem.Float.mant .bfloat x).log2.toNat = 7 := by
        change (Sem.Float.mant .bfloat x).toNat.log2 = 7; rw [hmant_eq, Nat.log2_eq_iff (by omega)]; omega
      have hr_eq : Sem.Float.roundSig (Sem.Float.mant .bfloat x) ((exp : Int) - 134) ((exp : Int) - 150) false =
          Sem.Float.mant .bfloat x <<< 16 := by
        unfold Sem.Float.roundSig
        simp only [show (exp : Int) - 150 ≤ (exp : Int) - 134 by omega, ↓reduceIte]
        rw [show (((exp : Int) - 134) - ((exp : Int) - 150)).toNat = 16 by omega]; rfl
      have hr_toNat : (Sem.Float.mant .bfloat x <<< 16).toNat = (fr + 128) * 2 ^ 16 := by
        rw [UInt64.toNat_shiftLeft, hmant_eq, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have hr_ne0 : Sem.Float.mant .bfloat x <<< 16 ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change (fr + 128) * 2 ^ 16 = 0 at this; omega
      let bits := ((exp - 1 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + (Sem.Float.mant .bfloat x <<< 16)
      have hbits_toNat : bits.toNat = exp * 2 ^ 23 + fr * 2 ^ 16 := by
        rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hr_toNat, show ((24 - 1 : Nat).toUInt64).toNat % 64 = 23 from rfl,
          show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)],
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hge : ¬ (bits ≥ 0x7F800000) := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits_toNat]; change ¬ 0x7F800000 ≤ exp * 2 ^ 23 + fr * 2 ^ 16; omega
      apply u64_eq_of_toNat_eq; rw [hshl]
      unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
      rw [hexpo_eq, roundG_eval 24 (-149) 0x7F800000 0x80000000 _ _ _ _ ((exp : Int) - 150)
        (Sem.Float.mant .bfloat x <<< 16) (exp - 1) bits
        hm_ne0 (by rw [hlog_eq]; omega) hr_eq hr_ne0 (by omega) (by omega) rfl]
      simp only [hge, ↓reduceIte]; rw [UInt64.toNat_add, hsgn_toNat, hbits_toNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem fpext_bf16_f32_eq (ftz : Bool) (x : UInt64) :
    Sem.Float.fpext .bfloat .float ftz x = Sem.Float.cvtR .bfloat .float (Sem.Float.roundE .float) x := by
  unfold Sem.Float.fpext Sem.Float.fcvt Sem.Float.rndFor; simp

private theorem fpext_bf16_f32_lt {x : UInt64} (hx : x.toNat < 2 ^ 16) (ftz : Bool) :
    (Sem.Float.fpext .bfloat .float ftz x).toNat < 2 ^ 32 := by
  rw [fpext_bf16_f32_eq, cvtR_bf16_f32_eq x hx]; split
  · decide
  · rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem bf16ToF32_val {d d' : Dag} {ftz : Bool} {a r : Arg}
    (h : bf16ToF32 d ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 32).toNat =
        (Sem.Float.fpext .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)).toNat % 2 ^ 32 := by
  unfold bf16ToF32 at h; dsimp only at h
  rcases h1 : isNaN d .bfloat a with ⟨d1, na⟩; rw [h1] at h; dsimp only at h
  rcases h2 : d1.concat 16 32 a (.imm 0) with ⟨d2, ext⟩; rw [h2] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1; obtain ⟨s2, v2⟩ := concat_val h2; obtain ⟨s3, v3⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc => ?_⟩
  have hc2 := hc.mono s3; have hc1 := hc2.mono s2
  have ha_lt : (a.val V 16).toNat < 2 ^ 16 := BitVec.isLt _
  have hau := bv_ofNat_u64 (by decide) ha_lt
  have hv1 := v1 V m0 mf hc1; dsimp only [FKind.bits] at hv1
  rw [fpext_bf16_f32_eq, cvtR_bf16_f32_eq _ (by rw [hau]; exact ha_lt), v3 V m0 mf hc, iff_ite_eq hv1]
  by_cases hna : Sem.Float.isNaN .bfloat (UInt64.ofNat (a.val V 16).toNat) = true
  · simp [hna]
  · simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
    have hv2 := congrArg BitVec.toNat (v2 V m0 mf hc2)
    rw [hv2, BitVec.toNat_setWidth, BitVec.toNat_append, Arg.val_imm, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      UInt64.toNat_shiftLeft, hau, show (16 : UInt64).toNat % 64 = 16 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem roundE_float_exp_field {ng : Bool} {exp fr : Nat} {m : UInt64}
    (hexp : exp ≤ 254) (hfr : fr < 2 ^ 23)
    (hm : m.toNat = if exp = 0 then fr else fr + 2 ^ 23) :
    (Sem.Float.roundE .float ng m (if exp = 0 then -149 else (exp : Int) - 150) false &&& 0x7F800000).toNat =
      exp * 2 ^ 23 := by
  unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
  have hsgn : (if ng then (0x80000000 : UInt64) else 0).toNat = (if ng then 2 ^ 31 else 0) := by cases ng <;> rfl
  have hexp_band : ∀ n : Nat, n < 2 ^ 32 → (n / 2 ^ 23) % 2 ^ 8 = exp →
      n &&& (0x7F800000 : UInt64).toNat = exp * 2 ^ 23 := fun n _ hdiv => by
    rw [show (0x7F800000 : UInt64).toNat = (2 ^ 8 - 1) * 2 ^ 23 from rfl, and_band_mask, hdiv]
  have hsh0 : ∀ (e : Int), Sem.Float.roundSig m e e false = m := fun e => by
    unfold Sem.Float.roundSig; simp only [Int.le_refl, ↓reduceIte]
    apply u64_eq_of_toNat_eq; rw [UInt64.toNat_shiftLeft, show (e - e).toNat = 0 by omega,
      show (0 : Nat).toUInt64.toNat % 64 = 0 from rfl, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt_size m)]
  by_cases he0 : exp = 0
  · subst he0; simp only [↓reduceIte] at hm ⊢
    by_cases hm0 : m = 0
    · subst hm0; rw [roundG_zero]; cases ng <;> rfl
    · have hm_ne : m.toNat ≠ 0 := fun h => hm0 (u64_eq_of_toNat_eq h)
      have hlog : m.log2.toNat < 23 := by change m.toNat.log2 < 23; rw [Nat.log2_lt hm_ne, hm]; exact hfr
      have hbits : ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + m = m := u64_eq_of_toNat_eq (by
        rw [UInt64.toNat_add, show ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64).toNat = 0 from rfl,
          Nat.zero_add, Nat.mod_eq_of_lt (UInt64.toNat_lt_size m)])
      have hge : ¬ (m ≥ 0x7F800000) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, hm]; change ¬ 0x7F800000 ≤ fr; omega
      rw [roundG_eval 24 (-149) 0x7F800000 0x80000000 ng m (-149) false (-149) m 0 m
        hm0 (by omega) (hsh0 _) hm0 rfl (by omega) hbits]
      simp only [hge, ↓reduceIte]
      rw [u64_and_toNat, UInt64.toNat_add, hsgn, hm, Nat.mod_eq_of_lt (by cases ng <;> simp <;> omega)]
      exact hexp_band _ (by cases ng <;> simp <;> omega) (by cases ng <;> simp <;> omega)
  · simp only [he0, ↓reduceIte] at hm ⊢
    have hm0 : m ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hm] at this; change fr + 2 ^ 23 = 0 at this; omega
    have hlog : m.log2.toNat = 23 := by change m.toNat.log2 = 23; rw [hm, Nat.log2_eq_iff (by omega)]; omega
    let bits := ((exp - 1 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + m
    have hbits : bits.toNat = exp * 2 ^ 23 + fr := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hm, show ((24 - 1 : Nat).toUInt64).toNat % 64 = 23 from rfl,
        show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)],
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hge : ¬ (bits ≥ 0x7F800000) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits]; change ¬ 0x7F800000 ≤ exp * 2 ^ 23 + fr; omega
    rw [roundG_eval 24 (-149) 0x7F800000 0x80000000 ng m ((exp : Int) - 150) false ((exp : Int) - 150) m
      (exp - 1) bits hm0 (by rw [hlog]; omega) (hsh0 _) hm0 (by omega) (by omega) rfl]
    simp only [hge, ↓reduceIte]
    rw [u64_and_toNat, UInt64.toNat_add, hsgn, hbits, Nat.mod_eq_of_lt (by cases ng <;> simp <;> omega)]
    exact hexp_band _ (by cases ng <;> simp <;> omega) (by cases ng <;> simp <;> omega)

private theorem roundE_float_exp0_eq0 {ng : Bool} {m : UInt64} (hm_lt : m.toNat < 2 ^ 23) :
    Sem.Float.roundE .float ng m (-149) false &&& 0x7F800000 = 0 :=
  u64_eq_of_toNat_eq (by simpa using roundE_float_exp_field (ng := ng) (exp := 0) (fr := m.toNat) (by omega) hm_lt rfl)

private theorem roundE_float_norm_ne0 {ng : Bool} {exp fr : Nat} {m : UInt64}
    (hexp1 : 1 ≤ exp) (hexp2 : exp ≤ 254) (hfr : fr < 2 ^ 23) (hm : m.toNat = fr + 2 ^ 23) :
    (Sem.Float.roundE .float ng m ((exp : Int) - 150) false &&& 0x7F800000 == 0) = false := by
  have h := roundE_float_exp_field (ng := ng) (exp := exp) (fr := fr) (m := m) hexp2 hfr (by simp [show exp ≠ 0 by omega, hm])
  simp only [show exp ≠ 0 by omega, ↓reduceIte] at h
  rw [u64_beq_eq_decide, h]; simp; omega

private theorem roundE_bfloat_of_f32_norm {sg exp fr : Nat} {ng : Bool} {m : UInt64}
    (hsg : sg < 2) (hng : ng = decide (sg = 1))
    (hexp1 : 1 ≤ exp) (hexp2 : exp ≤ 254) (hfr : fr < 2 ^ 23) (hm : m.toNat = fr + 2 ^ 23) :
    (Sem.Float.roundE .bfloat ng m ((exp : Int) - 150) false).toNat =
      sg * 2 ^ 15 + exp * 2 ^ 7 + fr / 2 ^ 16 +
        (if fr % 2 ^ 16 > 0x8000 ∨ (fr % 2 ^ 16 = 0x8000 ∧ (fr / 2 ^ 16) % 2 = 1) then 1 else 0) := by
  unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
  have hm0 : m ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hm] at this; change fr + 2 ^ 23 = 0 at this; omega
  have hlog : m.log2.toNat = 23 := by change m.toNat.log2 = 23; rw [hm, Nat.log2_eq_iff (by omega)]; omega
  let hiFr := fr / 2 ^ 16; let lo := fr % 2 ^ 16
  let carry : Nat := if lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1) then 1 else 0
  have hcarry_le : carry ≤ 1 := by simp only [carry]; split <;> omega
  have hr0_toNat : (m >>> (16 : UInt64)).toNat = hiFr + 128 := by
    rw [UInt64.toNat_shiftRight, hm, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have hrest_toNat : (m &&& (((1 : UInt64) <<< 16) - 1)).toNat = lo := by
    rw [u64_and_toNat, hm, show (((1 : UInt64) <<< 16) - 1).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hr0_lsb : ((m >>> (16 : UInt64)) &&& 1 == 1) = decide (hiFr % 2 = 1) := by
    rw [u64_beq_eq_decide, u64_and_toNat, hr0_toNat, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (hiFr + 128) % 2 = hiFr % 2 by omega]
  let r := Sem.Float.roundSig m ((exp : Int) - 150) ((exp : Int) - 134) false
  have hr_toNat : r.toNat = hiFr + 128 + carry := by
    show (Sem.Float.roundSig m ((exp : Int) - 150) ((exp : Int) - 134) false).toNat = _
    unfold Sem.Float.roundSig
    simp only [show ¬ ((exp : Int) - 134 ≤ (exp : Int) - 150) by omega,
      show (((exp : Int) - 134) - ((exp : Int) - 150)).toNat = 16 by omega, show ¬ (16 ≥ 64) by omega, ↓reduceIte]
    rw [show (16 : Nat).toUInt64 = (16 : UInt64) from rfl, show ((1 : UInt64) <<< ((16 : UInt64) - 1)) = (0x8000 : UInt64) from rfl,
      show ((m &&& (((1 : UInt64) <<< 16) - 1)) == 0x8000) = decide (lo = 0x8000) by rw [u64_beq_eq_decide, hrest_toNat]; rfl,
      Bool.false_or, hr0_lsb]
    have hgt_iff : ((0x8000 : UInt64) < (m &&& (((1 : UInt64) <<< 16) - 1))) ↔ lo > 0x8000 := by
      rw [UInt64.lt_iff_toNat_lt, hrest_toNat]; change 0x8000 < lo ↔ lo > 0x8000; omega
    have hup_iff : (decide ((0x8000 : UInt64) < (m &&& (((1 : UInt64) <<< 16) - 1))) ||
        (decide (lo = 0x8000) && decide (hiFr % 2 = 1))) = true ↔
        (lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1)) := by
      simp [Bool.or_eq_true, Bool.and_eq_true, hgt_iff]
    dsimp only [carry]
    by_cases hup : lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1)
    · simp only [hup_iff.mpr hup, hup, ↓reduceIte, UInt64.toNat_add, hr0_toNat, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [Bool.eq_false_iff.mpr (mt hup_iff.mp hup), hup, Bool.false_eq_true, ↓reduceIte, hr0_toNat, Nat.add_zero]
  have hr0 : r ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change hiFr + 128 + carry = 0 at this; omega
  let bits := ((exp - 1 : Nat).toUInt64 <<< (8 - 1 : Nat).toUInt64) + r
  have hbits : bits.toNat = exp * 2 ^ 7 + hiFr + carry := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hr_toNat, show ((8 - 1 : Nat).toUInt64).toNat % 64 = 7 from rfl,
      show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)],
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsgn16 : (if ng then (0x8000 : UInt64) else 0).toNat = sg * 2 ^ 15 := by
    rw [hng]; by_cases hs : sg = 1 <;> simp [hs] <;> omega
  rw [roundG_eval 8 (-133) 0x7F80 0x8000 ng m ((exp : Int) - 150) false ((exp : Int) - 134) r
    (exp - 1) bits hm0 (by rw [hlog]; omega) rfl hr0 (by omega) (by omega) rfl, UInt64.toNat_add, hsgn16]
  change _ = sg * 2 ^ 15 + exp * 2 ^ 7 + hiFr + carry
  by_cases hge : bits ≥ 0x7F80
  · simp only [hge, ↓reduceIte]; rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits] at hge
    rw [show (0x7F80 : UInt64).toNat = 0x7F80 from rfl, Nat.mod_eq_of_lt (by omega)]
    change 0x7F80 ≤ exp * 2 ^ 7 + hiFr + carry at hge; omega
  · simp only [hge, ↓reduceIte, hbits]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem f32_rne_div_eq (sg exp fr : Nat) :
    sg * 2 ^ 15 + exp * 2 ^ 7 + fr / 2 ^ 16 +
      (if fr % 2 ^ 16 > 0x8000 ∨ (fr % 2 ^ 16 = 0x8000 ∧ (fr / 2 ^ 16) % 2 = 1) then 1 else 0) =
      (sg * 2 ^ 31 + exp * 2 ^ 23 + fr + (if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF)) / 2 ^ 16 := by
  by_cases hodd : (fr / 2 ^ 16) % 2 = 1
  · simp only [hodd, ↓reduceIte, and_true]
    by_cases h1 : fr % 2 ^ 16 > 0x8000 <;> by_cases h2 : fr % 2 ^ 16 = 0x8000 <;> simp [h1, h2] <;> omega
  · simp only [hodd, ↓reduceIte, and_false, or_false]
    by_cases h1 : fr % 2 ^ 16 > 0x8000 <;> simp [h1] <;> omega

private theorem cvtR_f32_bf16_norm (x : UInt64) (sg exp fr : Nat)
    (hdecomp : x.toNat = sg * 2 ^ 31 + exp * 2 ^ 23 + fr)
    (hsg_lt : sg < 2) (hexp1 : 1 ≤ exp) (hexp_le : exp ≤ 254) (hfr_lt : fr < 2 ^ 23)
    (hneg : Sem.Float.neg .float x = decide (sg = 1))
    (hmant_eq : (Sem.Float.mant .float x).toNat = fr + 2 ^ 23)
    (hexpo_eq : Sem.Float.expo .float x = (exp : Int) - 150) :
    Sem.Float.roundBf (Sem.Float.neg .float x) (Sem.Float.mant .float x) (Sem.Float.expo .float x) false =
      ((x + (if x.toNat.testBit 16 then 0x8000 else 0x7FFF)) >>> 16) &&& 0xFFFF := by
  unfold Sem.Float.roundBf
  rw [hexpo_eq, roundE_float_norm_ne0 hexp1 hexp_le hfr_lt hmant_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply u64_eq_of_toNat_eq
  rw [roundE_bfloat_of_f32_norm hsg_lt hneg hexp1 hexp_le hfr_lt hmant_eq]
  have htb16 : x.toNat.testBit 16 = decide ((fr / 2 ^ 16) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show x.toNat / 2 ^ 16 % 2 = (fr / 2 ^ 16) % 2 by omega]
  rw [u64_and_toNat, UInt64.toNat_shiftRight, UInt64.toNat_add, htb16,
    show (16 : UInt64).toNat % 64 = 16 from rfl, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    show (if decide ((fr / 2 ^ 16) % 2 = 1) = true then (0x8000 : UInt64) else 0x7FFF).toNat =
      if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF by by_cases hodd : (fr / 2 ^ 16) % 2 = 1 <;> simp [hodd] <;> rfl,
    hdecomp]
  have hlt64 : sg * 2 ^ 31 + exp * 2 ^ 23 + fr + (if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF) < 2 ^ 64 := by split <;> omega
  have hlt16 : (sg * 2 ^ 31 + exp * 2 ^ 23 + fr + (if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF)) / 2 ^ 16 < 2 ^ 16 := by split <;> omega
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt16]
  exact f32_rne_div_eq sg exp fr

private theorem cvtR_f32_bf16_fin (x : UInt64) (hx : x.toNat < 2 ^ 32)
    (hna : Sem.Float.isNaN .float x = false) (hinf : Sem.Float.isInf .float x = false) :
    Sem.Float.roundBf (Sem.Float.neg .float x) (Sem.Float.mant .float x) (Sem.Float.expo .float x) false =
      if (x &&& 0x7F800000) == 0 then Sem.Float.zeroOf .bfloat (Sem.Float.neg .float x)
      else ((x + (if x.toNat.testBit 16 then 0x8000 else 0x7FFF)) >>> 16) &&& 0xFFFF := by
  let sg := x.toNat / 2 ^ 31; let exp := (x.toNat / 2 ^ 23) % 2 ^ 8; let fr := x.toNat % 2 ^ 23
  obtain ⟨hdecomp, hsg_lt, _, hfr_lt, _, _, hfr_and, habs_and, hneg, hexp_cond, hf_val⟩ :=
    ieee8_fields .float 23 31 (Or.inr ⟨rfl, rfl, rfl⟩) x hx
  dsimp only [Sem.Float.prec, Sem.Float.signBit, Sem.Float.infBits, Sem.Float.fracMask, Sem.Float.absMask] at hfr_and habs_and hexp_cond hf_val
  change Sem.Float.neg .float x = decide (sg = 1) at hneg
  change (x &&& 0x7F800000 == 0) = decide (exp = 0) at hexp_cond
  change (((x &&& 0x7F800000) >>> (24 - 1 : Nat).toUInt64)).toNat = exp at hf_val
  have hna_le : x.toNat % 2 ^ 31 ≤ 0x7F800000 := by
    unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits at hna; dsimp only at hna
    have : ¬ (0x7F800000 : UInt64) < (x &&& 0x7FFFFFFF) := by simpa using hna
    rw [UInt64.lt_iff_toNat_lt, habs_and] at this; exact Nat.le_of_not_lt this
  have hinf_ne : x.toNat % 2 ^ 31 ≠ 0x7F800000 := by
    unfold Sem.Float.isInf Sem.Float.absMask Sem.Float.infBits at hinf; dsimp only at hinf
    rw [u64_beq_eq_decide, habs_and] at hinf; simpa using hinf
  have hexp_le : exp ≤ 254 := by omega
  rw [hexp_cond]
  by_cases he0 : exp = 0
  · simp only [he0, decide_true, ↓reduceIte]
    have hmant_eq : (Sem.Float.mant .float x).toNat = fr := by
      unfold Sem.Float.mant Sem.Float.infBits Sem.Float.fracMask; dsimp only
      rw [hexp_cond]; simp only [he0, decide_true, ↓reduceIte]; exact hfr_and
    have hexpo_eq : Sem.Float.expo .float x = -149 := by
      unfold Sem.Float.expo Sem.Float.infBits Sem.Float.prec Sem.Float.emin; dsimp only
      rw [hf_val, he0]; rfl
    unfold Sem.Float.roundBf
    rw [hexpo_eq, roundE_float_exp0_eq0 (by rw [hmant_eq]; exact hfr_lt)]; simp
  · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmant_eq : (Sem.Float.mant .float x).toNat = fr + 2 ^ 23 := by
      unfold Sem.Float.mant Sem.Float.infBits Sem.Float.fracMask; dsimp only
      rw [hexp_cond]; simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.toNat_add, UInt64.toNat_add, hfr_and,
        show (0x7FFFFF : UInt64).toNat = 2 ^ 23 - 1 from rfl, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : fr + (2 ^ 23 - 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : fr + (2 ^ 23 - 1) + 1 < 2 ^ 64)]
    have hexpo_eq : Sem.Float.expo .float x = (exp : Int) - 150 := by
      unfold Sem.Float.expo Sem.Float.infBits Sem.Float.prec Sem.Float.emin; dsimp only
      rw [hf_val]; simp only [he0, beq_iff_eq, ↓reduceIte]; omega
    exact cvtR_f32_bf16_norm x sg exp fr hdecomp hsg_lt (Nat.pos_of_ne_zero he0) hexp_le hfr_lt hneg hmant_eq hexpo_eq

private theorem cvtR_f32_bf16_eq (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    Sem.Float.cvtR .float .bfloat Sem.Float.roundBf x =
      if Sem.Float.isNaN .float x then Sem.Float.qnan .bfloat
      else if (x &&& 0x7F800000) == 0 then Sem.Float.zeroOf .bfloat (Sem.Float.neg .float x)
      else ((x + (if x.toNat.testBit 16 then 0x8000 else 0x7FFF)) >>> 16) &&& 0xFFFF := by
  unfold Sem.Float.cvtR
  by_cases hna : Sem.Float.isNaN .float x = true
  · simp [hna]
  simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
  by_cases hinf : Sem.Float.isInf .float x = true
  · simp only [hinf, ↓reduceIte]
    have habs_and : (x &&& 0x7FFFFFFF).toNat = x.toNat % 2 ^ 31 := by
      rw [u64_and_toNat, show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold Sem.Float.isInf Sem.Float.absMask Sem.Float.infBits at hinf; dsimp only at hinf
    rw [u64_beq_eq_decide, habs_and] at hinf
    have hmod : x.toNat % 2 ^ 31 = 0x7F800000 := by simpa using hinf
    have hdm := Nat.div_add_mod x.toNat (2 ^ 31)
    by_cases hs : x.toNat / 2 ^ 31 = 1
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0xFF800000 : UInt64).toNat by change x.toNat = 0xFF800000; omega)]; decide
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0x7F800000 : UInt64).toNat by change x.toNat = 0x7F800000; omega)]; decide
  · simp only [Bool.not_eq_true] at hinf; simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    exact cvtR_f32_bf16_fin x hx hna hinf

private theorem fptrunc_f32_bf16_eq (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    Sem.Float.fptrunc .float .bfloat ftz x = Sem.Float.cvtR .float .bfloat Sem.Float.roundBf x := by
  unfold Sem.Float.fptrunc Sem.Float.fcvt Sem.Float.rndFor
  simp only [beq_self_eq_true, Bool.and_true, show (FKind.bfloat == FKind.float) = false by decide,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases ftz
  · rfl
  · simp only [↓reduceIte]
    rw [cvtR_f32_bf16_eq _ (flush_lt_two_pow .float hx), cvtR_f32_bf16_eq x hx, flush_eq .float x hx]
    dsimp only [Sem.Float.infBits, Sem.Float.signBit]
    by_cases he0 : (x &&& 0x7F800000 == 0) = true
    · simp only [he0, ↓reduceIte]
      have hna1 : Sem.Float.isNaN .float (x &&& 0x80000000) = false := by
        unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits; dsimp only
        rw [UInt64.and_assoc, show ((0x80000000 : UInt64) &&& 0x7FFFFFFF) = 0 by decide, UInt64.and_zero]; decide
      have hna2 : Sem.Float.isNaN .float x = false := by
        unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits; dsimp only
        have he0n : x.toNat &&& 0x7F800000 = 0 := by simpa [u64_and_toNat] using congrArg UInt64.toNat (beq_iff_eq.mp he0)
        rw [show (0x7F800000 : Nat) = (2 ^ 8 - 1) * 2 ^ 23 by decide, and_band_mask] at he0n
        rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, u64_and_toNat,
          show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        change ¬ 0x7F800000 < x.toNat % 2 ^ 31; omega
      have hexp1 : ((x &&& 0x80000000) &&& 0x7F800000 == 0) = true := by
        rw [UInt64.and_assoc, show ((0x80000000 : UInt64) &&& 0x7F800000) = 0 by decide, UInt64.and_zero]; rfl
      have hneg_eq : Sem.Float.neg .float (x &&& 0x80000000) = Sem.Float.neg .float x := by
        unfold Sem.Float.neg Sem.Float.signBit; dsimp only
        rw [UInt64.and_assoc, show ((0x80000000 : UInt64) &&& 0x80000000) = 0x80000000 by decide]
      simp only [hna1, hna2, Bool.false_eq_true, ↓reduceIte, hexp1, hneg_eq]
    · simp only [Bool.not_eq_true] at he0; simp only [he0, Bool.false_eq_true, ↓reduceIte]

theorem f32ToBf16_val {d d' : Dag} {ftz : Bool} {a r : Arg}
    (h : f32ToBf16 d ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 16).toNat =
        (Sem.Float.fptrunc .float .bfloat ftz (UInt64.ofNat (a.val V 32).toNat)).toNat % 2 ^ 16 := by
  unfold f32ToBf16 at h; dsimp only at h
  rcases h1 : isNaN d .float a with ⟨d1, na⟩; rw [h1] at h; dsimp only at h
  rcases h2 : d1.bin .and 32 a (.imm 0x7F800000) with ⟨d2, exp⟩; rw [h2] at h; dsimp only at h
  rcases h3 : d2.cmp .eq 32 exp (.imm 0) with ⟨d3, exp0⟩; rw [h3] at h; dsimp only at h
  rcases h4 : d3.extract 32 16 1 a with ⟨d4, lsb1⟩; rw [h4] at h; dsimp only at h
  rcases h5 : d4.ite 32 lsb1 (.imm 0x8000) (.imm 0x7FFF) with ⟨d5, rb⟩; rw [h5] at h; dsimp only at h
  rcases h6 : d5.bin .add 32 a rb with ⟨d6, sum⟩; rw [h6] at h; dsimp only at h
  rcases h7 : d6.extract 32 16 16 sum with ⟨d7, rne16⟩; rw [h7] at h; dsimp only at h
  rcases h8 : d7.extract 32 31 1 a with ⟨d8, sgn1⟩; rw [h8] at h; dsimp only at h
  rcases h9 : d8.ite 16 sgn1 (.imm 0x8000) (.imm 0) with ⟨d9, sgn16⟩; rw [h9] at h; dsimp only at h
  rcases h10 : d9.ite 16 exp0 sgn16 rne16 with ⟨d10, nonNaN⟩; rw [h10] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1; obtain ⟨s2, v2⟩ := bin_val (by decide) h2; obtain ⟨s3, v3⟩ := cmp_eq_holds h3
  obtain ⟨s4, v4⟩ := extract_val h4; obtain ⟨s5, v5⟩ := ite_val_toNat h5; obtain ⟨s6, v6⟩ := bin_val (by decide) h6
  obtain ⟨s7, v7⟩ := extract_val h7; obtain ⟨s8, v8⟩ := extract_val h8; obtain ⟨s9, v9⟩ := ite_val_toNat h9
  obtain ⟨s10, v10⟩ := ite_val_toNat h10; obtain ⟨s11, v11⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans s11))))))))),
    fun V m0 mf hc => ?_⟩
  have hc10 := hc.mono s11; have hc9 := hc10.mono s10; have hc8 := hc9.mono s9; have hc7 := hc8.mono s8
  have hc6 := hc7.mono s7; have hc5 := hc6.mono s6; have hc4 := hc5.mono s5; have hc3 := hc4.mono s4
  have hc2 := hc3.mono s3; have hc1 := hc2.mono s2
  have ha_lt : (a.val V 32).toNat < 2 ^ 32 := BitVec.isLt _
  have hau := bv_ofNat_u64 (by decide) ha_lt
  have hv1 := v1 V m0 mf hc1; dsimp only [FKind.bits] at hv1
  rw [fptrunc_f32_bf16_eq ftz _ (by rw [hau]; exact ha_lt),
    cvtR_f32_bf16_eq _ (by rw [hau]; exact ha_lt), v11 V m0 mf hc, iff_ite_eq hv1]
  by_cases hna : Sem.Float.isNaN .float (UInt64.ofNat (a.val V 32).toNat) = true
  · simp [hna]
  · simp only [Bool.not_eq_true] at hna
    simp only [hna, Bool.false_eq_true, ↓reduceIte, v10 V m0 mf hc10]
    have hv2 := congrArg BitVec.toNat (v2 V m0 mf hc2)
    have hv3 := v3 V m0 mf hc3
    simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0x7F800000 : Nat) % 2 ^ 32 = 0x7F800000 by decide] at hv2
    rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, hv2] at hv3
    have hexp_cond : ((UInt64.ofNat (a.val V 32).toNat &&& 0x7F800000 == 0) : Bool) =
        decide ((a.val V 32).toNat &&& 0x7F800000 = 0) := by rw [u64_beq_eq_decide, u64_and_toNat, hau]; rfl
    rw [hexp_cond, iff_ite_eq hv3]
    by_cases hz : (a.val V 32).toNat &&& 0x7F800000 = 0
    · simp only [hz, decide_true, ↓reduceIte, v9 V m0 mf hc9]
      have hsgn_iff : holds V sgn1 ↔ Sem.Float.neg .float (UInt64.ofNat (a.val V 32).toNat) = true := by
        unfold holds; rw [v8 V m0 mf hc8, BitVec.getLsbD_extractLsb']
        simp only [show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD,
          neg_iff_ge_signBit .float ha_lt, decide_eq_true_iff, Nat.testBit_eq_decide_div_mod_eq,
          show (Sem.Float.signBit .float).toNat = 2 ^ 31 by decide]; omega
      unfold Sem.Float.zeroOf Sem.Float.signBit
      rw [iff_ite_eq hsgn_iff]
      cases Sem.Float.neg .float (UInt64.ofNat (a.val V 32).toNat) <;> simp
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlsb_iff : holds V lsb1 ↔ (a.val V 32).toNat.testBit 16 = true := by
        unfold holds; rw [v4 V m0 mf hc4, BitVec.getLsbD_extractLsb']
        simp only [show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD]
      have hna_le : (a.val V 32).toNat % 2 ^ 31 ≤ 0x7F800000 := by
        unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits at hna
        have : ¬ (0x7F800000 : UInt64) < (UInt64.ofNat (a.val V 32).toNat &&& 0x7FFFFFFF) := by simpa using hna
        rw [UInt64.lt_iff_toNat_lt, u64_and_toNat, hau, show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod] at this
        change ¬ 0x7F800000 < (a.val V 32).toNat % 2 ^ 31 at this; omega
      have hrb_val : (rb.val V 32).toNat = if (a.val V 32).toNat.testBit 16 then 0x8000 else 0x7FFF := by
        rw [v5 V m0 mf hc5, iff_ite_eq hlsb_iff]; cases (a.val V 32).toNat.testBit 16 <;> simp
      have hno_ovf : (a.val V 32).toNat + (if (a.val V 32).toNat.testBit 16 then 0x8000 else 0x7FFF) < 2 ^ 32 := by
        by_cases hinf : (a.val V 32).toNat % 2 ^ 31 = 0x7F800000
        · have htb : (a.val V 32).toNat.testBit 16 = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, show (a.val V 32).toNat / 2 ^ 16 % 2 = 0 by omega]; rfl
          rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · split <;> omega
      have hv6 := congrArg BitVec.toNat (v6 V m0 mf hc6)
      simp only [Node.sem, BitVec.toNat_add] at hv6
      rw [congrArg BitVec.toNat (v7 V m0 mf hc7), BitVec.extractLsb'_toNat, hv6, hrb_val,
        Nat.mod_eq_of_lt hno_ovf, Nat.shiftRight_eq_div_pow, hau, u64_and_toNat, UInt64.toNat_shiftRight,
        UInt64.toNat_add, hau, show (16 : UInt64).toNat % 64 = 16 by decide,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
        show (if (a.val V 32).toNat.testBit 16 = true then (0x8000 : UInt64) else 0x7FFF).toNat =
          if (a.val V 32).toNat.testBit 16 = true then 0x8000 else 0x7FFF by cases (a.val V 32).toNat.testBit 16 <;> rfl,
        Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_mod]

private theorem bf16ToF32_fz32_val {d d' : Dag} {ftz : Bool} {a r : Arg}
    (h : (let (d1, r1) := bf16ToF32 d ftz a; fz32 d1 .float ftz r1) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 32).toNat =
        (Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)).toNat % 2 ^ 32 := by
  dsimp only at h; rcases h1 : bf16ToF32 d ftz a with ⟨d1, r1⟩; rw [h1] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bf16ToF32_val h1; obtain ⟨s2, v2⟩ := fz32_val h
  refine ⟨s1.trans s2, fun V m0 mf hc => ?_⟩
  have hfp_lt : (Sem.Float.fpext .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)).toNat < 2 ^ 32 :=
    fpext_bf16_f32_lt (by rw [bv_ofNat_u64 (by decide) (BitVec.isLt _)]; exact BitVec.isLt _) ftz
  have hv1 := v1 V m0 mf (hc.mono s2); rw [Nat.mod_eq_of_lt hfp_lt] at hv1
  have hv2 : (r.val V 32).toNat = (Sem.Float.fz32 .float ftz (UInt64.ofNat (r1.val V 32).toNat)).toNat := v2 V m0 mf hc
  rw [hv2, hv1, UInt64.ofNat_toNat]
  have heq : Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat) =
      Sem.Float.fz32 .float ftz (Sem.Float.fpext .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)) := by
    unfold Sem.Float.fptrunc Sem.Float.fpext Sem.Float.fcvt Sem.Float.fz32; simp
  rw [heq]
  exact (Nat.mod_eq_of_lt (by simpa [FKind.bits, UInt64.ofNat_toNat] using fz32_lt_two_pow .float ftz hfp_lt)).symm

private theorem opq_fpext_val {d d' : Dag} {k ko : FKind} {ftz : Bool} {a b c r : Arg}
    (h : opq d (.fpext k ko ftz) a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V (Opq.fpext k ko ftz).width).toNat = ((Opq.fpext k ko ftz).evalA V a b c).toNat % 2 ^ (Opq.fpext k ko ftz).width := by
  dsimp only [opq] at h; split at h
  · rename_i hbf; obtain ⟨rfl, rfl⟩ : k = .bfloat ∧ ko = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hbf
    simpa only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, FKind.bits] using bf16ToF32_val h
  · exact Prove.opaque_val h

private theorem opq_cvt_dispatch_val {d d' : Dag} {k ko : FKind} {ftz : Bool} {a b c r : Arg}
    {o : Opq} (hwidth : o.width = ko.bits)
    (heval_bf : k = .bfloat → ko = .float →
      ∀ V, o.evalA V a b c = Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat))
    (heval_fb : k = .float → ko = .bfloat →
      ∀ V, o.evalA V a b c = Sem.Float.fptrunc .float .bfloat ftz (UInt64.ofNat (a.val V 32).toNat))
    (h : (if k == .bfloat && ko == .float then let (d1, r1) := bf16ToF32 d ftz a; fz32 d1 .float ftz r1
          else if k == .float && ko == .bfloat then f32ToBf16 d ftz a
          else d.opaque o a b c) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  split at h
  · rename_i hbf; obtain ⟨rfl, rfl⟩ : k = .bfloat ∧ ko = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hbf
    obtain ⟨hs, hv⟩ := bf16ToF32_fz32_val h
    exact ⟨hs, fun V m0 mf hc => by rw [hwidth, heval_bf rfl rfl]; exact hv V m0 mf hc⟩
  · split at h
    · rename_i _ hfb; obtain ⟨rfl, rfl⟩ : k = .float ∧ ko = .bfloat := by simpa [Bool.and_eq_true, beq_iff_eq] using hfb
      obtain ⟨hs, hv⟩ := f32ToBf16_val h
      exact ⟨hs, fun V m0 mf hc => by rw [hwidth, heval_fb rfl rfl]; exact hv V m0 mf hc⟩
    · exact Prove.opaque_val h

private theorem opq_mmaCvtF32_val {d d' : Dag} {k : FKind} {a b c r : Arg}
    (h : opq d (.mmaCvtF32 k) a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V (Opq.mmaCvtF32 k).width).toNat = ((Opq.mmaCvtF32 k).evalA V a b c).toNat % 2 ^ (Opq.mmaCvtF32 k).width := by
  dsimp only [opq] at h; split at h
  · rename_i hbf; obtain rfl : k = .bfloat := by simpa [beq_iff_eq] using hbf
    obtain ⟨hs, hv⟩ := bf16ToF32_val (ftz := false) h
    exact ⟨hs, fun V m0 mf hc => by simpa only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, FKind.bits, fpext_bf16_f32_eq] using hv V m0 mf hc⟩
  · exact Prove.opaque_val h

/-! ## Unified dispatcher soundness -/

/-- Bit-for-bit soundness of `FloatBV.opq` (identical contract to `DagSem.opaque_val`). -/
theorem opq_val {d d' : Dag} {o : Opq} {a b c r : Arg} (h : opq d o a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  cases o with
  | fneg k => exact fneg_val h
  | fabs k => exact fabs_val h
  | fflush k => exact fflush_val h
  | fcmp p k ftz => exact fcmp_val h
  | fminmax isMax k ftz => exact fminmax_val h
  | fsat k ftz => exact fsat_val h
  | fclamp k ftz => exact fclamp_val h
  | fmax3 isMax k ftz => exact fmax3_val h
  | fmedian3 k ftz => exact fmedian3_val h
  | fpick isMax fz k => exact fpick_val h
  | fstep k ftz => exact fstep_val h
  | fpext k ko ftz => exact opq_fpext_val h
  | fconvert k ko ftz =>
    exact opq_cvt_dispatch_val rfl
      (fun hk hko _ => by subst hk hko; rfl) (fun hk hko _ => by subst hk hko; rfl) h
  | fptrunc k ko ftz =>
    exact opq_cvt_dispatch_val rfl
      (fun hk hko _ => by subst hk hko; rfl) (fun hk hko _ => by subst hk hko; rfl) h
  | mmaCvtF32 k => exact opq_mmaCvtF32_val h
  | mmaCvtBf =>
    dsimp only [opq] at h
    obtain ⟨hs, hv⟩ := f32ToBf16_val (ftz := false) h
    refine ⟨hs, fun V m0 mf hc => ?_⟩
    have hau : (UInt64.ofNat (a.val V 32).toNat).toNat < 2 ^ 32 := by
      rw [bv_ofNat_u64 (by decide) (BitVec.isLt _)]; exact BitVec.isLt _
    have hv' := hv V m0 mf hc
    rw [fptrunc_f32_bf16_eq false _ hau] at hv'; exact hv'
  | _ => exact Prove.opaque_val h

end AIRLean.Prove.FloatBV
