import AIRLean.Prove.FloatBV
import AIRLean.Prove.DagSem

/-!
# Soundness proofs for `Prove.FloatBV` (`V40c`)

Proves that every `QF_BV` lowering in `AIRLean.Prove.FloatBV` (`fneg`, `fabs`, `fcmp`, `fminmax`,
`fsat`, and the unified dispatcher `opq`) matches `Sem.Float` bit for bit under every consistent
assignment (`Dag.Cons`), preserving `Dag.Sub`.
-/

namespace AIRLean.Prove.FloatBV
open AIRLean.Symb AIRLean.IR AIRLean.Sem

/-! ## Format constants and bit-vector helpers -/

private theorem fkind_bits_le (k : FKind) : k.bits ≤ 64 := by
  cases k <;> decide

private theorem signBit_lt (k : FKind) : (Sem.Float.signBit k).toNat < 2 ^ k.bits := by
  cases k <;> decide

private theorem absMask_lt (k : FKind) : (Sem.Float.absMask k).toNat < 2 ^ k.bits := by
  cases k <;> decide

private theorem infBits_lt (k : FKind) : (Sem.Float.infBits k).toNat < 2 ^ k.bits := by
  cases k <;> decide

private theorem one_lt (k : FKind) : (Sem.Float.one k).toNat < 2 ^ k.bits := by
  cases k <;> decide

private theorem half_pow (k : FKind) : (Sem.Float.signBit k).toNat = 2 ^ (k.bits - 1) := by
  cases k <;> decide

private theorem absMask_eq (k : FKind) : (Sem.Float.absMask k).toNat = 2 ^ (k.bits - 1) - 1 := by
  cases k <;> decide

private theorem signBit_add_absMask (k : FKind) :
    (Sem.Float.signBit k).toNat + (Sem.Float.absMask k).toNat + 1 = 2 ^ k.bits := by
  cases k <;> decide

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.ofBitVec_toBitVec a ▸ UInt64.ofBitVec_toBitVec b ▸
    congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h)

private theorem bv_ofNat_u64 {w : Nat} (hw : w ≤ 64) {n : Nat} (hn : n < 2 ^ w) :
    (UInt64.ofNat n).toNat = n := by
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn h2)]

private theorem u64_and_toNat (a b : UInt64) : (a &&& b).toNat = a.toNat &&& b.toNat := by
  simp [UInt64.toNat_and]

private theorem u64_xor_toNat (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat := by
  simp [UInt64.toNat_xor]

private theorem u64_lt_iff (a b : UInt64) : (a < b) ↔ a.toNat < b.toNat :=
  UInt64.lt_iff_toNat_lt

private theorem u64_le_iff (a b : UInt64) : (a ≤ b) ↔ a.toNat ≤ b.toNat :=
  UInt64.le_iff_toNat_le

private theorem u64_eq_iff (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  cases h : a == b
  · simp only [beq_eq_false_iff_ne] at h
    have : a.toNat ≠ b.toNat := fun he => h (u64_eq_of_toNat_eq he)
    simp [this]
  · simp only [beq_iff_eq] at h
    subst h; simp

private theorem u64_and_absMask_lt (k : FKind) (x : UInt64) :
    (x &&& Sem.Float.absMask k).toNat < (Sem.Float.signBit k).toNat := by
  rw [u64_and_toNat, absMask_eq k, half_pow k]
  have : x.toNat &&& (2 ^ (k.bits - 1) - 1) = x.toNat % 2 ^ (k.bits - 1) :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  rw [this]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

local instance (V : Nat → PBV) (a : Arg) : Decidable (holds V a) :=
  inferInstanceAs (Decidable ((a.val V 1).getLsbD 0 = true))

private theorem and_two_pow_eq (x m : Nat) :
    x &&& 2 ^ m = if x.testBit m then 2 ^ m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : m = i
  · subst hi; cases hx : x.testBit m <;> simp
  · cases x.testBit m <;> simp [hi]

private theorem neg_iff_ge_signBit (k : FKind) {x : Nat} (hx : x < 2 ^ k.bits) :
    Sem.Float.neg k (UInt64.ofNat x) = decide ((Sem.Float.signBit k).toNat ≤ x) := by
  have hx64 : (UInt64.ofNat x).toNat = x := bv_ofNat_u64 (fkind_bits_le k) hx
  unfold Sem.Float.neg
  have hsb := half_pow k
  have h2k : 2 ^ k.bits = 2 * 2 ^ (k.bits - 1) := by cases k <;> decide
  have hne_iff :
      ((UInt64.ofNat x &&& Sem.Float.signBit k) != 0) = decide (x &&& (Sem.Float.signBit k).toNat ≠ 0) := by
    rw [bne, u64_eq_iff, u64_and_toNat, hx64]
    simp
  rw [hne_iff, hsb, and_two_pow_eq]
  by_cases hle : 2 ^ (k.bits - 1) ≤ x
  · have htb : x.testBit (k.bits - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : x / 2 ^ (k.bits - 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hdiv]
    simp [hle, htb]
  · have htb : x.testBit (k.bits - 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : x / 2 ^ (k.bits - 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [hle, htb]

private theorem and_lt_two_pow {w : Nat} (a b : Nat) (hb : b < 2 ^ w) : (a &&& b) < 2 ^ w :=
  Nat.lt_of_le_of_lt Nat.and_le_right hb

private theorem xor_lt_two_pow {w : Nat} {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (a ^^^ b) < 2 ^ w :=
  Nat.xor_lt_two_pow ha hb

private theorem ite_val_toNat {d d' : Dag} {w : Nat} {c a b r : Arg} (h : d.ite w c a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V w).toNat = if holds V c then (a.val V w).toNat else (b.val V w).toNat := by
  obtain ⟨hs, hv⟩ := ite_val h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  have h1 := hv V m0 mf hc
  rw [h1]
  by_cases hb : holds V c
  · have ht : (c.val V 1).getLsbD 0 = true := hb
    rw [ht]; simp [hb]
  · have hf : (c.val V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr hb
    rw [hf]; simp [hb]

private theorem cmp_eq_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .eq w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat = (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  have hv := v V m0 mf hc
  simp only [holds, hv, Node.sem]
  by_cases he : (a.val V w).toNat = (b.val V w).toNat
  · have hbv : a.val V w = b.val V w := BitVec.eq_of_toNat_eq he
    simp [hbv]
  · have hbv : a.val V w ≠ b.val V w := fun e => he (congrArg BitVec.toNat e)
    simp [hbv, he]

private theorem cmp_ult_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ult w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat < (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  have hv := v V m0 mf hc
  simp only [holds, hv, Node.sem, BitVec.ult]
  by_cases hlt : (a.val V w).toNat < (b.val V w).toNat <;> simp [hlt]

private theorem cmp_ule_holds {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ule w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat ≤ (b.val V w).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by decide) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  have hv := v V m0 mf hc
  simp only [holds, hv, Node.sem, BitVec.ule]
  by_cases hle : (a.val V w).toNat ≤ (b.val V w).toNat <;> simp [hle]

private theorem holds_iff_bit1 {V : Nat → PBV} {r : Arg} {b : Bool} (h : holds V r ↔ b = true) :
    (r.val V 1).toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  have hlt : (r.val V 1).toNat < 2 := BitVec.isLt _
  have htb : (r.val V 1).getLsbD 0 = decide ((r.val V 1).toNat = 1) := by
    rw [BitVec.getLsbD]
    have : (r.val V 1).toNat = 0 ∨ (r.val V 1).toNat = 1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> decide
  cases b with
  | true =>
    have hh : holds V r := h.mpr rfl
    unfold holds at hh; rw [htb] at hh
    have h1 : (r.val V 1).toNat = 1 := by simpa using hh
    rw [h1]; rfl
  | false =>
    have hh : ¬ holds V r := fun h' => by cases h.mp h'
    unfold holds at hh; rw [htb] at hh
    have h0 : (r.val V 1).toNat = 0 := by
      have : (r.val V 1).toNat ≠ 1 := fun h1 => hh (by simp [h1])
      omega
    rw [h0]; rfl

/-! ## `fneg` and `fabs` soundness -/

theorem fneg_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fneg d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fneg k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fneg at h
  obtain ⟨hs, hv⟩ := bin_val (by decide) h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  have hr := congrArg BitVec.toNat (hv V m0 mf hc)
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_xor, BitVec.toNat_ofNat] at hr
  rw [hr, Nat.mod_eq_of_lt (signBit_lt k)]
  unfold Sem.Float.fneg
  rw [u64_xor_toNat, bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]
  rw [Nat.mod_eq_of_lt (xor_lt_two_pow (BitVec.isLt _) (signBit_lt k))]

theorem fabs_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fabs d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fabs k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fabs at h
  obtain ⟨hs, hv⟩ := bin_val (by decide) h
  refine ⟨hs, fun V m0 mf hc => ?_⟩
  have hr := congrArg BitVec.toNat (hv V m0 mf hc)
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hr
  rw [hr, Nat.mod_eq_of_lt (absMask_lt k)]
  unfold Sem.Float.fabs
  rw [u64_and_toNat, bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]
  rw [Nat.mod_eq_of_lt (and_lt_two_pow _ _ (absMask_lt k))]

/-! ## `fz32`, `isNaN`, and `keyBV` soundness -/

private theorem frac23_bit : ∀ i < 23, (0x7FFFFF : Nat).testBit i = true := by decide
private theorem sgn23_bit : ∀ i < 23, (0x80000000 : Nat).testBit i = false := by decide
private theorem exp31_bit : ∀ i < 31, 23 ≤ i → (0x7F800000 : Nat).testBit i = true := by decide
private theorem sgn31_bit : ∀ i < 31, 23 ≤ i → (0x80000000 : Nat).testBit i = false := by decide

private theorem flush_float_eq (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    Sem.Float.flush .float x =
      if (x &&& 0x7F800000) == 0 then x &&& 0x80000000 else x := by
  unfold Sem.Float.flush Sem.Float.isSub Sem.Float.infBits Sem.Float.fracMask Sem.Float.signBit
  by_cases h1 : (x &&& 0x7F800000 == 0) = true
  · simp only [h1, Bool.true_and, ↓reduceIte]
    by_cases h2 : (x &&& 0x7FFFFF != 0) = true
    · simp [h2]
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      simp only [beq_iff_eq] at h1
      simp only [bne_eq_false_iff_eq] at h2
      apply u64_eq_of_toNat_eq
      rw [u64_and_toNat]
      have h80 : (0x80000000 : UInt64).toNat = 0x80000000 := rfl
      rw [h80]
      have he : x.toNat &&& 0x7F800000 = 0 := by
        simpa [u64_and_toNat] using congrArg UInt64.toNat h1
      have hf : x.toNat &&& 0x7FFFFF = 0 := by
        simpa [u64_and_toNat] using congrArg UInt64.toNat h2
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 32
      · by_cases hi31 : i = 31
        · subst hi31
          have h31 : (0x80000000 : Nat).testBit 31 = true := by decide
          rw [h31, Bool.and_true]
        · by_cases hi23 : i < 23
          · have hfb := congrArg (fun n => n.testBit i) hf
            rw [Nat.testBit_and, Nat.zero_testBit, frac23_bit i hi23, Bool.and_true] at hfb
            rw [hfb, sgn23_bit i hi23, Bool.false_and]
          · have heb := congrArg (fun n => n.testBit i) he
            rw [Nat.testBit_and, Nat.zero_testBit, exp31_bit i (by omega) (by omega), Bool.and_true] at heb
            rw [heb, sgn31_bit i (by omega) (by omega), Bool.false_and]
      · have hx0 : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hx0]
  · simp only [Bool.not_eq_true] at h1
    simp [h1]

theorem fz32_val {d d' : Dag} {k : FKind} {ftz : Bool} {a r : Arg} (h : fz32 d k ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)).toNat := by
  unfold fz32 at h
  by_cases hfz : (ftz && k == .float) = true
  · simp only [hfz, ↓reduceIte] at h
    have hk : k = .float := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hfz; exact hfz.2
    have hftz : ftz = true := by
      simp only [Bool.and_eq_true] at hfz; exact hfz.1
    subst hk; subst hftz
    rcases h1 : d.bin .and 32 a (.imm 0x7F800000) with ⟨d1, exp⟩
    rw [h1] at h; dsimp only at h
    rcases h2 : d1.cmp .eq 32 exp (.imm 0) with ⟨d2, exp0⟩
    rw [h2] at h; dsimp only at h
    rcases h3 : d2.bin .and 32 a (.imm 0x80000000) with ⟨d3, sgn⟩
    rw [h3] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := bin_val (by decide) h1
    obtain ⟨s2, v2⟩ := cmp_eq_holds h2
    obtain ⟨s3, v3⟩ := bin_val (by decide) h3
    obtain ⟨s4, v4⟩ := ite_val_toNat h
    refine ⟨s1.trans (s2.trans (s3.trans s4)), fun V m0 mf hc => ?_⟩
    have hv4 := v4 V m0 mf hc
    have hv3 := congrArg BitVec.toNat (v3 V m0 mf (hc.mono s4))
    have hv2 := v2 V m0 mf (hc.mono (s3.trans s4))
    have hv1 := congrArg BitVec.toNat (v1 V m0 mf (hc.mono (s2.trans (s3.trans s4))))
    change (r.val V 32).toNat = (Sem.Float.fz32 .float true (UInt64.ofNat (a.val V 32).toNat)).toNat
    unfold Sem.Float.fz32
    simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
    have ha_lt : (a.val V 32).toNat < 2 ^ 32 := BitVec.isLt _
    have hau : (UInt64.ofNat (a.val V 32).toNat).toNat = (a.val V 32).toNat :=
      bv_ofNat_u64 (by decide) ha_lt
    rw [flush_float_eq _ (by rw [hau]; exact ha_lt)]
    simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hv1 hv3
    have h0x7f : (0x7F800000 : Nat) % 2 ^ 32 = 0x7F800000 := by decide
    have h0x80 : (0x80000000 : Nat) % 2 ^ 32 = 0x80000000 := by decide
    rw [h0x7f] at hv1
    rw [h0x80] at hv3
    rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, hv1] at hv2
    have hcond : ((UInt64.ofNat (a.val V 32).toNat &&& 0x7F800000 == 0) : Bool) =
        decide ((a.val V 32).toNat &&& 0x7F800000 = 0) := by
      rw [u64_eq_iff, u64_and_toNat, hau]; rfl
    rw [hv4, hcond]
    by_cases hz : (a.val V 32).toNat &&& 0x7F800000 = 0
    · have hh : holds V exp0 := hv2.mpr hz
      simp only [hh, ↓reduceIte, hz, decide_true]
      rw [hv3, u64_and_toNat, hau]; rfl
    · have hh : ¬ holds V exp0 := fun h' => hz (hv2.mp h')
      simp only [hh, ↓reduceIte, hz, decide_false]
      exact hau.symm
  · simp only [Bool.not_eq_true] at hfz
    simp only [hfz, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    unfold Sem.Float.fz32
    simp only [hfz, Bool.false_eq_true, ↓reduceIte]
    exact (bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)).symm

private theorem fz32_u64_eq {k : FKind} {ftz : Bool} {a : UInt64} {n : Nat}
    (h : n = (Sem.Float.fz32 k ftz a).toNat) : UInt64.ofNat n = Sem.Float.fz32 k ftz a := by
  rw [h]; exact UInt64.ofNat_toNat

theorem isNaN_val {d d' : Dag} {k : FKind} {a r : Arg} (h : isNaN d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V r ↔ Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true) := by
  unfold isNaN at h
  rcases h1 : d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) with ⟨d1, mag⟩
  rw [h1] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bin_val (by decide) h1
  obtain ⟨s2, v2⟩ := cmp_ult_holds h
  refine ⟨s1.trans s2, fun V m0 mf hc => ?_⟩
  have hv2 := v2 V m0 mf hc
  have hv1 := congrArg BitVec.toNat (v1 V m0 mf (hc.mono s2))
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hv1
  rw [Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (infBits_lt k), hv1] at hv2
  unfold Sem.Float.isNaN
  rw [hv2, decide_eq_true_iff]
  change (Sem.Float.infBits k).toNat < (a.val V k.bits).toNat &&& (Sem.Float.absMask k).toNat ↔
    Sem.Float.infBits k < UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.absMask k
  rw [u64_lt_iff, u64_and_toNat, bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)]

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
  cases Sem.Float.neg k b with
  | true =>
    simp only [↓reduceIte]
    have hle : (b &&& Sem.Float.absMask k).toNat ≤ (0x8000000000000000 : UInt64).toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (u64_le_iff .. |>.mpr hle), h63]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : (0x8000000000000000 : UInt64).toNat + (b &&& Sem.Float.absMask k).toNat < 2 ^ 64 := by
      rw [h63]; omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum, h63]
    omega

private theorem key_lt_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a < Sem.Float.key k b) ↔ keyNat k a < keyNat k b := by
  rw [u64_lt_iff, keyNat_shift k a, keyNat_shift k b]; omega

private theorem key_le_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a ≤ Sem.Float.key k b) ↔ keyNat k a ≤ keyNat k b := by
  rw [u64_le_iff, keyNat_shift k a, keyNat_shift k b]; omega

private theorem key_eq_iff (k : FKind) (a b : UInt64) :
    (Sem.Float.key k a == Sem.Float.key k b) = decide (keyNat k a = keyNat k b) := by
  rw [u64_eq_iff, keyNat_shift k a, keyNat_shift k b]
  by_cases h : keyNat k a = keyNat k b <;> simp [h] <;> omega

theorem keyBV_val {d d' : Dag} {k : FKind} {a r : Arg} (h : keyBV d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = keyNat k (UInt64.ofNat (a.val V k.bits).toNat) := by
  unfold keyBV at h; dsimp only at h
  rcases h1 : d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) with ⟨d1, mag⟩
  rw [h1] at h; dsimp only at h
  rcases h2 : d1.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) a with ⟨d2, isNeg⟩
  rw [h2] at h; dsimp only at h
  rcases h3 : d2.bin .sub k.bits (.imm (Sem.Float.signBit k).toNat) mag with ⟨d3, negK⟩
  rw [h3] at h; dsimp only at h
  rcases h4 : d3.bin .add k.bits (.imm (Sem.Float.signBit k).toNat) mag with ⟨d4, posK⟩
  rw [h4] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := bin_val (by decide) h1
  obtain ⟨s2, v2⟩ := cmp_ule_holds h2
  obtain ⟨s3, v3⟩ := bin_val (by decide) h3
  obtain ⟨s4, v4⟩ := bin_val (by decide) h4
  obtain ⟨s5, v5⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans s5))), fun V m0 mf hc => ?_⟩
  have hv5 := v5 V m0 mf hc
  have hv4 := congrArg BitVec.toNat (v4 V m0 mf (hc.mono s5))
  have hv3 := congrArg BitVec.toNat (v3 V m0 mf (hc.mono (s4.trans s5)))
  have hv2 := v2 V m0 mf (hc.mono (s3.trans (s4.trans s5)))
  have hv1 := congrArg BitVec.toNat (v1 V m0 mf (hc.mono (s2.trans (s3.trans (s4.trans s5)))))
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau : (UInt64.ofNat (a.val V k.bits).toNat).toNat = (a.val V k.bits).toNat :=
    bv_ofNat_u64 (fkind_bits_le k) ha_lt
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hv1 hv3 hv4
  rw [Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  have hm_eq : (UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.absMask k).toNat = (mag.val V k.bits).toNat := by
    rw [u64_and_toNat, hau, hv1]
  have hm_lt : (mag.val V k.bits).toNat < (Sem.Float.signBit k).toNat := by
    rw [← hm_eq]; exact u64_and_absMask_lt k _
  have hsb_lt := signBit_lt k
  have h2k : (Sem.Float.signBit k).toNat + (Sem.Float.signBit k).toNat = 2 ^ k.bits := by
    have := signBit_add_absMask k; have := half_pow k; have := absMask_eq k; omega
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt] at hv2
  have hneg_iff : holds V isNeg ↔ Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true := by
    rw [hv2, neg_iff_ge_signBit k ha_lt, decide_eq_true_iff]
  rw [hv5]; unfold keyNat; rw [hm_eq]
  by_cases hn : Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · have hh : holds V isNeg := hneg_iff.mpr hn
    simp only [hh, hn, ↓reduceIte]
    rw [hv3, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
    have hlt_w : (Sem.Float.signBit k).toNat - (mag.val V k.bits).toNat < 2 ^ k.bits := by omega
    have heq : (2 ^ k.bits - (mag.val V k.bits).toNat + (Sem.Float.signBit k).toNat) % 2 ^ k.bits =
        (Sem.Float.signBit k).toNat - (mag.val V k.bits).toNat := by
      have : 2 ^ k.bits - (mag.val V k.bits).toNat + (Sem.Float.signBit k).toNat =
          2 ^ k.bits + ((Sem.Float.signBit k).toNat - (mag.val V k.bits).toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_w]
    exact heq
  · have hh : ¬ holds V isNeg := fun h' => hn (hneg_iff.mp h')
    simp only [hh, ↓reduceIte]
    simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rw [hv4, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## `fcmp` soundness -/

private def fcmpCore (p : FCmp) (un : Bool) (x y : UInt64) : Bool :=
  match p with
  | .false => false
  | .true => true
  | .oeq => !un && x == y
  | .ogt => !un && x > y
  | .oge => !un && x ≥ y
  | .olt => !un && x < y
  | .ole => !un && x ≤ y
  | .one => !un && x != y
  | .ord => !un
  | .ueq => un || x == y
  | .ugt => un || x > y
  | .uge => un || x ≥ y
  | .ult => un || x < y
  | .ule => un || x ≤ y
  | .une => un || x != y
  | .uno => un

private theorem fcmp_eq_core (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) :
    Sem.Float.fcmp p k ftz a b =
      let af := Sem.Float.fz32 k ftz a
      let bf := Sem.Float.fz32 k ftz b
      fcmpCore p (Sem.Float.isNaN k af || Sem.Float.isNaN k bf) (Sem.Float.key k af) (Sem.Float.key k bf) := by
  rfl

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
  | oeq =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_eq_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, key_eq_iff]
  | ogt =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ult k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ult_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, gt_iff_lt, key_lt_iff]
  | oge =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ule k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ule_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, ge_iff_le, key_le_iff]
  | olt =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ult k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ult_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, key_lt_iff]
  | ole =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ule k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 un with ⟨d2, nu⟩; rw [h2] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ule_holds h1; obtain ⟨s2, v2⟩ := not1_val h2; obtain ⟨s3, v3⟩ := and1_val h
    refine ⟨s1.trans (s2.trans s3), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v3 V m0 mf hc, v2 V m0 mf (hc.mono s3), v1 V m0 mf (hc.mono (s2.trans s3)), hun, hka, hkb]
    simp [fcmpCore, key_le_iff]
  | one =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, eq⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.not1 eq with ⟨d2, rel⟩; rw [h2] at h; dsimp only at h
    rcases h3 : d2.not1 un with ⟨d3, nu⟩; rw [h3] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_eq_holds h1; obtain ⟨s2, v2⟩ := not1_val h2
    obtain ⟨s3, v3⟩ := not1_val h3; obtain ⟨s4, v4⟩ := and1_val h
    refine ⟨s1.trans (s2.trans (s3.trans s4)), fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v4 V m0 mf hc, v3 V m0 mf (hc.mono s4), v2 V m0 mf (hc.mono (s3.trans s4)),
        v1 V m0 mf (hc.mono (s2.trans (s3.trans s4))), hun, hka, hkb]
    simp [fcmpCore, bne, key_eq_iff]
  | ueq =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .eq k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_eq_holds h1; obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, key_eq_iff]
  | ugt =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ult k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ult_holds h1; obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, gt_iff_lt, key_lt_iff]
  | uge =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ule k.bits kb ka with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ule_holds h1; obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, ge_iff_le, key_le_iff]
  | ult =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ult k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ult_holds h1; obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, key_lt_iff]
  | ule =>
    unfold fcmpRel at h; dsimp only at h
    rcases h1 : d.cmp .ule k.bits ka kb with ⟨d1, rel⟩; rw [h1] at h; dsimp only at h
    obtain ⟨s1, v1⟩ := cmp_ule_holds h1; obtain ⟨s2, v2⟩ := or1_val h
    refine ⟨s1.trans s2, fun V m0 mf hc a b hun hka hkb => ?_⟩
    rw [v2 V m0 mf hc, hun, v1 V m0 mf (hc.mono s2), hka, hkb]
    simp [fcmpCore, key_le_iff]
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
  obtain ⟨s6, v6⟩ := keyBV_val h6
  obtain ⟨s7, v7⟩ := keyBV_val h7
  obtain ⟨s8, v8⟩ := fcmpRel_val hp h
  refine ⟨s15.trans (s6.trans (s7.trans s8)), fun V m0 mf hc => holds_iff_bit1 ?_⟩
  have h5c := hc.mono (s6.trans (s7.trans s8))
  have hka : (ka.val V k.bits).toNat = keyNat k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) := by
    rw [v6 V m0 mf (hc.mono (s7.trans s8)), haf_fn V m0 mf h5c]
  have hkb : (kb.val V k.bits).toNat = keyNat k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat)) := by
    rw [v7 V m0 mf (hc.mono s8), hbf_fn V m0 mf h5c]
  rw [fcmp_eq_core]
  exact v8 V m0 mf hc _ _ (hun V m0 mf h5c) hka hkb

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
  have hpfB : (p == .false) = false := beq_false_of_ne hpf
  simp only [hpfB, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hpt : p = .true
  · subst hpt; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [Sem.Float.fcmp]⟩
  have hptB : (p == .true) = false := beq_false_of_ne hpt
  simp only [hptB, Bool.false_eq_true, ↓reduceIte] at h
  rcases h1 : fz32 d k ftz a with ⟨d1, af⟩; rw [h1] at h; dsimp only at h
  rcases h2 : fz32 d1 k ftz b with ⟨d2, bf⟩; rw [h2] at h; dsimp only at h
  rcases h3 : isNaN d2 k af with ⟨d3, na⟩; rw [h3] at h; dsimp only at h
  rcases h4 : isNaN d3 k bf with ⟨d4, nb⟩; rw [h4] at h; dsimp only at h
  rcases h5 : d4.or1 na nb with ⟨d5, un⟩; rw [h5] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := fz32_val h1
  obtain ⟨s2, v2⟩ := fz32_val h2
  obtain ⟨s3, v3⟩ := isNaN_val h3
  obtain ⟨s4, v4⟩ := isNaN_val h4
  obtain ⟨s5, v5⟩ := or1_val h5
  have s15 : d.Sub d5 := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have haf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (af.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat) :=
    fun V m0 mf hc => fz32_u64_eq (v1 V m0 mf (hc.mono (s2.trans (s3.trans (s4.trans s5)))))
  have hbf_fn : ∀ V m0 mf, d5.Cons V m0 mf →
      UInt64.ofNat (bf.val V k.bits).toNat = Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat) :=
    fun V m0 mf hc => fz32_u64_eq (v2 V m0 mf (hc.mono (s3.trans (s4.trans s5))))
  have hun : ∀ V m0 mf, d5.Cons V m0 mf →
      (holds V un ↔ (Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) ||
        Sem.Float.isNaN k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))) = true) := by
    intro V m0 mf hc
    rw [v5 V m0 mf hc, v3 V m0 mf (hc.mono (s4.trans s5)), v4 V m0 mf (hc.mono s5),
        haf_fn V m0 mf hc, hbf_fn V m0 mf hc, Bool.or_eq_true]
  by_cases huno : p = .uno
  · subst huno; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨s15, fun V m0 mf hc => holds_iff_bit1 (by simpa [Sem.Float.fcmp] using hun V m0 mf hc)⟩
  have hunoB : (p == .uno) = false := beq_false_of_ne huno
  simp only [hunoB, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hord : p = .ord
  · subst hord; simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨s6, v6⟩ := not1_val h
    refine ⟨s15.trans s6, fun V m0 mf hc => holds_iff_bit1 ?_⟩
    rw [v6 V m0 mf hc, hun V m0 mf (hc.mono s6)]; simp [Sem.Float.fcmp]
  have hordB : (p == .ord) = false := beq_false_of_ne hord
  simp only [hordB, Bool.false_eq_true, ↓reduceIte] at h
  rcases h6 : keyBV d5 k af with ⟨d6, ka⟩; rw [h6] at h; dsimp only at h
  rcases h7 : keyBV d6 k bf with ⟨d7, kb⟩; rw [h7] at h; dsimp only at h
  exact fcmp_rel_branch ⟨hpf, hpt, huno, hord⟩ s15 haf_fn hbf_fn hun h6 h7 h

/-! ## `fminmax` soundness -/

theorem fminmax_val {d d' : Dag} {isMax : Bool} {k : FKind} {ftz : Bool} {a b r : Arg}
    (h : fminmax d isMax k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.minmax isMax false k ftz (UInt64.ofNat (a.val V k.bits).toNat)
          (UInt64.ofNat (b.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fminmax at h; dsimp only at h
  rcases h1 : isNaN d k a with ⟨d1, na⟩; rw [h1] at h; dsimp only at h
  rcases h2 : isNaN d1 k b with ⟨d2, nb⟩; rw [h2] at h; dsimp only at h
  rcases h3 : fz32 d2 k ftz a with ⟨d3, af⟩; rw [h3] at h; dsimp only at h
  rcases h4 : fz32 d3 k ftz b with ⟨d4, bf⟩; rw [h4] at h; dsimp only at h
  rcases h5 : keyBV d4 k af with ⟨d5, ka⟩; rw [h5] at h; dsimp only at h
  rcases h6 : keyBV d5 k bf with ⟨d6, kb⟩; rw [h6] at h; dsimp only at h
  rcases h7 : (if isMax then d6.cmp .ult k.bits kb ka else d6.cmp .ult k.bits ka kb) with ⟨d7, pickA⟩
  rw [h7] at h; dsimp only at h
  rcases h8 : d7.ite k.bits pickA a b with ⟨d8, cmpRes⟩; rw [h8] at h; dsimp only at h
  rcases h9 : d8.ite k.bits nb a cmpRes with ⟨d9, noNa⟩; rw [h9] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1
  obtain ⟨s2, v2⟩ := isNaN_val h2
  obtain ⟨s3, v3⟩ := fz32_val h3
  obtain ⟨s4, v4⟩ := fz32_val h4
  obtain ⟨s5, v5⟩ := keyBV_val h5
  obtain ⟨s6, v6⟩ := keyBV_val h6
  have h7' : d6.Sub d7 ∧ ∀ V m0 mf, d7.Cons V m0 mf →
      (holds V pickA ↔
        if isMax then (kb.val V k.bits).toNat < (ka.val V k.bits).toNat
        else (ka.val V k.bits).toNat < (kb.val V k.bits).toNat) := by
    cases isMax with
    | true => simp only [↓reduceIte] at h7 ⊢; exact cmp_ult_holds h7
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢; exact cmp_ult_holds h7
  obtain ⟨s7, v7⟩ := h7'
  obtain ⟨s8, v8⟩ := ite_val_toNat h8
  obtain ⟨s9, v9⟩ := ite_val_toNat h9
  obtain ⟨s10, v10⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10)))))))),
    fun V m0 mf hc => ?_⟩
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hb_lt : (b.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau : (UInt64.ofNat (a.val V k.bits).toNat).toNat = (a.val V k.bits).toNat :=
    bv_ofNat_u64 (fkind_bits_le k) ha_lt
  have hbu : (UInt64.ofNat (b.val V k.bits).toNat).toNat = (b.val V k.bits).toNat :=
    bv_ofNat_u64 (fkind_bits_le k) hb_lt
  have hv10 := v10 V m0 mf hc
  have hv9 := v9 V m0 mf (hc.mono s10)
  have hv8 := v8 V m0 mf (hc.mono (s9.trans s10))
  have hv7 := v7 V m0 mf (hc.mono (s8.trans (s9.trans s10)))
  have hv6 := v6 V m0 mf (hc.mono (s7.trans (s8.trans (s9.trans s10))))
  have hv5 := v5 V m0 mf (hc.mono (s6.trans (s7.trans (s8.trans (s9.trans s10)))))
  have hv4 := v4 V m0 mf (hc.mono (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))
  have hv3 := v3 V m0 mf (hc.mono (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10)))))))
  have hv2 := v2 V m0 mf (hc.mono (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))))
  have hv1 := v1 V m0 mf (hc.mono (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10)))))))))
  have haf := fz32_u64_eq hv3
  have hbf := fz32_u64_eq hv4
  rw [hv10]; unfold Sem.Float.minmax
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hna : Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · have h1' : holds V na := hv1.mpr hna
    simp only [h1', hna, ↓reduceIte, hbu, Nat.mod_eq_of_lt hb_lt]
  · have h1' : ¬ holds V na := fun h' => hna (hv1.mp h')
    simp only [Bool.not_eq_true] at hna
    simp only [h1', hna, Bool.false_eq_true, ↓reduceIte, hv9]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · have h2' : holds V nb := hv2.mpr hnb
      simp only [h2', hnb, ↓reduceIte, hau, Nat.mod_eq_of_lt ha_lt]
    · have h2' : ¬ holds V nb := fun h' => hnb (hv2.mp h')
      simp only [Bool.not_eq_true] at hnb
      simp only [h2', hnb, Bool.false_eq_true, ↓reduceIte, hv8]
      cases isMax with
      | true =>
        simp only [↓reduceIte, gt_iff_lt] at hv7 ⊢
        rw [hv5, hv6, haf, hbf, ← key_lt_iff] at hv7
        by_cases hgt : Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat)) <
            Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat))
        · have hp : holds V pickA := hv7.mpr hgt
          simp only [hp, hgt, ↓reduceIte, hau, Nat.mod_eq_of_lt ha_lt]
        · have hp : ¬ holds V pickA := fun h' => hgt (hv7.mp h')
          simp only [hp, hgt, ↓reduceIte, hbu, Nat.mod_eq_of_lt hb_lt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hv7 ⊢
        rw [hv5, hv6, haf, hbf, ← key_lt_iff] at hv7
        by_cases hlt : Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)) <
            Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))
        · have hp : holds V pickA := hv7.mpr hlt
          simp only [hp, hlt, ↓reduceIte, hau, Nat.mod_eq_of_lt ha_lt]
        · have hp : ¬ holds V pickA := fun h' => hlt (hv7.mp h')
          simp only [hp, hlt, ↓reduceIte, hbu, Nat.mod_eq_of_lt hb_lt]

/-! ## `fsat` (`Sem.Float.saturate`) soundness -/

private theorem fz32_lt_two_pow (k : FKind) (ftz : Bool) {x : Nat} (hx : x < 2 ^ k.bits) :
    (Sem.Float.fz32 k ftz (UInt64.ofNat x)).toNat < 2 ^ k.bits := by
  unfold Sem.Float.fz32
  split
  · rename_i hfz
    have hk : k = .float := by simp only [Bool.and_eq_true, beq_iff_eq] at hfz; exact hfz.2
    subst hk
    unfold Sem.Float.flush
    split
    · rw [u64_and_toNat]; exact and_lt_two_pow _ _ (signBit_lt .float)
    · rw [bv_ofNat_u64 (fkind_bits_le .float) hx]; exact hx
  · rw [bv_ofNat_u64 (fkind_bits_le k) hx]; exact hx

private theorem pos_key_lt_iff (k : FKind) {z : UInt64} (hz_lt : z.toNat < 2 ^ k.bits)
    (hnn : Sem.Float.neg k z = false) :
    (Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k z) ↔ (Sem.Float.one k).toNat < z.toNat := by
  have hz_le : z.toNat < (Sem.Float.signBit k).toNat := by
    have h1 := neg_iff_ge_signBit k hz_lt
    rw [UInt64.ofNat_toNat, hnn] at h1
    exact Nat.lt_of_not_le fun hge => by
      have : decide ((Sem.Float.signBit k).toNat ≤ z.toNat) = true := decide_eq_true hge
      rw [this] at h1; cases h1
  have hm_z : (z &&& Sem.Float.absMask k).toNat = z.toNat := by
    rw [u64_and_toNat, absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k, Nat.mod_eq_of_lt hz_le]
  have hone_neg : Sem.Float.neg k (Sem.Float.one k) = false := by cases k <;> decide
  have hone_m : (Sem.Float.one k &&& Sem.Float.absMask k).toNat = (Sem.Float.one k).toNat := by
    cases k <;> decide
  rw [key_lt_iff]
  unfold keyNat
  simp only [hone_neg, hnn, Bool.false_eq_true, ↓reduceIte, hm_z, hone_m]
  omega

theorem fsat_val {d d' : Dag} {k : FKind} {ftz : Bool} {x r : Arg} (h : fsat d k ftz x = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat =
        (Sem.Float.saturate k ftz (UInt64.ofNat (x.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fsat at h; dsimp only at h
  rcases h1 : isNaN d k x with ⟨d1, nx⟩; rw [h1] at h; dsimp only at h
  rcases h2 : fz32 d1 k ftz x with ⟨d2, z⟩; rw [h2] at h; dsimp only at h
  rcases h3 : d2.cmp .eq k.bits z (.imm 0) with ⟨d3, isZ⟩; rw [h3] at h; dsimp only at h
  rcases h4 : d3.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) z with ⟨d4, isNeg⟩
  rw [h4] at h; dsimp only at h
  rcases h5 : d4.or1 isZ isNeg with ⟨d5, le0⟩; rw [h5] at h; dsimp only at h
  rcases h6 : d5.cmp .ult k.bits (.imm (Sem.Float.one k).toNat) z with ⟨d6, gt1⟩
  rw [h6] at h; dsimp only at h
  rcases h7 : d6.ite k.bits gt1 (.imm (Sem.Float.one k).toNat) z with ⟨d7, clamped⟩
  rw [h7] at h; dsimp only at h
  rcases h8 : d7.ite k.bits le0 (.imm 0) clamped with ⟨d8, nonNaN⟩; rw [h8] at h; dsimp only at h
  obtain ⟨s1, v1⟩ := isNaN_val h1
  obtain ⟨s2, v2⟩ := fz32_val h2
  obtain ⟨s3, v3⟩ := cmp_eq_holds h3
  obtain ⟨s4, v4⟩ := cmp_ule_holds h4
  obtain ⟨s5, v5⟩ := or1_val h5
  obtain ⟨s6, v6⟩ := cmp_ult_holds h6
  obtain ⟨s7, v7⟩ := ite_val_toNat h7
  obtain ⟨s8, v8⟩ := ite_val_toNat h8
  obtain ⟨s9, v9⟩ := ite_val_toNat h
  refine ⟨s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))),
    fun V m0 mf hc => ?_⟩
  have hv9 := v9 V m0 mf hc
  have hv8 := v8 V m0 mf (hc.mono s9)
  have hv7 := v7 V m0 mf (hc.mono (s8.trans s9))
  have hv6 := v6 V m0 mf (hc.mono (s7.trans (s8.trans s9)))
  have hv5 := v5 V m0 mf (hc.mono (s6.trans (s7.trans (s8.trans s9))))
  have hv4 := v4 V m0 mf (hc.mono (s5.trans (s6.trans (s7.trans (s8.trans s9)))))
  have hv3 := v3 V m0 mf (hc.mono (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))
  have hv2 := v2 V m0 mf (hc.mono (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))
  have hv1 := v1 V m0 mf (hc.mono (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))))
  have hx_lt : (x.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  let zu := Sem.Float.fz32 k ftz (UInt64.ofNat (x.val V k.bits).toNat)
  have hz_lt : zu.toNat < 2 ^ k.bits := fz32_lt_two_pow k ftz hx_lt
  rw [hv9]; unfold Sem.Float.saturate
  by_cases hnx : Sem.Float.isNaN k (UInt64.ofNat (x.val V k.bits).toNat) = true
  · have h1' : holds V nx := hv1.mpr hnx
    simp [h1', hnx]
  · have h1' : ¬ holds V nx := fun h' => hnx (hv1.mp h')
    simp only [h1', hnx, ↓reduceIte, hv8]
    change (if holds V le0 then ((Arg.imm 0).val V k.bits).toNat else (clamped.val V k.bits).toNat) =
      (if Sem.Float.neg k zu || Sem.Float.isZero k zu then (0 : UInt64)
       else if Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu then Sem.Float.one k else zu).toNat % 2 ^ k.bits
    have hle0_iff : holds V le0 ↔ (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true := by
      rw [hv5, hv3, hv4]
      simp only [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (signBit_lt k), hv2]
      have hneg : Sem.Float.neg k zu = decide ((Sem.Float.signBit k).toNat ≤ zu.toNat) := by
        have := neg_iff_ge_signBit k hz_lt
        rwa [UInt64.ofNat_toNat] at this
      rw [Bool.or_eq_true, hneg, decide_eq_true_iff]
      unfold Sem.Float.isZero
      rw [u64_eq_iff, u64_and_toNat, decide_eq_true_iff]
      constructor
      · rintro (hz0 | hge)
        · right
          change zu.toNat = 0 at hz0
          simp [hz0]
        · left; exact hge
      · rintro (hge | hm0)
        · right; exact hge
        · by_cases hge : (Sem.Float.signBit k).toNat ≤ zu.toNat
          · right; exact hge
          · left
            have hmod : zu.toNat &&& (Sem.Float.absMask k).toNat = zu.toNat := by
              rw [absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hm0; exact hm0
    by_cases hle0 : (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true
    · have hh : holds V le0 := hle0_iff.mpr hle0
      simp [hh, hle0]
    · have hh : ¬ holds V le0 := fun h' => hle0 (hle0_iff.mp h')
      have hnn : Sem.Float.neg k zu = false := by
        cases h : Sem.Float.neg k zu
        · rfl
        · exact (hle0 (by simp [h])).elim
      simp only [Bool.not_eq_true] at hle0
      simp only [hh, hle0, Bool.false_eq_true, ↓reduceIte, hv7]
      have hgt1_iff : holds V gt1 ↔ Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu := by
        rw [hv6, Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (one_lt k), hv2]
        exact (pos_key_lt_iff k hz_lt hnn).symm
      by_cases hgt : Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu
      · have hg : holds V gt1 := hgt1_iff.mpr hgt
        simp only [hg, hgt, ↓reduceIte, Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (one_lt k)]
      · have hg : ¬ holds V gt1 := fun h' => hgt (hgt1_iff.mp h')
        simp only [hg, hgt, ↓reduceIte, Nat.mod_eq_of_lt hz_lt]
        exact hv2

/-! ## Unified dispatcher soundness -/

/-- Bit-for-bit soundness of `FloatBV.opq` (identical contract to `DagSem.opaque_val`). -/
theorem opq_val {d d' : Dag} {o : Opq} {a b c r : Arg} (h : opq d o a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  unfold opq at h
  cases o with
  | fneg k => exact fneg_val h
  | fabs k => exact fabs_val h
  | fcmp p k ftz => exact fcmp_val h
  | fminmax isMax k ftz => exact fminmax_val h
  | fsat k ftz => exact fsat_val h
  | _ => exact Prove.opaque_val h

end AIRLean.Prove.FloatBV
