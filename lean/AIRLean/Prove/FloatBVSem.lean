import AIRLean.Prove.FloatBV
import AIRLean.Prove.DagSem
import AIRLean.Prove.ProofUtil

/-!
# Soundness proofs for `Prove.FloatBV` (`V40c` / Wave 2C)

Proves that every `QF_BV` lowering in `AIRLean.Prove.FloatBV` matches `Sem.Float` /
`Sem.Group.fpick` bit for bit under every consistent assignment (`Dag.Cons`), preserving `Dag.Sub`.
-/

namespace AIRLean.Prove.FloatBV
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Prove.ProofUtil

/-! ## Format constants, `dag_step` combinator, and bit-vector helpers -/

private theorem signBit_lt (k : FKind) : (Sem.Float.signBit k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem absMask_lt (k : FKind) : (Sem.Float.absMask k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem infBits_lt (k : FKind) : (Sem.Float.infBits k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem one_lt (k : FKind) : (Sem.Float.one k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem qnan_lt (k : FKind) : (Sem.Float.qnan k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem inf_or_frac_eq_abs (k : FKind) : (Sem.Float.infBits k).toNat ||| (Sem.Float.fracMask k).toNat = (Sem.Float.absMask k).toNat := by cases k <;> decide
private theorem sgn_or_abs_eq_mask (k : FKind) : (Sem.Float.signBit k).toNat ||| (Sem.Float.absMask k).toNat = 2 ^ k.bits - 1 := by cases k <;> decide
private theorem half_pow (k : FKind) : (Sem.Float.signBit k).toNat = 2 ^ (k.bits - 1) := by cases k <;> decide
private theorem absMask_eq (k : FKind) : (Sem.Float.absMask k).toNat = 2 ^ (k.bits - 1) - 1 := by cases k <;> decide
private theorem signBit_add_absMask (k : FKind) : (Sem.Float.signBit k).toNat + (Sem.Float.absMask k).toNat + 1 = 2 ^ k.bits := by cases k <;> decide

private theorem bv_ofNat_u64 {w : Nat} (hw : w ≤ 64) {n : Nat} (hn : n < 2 ^ w) :
    (UInt64.ofNat n).toNat = n := u64_ofNat_toNat_of_lt hw hn

private theorem u64_and_absMask_lt (k : FKind) (x : UInt64) :
    (x &&& Sem.Float.absMask k).toNat < (Sem.Float.signBit k).toNat := by
  rw [u64_and_toNat, absMask_eq k, half_pow k, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

local instance (V : Nat → PBV) (a : Arg) : Decidable (holds V a) :=
  inferInstanceAs (Decidable ((a.val V 1).getLsbD 0 = true))

private theorem dag_step {d d1 d' : Dag} {P Q : (Nat → PBV) → Prop}
    (h1 : d.Sub d1 ∧ ∀ V m0 mf, d1.Cons V m0 mf → P V)
    (h2 : d1.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → P V → Q V) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → Q V :=
  ⟨h1.1.trans h2.1, fun V m0 mf hc => h2.2 V m0 mf hc (h1.2 V m0 mf (hc.mono h2.1))⟩

local macro "dstep " d1:ident x:ident " := " e:term " by " lem:term " at " h:ident : tactic =>
  `(tactic| (
    try dsimp only at $h:ident
    have ⟨$d1, $x, htmp⟩ : ∃ a b, $e = (a, b) := ⟨_, _, rfl⟩
    rw [htmp] at $h:ident; try dsimp only at $h:ident
    refine dag_step ($lem htmp) ?_; clear htmp))

private theorem ite_toNat_val {d d' : Dag} {w : Nat} {c a b r : Arg} (h : d.ite w c a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V w).toNat = if holds V c then (a.val V w).toNat else (b.val V w).toNat :=
  let ⟨hs, hv⟩ := ite_val h
  ⟨hs, fun V m0 mf hc => by
    rw [hv V m0 mf hc]; by_cases hb : holds V c
    · simp [show (c.val V 1).getLsbD 0 = true from hb, hb]
    · rw [Bool.eq_false_iff.mpr hb]; simp [hb]⟩

private theorem cmp_eq_val {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .eq w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat = (b.val V w).toNat) :=
  let ⟨s, v⟩ := cmp_val (by decide) h
  ⟨s, fun V m0 mf hc => by
    simp only [holds, v V m0 mf hc, Node.sem, BitVec.getLsbD_setWidth, Nat.lt_one_iff, decide_true, Bool.true_and, BitVec.getLsbD_ofBool, beq_iff_eq]
    exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩⟩

private theorem cmp_ult_val {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ult w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat < (b.val V w).toNat) :=
  let ⟨s, v⟩ := cmp_val (by decide) h
  ⟨s, fun V m0 mf hc => by
    simp only [holds, v V m0 mf hc, Node.sem, BitVec.getLsbD_setWidth, Nat.lt_one_iff, decide_true, Bool.true_and, BitVec.getLsbD_ofBool, BitVec.ult, decide_eq_true_eq]⟩

private theorem cmp_ule_val {d d' : Dag} {w : Nat} {a b r : Arg} (h : d.cmp .ule w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V r ↔ (a.val V w).toNat ≤ (b.val V w).toNat) :=
  let ⟨s, v⟩ := cmp_val (by decide) h
  ⟨s, fun V m0 mf hc => by
    simp only [holds, v V m0 mf hc, Node.sem, BitVec.getLsbD_setWidth, Nat.lt_one_iff, decide_true, Bool.true_and, BitVec.getLsbD_ofBool, BitVec.ule, decide_eq_true_eq]⟩

private theorem neg_iff_ge_signBit (k : FKind) {x : Nat} (hx : x < 2 ^ k.bits) :
    Sem.Float.neg k (UInt64.ofNat x) = decide ((Sem.Float.signBit k).toNat ≤ x) := by
  have hx64 := bv_ofNat_u64 (fkind_bits_le k) hx
  have h2k : 2 ^ k.bits = 2 * 2 ^ (k.bits - 1) := by cases k <;> decide
  have hand : x &&& 2 ^ (k.bits - 1) = if x.testBit (k.bits - 1) then 2 ^ (k.bits - 1) else 0 :=
    Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_and, Nat.testBit_two_pow]; by_cases hj : k.bits - 1 = j
      · subst hj; cases x.testBit (k.bits - 1) <;> simp
      · cases x.testBit (k.bits - 1) <;> simp [hj]
  have htb : x.testBit (k.bits - 1) = decide (2 ^ (k.bits - 1) ≤ x) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; by_cases hle : 2 ^ (k.bits - 1) ≤ x
    · rw [show x / 2 ^ (k.bits - 1) = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]; simp [hle]
    · rw [Nat.div_eq_of_lt (by omega)]; simp [hle]
  unfold Sem.Float.neg; rw [bne, u64_beq_eq_decide, u64_and_toNat, hx64, half_pow k, hand, htb]
  by_cases hle : 2 ^ (k.bits - 1) ≤ x <;> simp [hle, Nat.ne_of_gt (Nat.two_pow_pos _)]

private theorem holds_iff_toNat_eq_one (V : Nat → PBV) (r : Arg) : holds V r ↔ (r.val V 1).toNat = 1 := by
  have hlt : (r.val V 1).toNat < 2 := BitVec.isLt _
  unfold holds; rw [BitVec.getLsbD]
  rcases (by omega : (r.val V 1).toNat = 0 ∨ (r.val V 1).toNat = 1) with h' | h' <;> rw [h'] <;> decide

private theorem holds_iff_bit1 {V : Nat → PBV} {r : Arg} {b : Bool} (h : holds V r ↔ b = true) :
    (r.val V 1).toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  have hlt : (r.val V 1).toNat < 2 := BitVec.isLt _
  have h1 := (holds_iff_toNat_eq_one V r).symm.trans h
  cases b
  · simp at h1; rw [show (r.val V 1).toNat = 0 by omega]; rfl
  · rw [h1.mpr rfl]; rfl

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
    Sem.Float.flush k x = if (x &&& Sem.Float.infBits k) == 0 then x &&& Sem.Float.signBit k else x := by
  unfold Sem.Float.flush Sem.Float.isSub
  by_cases h1 : (x &&& Sem.Float.infBits k == 0) = true
  · simp only [h1, Bool.true_and, ↓reduceIte]
    by_cases h2 : (x &&& Sem.Float.fracMask k != 0) = true
    · simp [h2]
    · simp only [Bool.not_eq_true] at h2; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have he : x.toNat &&& (Sem.Float.infBits k).toNat = 0 := by simpa [u64_and_toNat] using congrArg UInt64.toNat (beq_iff_eq.mp h1)
      have hf : x.toNat &&& (Sem.Float.fracMask k).toNat = 0 := by simpa [u64_and_toNat] using congrArg UInt64.toNat (bne_eq_false_iff_eq.mp h2)
      have habs : x.toNat &&& (Sem.Float.absMask k).toNat = 0 := by rw [← inf_or_frac_eq_abs k, Nat.and_or_distrib_left, he, hf]; rfl
      have hmask : x.toNat &&& (2 ^ k.bits - 1) = x.toNat := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
      apply u64_eq_of_toNat_eq; rw [u64_and_toNat, ← hmask, ← sgn_or_abs_eq_mask k, Nat.and_or_distrib_left, habs, Nat.or_zero, Nat.and_assoc, Nat.and_self]
  · simp only [Bool.not_eq_true] at h1; simp [h1]

private theorem flush_lt_two_pow (k : FKind) {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    (Sem.Float.flush k x).toNat < 2 ^ k.bits := by
  unfold Sem.Float.flush; split; rw [u64_and_toNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (signBit_lt k); exact hx

private theorem fflush_val_raw {d d' : Dag} {k : FKind} {a r : Arg} (h : fflush d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)).toNat := by
  unfold fflush at h
  dstep d1 exp  := d.bin .and k.bits a (.imm (Sem.Float.infBits k).toNat) by bin_val (by decide) at h
  dstep d2 exp0 := d1.cmp .eq k.bits exp (.imm 0) by cmp_eq_val at h
  dstep d3 sgn  := d2.bin .and k.bits a (.imm (Sem.Float.signBit k).toNat) by bin_val (by decide) at h
  obtain ⟨hs4, hv4⟩ := ite_toNat_val h
  refine ⟨hs4, fun V m0 mf hc hv3 hv2 hv1 => ?_⟩
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt
  have hv1 := congrArg BitVec.toNat hv1; have hv3 := congrArg BitVec.toNat hv3
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (infBits_lt k), Nat.mod_eq_of_lt (signBit_lt k)] at hv1 hv3
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, hv1] at hv2
  have hcond : ((UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.infBits k == 0) : Bool) =
      decide ((a.val V k.bits).toNat &&& (Sem.Float.infBits k).toNat = 0) := by rw [u64_beq_eq_decide, u64_and_toNat, hau]; rfl
  rw [flush_eq k _ (by rw [hau]; exact ha_lt), hv4 V m0 mf hc, hcond, iff_ite_eq hv2]
  by_cases hz : (a.val V k.bits).toNat &&& (Sem.Float.infBits k).toNat = 0 <;> simp [hz, hv3, hau]

theorem fflush_val {d d' : Dag} {k : FKind} {a r : Arg} (h : fflush d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.flush k (UInt64.ofNat (a.val V k.bits).toNat)).toNat % 2 ^ k.bits :=
  let ⟨hs, hv⟩ := fflush_val_raw h
  ⟨hs, fun V m0 mf hc => by
    have hlt : (UInt64.ofNat (a.val V k.bits).toNat).toNat < 2 ^ k.bits := by rw [bv_ofNat_u64 (fkind_bits_le k) (a.val V k.bits).isLt]; exact (a.val V k.bits).isLt
    rw [hv V m0 mf hc]; exact (Nat.mod_eq_of_lt (flush_lt_two_pow k hlt)).symm⟩

theorem fz32_val {d d' : Dag} {k : FKind} {ftz : Bool} {a r : Arg} (h : fz32 d k ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat)).toNat := by
  unfold fz32 at h
  by_cases hfz : (ftz && k == .float) = true
  · simp only [hfz, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ : ftz = true ∧ k = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hfz
    simpa [Sem.Float.fz32] using fflush_val_raw h
  · simp only [Bool.not_eq_true] at hfz; simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp only [Sem.Float.fz32, hfz, Bool.false_eq_true, ↓reduceIte]; exact (bv_ofNat_u64 (fkind_bits_le k) (BitVec.isLt _)).symm⟩

private theorem fz32_u64_eq {k : FKind} {ftz : Bool} {a : UInt64} {n : Nat}
    (h : n = (Sem.Float.fz32 k ftz a).toNat) : UInt64.ofNat n = Sem.Float.fz32 k ftz a := by
  rw [h]; exact UInt64.ofNat_toNat

theorem isNaN_val {d d' : Dag} {k : FKind} {a r : Arg} (h : isNaN d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V r ↔ Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true) := by
  unfold isNaN at h
  dstep d1 mag := d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) by bin_val (by decide) at h
  obtain ⟨hs2, hv2⟩ := cmp_ult_val h
  refine ⟨hs2, fun V m0 mf hc hv1 => ?_⟩
  have hv1 := congrArg BitVec.toNat hv1
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  have hv2' := hv2 V m0 mf hc
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (infBits_lt k), hv1] at hv2'
  rw [hv2', Sem.Float.isNaN, decide_eq_true_iff]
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
  unfold Sem.Float.key keyNat; cases Sem.Float.neg k b
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [h63]; omega), h63]; omega
  · simp only [↓reduceIte]; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h63]; omega

private theorem key_lt_iff (k : FKind) (a b : UInt64) : (Sem.Float.key k a < Sem.Float.key k b) ↔ keyNat k a < keyNat k b := by
  rw [UInt64.lt_iff_toNat_lt, keyNat_shift k a, keyNat_shift k b]; omega
private theorem key_le_iff (k : FKind) (a b : UInt64) : (Sem.Float.key k a ≤ Sem.Float.key k b) ↔ keyNat k a ≤ keyNat k b := by
  rw [UInt64.le_iff_toNat_le, keyNat_shift k a, keyNat_shift k b]; omega
private theorem key_eq_iff (k : FKind) (a b : UInt64) : (Sem.Float.key k a == Sem.Float.key k b) = decide (keyNat k a = keyNat k b) := by
  rw [u64_beq_eq_decide, keyNat_shift k a, keyNat_shift k b]; by_cases h : keyNat k a = keyNat k b <;> simp [h] <;> omega

theorem keyBV_val {d d' : Dag} {k : FKind} {a r : Arg} (h : keyBV d k a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V k.bits).toNat = keyNat k (UInt64.ofNat (a.val V k.bits).toNat) := by
  unfold keyBV at h
  dstep d1 mag   := d.bin .and k.bits a (.imm (Sem.Float.absMask k).toNat) by bin_val (by decide) at h
  dstep d2 isNeg := d1.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) a by cmp_ule_val at h
  dstep d3 negK  := d2.bin .sub k.bits (.imm (Sem.Float.signBit k).toNat) mag by bin_val (by decide) at h
  dstep d4 posK  := d3.bin .add k.bits (.imm (Sem.Float.signBit k).toNat) mag by bin_val (by decide) at h
  obtain ⟨hs5, hv5⟩ := ite_toNat_val h
  refine ⟨hs5, fun V m0 mf hc hv4 hv3 hv2 hv1 => ?_⟩
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt
  have hv1 := congrArg BitVec.toNat hv1; have hv3 := congrArg BitVec.toNat hv3; have hv4 := congrArg BitVec.toNat hv4
  simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat] at hv1 hv3 hv4
  rw [Nat.mod_eq_of_lt (absMask_lt k)] at hv1
  have hm_eq : (UInt64.ofNat (a.val V k.bits).toNat &&& Sem.Float.absMask k).toNat = (mag.val V k.bits).toNat := by rw [u64_and_toNat, hau, hv1]
  have hm_lt : (mag.val V k.bits).toNat < (Sem.Float.signBit k).toNat := hm_eq ▸ u64_and_absMask_lt k _
  have hsb_lt := signBit_lt k
  have h2k : (Sem.Float.signBit k).toNat + (Sem.Float.signBit k).toNat = 2 ^ k.bits := by
    have := signBit_add_absMask k; have := half_pow k; have := absMask_eq k; omega
  rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt] at hv2
  have hneg_iff : holds V isNeg ↔ Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true := by
    rw [hv2, neg_iff_ge_signBit k ha_lt, decide_eq_true_iff]
  rw [hv5 V m0 mf hc, iff_ite_eq hneg_iff]; unfold keyNat; rw [hm_eq]
  by_cases hn : Sem.Float.neg k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp only [hn, ↓reduceIte, hv3, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
    rw [show 2 ^ k.bits - (mag.val V k.bits).toNat + (Sem.Float.signBit k).toNat = 2 ^ k.bits + ((Sem.Float.signBit k).toNat - (mag.val V k.bits).toNat) by omega,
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

private theorem fcmpWrap_val {d d' : Dag} {w : Nat} {op : Symb.Op} {x y un r : Arg} {neg isOrd : Bool} {relP : Nat → Nat → Prop}
    (hop : ∀ {da da' : Dag} {res : Arg}, da.cmp op w x y = (da', res) → da.Sub da' ∧ ∀ V m0 mf, da'.Cons V m0 mf → (holds V res ↔ relP (x.val V w).toNat (y.val V w).toNat))
    (h : fcmpWrap d w op x y un neg isOrd = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V r ↔ let base := if neg then ¬ relP (x.val V w).toNat (y.val V w).toNat else relP (x.val V w).toNat (y.val V w).toNat
        if isOrd then ¬ holds V un ∧ base else holds V un ∨ base) := by
  unfold fcmpWrap at h
  dstep d1 r0 := d.cmp op w x y by hop at h
  have hneg : ∀ {d2 r1}, (if neg then d1.not1 r0 else (d1, r0)) = (d2, r1) →
      d1.Sub d2 ∧ ∀ V m0 mf, d2.Cons V m0 mf → (holds V r1 ↔ if neg then ¬ holds V r0 else holds V r0) := fun hn => by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => Iff.rfl⟩
    · simp only [↓reduceIte] at hn ⊢; exact not1_val hn
  dstep d2 r1 := (if neg then d1.not1 r0 else (d1, r0)) by hneg at h
  cases isOrd
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hs, hv⟩ := or1_val h; exact ⟨hs, fun V m0 mf hc hv2 hv1 => by rw [hv V m0 mf hc, hv2, hv1]⟩
  · simp only [↓reduceIte] at h ⊢
    dstep d3 nu := d2.not1 un by not1_val at h
    obtain ⟨hs, hv⟩ := and1_val h; exact ⟨hs, fun V m0 mf hc hv3 hv2 hv1 => by rw [hv V m0 mf hc, hv3, hv2, hv1]⟩

private theorem fcmpRel_val {d d' : Dag} {p : FCmp} {k : FKind} {un ka kb r : Arg}
    (hp : p ≠ .false ∧ p ≠ .true ∧ p ≠ .uno ∧ p ≠ .ord) (h : fcmpRel d p k.bits un ka kb = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ (a b : UInt64),
      (holds V un ↔ (Sem.Float.isNaN k a || Sem.Float.isNaN k b) = true) →
      (ka.val V k.bits).toNat = keyNat k a → (kb.val V k.bits).toNat = keyNat k b →
      (holds V r ↔ fcmpCore p (Sem.Float.isNaN k a || Sem.Float.isNaN k b) (Sem.Float.key k a) (Sem.Float.key k b) = true) := by
  unfold fcmpRel at h
  cases p with
  | «false» => exact (hp.1 rfl).elim
  | «true» => exact (hp.2.1 rfl).elim
  | uno => exact (hp.2.2.1 rfl).elim
  | ord => exact (hp.2.2.2 rfl).elim
  | oeq | ueq | one | une =>
    obtain ⟨hs, hv⟩ := fcmpWrap_val cmp_eq_val h
    exact ⟨hs, fun V m0 mf hc a b hun hka hkb => by rw [hv V m0 mf hc, hun, hka, hkb]; simp [fcmpCore, bne, key_eq_iff]⟩
  | ogt | ugt | olt | ult =>
    obtain ⟨hs, hv⟩ := fcmpWrap_val cmp_ult_val h
    exact ⟨hs, fun V m0 mf hc a b hun hka hkb => by rw [hv V m0 mf hc, hun, hka, hkb]; simp [fcmpCore, gt_iff_lt, key_lt_iff]⟩
  | oge | uge | ole | ule =>
    obtain ⟨hs, hv⟩ := fcmpWrap_val cmp_ule_val h
    exact ⟨hs, fun V m0 mf hc a b hun hka hkb => by rw [hv V m0 mf hc, hun, hka, hkb]; simp [fcmpCore, ge_iff_le, key_le_iff]⟩

theorem fcmp_val {d d' : Dag} {p : FCmp} {k : FKind} {ftz : Bool} {a b r : Arg} (h : fcmp d p k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 1).toNat = (if Sem.Float.fcmp p k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat) then (1 : UInt64) else 0).toNat % 2 ^ 1 := by
  unfold fcmp at h
  by_cases hpf : p = .false
  · subst hpf; simp only [beq_self_eq_true, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [Sem.Float.fcmp]⟩
  rw [ite_eq_right (by simp [hpf])] at h
  by_cases hpt : p = .true
  · subst hpt; simp only [beq_self_eq_true, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [Sem.Float.fcmp]⟩
  rw [ite_eq_right (by simp [hpt])] at h
  dstep d1 af := fz32 d k ftz a by fz32_val at h
  dstep d2 bf := fz32 d1 k ftz b by fz32_val at h
  dstep d3 na := isNaN d2 k af by isNaN_val at h
  dstep d4 nb := isNaN d3 k bf by isNaN_val at h
  dstep d5 un := d4.or1 na nb by or1_val at h
  by_cases huno : p = .uno
  · subst huno; simp only [beq_self_eq_true, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ hv5 hv4 hv3 hv2 hv1 => holds_iff_bit1 (by simpa [Sem.Float.fcmp, hv5, hv3, hv4, fz32_u64_eq hv1, fz32_u64_eq hv2, Bool.or_eq_true] using Iff.rfl)⟩
  rw [ite_eq_right (by simp [huno])] at h
  by_cases hord : p = .ord
  · subst hord; simp only [beq_self_eq_true, ↓reduceIte] at h; obtain ⟨hs, hv6⟩ := not1_val h
    exact ⟨hs, fun V m0 mf hc hv5 hv4 hv3 hv2 hv1 => holds_iff_bit1 (by rw [hv6 V m0 mf hc, hv5, hv3, hv4, fz32_u64_eq hv1, fz32_u64_eq hv2]; simp [Sem.Float.fcmp, Bool.or_eq_true])⟩
  rw [ite_eq_right (by simp [hord])] at h
  dstep d6 ka := keyBV d5 k af by keyBV_val at h
  dstep d7 kb := keyBV d6 k bf by keyBV_val at h
  obtain ⟨hs8, hv8⟩ := fcmpRel_val ⟨hpf, hpt, huno, hord⟩ h
  exact ⟨hs8, fun V m0 mf hc hv7 hv6 hv5 hv4 hv3 hv2 hv1 =>
    holds_iff_bit1 (hv8 V m0 mf hc _ _ (by rw [hv5, hv3, hv4, fz32_u64_eq hv1, fz32_u64_eq hv2, Bool.or_eq_true])
      (by rw [hv6, fz32_u64_eq hv1]) (by rw [hv7, fz32_u64_eq hv2]))⟩

/-! ## `fminmaxAux` / `fminmax` soundness -/

private theorem minmax_lt_two_pow (isMax tieFirst : Bool) (k : FKind) (ftz : Bool)
    {a b : UInt64} (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    (Sem.Float.minmax isMax tieFirst k ftz a b).toNat < 2 ^ k.bits := by
  unfold Sem.Float.minmax; split; exact hb; split; exact ha; dsimp only; split; exact ha
  cases isMax <;> (simp only [↓reduceIte, Bool.false_eq_true]; split <;> assumption)

private theorem ite_tie_eq_ite_le {α : Type} (x y : UInt64) (a b : α) :
    (if (x == y) = true then a else if y < x then a else b) = (if y ≤ x then a else b) := by
  by_cases heq : x = y
  · subst heq; simp
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    exact iff_ite_eq (by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; have : x.toNat ≠ y.toNat := fun h => heq (u64_eq_of_toNat_eq h); omega) a b

private theorem fminmaxAux_val {d d' : Dag} {isMax tieFirst : Bool} {k : FKind} {ftz : Bool} {a b r : Arg}
    (h : fminmaxAux d isMax tieFirst k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.minmax isMax tieFirst k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat)).toNat := by
  unfold fminmaxAux at h
  dstep d1 na := isNaN d k a by isNaN_val at h
  dstep d2 nb := isNaN d1 k b by isNaN_val at h
  dstep d3 af := fz32 d2 k ftz a by fz32_val at h
  dstep d4 bf := fz32 d3 k ftz b by fz32_val at h
  dstep d5 ka := keyBV d4 k af by keyBV_val at h
  dstep d6 kb := keyBV d5 k bf by keyBV_val at h
  have hcmp : ∀ {d7 pickA}, (if isMax then d6.cmp (if tieFirst then Symb.Op.ule else .ult) k.bits kb ka
      else d6.cmp (if tieFirst then Symb.Op.ule else .ult) k.bits ka kb) = (d7, pickA) →
      d6.Sub d7 ∧ ∀ V m0 mf, d7.Cons V m0 mf → (holds V pickA ↔ match tieFirst, isMax with
        | true, true => (kb.val V k.bits).toNat ≤ (ka.val V k.bits).toNat
        | true, false => (ka.val V k.bits).toNat ≤ (kb.val V k.bits).toNat
        | false, true => (kb.val V k.bits).toNat < (ka.val V k.bits).toNat
        | false, false => (ka.val V k.bits).toNat < (kb.val V k.bits).toNat) := fun hc => by
    cases tieFirst with
    | false => cases isMax <;> exact cmp_ult_val hc
    | true => cases isMax <;> exact cmp_ule_val hc
  dstep d7 pickA := (if isMax then d6.cmp (if tieFirst then Symb.Op.ule else .ult) k.bits kb ka
      else d6.cmp (if tieFirst then Symb.Op.ule else .ult) k.bits ka kb) by hcmp at h
  dstep d8 cmpRes := d7.ite k.bits pickA a b by ite_toNat_val at h
  dstep d9 noNa   := d8.ite k.bits nb a cmpRes by ite_toNat_val at h
  obtain ⟨hs10, hv10⟩ := ite_toNat_val h
  refine ⟨hs10, fun V m0 mf hc hv9 hv8 hv7 hv6 hv5 hv4 hv3 hv2 hv1 => ?_⟩
  have hau := bv_ofNat_u64 (fkind_bits_le k) (a.val V k.bits).isLt
  have hbu := bv_ofNat_u64 (fkind_bits_le k) (b.val V k.bits).isLt
  rw [hv10 V m0 mf hc, iff_ite_eq hv1]; unfold Sem.Float.minmax
  by_cases hna : Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp [hna, hbu]
  · simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte, hv9, iff_ite_eq hv2]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, hau]
    · simp only [Bool.not_eq_true] at hnb; simp only [hnb, Bool.false_eq_true, ↓reduceIte, hv8]
      rw [hv5, hv6, fz32_u64_eq hv3, fz32_u64_eq hv4] at hv7
      let kx := Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (a.val V k.bits).toNat))
      let ky := Sem.Float.key k (Sem.Float.fz32 k ftz (UInt64.ofNat (b.val V k.bits).toNat))
      cases tieFirst <;> cases isMax <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, gt_iff_lt] at hv7 ⊢
      · rw [← key_lt_iff] at hv7; rw [iff_ite_eq hv7]; split <;> simp [hau, hbu]
      · rw [← key_lt_iff] at hv7; rw [iff_ite_eq hv7]; split <;> simp [hau, hbu]
      · rw [← key_le_iff] at hv7
        rw [show (kx == ky) = (ky == kx) by rw [u64_beq_eq_decide, u64_beq_eq_decide]; simp [eq_comm], ite_tie_eq_ite_le ky kx, iff_ite_eq hv7]
        split <;> simp [hau, hbu]
      · rw [← key_le_iff] at hv7; rw [ite_tie_eq_ite_le kx ky, iff_ite_eq hv7]; split <;> simp [hau, hbu]

theorem fminmax_val {d d' : Dag} {isMax : Bool} {k : FKind} {ftz : Bool} {a b r : Arg}
    (h : fminmax d isMax k ftz a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.minmax isMax false k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat)).toNat % 2 ^ k.bits :=
  let ⟨hs, hv⟩ := fminmaxAux_val h
  ⟨hs, fun V m0 mf hc => by
    have hlt : ∀ x : Arg, (UInt64.ofNat (x.val V k.bits).toNat).toNat < 2 ^ k.bits := fun x => by
      rw [bv_ofNat_u64 (fkind_bits_le k) (x.val V k.bits).isLt]; exact (x.val V k.bits).isLt
    rw [hv V m0 mf hc]; exact (Nat.mod_eq_of_lt (minmax_lt_two_pow isMax false k ftz (hlt a) (hlt b))).symm⟩

/-! ## `fsat` (`Sem.Float.saturate`) soundness -/

private theorem fz32_lt_two_pow (k : FKind) (ftz : Bool) {x : Nat} (hx : x < 2 ^ k.bits) :
    (Sem.Float.fz32 k ftz (UInt64.ofNat x)).toNat < 2 ^ k.bits := by
  unfold Sem.Float.fz32; split
  · rename_i hfz; obtain rfl : k = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true _ _ |>.mp hfz).2
    exact flush_lt_two_pow .float (by rw [bv_ofNat_u64 (fkind_bits_le .float) hx]; exact hx)
  · rw [bv_ofNat_u64 (fkind_bits_le k) hx]; exact hx

private theorem pos_key_lt_iff (k : FKind) {z : UInt64} (hz_lt : z.toNat < 2 ^ k.bits) (hnn : Sem.Float.neg k z = false) :
    (Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k z) ↔ (Sem.Float.one k).toNat < z.toNat := by
  have hz_le : z.toNat < (Sem.Float.signBit k).toNat := by
    have h1 := neg_iff_ge_signBit k hz_lt; rw [UInt64.ofNat_toNat, hnn] at h1
    exact Nat.lt_of_not_le fun hge => by rw [decide_eq_true hge] at h1; cases h1
  have hm_z : (z &&& Sem.Float.absMask k).toNat = z.toNat := by
    rw [u64_and_toNat, absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k, Nat.mod_eq_of_lt hz_le]
  have hone_neg : Sem.Float.neg k (Sem.Float.one k) = false := by cases k <;> decide
  have hone_m : (Sem.Float.one k &&& Sem.Float.absMask k).toNat = (Sem.Float.one k).toNat := by cases k <;> decide
  rw [key_lt_iff]; unfold keyNat; simp only [hone_neg, hnn, Bool.false_eq_true, ↓reduceIte, hm_z, hone_m]; omega

theorem fsat_val {d d' : Dag} {k : FKind} {ftz : Bool} {x r : Arg} (h : fsat d k ftz x = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.saturate k ftz (UInt64.ofNat (x.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fsat at h
  dstep d1 nx      := isNaN d k x by isNaN_val at h
  dstep d2 z       := fz32 d1 k ftz x by fz32_val at h
  dstep d3 isZ     := d2.cmp .eq k.bits z (.imm 0) by cmp_eq_val at h
  dstep d4 isNeg   := d3.cmp .ule k.bits (.imm (Sem.Float.signBit k).toNat) z by cmp_ule_val at h
  dstep d5 le0     := d4.or1 isZ isNeg by or1_val at h
  dstep d6 gt1     := d5.cmp .ult k.bits (.imm (Sem.Float.one k).toNat) z by cmp_ult_val at h
  dstep d7 clamped := d6.ite k.bits gt1 (.imm (Sem.Float.one k).toNat) z by ite_toNat_val at h
  dstep d8 nonNaN  := d7.ite k.bits le0 (.imm 0) clamped by ite_toNat_val at h
  obtain ⟨hs9, hv9⟩ := ite_toNat_val h
  refine ⟨hs9, fun V m0 mf hc hv8 hv7 hv6 hv5 hv4 hv3 hv2 hv1 => ?_⟩
  let zu := Sem.Float.fz32 k ftz (UInt64.ofNat (x.val V k.bits).toNat)
  have hz_lt : zu.toNat < 2 ^ k.bits := fz32_lt_two_pow k ftz (BitVec.isLt _)
  rw [hv9 V m0 mf hc, iff_ite_eq hv1]; unfold Sem.Float.saturate
  by_cases hnx : Sem.Float.isNaN k (UInt64.ofNat (x.val V k.bits).toNat) = true
  · simp [hnx]
  · simp only [Bool.not_eq_true] at hnx; simp only [hnx, Bool.false_eq_true, ↓reduceIte, hv8]
    change (if holds V le0 then ((Arg.imm 0).val V k.bits).toNat else (clamped.val V k.bits).toNat) =
      (if Sem.Float.neg k zu || Sem.Float.isZero k zu then (0 : UInt64) else if Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu then Sem.Float.one k else zu).toNat % 2 ^ k.bits
    have hle0_iff : holds V le0 ↔ (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true := by
      rw [hv5, hv3, hv4]; simp only [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (signBit_lt k), hv2]
      have hneg : Sem.Float.neg k zu = decide ((Sem.Float.signBit k).toNat ≤ zu.toNat) := by simpa [UInt64.ofNat_toNat] using neg_iff_ge_signBit k hz_lt
      rw [Bool.or_eq_true, hneg, decide_eq_true_iff, Sem.Float.isZero, u64_beq_eq_decide, u64_and_toNat, decide_eq_true_iff, absMask_eq k, Nat.and_two_pow_sub_one_eq_mod, ← half_pow k]
      change (zu.toNat = 0 ∨ (Sem.Float.signBit k).toNat ≤ zu.toNat) ↔ ((Sem.Float.signBit k).toNat ≤ zu.toNat ∨ zu.toNat % (Sem.Float.signBit k).toNat = 0)
      constructor
      · rintro (hz0 | hge); right; simp [hz0]; left; exact hge
      · rintro (hge | hmod); right; exact hge
        by_cases hge : (Sem.Float.signBit k).toNat ≤ zu.toNat; right; exact hge; left; rwa [Nat.mod_eq_of_lt (by omega)] at hmod
    rw [iff_ite_eq hle0_iff]
    by_cases hle0 : (Sem.Float.neg k zu || Sem.Float.isZero k zu) = true
    · simp [hle0]
    · have hnn : Sem.Float.neg k zu = false := by cases h' : Sem.Float.neg k zu <;> simp_all
      simp only [Bool.not_eq_true] at hle0; simp only [hle0, Bool.false_eq_true, ↓reduceIte, hv7]
      have hgt1_iff : holds V gt1 ↔ Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu := by
        rw [hv6, Arg.val_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (one_lt k), hv2]; exact (pos_key_lt_iff k hz_lt hnn).symm
      rw [iff_ite_eq hgt1_iff]
      by_cases hgt : Sem.Float.key k (Sem.Float.one k) < Sem.Float.key k zu
      · simp [hgt, Nat.mod_eq_of_lt (one_lt k)]
      · simp [hgt, Nat.mod_eq_of_lt hz_lt, hv2]; rfl

/-! ## `fclamp`, `fmax3`, and `fmedian3` soundness -/

private theorem fminmax2_val {d d' : Dag} {isMax1 isMax2 : Bool} {k : FKind} {ftz : Bool} {a b c r : Arg}
    (h : (let (d1, m) := fminmax d isMax1 k ftz a b; fminmax d1 isMax2 k ftz m c) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.minmax isMax2 false k ftz
        (Sem.Float.minmax isMax1 false k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat))
        (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  dstep d1 m := fminmax d isMax1 k ftz a b by fminmaxAux_val at h
  obtain ⟨hs2, hv2⟩ := fminmax_val h
  exact ⟨hs2, fun V m0 mf hc hv1 => by rw [hv2 V m0 mf hc, hv1, UInt64.ofNat_toNat]⟩

theorem fclamp_val {d d' : Dag} {k : FKind} {ftz : Bool} {x lo hi r : Arg} (h : fclamp d k ftz x lo hi = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.clamp k ftz (UInt64.ofNat (x.val V k.bits).toNat) (UInt64.ofNat (lo.val V k.bits).toNat) (UInt64.ofNat (hi.val V k.bits).toNat)).toNat % 2 ^ k.bits := fminmax2_val h

theorem fmax3_val {d d' : Dag} {isMax : Bool} {k : FKind} {ftz : Bool} {a b c r : Arg} (h : fmax3 d isMax k ftz a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fmax3 isMax k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat) (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := fminmax2_val h

theorem fmedian3_val {d d' : Dag} {k : FKind} {ftz : Bool} {a b c r : Arg} (h : fmedian3 d k ftz a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.fmedian3 k ftz (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat) (UInt64.ofNat (c.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fmedian3 at h
  dstep d1 hiAB := fminmaxAux d true false k ftz a b by fminmaxAux_val at h
  dstep d2 loAB := fminmaxAux d1 false false k ftz a b by fminmaxAux_val at h
  dstep d3 mid  := fminmaxAux d2 true true k ftz loAB c by fminmaxAux_val at h
  obtain ⟨hs4, hv4⟩ := fminmaxAux_val h
  refine ⟨hs4, fun V m0 mf hc hv3 hv2 hv1 => ?_⟩
  rw [hv4 V m0 mf hc, hv1, hv3, hv2, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  have hlt : ∀ x : Arg, (UInt64.ofNat (x.val V k.bits).toNat).toNat < 2 ^ k.bits := fun x => by
    rw [bv_ofNat_u64 (fkind_bits_le k) (x.val V k.bits).isLt]; exact (x.val V k.bits).isLt
  exact (Nat.mod_eq_of_lt (minmax_lt_two_pow false true k ftz (minmax_lt_two_pow true false k ftz (hlt a) (hlt b))
    (minmax_lt_two_pow true true k ftz (minmax_lt_two_pow false false k ftz (hlt a) (hlt b)) (hlt c)))).symm

/-! ## `fpick` (`Sem.Group.fpick`) and `fstep` (`Sem.Float.step`) soundness -/

theorem fpick_val {d d' : Dag} {isMax fz : Bool} {k : FKind} {a b r : Arg} (h : fpick d isMax fz k a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Group.fpick isMax fz k (UInt64.ofNat (a.val V k.bits).toNat) (UInt64.ofNat (b.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fpick at h
  have hfl : ∀ {da da' x y}, (if fz then fflush da k x else (da, x)) = (da', y) →
      da.Sub da' ∧ ∀ V m0 mf, da'.Cons V m0 mf →
        UInt64.ofNat (y.val V k.bits).toNat = if fz then Sem.Float.flush k (UInt64.ofNat (x.val V k.bits).toNat) else UInt64.ofNat (x.val V k.bits).toNat := fun hf => by
    cases fz
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf; exact ⟨Dag.Sub.refl _, fun _ _ _ _ => rfl⟩
    · simp only [↓reduceIte] at hf ⊢; obtain ⟨hs, hv⟩ := fflush_val_raw hf; exact ⟨hs, fun V m0 mf hc => by rw [hv V m0 mf hc, UInt64.ofNat_toNat]⟩
  dstep d1 na := isNaN d k a by isNaN_val at h
  dstep d2 nb := isNaN d1 k b by isNaN_val at h
  dstep d3 af := (if fz then fflush d2 k a else (d2, a)) by hfl at h
  dstep d4 bf := (if fz then fflush d3 k b else (d3, b)) by hfl at h
  dstep d5 ka := keyBV d4 k af by keyBV_val at h
  dstep d6 kb := keyBV d5 k bf by keyBV_val at h
  have hcmp : ∀ {d7 pickB}, (if isMax then d6.cmp .ult k.bits ka kb else d6.cmp .ult k.bits kb ka) = (d7, pickB) →
      d6.Sub d7 ∧ ∀ V m0 mf, d7.Cons V m0 mf → (holds V pickB ↔ if isMax then (ka.val V k.bits).toNat < (kb.val V k.bits).toNat else (kb.val V k.bits).toNat < (ka.val V k.bits).toNat) := fun hc => by
    cases isMax <;> simp only [↓reduceIte, Bool.false_eq_true] at hc ⊢ <;> exact cmp_ult_val hc
  dstep d7 pickB  := (if isMax then d6.cmp .ult k.bits ka kb else d6.cmp .ult k.bits kb ka) by hcmp at h
  dstep d8 cmpRes := d7.ite k.bits pickB b a by ite_toNat_val at h
  dstep d9 noNa   := d8.ite k.bits nb a cmpRes by ite_toNat_val at h
  dstep d10 aNa   := d9.ite k.bits nb (.imm (Sem.Float.qnan k).toNat) b by ite_toNat_val at h
  obtain ⟨hs11, hv11⟩ := ite_toNat_val h
  refine ⟨hs11, fun V m0 mf hc hv10 hv9 hv8 hv7 hv6 hv5 hv4 hv3 hv2 hv1 => ?_⟩
  have ha_lt : (a.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hb_lt : (b.val V k.bits).toNat < 2 ^ k.bits := BitVec.isLt _
  have hau := bv_ofNat_u64 (fkind_bits_le k) ha_lt; have hbu := bv_ofNat_u64 (fkind_bits_le k) hb_lt
  rw [hv11 V m0 mf hc, iff_ite_eq hv1]; unfold Sem.Group.fpick
  by_cases hna : Sem.Float.isNaN k (UInt64.ofNat (a.val V k.bits).toNat) = true
  · simp only [hna, ↓reduceIte, hv10, iff_ite_eq hv2]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, Nat.mod_eq_of_lt (qnan_lt k)]
    · simp [hnb, hbu, Nat.mod_eq_of_lt hb_lt]
  · simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte, hv9, iff_ite_eq hv2]
    by_cases hnb : Sem.Float.isNaN k (UInt64.ofNat (b.val V k.bits).toNat) = true
    · simp [hnb, hau, Nat.mod_eq_of_lt ha_lt]
    · simp only [Bool.not_eq_true] at hnb; simp only [hnb, Bool.false_eq_true, ↓reduceIte, hv8]
      rw [hv5, hv6, hv3, hv4] at hv7
      cases isMax <;> (simp only [↓reduceIte, Bool.false_eq_true] at hv7 ⊢; rw [← key_lt_iff] at hv7; by_cases hp : holds V pickB <;> simp [hp, hv7.mp, mt hv7.mpr, hau, hbu, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt])

theorem fstep_val {d d' : Dag} {k : FKind} {ftz : Bool} {edge x r : Arg} (h : fstep d k ftz edge x = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V k.bits).toNat = (Sem.Float.step k ftz (UInt64.ofNat (edge.val V k.bits).toNat) (UInt64.ofNat (x.val V k.bits).toNat)).toNat % 2 ^ k.bits := by
  unfold fstep at h
  dstep d1 lt := fcmp d .olt k ftz x edge by fcmp_val at h
  obtain ⟨hs2, hv2⟩ := ite_toNat_val h
  refine ⟨hs2, fun V m0 mf hc hv1 => ?_⟩
  rw [hv2 V m0 mf hc]; unfold Sem.Float.step
  have hholds : holds V lt ↔ Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat) (UInt64.ofNat (edge.val V k.bits).toNat) = true := by
    rw [holds_iff_toNat_eq_one, hv1]; cases Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat) (UInt64.ofNat (edge.val V k.bits).toNat) <;> decide
  rw [iff_ite_eq hholds]
  cases Sem.Float.fcmp .olt k ftz (UInt64.ofNat (x.val V k.bits).toNat) (UInt64.ofNat (edge.val V k.bits).toNat) <;> simp [Nat.mod_eq_of_lt (one_lt k)]

/-! ## `bf16ToF32` and `f32ToBf16` soundness -/

private theorem and_band_mask (n lo w : Nat) : n &&& ((2 ^ w - 1) * 2 ^ lo) = ((n / 2 ^ lo) % 2 ^ w) * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h : lo ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow, show i - lo + lo = i by omega]
    exact Bool.and_comm _ _
  · simp [h]

private theorem roundG_zero (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (e : Int) (st : Bool) :
    Sem.Float.roundG p em inf sb ng 0 e st = if ng then sb else 0 := by unfold Sem.Float.roundG; simp

private theorem roundG_eval (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (m : UInt64)
    (e : Int) (st : Bool) (q : Int) (r : UInt64) (qq : Nat) (bits : UInt64)
    (hm : m ≠ 0) (hq : max ((m.log2.toNat : Int) + 1 + e - p) em = q)
    (hr : Sem.Float.roundSig m e q st = r) (hr0 : r ≠ 0) (hqq : (q - em).toNat = qq) (hqq_lt : qq < 2048)
    (hbits : (qq.toUInt64 <<< (p - 1).toUInt64) + r = bits) :
    Sem.Float.roundG p em inf sb ng m e st = (if ng then sb else 0) + (if bits ≥ inf then inf else bits) := by
  unfold Sem.Float.roundG
  simp only [beq_false_of_ne hm, beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, hq, hr, hqq, show ¬ (qq ≥ 2048) by omega, hbits]
  split <;> rfl

/-- Shared 8-bit-exponent IEEE field extraction for `.bfloat` (`p=7, s=15`) and `.float` (`p=23, s=31`). -/
private theorem ieee8_fields (k : FKind) (p s : Nat)
    (hk : (k = .bfloat ∧ p = 7 ∧ s = 15) ∨ (k = .float ∧ p = 23 ∧ s = 31)) (x : UInt64) (hx : x.toNat < 2 ^ k.bits) :
    let sg := x.toNat / 2 ^ s; let exp := (x.toNat / 2 ^ p) % 2 ^ 8; let fr := x.toNat % 2 ^ p
    x.toNat = sg * 2 ^ s + exp * 2 ^ p + fr ∧ sg < 2 ∧ exp < 256 ∧ fr < 2 ^ p ∧
    (x &&& Sem.Float.signBit k).toNat = sg * 2 ^ s ∧ (x &&& Sem.Float.infBits k).toNat = exp * 2 ^ p ∧
    (x &&& Sem.Float.fracMask k).toNat = fr ∧ (x &&& Sem.Float.absMask k).toNat = x.toNat % 2 ^ s ∧
    Sem.Float.neg k x = decide (sg = 1) ∧ ((x &&& Sem.Float.infBits k) == 0) = decide (exp = 0) ∧
    (((x &&& Sem.Float.infBits k) >>> (Sem.Float.prec k - 1).toUInt64)).toNat = exp := by
  have h2p : 0 < 2 ^ p := Nat.two_pow_pos p
  have hsg_lt : x.toNat / 2 ^ s < 2 := by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (dsimp only [FKind.bits] at hx; omega)
  have hexp_and : (x &&& Sem.Float.infBits k).toNat = ((x.toNat / 2 ^ p) % 2 ^ 8) * 2 ^ p := by
    rw [u64_and_toNat, show (Sem.Float.infBits k).toNat = (2 ^ 8 - 1) * 2 ^ p by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, and_band_mask]
  have hsg_and : (x &&& Sem.Float.signBit k).toNat = (x.toNat / 2 ^ s) * 2 ^ s := by
    rw [u64_and_toNat, show (Sem.Float.signBit k).toNat = (2 ^ 1 - 1) * 2 ^ s by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, and_band_mask, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega, hsg_lt, Nat.mod_lt _ (by decide), Nat.mod_lt _ h2p, hsg_and, hexp_and,
    by rw [u64_and_toNat, show (Sem.Float.fracMask k).toNat = 2 ^ p - 1 by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, Nat.and_two_pow_sub_one_eq_mod],
    by rw [u64_and_toNat, show (Sem.Float.absMask k).toNat = 2 ^ s - 1 by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, Nat.and_two_pow_sub_one_eq_mod],
    by unfold Sem.Float.neg; rw [bne, u64_beq_eq_decide, hsg_and]; change (!decide ((x.toNat / 2 ^ s) * 2 ^ s = 0)) = decide (x.toNat / 2 ^ s = 1)
       generalize x.toNat / 2 ^ s = q at hsg_lt ⊢
       by_cases h : q = 1
       · simp [h]
       · have h0 : q = 0 := by omega
         simp [h0],
    by rw [u64_beq_eq_decide, hexp_and]; by_cases h0 : (x.toNat / 2 ^ p) % 2 ^ 8 = 0
       · simp [h0]
       · simp [h0]; rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega,
    by rw [UInt64.toNat_shiftRight, hexp_and, show (Sem.Float.prec k - 1).toUInt64.toNat % 64 = p by rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ h2p]⟩

private theorem ieee8_fin_mant_expo (k : FKind) (p s : Nat) (em : Int)
    (hk : (k = .bfloat ∧ p = 7 ∧ s = 15 ∧ em = -133) ∨ (k = .float ∧ p = 23 ∧ s = 31 ∧ em = -149))
    (x : UInt64) (hx : x.toNat < 2 ^ k.bits) (hna : Sem.Float.isNaN k x = false) (hinf : Sem.Float.isInf k x = false) :
    let exp : Nat := (x.toNat / 2 ^ p) % 2 ^ 8; let fr : Nat := x.toNat % 2 ^ p
    exp ≤ 254 ∧ (Sem.Float.mant k x).toNat = (if exp = 0 then fr else fr + 2 ^ p) ∧
    Sem.Float.expo k x = (if exp = 0 then em else (exp : Int) + em - 1) := by
  have hk0 : (k = .bfloat ∧ p = 7 ∧ s = 15) ∨ (k = .float ∧ p = 23 ∧ s = 31) := by rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  obtain ⟨hdecomp, _, _, hfr_lt, _, _, hfr_and, habs_and, _, hm_cond, hf_val⟩ := ieee8_fields k p s hk0 x hx
  have hna_le : x.toNat % 2 ^ s ≤ (Sem.Float.infBits k).toNat := by
    unfold Sem.Float.isNaN at hna; have : ¬ Sem.Float.infBits k < (x &&& Sem.Float.absMask k) := by simpa using hna
    rw [UInt64.lt_iff_toNat_lt, habs_and] at this; exact Nat.le_of_not_lt this
  have hinf_ne : x.toNat % 2 ^ s ≠ (Sem.Float.infBits k).toNat := by
    unfold Sem.Float.isInf at hinf; rw [u64_beq_eq_decide, habs_and] at hinf; simpa using hinf
  refine ⟨by rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
             · rw [show (Sem.Float.infBits .bfloat).toNat = 0x7F80 by decide] at hna_le hinf_ne; omega
             · rw [show (Sem.Float.infBits .float).toNat = 0x7F800000 by decide] at hna_le hinf_ne; omega,
    by unfold Sem.Float.mant; rw [hm_cond]; by_cases he0 : (x.toNat / 2 ^ p) % 2 ^ 8 = 0
       · simp only [he0, decide_true, ↓reduceIte]; exact hfr_and
       · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [UInt64.toNat_add, UInt64.toNat_add, hfr_and]
         rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
         · rw [show (Sem.Float.fracMask .bfloat).toNat = 2 ^ 7 - 1 by decide, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
         · rw [show (Sem.Float.fracMask .float).toNat = 2 ^ 23 - 1 by decide, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)],
    by unfold Sem.Float.expo; rw [hf_val]; by_cases he0 : (x.toNat / 2 ^ p) % 2 ^ 8 = 0
       · simp only [he0, beq_self_eq_true, ↓reduceIte]; rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
       · simp only [he0, beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]; rcases hk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (dsimp only [Sem.Float.emin]; omega)⟩

private theorem cvtR_bf16_f32_eq (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    Sem.Float.cvtR .bfloat .float (Sem.Float.roundE .float) x =
      if Sem.Float.isNaN .bfloat x then Sem.Float.qnan .float else x <<< 16 := by
  unfold Sem.Float.cvtR; by_cases hna : Sem.Float.isNaN .bfloat x = true; simp [hna]
  simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
  let sg := x.toNat / 2 ^ 15; let exp := (x.toNat / 2 ^ 7) % 2 ^ 8; let fr := x.toNat % 2 ^ 7
  obtain ⟨hdecomp, hsg_lt, _, hfr_lt, _, _, _, habs_and, hneg, _, _⟩ := ieee8_fields .bfloat 7 15 (Or.inl ⟨rfl, rfl, rfl⟩) x hx
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  by_cases hinf : Sem.Float.isInf .bfloat x = true
  · simp only [hinf, ↓reduceIte]; unfold Sem.Float.isInf at hinf; rw [u64_beq_eq_decide, habs_and] at hinf
    have hmod : x.toNat % 2 ^ 15 = 0x7F80 := by simpa [Sem.Float.infBits] using of_decide_eq_true hinf
    by_cases hs : sg = 1
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0xFF80 : UInt64).toNat by change x.toNat = 0xFF80; omega)]; rfl
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0x7F80 : UInt64).toNat by change x.toNat = 0x7F80; omega)]; rfl
  · simp only [Bool.not_eq_true] at hinf; simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hexp_le, hmant_all, hexpo_all⟩ := ieee8_fin_mant_expo .bfloat 7 15 (-133) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) x hx hna hinf
    have hsgn_toNat : (if Sem.Float.neg .bfloat x then (0x80000000 : UInt64) else 0).toNat = sg * 2 ^ 31 := by
      rw [hneg]; by_cases hs : sg = 1 <;> (dsimp only [sg] at hs ⊢; simp [hs]; try omega)
    by_cases he0 : exp = 0
    · dsimp only [exp] at he0; simp only [he0, ↓reduceIte] at hmant_all hexpo_all
      by_cases hfr0 : fr = 0
      · have hmant0 : Sem.Float.mant .bfloat x = 0 := u64_eq_of_toNat_eq (hmant_all.trans hfr0)
        apply u64_eq_of_toNat_eq; rw [hshl]; unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
        rw [hmant0, roundG_zero, hsgn_toNat]; omega
      · have hm_ne0 : Sem.Float.mant .bfloat x ≠ 0 := fun h => hfr0 (by simpa [hmant_all] using congrArg UInt64.toNat h)
        have hlog_lt : (Sem.Float.mant .bfloat x).log2.toNat < 7 := by change (Sem.Float.mant .bfloat x).toNat.log2 < 7; rw [hmant_all, Nat.log2_lt hfr0]; omega
        have hr_toNat : (Sem.Float.mant .bfloat x <<< 16).toNat = fr * 2 ^ 16 := by
          rw [UInt64.toNat_shiftLeft, hmant_all, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        have hr_ne0 : Sem.Float.mant .bfloat x <<< 16 ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change fr * 2 ^ 16 = 0 at this; omega
        have hbits_eq : ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + (Sem.Float.mant .bfloat x <<< 16) = Sem.Float.mant .bfloat x <<< 16 :=
          u64_eq_of_toNat_eq (by rw [UInt64.toNat_add, hr_toNat, show ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64).toNat = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
        have hge : ¬ (Sem.Float.mant .bfloat x <<< 16 ≥ 0x7F800000) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, hr_toNat]; change ¬ 0x7F800000 ≤ fr * 2 ^ 16; omega
        apply u64_eq_of_toNat_eq; rw [hshl]; unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
        rw [hexpo_all, roundG_eval 24 (-149) 0x7F800000 0x80000000 _ _ _ _ (-149) (Sem.Float.mant .bfloat x <<< 16) 0 (Sem.Float.mant .bfloat x <<< 16)
          hm_ne0 (by omega) (by unfold Sem.Float.roundSig; simp only [show (-149 : Int) ≤ -133 by omega, ↓reduceIte]; rfl) hr_ne0 rfl (by omega) hbits_eq]
        simp only [hge, ↓reduceIte]; rw [UInt64.toNat_add, hsgn_toNat, hr_toNat, Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp only [exp] at he0; simp only [he0, ↓reduceIte] at hmant_all hexpo_all
      have hm_ne0 : Sem.Float.mant .bfloat x ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hmant_all] at this; change fr + 2 ^ 7 = 0 at this; omega
      have hlog_eq : (Sem.Float.mant .bfloat x).log2.toNat = 7 := by change (Sem.Float.mant .bfloat x).toNat.log2 = 7; rw [hmant_all, Nat.log2_eq_iff (by omega)]; omega
      have hr_toNat : (Sem.Float.mant .bfloat x <<< 16).toNat = (fr + 128) * 2 ^ 16 := by
        rw [UInt64.toNat_shiftLeft, hmant_all, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have hr_ne0 : Sem.Float.mant .bfloat x <<< 16 ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change (fr + 128) * 2 ^ 16 = 0 at this; omega
      let bits := ((exp - 1 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + (Sem.Float.mant .bfloat x <<< 16)
      have hbits_toNat : bits.toNat = exp * 2 ^ 23 + fr * 2 ^ 16 := by
        rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hr_toNat, show ((24 - 1 : Nat).toUInt64).toNat % 64 = 23 from rfl,
          show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)], Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hge : ¬ (bits ≥ 0x7F800000) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits_toNat]; change ¬ 0x7F800000 ≤ exp * 2 ^ 23 + fr * 2 ^ 16; omega
      have hrsig : Sem.Float.roundSig (Sem.Float.mant .bfloat x) ((exp : Int) + -133 - 1) ((exp : Int) - 150) false = Sem.Float.mant .bfloat x <<< 16 := by
        unfold Sem.Float.roundSig
        rw [ite_eq_left (by omega), show ((exp : Int) + -133 - 1 - ((exp : Int) - 150)).toNat = 16 by omega]; rfl
      apply u64_eq_of_toNat_eq; rw [hshl]; unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
      rw [hexpo_all, roundG_eval 24 (-149) 0x7F800000 0x80000000 _ _ _ _ ((exp : Int) - 150) (Sem.Float.mant .bfloat x <<< 16) (exp - 1) bits
        hm_ne0 (by rw [hlog_eq]; omega) hrsig hr_ne0 (by omega) (by omega) rfl]
      simp only [hge, ↓reduceIte]; rw [UInt64.toNat_add, hsgn_toNat, hbits_toNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem fpext_bf16_f32_eq (ftz : Bool) (x : UInt64) :
    Sem.Float.fpext .bfloat .float ftz x = Sem.Float.cvtR .bfloat .float (Sem.Float.roundE .float) x := by
  unfold Sem.Float.fpext Sem.Float.fcvt Sem.Float.rndFor; simp

private theorem fpext_bf16_f32_lt {x : UInt64} (hx : x.toNat < 2 ^ 16) (ftz : Bool) :
    (Sem.Float.fpext .bfloat .float ftz x).toNat < 2 ^ 32 := by
  rw [fpext_bf16_f32_eq, cvtR_bf16_f32_eq x hx]; split; decide
  rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem bf16ToF32_val {d d' : Dag} {ftz : Bool} {a r : Arg} (h : bf16ToF32 d ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 32).toNat = (Sem.Float.fpext .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)).toNat % 2 ^ 32 := by
  unfold bf16ToF32 at h
  dstep d1 na  := isNaN d .bfloat a by isNaN_val at h
  dstep d2 ext := d1.concat 16 32 a (.imm 0) by concat_val at h
  obtain ⟨hs3, hv3⟩ := ite_toNat_val h
  refine ⟨hs3, fun V m0 mf hc hv2 hv1 => ?_⟩
  have ha_lt : (a.val V 16).toNat < 2 ^ 16 := BitVec.isLt _
  have hau := bv_ofNat_u64 (w := 16) (by decide) ha_lt
  dsimp only [FKind.bits] at hv1
  rw [fpext_bf16_f32_eq, cvtR_bf16_f32_eq _ (by rw [hau]; exact ha_lt), hv3 V m0 mf hc, iff_ite_eq hv1]
  by_cases hna : Sem.Float.isNaN .bfloat (UInt64.ofNat (a.val V 16).toNat) = true
  · simp [hna]
  · simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
    rw [congrArg BitVec.toNat hv2, BitVec.toNat_setWidth, BitVec.toNat_append, Arg.val_imm, BitVec.toNat_ofNat,
      Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), UInt64.toNat_shiftLeft, hau,
      show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem roundE_float_exp_field {ng : Bool} {exp fr : Nat} {m : UInt64}
    (hexp : exp ≤ 254) (hfr : fr < 2 ^ 23) (hm : m.toNat = if exp = 0 then fr else fr + 2 ^ 23) :
    (Sem.Float.roundE .float ng m (if exp = 0 then -149 else (exp : Int) - 150) false &&& 0x7F800000).toNat = exp * 2 ^ 23 := by
  unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
  have hsgn : (if ng then (0x80000000 : UInt64) else 0).toNat = (if ng then 2 ^ 31 else 0) := by cases ng <;> rfl
  have hexp_band : ∀ n : Nat, n < 2 ^ 32 → (n / 2 ^ 23) % 2 ^ 8 = exp → n &&& (0x7F800000 : UInt64).toNat = exp * 2 ^ 23 :=
    fun _ _ hdiv => by rw [show (0x7F800000 : UInt64).toNat = (2 ^ 8 - 1) * 2 ^ 23 from rfl, and_band_mask, hdiv]
  have hsh0 : ∀ (e : Int), Sem.Float.roundSig m e e false = m := fun e => by
    unfold Sem.Float.roundSig; simp only [Int.le_refl, ↓reduceIte]
    exact u64_eq_of_toNat_eq (by rw [UInt64.toNat_shiftLeft, show (e - e).toNat = 0 by omega, show (0 : Nat).toUInt64.toNat % 64 = 0 from rfl, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt_size m)])
  by_cases he0 : exp = 0
  · subst he0; simp only [↓reduceIte] at hm ⊢
    by_cases hm0 : m = 0; subst hm0; rw [roundG_zero]; cases ng <;> rfl
    have hlog : m.log2.toNat < 23 := by change m.toNat.log2 < 23; rw [Nat.log2_lt (fun h => hm0 (u64_eq_of_toNat_eq h)), hm]; exact hfr
    have hbits : ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + m = m :=
      u64_eq_of_toNat_eq (by rw [UInt64.toNat_add, show ((0 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64).toNat = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt (UInt64.toNat_lt_size m)])
    have hge : ¬ (m ≥ 0x7F800000) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, hm]; change ¬ 0x7F800000 ≤ fr; omega
    rw [roundG_eval 24 (-149) 0x7F800000 0x80000000 ng m (-149) false (-149) m 0 m hm0 (by omega) (hsh0 _) hm0 rfl (by omega) hbits]
    simp only [hge, ↓reduceIte]; rw [u64_and_toNat, UInt64.toNat_add, hsgn, hm, Nat.mod_eq_of_lt (by cases ng <;> simp <;> omega)]
    exact hexp_band _ (by cases ng <;> simp <;> omega) (by cases ng <;> simp <;> omega)
  · simp only [he0, ↓reduceIte] at hm ⊢
    have hm0 : m ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hm] at this; change fr + 2 ^ 23 = 0 at this; omega
    have hlog : m.log2.toNat = 23 := by change m.toNat.log2 = 23; rw [hm, Nat.log2_eq_iff (by omega)]; omega
    let bits := ((exp - 1 : Nat).toUInt64 <<< (24 - 1 : Nat).toUInt64) + m
    have hbits : bits.toNat = exp * 2 ^ 23 + fr := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hm, show ((24 - 1 : Nat).toUInt64).toNat % 64 = 23 from rfl,
        show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)], Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hge : ¬ (bits ≥ 0x7F800000) := by rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits]; change ¬ 0x7F800000 ≤ exp * 2 ^ 23 + fr; omega
    rw [roundG_eval 24 (-149) 0x7F800000 0x80000000 ng m ((exp : Int) - 150) false ((exp : Int) - 150) m (exp - 1) bits hm0 (by rw [hlog]; omega) (hsh0 _) hm0 (by omega) (by omega) rfl]
    simp only [hge, ↓reduceIte]; rw [u64_and_toNat, UInt64.toNat_add, hsgn, hbits, Nat.mod_eq_of_lt (by cases ng <;> simp <;> omega)]
    exact hexp_band _ (by cases ng <;> simp <;> omega) (by cases ng <;> simp <;> omega)

private theorem roundE_bfloat_of_f32_norm {sg exp fr : Nat} {ng : Bool} {m : UInt64}
    (hsg : sg < 2) (hng : ng = decide (sg = 1)) (hexp1 : 1 ≤ exp) (hexp2 : exp ≤ 254) (hfr : fr < 2 ^ 23) (hm : m.toNat = fr + 2 ^ 23) :
    (Sem.Float.roundE .bfloat ng m ((exp : Int) - 150) false).toNat =
      sg * 2 ^ 15 + exp * 2 ^ 7 + fr / 2 ^ 16 + (if fr % 2 ^ 16 > 0x8000 ∨ (fr % 2 ^ 16 = 0x8000 ∧ (fr / 2 ^ 16) % 2 = 1) then 1 else 0) := by
  unfold Sem.Float.roundE Sem.Float.prec Sem.Float.emin Sem.Float.infBits Sem.Float.signBit; dsimp only
  have hm0 : m ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hm] at this; change fr + 2 ^ 23 = 0 at this; omega
  have hlog : m.log2.toNat = 23 := by change m.toNat.log2 = 23; rw [hm, Nat.log2_eq_iff (by omega)]; omega
  let hiFr := fr / 2 ^ 16; let lo := fr % 2 ^ 16
  let carry : Nat := if lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1) then 1 else 0
  have hcarry_le : carry ≤ 1 := by simp only [carry]; split <;> omega
  have hr0_toNat : (m >>> (16 : UInt64)).toNat = hiFr + 128 := by rw [UInt64.toNat_shiftRight, hm, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have hrest_toNat : (m &&& (((1 : UInt64) <<< 16) - 1)).toNat = lo := by rw [u64_and_toNat, hm, show (((1 : UInt64) <<< 16) - 1).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hr0_lsb : ((m >>> (16 : UInt64)) &&& 1 == 1) = decide (hiFr % 2 = 1) := by
    rw [u64_beq_eq_decide, u64_and_toNat, hr0_toNat, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (hiFr + 128) % 2 = hiFr % 2 by omega]
  let r := Sem.Float.roundSig m ((exp : Int) - 150) ((exp : Int) - 134) false
  have hr_toNat : r.toNat = hiFr + 128 + carry := by
    show (Sem.Float.roundSig m ((exp : Int) - 150) ((exp : Int) - 134) false).toNat = _; unfold Sem.Float.roundSig
    simp only [show ¬ ((exp : Int) - 134 ≤ (exp : Int) - 150) by omega, show (((exp : Int) - 134) - ((exp : Int) - 150)).toNat = 16 by omega, show ¬ (16 ≥ 64) by omega, ↓reduceIte]
    rw [show (16 : Nat).toUInt64 = (16 : UInt64) from rfl, show ((1 : UInt64) <<< ((16 : UInt64) - 1)) = (0x8000 : UInt64) from rfl,
      show ((m &&& (((1 : UInt64) <<< 16) - 1)) == 0x8000) = decide (lo = 0x8000) by rw [u64_beq_eq_decide, hrest_toNat]; rfl, Bool.false_or, hr0_lsb]
    have hgt_iff : ((0x8000 : UInt64) < (m &&& (((1 : UInt64) <<< 16) - 1))) ↔ lo > 0x8000 := by rw [UInt64.lt_iff_toNat_lt, hrest_toNat]; change 0x8000 < lo ↔ lo > 0x8000; omega
    have hup_iff : (decide ((0x8000 : UInt64) < (m &&& (((1 : UInt64) <<< 16) - 1))) || (decide (lo = 0x8000) && decide (hiFr % 2 = 1))) = true ↔ (lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1)) := by
      simp [Bool.or_eq_true, Bool.and_eq_true, hgt_iff]
    dsimp only [carry]; by_cases hup : lo > 0x8000 ∨ (lo = 0x8000 ∧ hiFr % 2 = 1)
    · simp only [hup_iff.mpr hup, hup, ↓reduceIte, UInt64.toNat_add, hr0_toNat, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [Bool.eq_false_iff.mpr (mt hup_iff.mp hup), hup, Bool.false_eq_true, ↓reduceIte, hr0_toNat, Nat.add_zero]
  have hr0 : r ≠ 0 := fun h => by have := congrArg UInt64.toNat h; rw [hr_toNat] at this; change hiFr + 128 + carry = 0 at this; omega
  let bits := ((exp - 1 : Nat).toUInt64 <<< (8 - 1 : Nat).toUInt64) + r
  have hbits : bits.toNat = exp * 2 ^ 7 + hiFr + carry := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hr_toNat, show ((8 - 1 : Nat).toUInt64).toNat % 64 = 7 from rfl,
      show (exp - 1 : Nat).toUInt64.toNat = exp - 1 by simp [Nat.mod_eq_of_lt (by omega : exp - 1 < 2 ^ 64)], Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsgn16 : (if ng then (0x8000 : UInt64) else 0).toNat = sg * 2 ^ 15 := by rw [hng]; by_cases hs : sg = 1 <;> simp [hs] <;> omega
  rw [roundG_eval 8 (-133) 0x7F80 0x8000 ng m ((exp : Int) - 150) false ((exp : Int) - 134) r (exp - 1) bits hm0 (by rw [hlog]; omega) rfl hr0 (by omega) (by omega) rfl, UInt64.toNat_add, hsgn16]
  change _ = sg * 2 ^ 15 + exp * 2 ^ 7 + hiFr + carry
  by_cases hge : bits ≥ 0x7F80
  · simp only [hge, ↓reduceIte]; rw [ge_iff_le, UInt64.le_iff_toNat_le, hbits] at hge
    rw [show (0x7F80 : UInt64).toNat = 0x7F80 from rfl, Nat.mod_eq_of_lt (by omega)]; change 0x7F80 ≤ exp * 2 ^ 7 + hiFr + carry at hge; omega
  · simp only [hge, ↓reduceIte, hbits]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem cvtR_f32_bf16_eq (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    Sem.Float.cvtR .float .bfloat Sem.Float.roundBf x =
      if Sem.Float.isNaN .float x then Sem.Float.qnan .bfloat
      else if (x &&& 0x7F800000) == 0 then Sem.Float.zeroOf .bfloat (Sem.Float.neg .float x)
      else ((x + (if x.toNat.testBit 16 then 0x8000 else 0x7FFF)) >>> 16) &&& 0xFFFF := by
  unfold Sem.Float.cvtR; by_cases hna : Sem.Float.isNaN .float x = true; simp [hna]
  simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte]
  let sg := x.toNat / 2 ^ 31; let exp := (x.toNat / 2 ^ 23) % 2 ^ 8; let fr := x.toNat % 2 ^ 23
  obtain ⟨hdecomp, hsg_lt, _, hfr_lt, _, _, _, habs_and, hneg, hexp_cond, _⟩ := ieee8_fields .float 23 31 (Or.inr ⟨rfl, rfl, rfl⟩) x hx
  by_cases hinf : Sem.Float.isInf .float x = true
  · simp only [hinf, ↓reduceIte]; unfold Sem.Float.isInf at hinf; rw [u64_beq_eq_decide, habs_and] at hinf
    have hmod : x.toNat % 2 ^ 31 = 0x7F800000 := by simpa [Sem.Float.infBits] using of_decide_eq_true hinf
    by_cases hs : sg = 1
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0xFF800000 : UInt64).toNat by change x.toNat = 0xFF800000; omega)]; decide
    · rw [u64_eq_of_toNat_eq (show x.toNat = (0x7F800000 : UInt64).toNat by change x.toNat = 0x7F800000; omega)]; decide
  · simp only [Bool.not_eq_true] at hinf; simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hexp_le, hmant_all, hexpo_all⟩ := ieee8_fin_mant_expo .float 23 31 (-149) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) x hx hna hinf
    change (x &&& 0x7F800000 == 0) = decide (exp = 0) at hexp_cond; rw [hexp_cond]
    by_cases he0 : exp = 0
    · dsimp only [exp] at he0 ⊢; simp only [he0, decide_true, ↓reduceIte] at hmant_all hexpo_all ⊢
      unfold Sem.Float.roundBf
      have hz0 : Sem.Float.roundE .float (Sem.Float.neg .float x) (Sem.Float.mant .float x) (-149) false &&& 0x7F800000 = 0 :=
        u64_eq_of_toNat_eq (by simpa using roundE_float_exp_field (ng := Sem.Float.neg .float x) (exp := 0) (fr := (Sem.Float.mant .float x).toNat) (by omega) (by rw [hmant_all]; exact hfr_lt) rfl)
      rw [hexpo_all, hz0]; simp
    · dsimp only [exp] at he0 ⊢; simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte] at hmant_all hexpo_all ⊢
      have hexpo_eq : Sem.Float.expo .float x = (exp : Int) - 150 := by omega
      have hne0 : (Sem.Float.roundE .float (Sem.Float.neg .float x) (Sem.Float.mant .float x) ((exp : Int) - 150) false &&& 0x7F800000 == 0) = false := by
        have h := roundE_float_exp_field (ng := Sem.Float.neg .float x) (exp := exp) (fr := fr) (m := Sem.Float.mant .float x) hexp_le hfr_lt (by dsimp only [exp, fr]; simp [he0, hmant_all])
        dsimp only [exp] at h; simp only [he0, ↓reduceIte] at h; rw [u64_beq_eq_decide, h]; simp; omega
      unfold Sem.Float.roundBf; rw [hexpo_eq, hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply u64_eq_of_toNat_eq; rw [roundE_bfloat_of_f32_norm hsg_lt hneg (Nat.pos_of_ne_zero he0) hexp_le hfr_lt hmant_all]
      have htb16 : x.toNat.testBit 16 = decide ((fr / 2 ^ 16) % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq, show x.toNat / 2 ^ 16 % 2 = (fr / 2 ^ 16) % 2 by omega]
      rw [u64_and_toNat, UInt64.toNat_shiftRight, UInt64.toNat_add, htb16, show (16 : UInt64).toNat % 64 = 16 from rfl,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
        show (if decide ((fr / 2 ^ 16) % 2 = 1) = true then (0x8000 : UInt64) else 0x7FFF).toNat = if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF by by_cases hodd : (fr / 2 ^ 16) % 2 = 1 <;> simp [hodd] <;> rfl]
      have hadd_lt : x.toNat + (if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF) < 2 ^ 64 := by split <;> omega
      have hdiv_lt : (x.toNat + (if (fr / 2 ^ 16) % 2 = 1 then 0x8000 else 0x7FFF)) / 2 ^ 16 < 2 ^ 16 := by split <;> omega
      rw [Nat.mod_eq_of_lt hadd_lt, Nat.mod_eq_of_lt hdiv_lt]
      dsimp only [sg, exp, fr] at hdecomp hsg_lt hfr_lt hexp_le ⊢
      by_cases hodd : (x.toNat % 2 ^ 23 / 2 ^ 16) % 2 = 1
      · simp only [hodd, ↓reduceIte, and_true]
        by_cases h1 : x.toNat % 2 ^ 23 % 2 ^ 16 > 0x8000
        · simp only [h1, true_or, ↓reduceIte]; omega
        · by_cases h2 : x.toNat % 2 ^ 23 % 2 ^ 16 = 0x8000 <;> simp only [h1, h2, or_true, or_false, ↓reduceIte] <;> omega
      · simp only [hodd, ↓reduceIte, and_false, or_false]
        by_cases h1 : x.toNat % 2 ^ 23 % 2 ^ 16 > 0x8000 <;> simp only [h1, ↓reduceIte] <;> omega

private theorem fptrunc_f32_bf16_eq (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    Sem.Float.fptrunc .float .bfloat ftz x = Sem.Float.cvtR .float .bfloat Sem.Float.roundBf x := by
  unfold Sem.Float.fptrunc Sem.Float.fcvt Sem.Float.rndFor
  simp only [beq_self_eq_true, Bool.and_true, show (FKind.bfloat == FKind.float) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases ftz; rfl
  simp only [↓reduceIte]; rw [cvtR_f32_bf16_eq _ (flush_lt_two_pow .float hx), cvtR_f32_bf16_eq x hx, flush_eq .float x hx]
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
      rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, u64_and_toNat, show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      change ¬ 0x7F800000 < x.toNat % 2 ^ 31; omega
    have hexp1 : ((x &&& 0x80000000) &&& 0x7F800000 == 0) = true := by
      rw [UInt64.and_assoc, show ((0x80000000 : UInt64) &&& 0x7F800000) = 0 by decide, UInt64.and_zero]; rfl
    have hneg_eq : Sem.Float.neg .float (x &&& 0x80000000) = Sem.Float.neg .float x := by
      unfold Sem.Float.neg Sem.Float.signBit; dsimp only; rw [UInt64.and_assoc, show ((0x80000000 : UInt64) &&& 0x80000000) = 0x80000000 by decide]
    simp only [hna1, hna2, Bool.false_eq_true, ↓reduceIte, hexp1, hneg_eq]
  · simp only [Bool.not_eq_true] at he0; simp only [he0, Bool.false_eq_true, ↓reduceIte]

theorem f32ToBf16_val {d d' : Dag} {ftz : Bool} {a r : Arg} (h : f32ToBf16 d ftz a = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 16).toNat = (Sem.Float.fptrunc .float .bfloat ftz (UInt64.ofNat (a.val V 32).toNat)).toNat % 2 ^ 16 := by
  unfold f32ToBf16 at h
  dstep d1 na     := isNaN d .float a by isNaN_val at h
  dstep d2 exp    := d1.bin .and 32 a (.imm 0x7F800000) by bin_val (by decide) at h
  dstep d3 exp0   := d2.cmp .eq 32 exp (.imm 0) by cmp_eq_val at h
  dstep d4 lsb1   := d3.extract 32 16 1 a by extract_val at h
  dstep d5 rb     := d4.ite 32 lsb1 (.imm 0x8000) (.imm 0x7FFF) by ite_toNat_val at h
  dstep d6 sum    := d5.bin .add 32 a rb by bin_val (by decide) at h
  dstep d7 rne16  := d6.extract 32 16 16 sum by extract_val at h
  dstep d8 sgn1   := d7.extract 32 31 1 a by extract_val at h
  dstep d9 sgn16  := d8.ite 16 sgn1 (.imm 0x8000) (.imm 0) by ite_toNat_val at h
  dstep d10 nonNa := d9.ite 16 exp0 sgn16 rne16 by ite_toNat_val at h
  obtain ⟨hs11, hv11⟩ := ite_toNat_val h
  refine ⟨hs11, fun V m0 mf hc hv10 hv9 hv8 hv7 hv6 hv5 hv4 hv3 hv2 hv1 => ?_⟩
  have ha_lt : (a.val V 32).toNat < 2 ^ 32 := BitVec.isLt _
  have hau := bv_ofNat_u64 (w := 32) (by decide) ha_lt
  dsimp only [FKind.bits] at hv1
  rw [fptrunc_f32_bf16_eq ftz _ (by rw [hau]; exact ha_lt), cvtR_f32_bf16_eq _ (by rw [hau]; exact ha_lt), hv11 V m0 mf hc, iff_ite_eq hv1]
  by_cases hna : Sem.Float.isNaN .float (UInt64.ofNat (a.val V 32).toNat) = true
  · simp [hna]
  · simp only [Bool.not_eq_true] at hna; simp only [hna, Bool.false_eq_true, ↓reduceIte, hv10]
    have hv2 := congrArg BitVec.toNat hv2
    simp only [Node.sem, Arg.val_imm, BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7F800000 : Nat) % 2 ^ 32 = 0x7F800000 by decide] at hv2
    rw [Arg.val_imm, BitVec.toNat_ofNat, Nat.zero_mod, hv2] at hv3
    have hexp_cond : ((UInt64.ofNat (a.val V 32).toNat &&& 0x7F800000 == 0) : Bool) = decide ((a.val V 32).toNat &&& 0x7F800000 = 0) := by
      rw [u64_beq_eq_decide, u64_and_toNat, hau]; rfl
    rw [hexp_cond, iff_ite_eq hv3]
    by_cases hz : (a.val V 32).toNat &&& 0x7F800000 = 0
    · simp only [hz, decide_true, ↓reduceIte, hv9]
      have hsgn_iff : holds V sgn1 ↔ Sem.Float.neg .float (UInt64.ofNat (a.val V 32).toNat) = true := by
        unfold holds; rw [hv8, BitVec.getLsbD_extractLsb']
        simp only [show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD, neg_iff_ge_signBit .float ha_lt, decide_eq_true_iff, Nat.testBit_eq_decide_div_mod_eq, show (Sem.Float.signBit .float).toNat = 2 ^ 31 by decide]; omega
      unfold Sem.Float.zeroOf Sem.Float.signBit; rw [iff_ite_eq hsgn_iff]; cases Sem.Float.neg .float (UInt64.ofNat (a.val V 32).toNat) <;> simp
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlsb_iff : holds V lsb1 ↔ (a.val V 32).toNat.testBit 16 = true := by
        unfold holds; rw [hv4, BitVec.getLsbD_extractLsb']; simp only [show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD]
      have hna_le : (a.val V 32).toNat % 2 ^ 31 ≤ 0x7F800000 := by
        unfold Sem.Float.isNaN Sem.Float.absMask Sem.Float.infBits at hna
        have : ¬ (0x7F800000 : UInt64) < (UInt64.ofNat (a.val V 32).toNat &&& 0x7FFFFFFF) := by simpa using hna
        rw [UInt64.lt_iff_toNat_lt, u64_and_toNat, hau, show (0x7FFFFFFF : UInt64).toNat = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
        change ¬ 0x7F800000 < (a.val V 32).toNat % 2 ^ 31 at this; omega
      have hrb_val : (rb.val V 32).toNat = if (a.val V 32).toNat.testBit 16 then 0x8000 else 0x7FFF := by
        rw [hv5, iff_ite_eq hlsb_iff]; cases (a.val V 32).toNat.testBit 16 <;> simp
      have hno_ovf : (a.val V 32).toNat + (if (a.val V 32).toNat.testBit 16 then 0x8000 else 0x7FFF) < 2 ^ 32 := by
        by_cases hinf : (a.val V 32).toNat % 2 ^ 31 = 0x7F800000
        · rw [show (a.val V 32).toNat.testBit 16 = false by rw [Nat.testBit_eq_decide_div_mod_eq, show (a.val V 32).toNat / 2 ^ 16 % 2 = 0 by omega]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · split <;> omega
      have hv6 := congrArg BitVec.toNat hv6; simp only [Node.sem, BitVec.toNat_add] at hv6
      rw [congrArg BitVec.toNat hv7, BitVec.extractLsb'_toNat, hv6, hrb_val, Nat.mod_eq_of_lt hno_ovf, Nat.shiftRight_eq_div_pow, hau,
        u64_and_toNat, UInt64.toNat_shiftRight, UInt64.toNat_add, hau, show (16 : UInt64).toNat % 64 = 16 by decide,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
        show (if (a.val V 32).toNat.testBit 16 = true then (0x8000 : UInt64) else 0x7FFF).toNat = if (a.val V 32).toNat.testBit 16 = true then 0x8000 else 0x7FFF by cases (a.val V 32).toNat.testBit 16 <;> rfl,
        Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_mod]

private theorem bf16ToF32_fz32_val {d d' : Dag} {ftz : Bool} {a r : Arg}
    (h : (let (d1, r1) := bf16ToF32 d ftz a; fz32 d1 .float ftz r1) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V 32).toNat = (Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)).toNat % 2 ^ 32 := by
  dstep d1 r1 := bf16ToF32 d ftz a by bf16ToF32_val at h
  obtain ⟨hs2, hv2⟩ := fz32_val h
  refine ⟨hs2, fun V m0 mf hc hv1 => ?_⟩
  have ha16 : (UInt64.ofNat (a.val V 16).toNat).toNat < 2 ^ 16 := by
    rw [bv_ofNat_u64 (w := 16) (by decide) (a.val V 16).isLt]; exact (a.val V 16).isLt
  have hfp_lt := fpext_bf16_f32_lt ha16 ftz
  rw [Nat.mod_eq_of_lt hfp_lt] at hv1
  have heq : Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat) =
      Sem.Float.fz32 .float ftz (Sem.Float.fpext .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat)) := by
    unfold Sem.Float.fptrunc Sem.Float.fpext Sem.Float.fcvt Sem.Float.fz32; simp
  have hv2' := hv2 V m0 mf hc; dsimp only [FKind.bits] at hv2'
  rw [hv2', hv1, UInt64.ofNat_toNat, heq]
  exact (Nat.mod_eq_of_lt (by simpa [FKind.bits, UInt64.ofNat_toNat] using fz32_lt_two_pow .float ftz hfp_lt)).symm

private theorem opq_cvt_dispatch_val {d d' : Dag} {k ko : FKind} {ftz : Bool} {a b c r : Arg} {o : Opq}
    (hwidth : o.width = ko.bits)
    (heval_bf : k = .bfloat → ko = .float → ∀ V, o.evalA V a b c = Sem.Float.fptrunc .bfloat .float ftz (UInt64.ofNat (a.val V 16).toNat))
    (heval_fb : k = .float → ko = .bfloat → ∀ V, o.evalA V a b c = Sem.Float.fptrunc .float .bfloat ftz (UInt64.ofNat (a.val V 32).toNat))
    (h : (if k == .bfloat && ko == .float then let (d1, r1) := bf16ToF32 d ftz a; fz32 d1 .float ftz r1
          else if k == .float && ko == .bfloat then f32ToBf16 d ftz a else d.opaque o a b c) = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  split at h
  · rename_i hbf; obtain ⟨rfl, rfl⟩ : k = .bfloat ∧ ko = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hbf
    obtain ⟨hs, hv⟩ := bf16ToF32_fz32_val h; exact ⟨hs, fun V m0 mf hc => by rw [hwidth, heval_bf rfl rfl]; exact hv V m0 mf hc⟩
  · split at h
    · rename_i _ hfb; obtain ⟨rfl, rfl⟩ : k = .float ∧ ko = .bfloat := by simpa [Bool.and_eq_true, beq_iff_eq] using hfb
      obtain ⟨hs, hv⟩ := f32ToBf16_val h; exact ⟨hs, fun V m0 mf hc => by rw [hwidth, heval_fb rfl rfl]; exact hv V m0 mf hc⟩
    · exact Prove.opaque_val h

/-! ## Unified dispatcher soundness -/

/-- Bit-for-bit soundness of `FloatBV.opq` (identical contract to `DagSem.opaque_val`). -/
theorem opq_val {d d' : Dag} {o : Opq} {a b c r : Arg} (h : opq d o a b c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (r.val V o.width).toNat = (o.evalA V a b c).toNat % 2 ^ o.width := by
  cases o with
  | fneg _ => exact fneg_val h
  | fabs _ => exact fabs_val h
  | fflush _ => exact fflush_val h
  | fcmp _ _ _ => exact fcmp_val h
  | fminmax _ _ _ => exact fminmax_val h
  | fsat _ _ => exact fsat_val h
  | fclamp _ _ => exact fclamp_val h
  | fmax3 _ _ _ => exact fmax3_val h
  | fmedian3 _ _ => exact fmedian3_val h
  | fpick _ _ _ => exact fpick_val h
  | fstep _ _ => exact fstep_val h
  | fpext k ko _ =>
    dsimp only [opq] at h; split at h
    · rename_i hbf; obtain ⟨rfl, rfl⟩ : k = .bfloat ∧ ko = .float := by simpa [Bool.and_eq_true, beq_iff_eq] using hbf
      simpa only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, FKind.bits] using bf16ToF32_val h
    · exact Prove.opaque_val h
  | fconvert _ _ _ =>
    exact opq_cvt_dispatch_val rfl (fun hk hko _ => by subst hk hko; rfl) (fun hk hko _ => by subst hk hko; rfl) h
  | fptrunc _ _ _ =>
    exact opq_cvt_dispatch_val rfl (fun hk hko _ => by subst hk hko; rfl) (fun hk hko _ => by subst hk hko; rfl) h
  | mmaCvtF32 k =>
    dsimp only [opq] at h; split at h
    · rename_i hbf; obtain rfl : k = .bfloat := by simpa [beq_iff_eq] using hbf
      obtain ⟨hs, hv⟩ := bf16ToF32_val (ftz := false) h
      exact ⟨hs, fun V m0 mf hc => by simpa only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, FKind.bits, fpext_bf16_f32_eq] using hv V m0 mf hc⟩
    · exact Prove.opaque_val h
  | mmaCvtBf =>
    dsimp only [opq] at h; obtain ⟨hs, hv⟩ := f32ToBf16_val (ftz := false) h
    exact ⟨hs, fun V m0 mf hc => by have hv' := hv V m0 mf hc; rwa [fptrunc_f32_bf16_eq false _ (by rw [bv_ofNat_u64 (w := 32) (by decide) (a.val V 32).isLt]; exact (a.val V 32).isLt)] at hv'⟩
  | _ => exact Prove.opaque_val h

end AIRLean.Prove.FloatBV
