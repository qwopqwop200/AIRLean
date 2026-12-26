import AIRLean.Sem.IntDefs
import AIRLean.Sem.ProofUtil

/-!
# Integer semantics: the executable

The integer operations of `AIRLean.Sem.IntSpec` on `UInt64`: a value of width `w` (`1 ≤ w ≤ 64`)
is held in the low `w` bits of a `UInt64`, the other bits zero (`Val.int w bits`). Each operation
returns `R Val`: a value, poison, or a `Fault` for immediate undefined behaviour.

`Rel w x X` says that `x` holds `X : BitVec w`. Every helper has a `rel_*` lemma, and every
operation a theorem `<op>_eq`: on the encoding `u64 X` of any `X Y : BitVec w` it returns the
specification's result, for every width `1 ≤ w ≤ 64`.
-/

namespace AIRLean.Sem.Int
open IntSpec AIRLean.Sem.ProofUtil
open PoisonOr (poison value)

/-! ## Encoding -/

/-- `x` holds the bit vector `X`. -/
def Rel (w : Nat) (x : UInt64) (X : BitVec w) : Prop := x.toNat = X.toNat

/-- The executable value of a specification result. -/
def ofW (w : Nat) : IntW w → Val
  | poison => .poison (.int w)
  | value v => .int w (u64 v)

section Lemmas
variable {w : Nat} {x y r : UInt64} {X Y : BitVec w}

private theorem toNat_u64_of_lt {n : Nat} (hn : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem toNat_one_shl {n : Nat} (hn : n < 64) : ((1 : UInt64) <<< n.toUInt64).toNat = 2 ^ n := by
  simpa using u64_shl_toNat 1 n hn (by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hn)

theorem two_pow_le64 (hw : w ≤ 64) : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw

theorem toNat_mask (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  unfold mask; split
  · have : w = 64 := by omega
    subst this; rfl
  · have hs := toNat_one_shl (n := w) (by omega)
    rw [u64_sub_toNat (by rw [hs]; exact Nat.one_le_two_pow), hs]; rfl

theorem toNat_and_mask (hw : w ≤ 64) (r : UInt64) :
    (r &&& mask w).toNat = r.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, toNat_mask hw, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_top (h0 : 0 < w) (hw : w ≤ 64) : (top w).toNat = 2 ^ (w - 1) :=
  toNat_one_shl (by omega)

theorem Rel.lt (h : Rel w x X) : x.toNat < 2 ^ w := h ▸ X.isLt

theorem rel_u64 (hw : w ≤ 64) (X : BitVec w) : Rel w (u64 X) X := by
  unfold Rel u64
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le X.isLt (two_pow_le64 hw))]

theorem Rel.eq_u64 (h : Rel w r X) : r = u64 X := by
  apply UInt64.toNat_inj.mp
  unfold u64
  rw [UInt64.toNat_ofNat', ← h, Nat.mod_eq_of_lt r.toNat_lt]

theorem Rel.ofW (h : Rel w r X) : Val.int w r = ofW w (value X) := by
  simp [Int.ofW, h.eq_u64]

theorem Rel.beq (hx : Rel w x X) (hy : Rel w y Y) : (x == y) = (X == Y) := by
  unfold Rel at hx hy
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, hx, hy, BitVec.toNat_eq]

theorem Rel.bne (hx : Rel w x X) (hy : Rel w y Y) : (x != y) = (X != Y) := by
  unfold _root_.bne; rw [hx.beq hy]

theorem Rel.eq_iff (hx : Rel w x X) (hy : Rel w y Y) : x = y ↔ X = Y := by
  unfold Rel at hx hy
  rw [← UInt64.toNat_inj, hx, hy, BitVec.toNat_eq]

theorem rel_zero : Rel w 0 0#w := by simp [Rel]

theorem rel_top (h0 : 0 < w) (hw : w ≤ 64) : Rel w (top w) (BitVec.intMin w) := by
  rw [Rel, toNat_top h0 hw, BitVec.toNat_intMin_of_pos h0]

theorem rel_mask (hw : w ≤ 64) : Rel w (mask w) (BitVec.allOnes w) := by
  rw [Rel, toNat_mask hw, BitVec.toNat_allOnes]

theorem width_le (hw : w ≤ 64) (hy : Rel w y Y) : w.toUInt64 ≤ y ↔ w ≤ Y.toNat := by
  unfold Rel at hy
  rw [UInt64.le_iff_toNat_le, hy]; simp; omega

theorem Rel.ult (hx : Rel w x X) (hy : Rel w y Y) : decide (x < y) = X.ult Y := by
  unfold Rel at hx hy
  simp only [BitVec.ult_eq_decide, UInt64.lt_iff_toNat_lt, hx, hy]

theorem Rel.ule (hx : Rel w x X) (hy : Rel w y Y) : decide (x ≤ y) = X.ule Y := by
  unfold Rel at hx hy
  simp only [BitVec.ule_eq_decide, UInt64.le_iff_toNat_le, hx, hy]

theorem Rel.msb (h0 : 0 < w) (hw : w ≤ 64) (h : Rel w x X) : msb w x = X.msb := by
  unfold Int.msb; unfold Rel at h
  simp only [BitVec.msb_eq_decide, UInt64.le_iff_toNat_le, toNat_top h0 hw, h]

theorem rel_add (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) : Rel w (addE w x y) (X + Y) := by
  unfold Rel at *
  rw [addE, toNat_and_mask hw, UInt64.toNat_add, BitVec.toNat_add, hx, hy,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

theorem rel_mul (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) : Rel w (mulE w x y) (X * Y) := by
  unfold Rel at *
  rw [mulE, toNat_and_mask hw, UInt64.toNat_mul, BitVec.toNat_mul, hx, hy,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

/-- `(2^64 - b + a) mod 2^w = (2^w - b + a) mod 2^w` for `b ≤ 2^w`. -/
theorem sub_mod64 (hw : w ≤ 64) (a b : Nat) (hb : b ≤ 2 ^ w) :
    (2 ^ 64 - b + a) % 2 ^ w = (2 ^ w - b + a) % 2 ^ w := by
  have hk : 2 ^ 64 = 2 ^ w * 2 ^ (64 - w) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : 1 ≤ 2 ^ (64 - w) := Nat.one_le_two_pow
  have e : 2 ^ w * 2 ^ (64 - w) = 2 ^ w + 2 ^ w * (2 ^ (64 - w) - 1) := by
    rw [Nat.mul_sub_one]; have := Nat.le_mul_of_pos_right (2 ^ w) h1; omega
  rw [hk, e]
  have : 2 ^ w + 2 ^ w * (2 ^ (64 - w) - 1) - b + a = (2 ^ w - b + a) + 2 ^ w * (2 ^ (64 - w) - 1) := by
    omega
  rw [this, Nat.add_mul_mod_self_left]

theorem rel_sub (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) : Rel w (subE w x y) (X - Y) := by
  unfold Rel at *
  rw [subE, toNat_and_mask hw, UInt64.toNat_sub, BitVec.toNat_sub, hx, hy,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), sub_mod64 hw _ _ (Nat.le_of_lt Y.isLt)]

theorem rel_neg (hw : w ≤ 64) (hx : Rel w x X) : Rel w (negE w x) (-X) := by
  have h := rel_sub hw (show Rel w 0 0#w by simp [Rel]) hx
  rwa [BitVec.zero_sub] at h

theorem rel_not (hw : w ≤ 64) (hx : Rel w x X) : Rel w (notE w x) (~~~X) := by
  have hl := hx.lt; unfold Rel at *
  rw [notE, u64_sub_toNat (by rw [toNat_mask hw]; omega), toNat_mask hw, BitVec.toNat_not, hx]

theorem rel_and (hx : Rel w x X) (hy : Rel w y Y) : Rel w (x &&& y) (X &&& Y) := by
  unfold Rel at *; rw [UInt64.toNat_and, BitVec.toNat_and, hx, hy]
theorem rel_or (hx : Rel w x X) (hy : Rel w y Y) : Rel w (x ||| y) (X ||| Y) := by
  unfold Rel at *; rw [UInt64.toNat_or, BitVec.toNat_or, hx, hy]
theorem rel_xor (hx : Rel w x X) (hy : Rel w y Y) : Rel w (x ^^^ y) (X ^^^ Y) := by
  unfold Rel at *; rw [UInt64.toNat_xor, BitVec.toNat_xor, hx, hy]
theorem rel_udiv (hx : Rel w x X) (hy : Rel w y Y) : Rel w (x / y) (X / Y) := by
  unfold Rel at *; rw [UInt64.toNat_div, BitVec.toNat_udiv, hx, hy]
theorem rel_umod (hx : Rel w x X) (hy : Rel w y Y) : Rel w (x % y) (X % Y) := by
  unfold Rel at *; rw [UInt64.toNat_mod, BitVec.toNat_umod, hx, hy]

theorem rel_shl (hw : w ≤ 64) (hx : Rel w x X) (hs : y.toNat < 64) :
    Rel w (shlE w x y) (X <<< y.toNat) := by
  unfold Rel at *
  rw [shlE, toNat_and_mask hw, UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft, hx,
    Nat.mod_eq_of_lt hs, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

theorem rel_lshr (hx : Rel w x X) (hs : y.toNat < 64) : Rel w (x >>> y) (X >>> y.toNat) := by
  unfold Rel at *
  rw [UInt64.toNat_shiftRight, BitVec.toNat_ushiftRight, hx, Nat.mod_eq_of_lt hs]

theorem rel_ashr (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hs : y.toNat < 64) :
    Rel w (ashrE w x y) (X.sshiftRight y.toNat) := by
  unfold ashrE
  rw [hx.msb h0 hw]
  cases hm : X.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm]; exact rel_lshr hx hs
  · rw [BitVec.sshiftRight_eq_of_msb_true hm]
    exact rel_not hw (rel_lshr (rel_not hw hx) hs)

theorem rel_abs (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) : Rel w (absE w x) X.abs := by
  unfold absE BitVec.abs
  rw [hx.msb h0 hw]
  cases X.msb
  · exact hx
  · exact rel_neg hw hx

theorem rel_sdiv (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (sdivE w x y) (X.sdiv Y) := by
  unfold sdivE
  rw [hx.msb h0 hw, hy.msb h0 hw, BitVec.sdiv_eq]
  cases X.msb <;> cases Y.msb <;> simp only [BitVec.udiv_eq]
  · exact rel_udiv hx hy
  · exact rel_neg hw (rel_udiv hx (rel_neg hw hy))
  · exact rel_neg hw (rel_udiv (rel_neg hw hx) hy)
  · exact rel_udiv (rel_neg hw hx) (rel_neg hw hy)

theorem rel_srem (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (sremE w x y) (X.srem Y) := by
  unfold sremE
  rw [hx.msb h0 hw, hy.msb h0 hw, BitVec.srem_eq]
  cases X.msb <;> cases Y.msb <;> simp only
  · exact rel_umod hx hy
  · exact rel_umod hx (rel_neg hw hy)
  · exact rel_neg hw (rel_umod (rel_neg hw hx) hy)
  · exact rel_neg hw (rel_umod (rel_neg hw hx) (rel_neg hw hy))

theorem mulGt_eq (x y l : UInt64) : mulGt x y l = decide (x.toNat * y.toNat > l.toNat) := by
  unfold mulGt
  by_cases hx : x = 0
  · subst hx; simp
  have hx' : 0 < x.toNat := Nat.pos_of_ne_zero (by simpa [← UInt64.toNat_inj] using hx)
  have hl := l.toNat_lt
  rw [show (x != 0) = true by simpa using hx, Bool.true_and]
  by_cases hp : x.toNat * y.toNat < 2 ^ 64
  · have hm : (x * y).toNat = x.toNat * y.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hp]
    have hd : (x * y) / x = y := UInt64.toNat_inj.mp (by rw [UInt64.toNat_div, hm, Nat.mul_div_cancel_left _ hx'])
    simp [hd, UInt64.lt_iff_toNat_lt, hm]
  · have hd : (x * y) / x ≠ y := fun h => by
      have h2 := congrArg UInt64.toNat h; rw [UInt64.toNat_div, UInt64.toNat_mul] at h2
      have h3 := Nat.div_mul_le_self (x.toNat * y.toNat % 2 ^ 64) x.toNat; rw [h2, Nat.mul_comm] at h3
      have := Nat.mod_lt (x.toNat * y.toNat) (show 2 ^ 64 > 0 by decide); omega
    rw [show ((x * y) / x != y) = true by simpa using hd, Bool.true_or, eq_comm, decide_eq_true_iff]; omega

theorem uadd_ovf (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    decide (addE w x y < x) = X.uaddOverflow Y := by
  have hr := rel_add hw hx hy
  have := X.isLt; have := Y.isLt
  unfold Rel at *
  simp only [BitVec.uaddOverflow, UInt64.lt_iff_toNat_lt, hr, hx, BitVec.toNat_add]
  by_cases h : X.toNat + Y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; simp; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp; omega

/-- `X.toInt` from the sign and the magnitude `X.abs.toNat`. -/
theorem toInt_eq_abs (h0 : 0 < w) (X : BitVec w) :
    X.toInt = if X.msb then -(X.abs.toNat : Int) else (X.abs.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.abs_eq]
  cases hm : X.msb
  · have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm; simp [this]
  · have h1 := BitVec.msb_eq_true_iff_two_mul_ge.mp hm
    have h2 : ¬ 2 * X.toNat < 2 ^ w := by omega
    have hp : 0 < X.toNat := by
      have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have := Nat.one_le_two_pow (n := w - 1); omega
    simp only [h2, ite_false, ite_true, BitVec.toNat_neg]
    rw [Nat.mod_eq_of_lt (by omega)]
    have := X.isLt
    omega

theorem smul_ovf (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    (if msb w x == msb w y then mulGt (absE w x) (absE w y) (top w - 1)
     else mulGt (absE w x) (absE w y) (top w)) = X.smulOverflow Y := by
  have ha := rel_abs h0 hw hx; have hb := rel_abs h0 hw hy
  unfold Rel at ha hb
  have ht := toNat_top h0 hw
  have ht1 : (top w - 1).toNat = 2 ^ (w - 1) - 1 := by
    rw [UInt64.toNat_sub_of_le, ht]; · rfl
    rw [UInt64.le_iff_toNat_le, ht]; exact Nat.one_le_two_pow
  rw [hx.msb h0 hw, hy.msb h0 hw, mulGt_eq, mulGt_eq, ht, ht1, ha, hb, BitVec.smulOverflow]
  have hX := toInt_eq_abs h0 X; have hY := toInt_eq_abs h0 Y
  have hpos := Nat.one_le_two_pow (n := w - 1)
  have hcast : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  rw [hcast]
  generalize X.abs.toNat = a at *
  generalize Y.abs.toNat = b at *
  generalize 2 ^ (w - 1) = t at *
  cases hmx : X.msb <;> cases hmy : Y.msb <;>
    simp only [hmx, hmy, Bool.false_eq_true, ite_true, ite_false] at hX hY <;> rw [hX, hY] <;>
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.natCast_mul, beq_self_eq_true,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true]  <;>
    rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, decide_eq_true_eq] <;> omega

private theorem saddOvf_eq (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    saddOvf w x y (addE w x y) = X.saddOverflow Y := by
  simp only [saddOvf, hx.msb h0 hw, hy.msb h0 hw, (rel_add hw hx hy).msb h0 hw, BitVec.saddOverflow_eq]

private theorem ssubOvf_eq (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    ssubOvf w x y (subE w x y) = X.ssubOverflow Y := by
  simp only [ssubOvf, hx.msb h0 hw, hy.msb h0 hw, (rel_sub hw hx hy).msb h0 hw, BitVec.ssubOverflow_eq]

private theorem usubOvf_eq (hx : Rel w x X) (hy : Rel w y Y) :
    decide (x < y) = X.usubOverflow Y := by
  rw [hx.ult hy, BitVec.usubOverflow_eq, BitVec.ult_eq_decide_lt]

private theorem umulOvf_eq (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    mulGt x y (mask w) = X.umulOverflow Y := by
  unfold Rel at hx hy
  rw [mulGt_eq, toNat_mask hw, hx, hy, BitVec.umulOverflow]
  have := Nat.one_le_two_pow (n := w); simp only [decide_eq_decide]; omega

end Lemmas

/-! ## Binary operation proofs -/

section Proofs
variable {w : Nat}

private theorem pois_ite_eq {w : Nat} (c : Bool) {r : UInt64} {R : BitVec w} (hr : Rel w r R) :
    (if c then pois w else ok w r) = .ok (ofW w (if c then poison else value R)) := by
  cases c <;> simp [pois, ok, ofW, hr.eq_u64]

private theorem arith_eq_of {w : Nat} (f : IntFlags) {so SO uo UO : Bool}
    {r : UInt64} {R : BitVec w} (hs : so = SO) (hu : uo = UO) (hr : Rel w r R) :
    (if f.nsw && so || f.nuw && uo then pois w else ok w r) =
      .ok (ofW w (if f.nsw && SO || f.nuw && UO then poison else value R)) := by
  rw [hs, hu]; exact pois_ite_eq _ hr

theorem add_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    add f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.add f X Y)) :=
  arith_eq_of f (saddOvf_eq h0 hw (rel_u64 hw X) (rel_u64 hw Y))
    (uadd_ovf hw (rel_u64 hw X) (rel_u64 hw Y)) (rel_add hw (rel_u64 hw X) (rel_u64 hw Y))
theorem sub_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    sub f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.sub f X Y)) :=
  arith_eq_of f (ssubOvf_eq h0 hw (rel_u64 hw X) (rel_u64 hw Y))
    (usubOvf_eq (rel_u64 hw X) (rel_u64 hw Y)) (rel_sub hw (rel_u64 hw X) (rel_u64 hw Y))
theorem mul_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    mul f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.mul f X Y)) :=
  arith_eq_of f (smul_ovf h0 hw (rel_u64 hw X) (rel_u64 hw Y))
    (umulOvf_eq hw (rel_u64 hw X) (rel_u64 hw Y)) (rel_mul hw (rel_u64 hw X) (rel_u64 hw Y))

private theorem bitop_eq_of {w : Nat} {r : UInt64} {R : BitVec w} (hr : Rel w r R) :
    ok w r = .ok (ofW w (value R)) := by simp [ok, ofW, hr.eq_u64]

theorem and_eq (hw : w ≤ 64) (X Y : BitVec w) :
    and w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.and X Y)) :=
  bitop_eq_of (rel_and (rel_u64 hw X) (rel_u64 hw Y))
theorem or_eq (hw : w ≤ 64) (X Y : BitVec w) :
    or w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.or X Y)) :=
  bitop_eq_of (rel_or (rel_u64 hw X) (rel_u64 hw Y))
theorem xor_eq (hw : w ≤ 64) (X Y : BitVec w) :
    xor w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.xor X Y)) :=
  bitop_eq_of (rel_xor (rel_u64 hw X) (rel_u64 hw Y))

private theorem shift_eq_of {w : Nat} (hw : w ≤ 64) (Y : BitVec w)
    {c C : Bool} {r : UInt64} {R : BitVec w}
    (h : ¬ w ≤ Y.toNat → (u64 Y).toNat < 64 → c = C ∧ Rel w r R) :
    (if w.toUInt64 ≤ u64 Y then pois w else if c then pois w else ok w r) =
      .ok (ofW w (if w ≤ Y.toNat then poison else if C then poison else value R)) := by
  have hy := rel_u64 hw Y
  by_cases hs : w ≤ Y.toNat
  · simp [(width_le hw hy).mpr hs, hs, pois, ofW]
  · obtain ⟨hc, hr⟩ := h hs (by rw [hy]; omega)
    rw [ite_eq_right (fun e => hs ((width_le hw hy).mp e)), ite_eq_right hs, hc]
    exact pois_ite_eq C hr

theorem shl_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    shl f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.shl f X Y)) :=
  shift_eq_of hw Y fun _ hs64 => by
    have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_shl hw hx hs64
    have h1 := rel_ashr h0 hw hr hs64; have h2 := rel_lshr hr hs64; rw [hy] at hr h1 h2
    exact ⟨by simp [h1.bne hx, h2.bne hx, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq'], hr⟩

theorem lshr_eq (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    lshr f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.lshr f X Y)) :=
  shift_eq_of hw Y fun _ hs64 => by
    have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_lshr hx hs64
    have h1 := rel_shl hw hr hs64; rw [hy] at hr h1
    exact ⟨by simp [h1.bne hx, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq'], hr⟩

theorem ashr_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    ashr f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.ashr f X Y)) :=
  shift_eq_of hw Y fun _ hs64 => by
    have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_ashr h0 hw hx hs64
    have h1 := rel_shl hw (rel_lshr hx hs64) hs64; rw [hy] at hr h1
    exact ⟨by simp [h1.bne hx, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq'], hr⟩

theorem map_pure (v : IntW w) : (pure v : Except Fault (IntW w)).map (ofW w) = .ok (ofW w v) :=
  rfl

private theorem div_eq_of {w : Nat} (hw : w ≤ 64) (Y : BitVec w)
    {ovf Ovf : Prop} [Decidable ovf] [Decidable Ovf] (hovf : ovf ↔ Ovf)
    {body : R Val} {spec : IntW w}
    (hb : Y ≠ 0 → ¬ Ovf → body = .ok (ofW w spec)) :
    (if u64 Y = 0 then .error .divByZero else if ovf then .error .divOverflow else body) =
      ((if Y = 0 then throw Fault.divByZero else if Ovf then throw Fault.divOverflow else pure spec :
        Except Fault (IntW w))).map (ofW w) := by
  have hy := rel_u64 hw Y
  by_cases h0 : Y = 0
  · rw [ite_eq_left ((hy.eq_iff rel_zero).mpr h0), ite_eq_left h0]; rfl
  · rw [ite_eq_right (fun e => h0 ((hy.eq_iff rel_zero).mp e)), ite_eq_right h0]
    by_cases h2 : Ovf
    · rw [ite_eq_left (hovf.mpr h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun e => h2 (hovf.mp e)), ite_eq_right h2, map_pure]; exact hb h0 h2

private theorem udiv_eq_of {w : Nat} (hw : w ≤ 64) (Y : BitVec w) {body : R Val} {spec : IntW w}
    (hb : Y ≠ 0 → body = .ok (ofW w spec)) :
    (if u64 Y = 0 then .error .divByZero else body) =
      ((if Y = 0 then throw Fault.divByZero else pure spec : Except Fault (IntW w))).map (ofW w) := by
  simpa using div_eq_of hw Y (ovf := False) (Ovf := False) Iff.rfl (body := body) (spec := spec) (fun h _ => hb h)

theorem udiv_eq (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    udiv f w (u64 X) (u64 Y) = (IntSpec.udiv f X Y).map (ofW w) :=
  let hx := rel_u64 hw X; let hy := rel_u64 hw Y
  udiv_eq_of hw Y fun _ => by rw [(rel_umod hx hy).bne rel_zero]; exact pois_ite_eq _ (rel_udiv hx hy)

theorem urem_eq (hw : w ≤ 64) (X Y : BitVec w) :
    urem w (u64 X) (u64 Y) = (IntSpec.urem X Y).map (ofW w) :=
  udiv_eq_of hw Y fun _ => bitop_eq_of (rel_umod (rel_u64 hw X) (rel_u64 hw Y))

private theorem sdiv_ovf_iff {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    (u64 X = top w ∧ u64 Y = mask w) ↔ (X = BitVec.intMin w ∧ Y = BitVec.allOnes w) := by
  rw [(rel_u64 hw X).eq_iff (rel_top h0 hw), (rel_u64 hw Y).eq_iff (rel_mask hw)]

theorem sdiv_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    sdiv f w (u64 X) (u64 Y) = (IntSpec.sdiv f X Y).map (ofW w) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  exact div_eq_of hw Y (sdiv_ovf_iff h0 hw X Y) fun _ _ => by
    rw [(rel_srem h0 hw hx hy).bne rel_zero]; exact pois_ite_eq _ (rel_sdiv h0 hw hx hy)

theorem srem_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    srem w (u64 X) (u64 Y) = (IntSpec.srem X Y).map (ofW w) :=
  div_eq_of hw Y (sdiv_ovf_iff h0 hw X Y) fun _ _ =>
    bitop_eq_of (rel_srem h0 hw (rel_u64 hw X) (rel_u64 hw Y))

end Proofs

/-! ## Comparison and cast proofs -/

section Proofs
variable {w v : Nat} {x y : UInt64} {X Y : BitVec w}

theorem Rel.slt (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    slt w x y = X.slt Y := by
  rw [Int.slt, hx.msb h0 hw, hy.msb h0 hw, hx.ult hy, BitVec.slt_eq_ult]

theorem icmp_eq (h0 : 0 < w) (hw : w ≤ 64) (p : IR.ICmp) (X Y : BitVec w) :
    icmp p w (u64 X) (u64 Y) = IntSpec.icmp p X Y := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  cases p <;> simp only [icmp, IntSpec.icmp, hx.beq hy, hx.bne hy, hx.ult hy, hy.ult hx,
    hx.ule hy, hy.ule hx, hx.slt h0 hw hy, hy.slt h0 hw hx, BitVec.sle_eq_not_slt]

theorem rel_trunc (hv : v ≤ 64) (hx : Rel w x X) : Rel v (trunc v x) (X.setWidth v) := by
  unfold Rel at *; rw [trunc, toNat_and_mask hv, BitVec.toNat_setWidth, hx]

theorem rel_zext (hwv : w ≤ v) (hx : Rel w x X) : Rel v x (X.setWidth v) := by
  have := hx.lt
  unfold Rel at *
  rw [BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le X.isLt (Nat.pow_le_pow_right (by decide) hwv)

theorem rel_sext (h0 : 0 < w) (hwv : w ≤ v) (hv : v ≤ 64) (hx : Rel w x X) :
    Rel v (sext w v x) (X.signExtend v) := by
  unfold sext
  rw [hx.msb h0 (Nat.le_trans hwv hv)]
  cases hm : X.msb <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]; exact rel_zext hwv hx
  · rw [BitVec.signExtend_eq_not_setWidth_not_of_msb_true hm]
    have h1 : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
    have h2 := two_pow_le64 hv
    have h3 := X.isLt
    have h4 := Nat.one_le_two_pow (n := w)
    have hle : mask w ≤ mask v := by
      rw [UInt64.le_iff_toNat_le, toNat_mask hv, toNat_mask (Nat.le_trans hwv hv)]; omega
    unfold Rel at *
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hle, toNat_mask hv,
      toNat_mask (Nat.le_trans hwv hv), BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_not,
      hx, Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 - X.toNat < 2 ^ v),
      Nat.mod_eq_of_lt (by omega)]
    omega

end Proofs

/-! ## Proofs for the intrinsics -/

/-- The executable result of a `with.overflow` specification. -/
def ofPair (w : Nat) : BitVec w × Bool → Val
  | (r, o) => pair w (u64 r) o

section Proofs
variable {w v n : Nat} {x y z a b : UInt64} {X Y Z A B : BitVec w}

theorem rel_ite {c d : Prop} [Decidable c] [Decidable d] (hcd : c ↔ d) (h1 : Rel w a A)
    (h2 : Rel w b B) : Rel w (if c then a else b) (if d then A else B) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hcd.mp h)]; exact h1
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hcd.mpr e))]; exact h2

theorem rel_ite' {c d : Prop} [Decidable c] [Decidable d] (hcd : c ↔ d) (h1 : c → Rel w a A)
    (h2 : ¬c → Rel w b B) : Rel w (if c then a else b) (if d then A else B) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hcd.mp h)]; exact h1 h
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hcd.mpr e))]; exact h2 h

theorem rel_umax (hx : Rel w x X) (hy : Rel w y Y) : Rel w (umax x y) (IntSpec.umax X Y) :=
  rel_ite (by rw [← hy.ule hx, decide_eq_true_iff]) hx hy
theorem rel_umin (hx : Rel w x X) (hy : Rel w y Y) : Rel w (umin x y) (IntSpec.umin X Y) :=
  rel_ite (by rw [← hx.ule hy, decide_eq_true_iff]) hx hy
theorem rel_smax (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (smax w x y) (IntSpec.smax X Y) :=
  rel_ite (by rw [hx.slt h0 hw hy, BitVec.sle_eq_not_slt]) hx hy
theorem rel_smin (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (smin w x y) (IntSpec.smin X Y) :=
  rel_ite (by rw [hy.slt h0 hw hx, BitVec.sle_eq_not_slt]) hx hy

private theorem cond_pois_eq {w : Nat} (p : Bool) {x t r : UInt64} {X T R : BitVec w}
    (hx : Rel w x X) (ht : Rel w t T) (hr : Rel w r R) :
    (if p && x == t then pois w else ok w r) =
      .ok (ofW w (if p && X == T then poison else value R)) := by
  rw [hx.beq ht]; exact pois_ite_eq _ hr

theorem abs_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    abs p w (u64 X) = .ok (ofW w (IntSpec.abs p X)) :=
  cond_pois_eq p (rel_u64 hw X) (rel_top h0 hw) (rel_abs h0 hw (rel_u64 hw X))

theorem toNat_bit (hx : Rel w x X) (hn : n < 64) :
    ((x >>> n.toUInt64) &&& 1).toNat = (X.getLsbD n).toNat := by
  have h1 : n.toUInt64.toNat = n := by simp; omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, Nat.mod_eq_of_lt hn, UInt64.toNat_one,
    Nat.and_one_is_mod, ← BitVec.testBit_toNat, Nat.toNat_testBit, hx, Nat.shiftRight_eq_div_pow]

theorem bit_eq (hx : Rel w x X) (hn : n < 64) : bit x n = X.getLsbD n := by
  have h := toNat_bit hx hn
  unfold bit
  cases hb : X.getLsbD n <;> rw [hb] at h <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  · simp [← UInt64.toNat_inj, h]
  · simp [← UInt64.toNat_inj, h]

theorem cpopNatRec_le (X : BitVec w) (n acc : Nat) : X.cpopNatRec n acc ≤ acc + n := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec]
  | succ n ih =>
    simp only [BitVec.cpopNatRec]
    have := ih (acc + (X.getLsbD n).toNat)
    have := Bool.toNat_le (X.getLsbD n)
    omega

theorem toNat_cpopE (hx : Rel w x X) (n : Nat) (hn : n ≤ 64) (acc : UInt64)
    (ha : acc.toNat + n < 2 ^ 64) : (cpopE x n acc).toNat = X.cpopNatRec n acc.toNat := by
  induction n generalizing acc with
  | zero => simp [cpopE, BitVec.cpopNatRec]
  | succ n ih =>
    simp only [cpopE, BitVec.cpopNatRec]
    have hb := toNat_bit hx (n := n) (by omega)
    have hb1 := Bool.toNat_le (X.getLsbD n)
    have hacc : (acc + ((x >>> n.toUInt64) &&& 1)).toNat = acc.toNat + (X.getLsbD n).toNat := by
      rw [UInt64.toNat_add, hb, Nat.mod_eq_of_lt (by omega)]
    rw [ih (by omega) _ (by omega), hacc]

theorem rel_ctpop (hw : w ≤ 64) (hx : Rel w x X) : Rel w (ctpop w x) X.cpop := by
  have h := toNat_cpopE hx w hw 0 (by simp; have := two_pow_le64 hw; have := Nat.lt_two_pow_self (n := 64); omega)
  have hl := cpopNatRec_le X w 0
  have hw2 := Nat.lt_two_pow_self (n := w)
  rw [Rel, ctpop, h, BitVec.cpop, BitVec.toNat_ofNat, UInt64.toNat_zero, Nat.mod_eq_of_lt (by omega)]

theorem rel_natw (hw : w ≤ 64) (k : Nat) (hk : k ≤ w) : Rel w k.toUInt64 (BitVec.ofNat w k) := by
  have := Nat.lt_two_pow_self (n := w)
  rw [Rel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

private theorem rel_clzAux (hw : w ≤ 64) {Y : BitVec w} {f : Nat → UInt64}
    (h0 : f 0 = if Y.getLsbD 0 then (w - 1).toUInt64 else w.toUInt64)
    (hs : ∀ n, n + 1 < w → f (n + 1) = if Y.getLsbD (n + 1) then (w - 1 - (n + 1)).toUInt64 else f n) :
    ∀ n, n < w → Rel w (f n) (BitVec.clzAuxRec Y n)
  | 0, hn => by rw [h0, BitVec.clzAuxRec]; exact rel_ite Iff.rfl (rel_natw hw _ (by omega)) (rel_natw hw _ (by omega))
  | n + 1, hn => by rw [hs n hn, BitVec.clzAuxRec]; exact rel_ite Iff.rfl (rel_natw hw _ (by omega)) (rel_clzAux hw h0 hs n (by omega))

theorem rel_clzE (hw : w ≤ 64) (hx : Rel w x X) (n : Nat) (hn : n < w) :
    Rel w (clzE w x n) (BitVec.clzAuxRec X n) :=
  rel_clzAux hw
    (by simp only [clzE, bit_eq hx (show 0 < 64 by omega)])
    (fun m hm => by simp only [clzE, bit_eq hx (show m + 1 < 64 by omega)]) n hn

theorem rel_ctzE (hw : w ≤ 64) (hx : Rel w x X) (n : Nat) (hn : n < w) :
    Rel w (ctzE w x n) (BitVec.clzAuxRec X.reverse n) :=
  have hbit : ∀ k, k < w → bit x (w - 1 - k) = X.reverse.getLsbD k := fun k hk => by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, bit_eq hx (by omega)]; simp [hk]
  rel_clzAux hw
    (by rw [ctzE, ← hbit 0 (by omega)]; simp)
    (fun m hm => by rw [ctzE, hbit (m + 1) hm]) n hn

theorem ctlz_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    ctlz p w (u64 X) = .ok (ofW w (IntSpec.ctlz p X)) :=
  cond_pois_eq p (rel_u64 hw X) rel_zero (rel_clzE hw (rel_u64 hw X) (w - 1) (by omega))
theorem cttz_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    cttz p w (u64 X) = .ok (ofW w (IntSpec.cttz p X)) :=
  cond_pois_eq p (rel_u64 hw X) rel_zero (rel_ctzE hw (rel_u64 hw X) (w - 1) (by omega))

private theorem ovf_pair_eq {w : Nat} {r : UInt64} {R : BitVec w} {o O : Bool}
    (hr : Rel w r R) (ho : o = O) : pair w r o = ofPair w (R, O) := by simp [ofPair, hr.eq_u64, ho]

theorem saddo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    saddo w (u64 X) (u64 Y) = ofPair w (IntSpec.saddo X Y) :=
  ovf_pair_eq (rel_add hw (rel_u64 hw X) (rel_u64 hw Y)) (saddOvf_eq h0 hw (rel_u64 hw X) (rel_u64 hw Y))
theorem uaddo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    uaddo w (u64 X) (u64 Y) = ofPair w (IntSpec.uaddo X Y) :=
  ovf_pair_eq (rel_add hw (rel_u64 hw X) (rel_u64 hw Y)) (uadd_ovf hw (rel_u64 hw X) (rel_u64 hw Y))
theorem ssubo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    ssubo w (u64 X) (u64 Y) = ofPair w (IntSpec.ssubo X Y) :=
  ovf_pair_eq (rel_sub hw (rel_u64 hw X) (rel_u64 hw Y)) (ssubOvf_eq h0 hw (rel_u64 hw X) (rel_u64 hw Y))
theorem usubo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    usubo w (u64 X) (u64 Y) = ofPair w (IntSpec.usubo X Y) :=
  ovf_pair_eq (rel_sub hw (rel_u64 hw X) (rel_u64 hw Y)) (usubOvf_eq (rel_u64 hw X) (rel_u64 hw Y))
theorem smulo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    smulo w (u64 X) (u64 Y) = ofPair w (IntSpec.smulo X Y) :=
  ovf_pair_eq (rel_mul hw (rel_u64 hw X) (rel_u64 hw Y)) (smul_ovf h0 hw (rel_u64 hw X) (rel_u64 hw Y))
theorem umulo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    umulo w (u64 X) (u64 Y) = ofPair w (IntSpec.umulo X Y) :=
  ovf_pair_eq (rel_mul hw (rel_u64 hw X) (rel_u64 hw Y)) (umulOvf_eq hw (rel_u64 hw X) (rel_u64 hw Y))

theorem toNat_modw (h0 : 0 < w) (hw : w ≤ 64) (z : UInt64) :
    (z % w.toUInt64).toNat = z.toNat % w := by
  rw [UInt64.toNat_mod]; congr; simp; omega

private theorem rel_funnel (h0 : 0 < w) (hw : w ≤ 64) (left : Bool)
    (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (if left then fshl w x y z else fshr w x y z)
          (if left then IntSpec.fshl X Y Z else IntSpec.fshr X Y Z) := by
  have hs := toNat_modw h0 hw z
  have hsw : z.toNat % w < w := Nat.mod_lt _ h0
  rw [hz] at hs hsw
  have hc : z % w.toUInt64 = 0 ↔ Z.toNat % w = 0 := by rw [← UInt64.toNat_inj, hs]; simp
  have h1 : (w.toUInt64 - z % w.toUInt64).toNat = w - Z.toNat % w := by
    rw [u64_sub_toNat (by rw [hs, toNat_u64_of_lt (by omega)]; omega), hs, toNat_u64_of_lt (by omega)]
  cases left <;> simp only [↓reduceIte, Bool.false_eq_true, fshl, fshr, IntSpec.fshl, IntSpec.fshr]
  · refine rel_ite' hc (fun _ => hy) fun h00 => ?_
    rw [hc] at h00
    have ha := rel_shl hw hx (y := w.toUInt64 - z % w.toUInt64) (by rw [h1]; omega)
    have hb := rel_lshr hy (y := z % w.toUInt64) (by rw [hs]; omega)
    rw [h1] at ha; rw [hs] at hb; exact rel_or ha hb
  · refine rel_ite' hc (fun _ => hx) fun h00 => ?_
    rw [hc] at h00
    have ha := rel_shl hw hx (y := z % w.toUInt64) (by rw [hs]; omega)
    have hb := rel_lshr hy (y := w.toUInt64 - z % w.toUInt64) (by rw [h1]; omega)
    rw [hs] at ha; rw [h1] at hb; exact rel_or ha hb

theorem rel_fshl (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (fshl w x y z) (IntSpec.fshl X Y Z) :=
  rel_funnel h0 hw true hx hy hz

theorem rel_fshr (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (fshr w x y z) (IntSpec.fshr X Y Z) :=
  rel_funnel h0 hw false hx hy hz

theorem rel_ofInt (hw : w ≤ 64) (i : Int) : Rel w (ofInt w i) (BitVec.ofInt w i) := by
  have h2 := two_pow_le64 hw
  have hc : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by simp
  have hp : 0 < 2 ^ w := Nat.one_le_two_pow
  have h1 : (i % ((2 ^ w : Nat) : Int)).toNat < 2 ^ w := by
    have := Int.emod_lt_of_pos i (b := ((2 ^ w : Nat) : Int)) (by omega)
    have := Int.emod_nonneg i (b := ((2 ^ w : Nat) : Int)) (by omega)
    omega
  rw [Rel, ofInt, UInt64.toNat_ofNat', hc, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofInt]

theorem Rel.ival (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (s : Bool) :
    ival s w x = IntSpec.ival s X := by
  unfold Int.ival IntSpec.ival
  rw [hx.msb h0 hw, BitVec.toInt_eq_toNat_cond, hx]
  cases s
  · simp
  · cases hm : X.msb
    · have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm; simp [this]
    · have := BitVec.msb_eq_true_iff_two_mul_ge.mp hm
      have h : ¬ 2 * X.toNat < 2 ^ w := by omega
      simp [h]

theorem testBit_bitShl {k : Nat} (hx : Rel w x X) (hn : n < 64) (hk : k < 64) (i : Nat) :
    (((x >>> n.toUInt64) &&& 1) <<< k.toUInt64).toNat.testBit i =
      (X.getLsbD n && decide (i = k)) := by
  have hk' : k.toUInt64.toNat = k := by simp; omega
  have hb1 := Bool.toNat_le (X.getLsbD n)
  have hlt : (X.getLsbD n).toNat * 2 ^ k < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_right (2 ^ k) hb1
    omega
  rw [UInt64.toNat_shiftLeft, toNat_bit hx hn, hk', Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hlt, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  cases X.getLsbD n
  · simp
  · by_cases h : i = k
    · subst h; simp
    · simp only [h, decide_false, Bool.and_false]
      rw [Bool.toNat_true]
      cases h1 : Nat.testBit 1 (i - k)
      · simp
      · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
        simp only [Bool.and_true, decide_eq_false_iff_not]; omega

theorem testBit_revE (hx : Rel w x X) (n : Nat) (hn : n ≤ w) (hw : w ≤ 64) (acc : UInt64)
    (i : Nat) : (revE w x n acc).toNat.testBit i =
      (acc.toNat.testBit i || (decide (i < w) && decide (w - 1 - i < n) && X.getLsbD (w - 1 - i))) := by
  induction n generalizing acc with
  | zero => simp [revE]
  | succ n ih =>
    rw [revE, ih (by omega), UInt64.toNat_or, Nat.testBit_or,
      testBit_bitShl (k := w - 1 - n) hx (by omega) (by omega)]
    by_cases h : i = w - 1 - n
    · subst h
      have h1 : w - 1 - (w - 1 - n) = n := by omega
      simp [h1, show w - 1 - n < w by omega]
    · have h2 : decide (w - 1 - i < n + 1) = (decide (w - 1 - i < n) || decide (w - 1 - i = n)) := by
        by_cases h3 : w - 1 - i < n <;> by_cases h4 : w - 1 - i = n <;> simp [h3, h4] <;> omega
      by_cases h5 : i < w
      · have : ¬ w - 1 - i = n := by omega
        simp [h, h2, this]
      · simp [h, h5]

theorem rel_bitreverse (hw : w ≤ 64) (hx : Rel w x X) : Rel w (bitreverse w x) X.reverse := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitreverse, testBit_revE hx w (Nat.le_refl w) hw 0 i, BitVec.testBit_toNat,
    BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  by_cases h : i < w
  · simp [h, show w - 1 - i < w by omega]
  · simp [h]

theorem bswapNat_lt (k y : Nat) : bswapNat k y < 2 ^ (8 * k) := by
  induction k generalizing y with
  | zero => simp [bswapNat]
  | succ k ih =>
    rw [bswapNat]
    have h1 := ih (y / 256)
    have h2 : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_succ, Nat.pow_add]; omega
    have h3 := Nat.mul_le_mul_right (2 ^ (8 * k)) (show y % 256 ≤ 255 by omega)
    omega

theorem toNat_bswapE (k : Nat) (hk : k ≤ 8) (x : UInt64) :
    (bswapE k x).toNat = bswapNat k x.toNat := by
  induction k generalizing x with
  | zero => simp [bswapE, bswapNat]
  | succ k ih =>
    rw [bswapE, bswapNat, UInt64.toNat_or, ih (by omega), UInt64.toNat_shiftLeft,
      UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h8 : (8 * k).toUInt64.toNat = 8 * k := by simp; omega
    have h255 : (255 : UInt64).toNat = 2 ^ 8 - 1 := rfl
    rw [h8, h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show 8 * k < 64 by omega),
      show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
    have hlt : x.toNat % 2 ^ 8 * 2 ^ (8 * k) < 2 ^ 64 := by
      have : 2 ^ (8 * k) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_right (2 ^ (8 * k)) (show x.toNat % 2 ^ 8 ≤ 255 by omega)
      omega
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (bswapNat_lt k _), Nat.shiftLeft_eq]

theorem rel_bswap (hw : w ≤ 64) (hx : Rel w x X) : Rel w (bswap w x) (IntSpec.bswap X) := by
  have h1 := bswapNat_lt (w / 8) X.toNat
  have h2 : 2 ^ (8 * (w / 8)) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Rel, bswap, toNat_bswapE _ (by omega), hx, IntSpec.bswap, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem rel_ival2 (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (f : Int → Int → Int)
    (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (ofInt w (f (ival s w x) (ival s w y))) (BitVec.ofInt w (f (IntSpec.ival s X) (IntSpec.ival s Y))) := by
  rw [hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_addSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (addSat s w x y) (IntSpec.addSat s X Y) :=
  rel_ival2 h0 hw s (fun a b => clampI s w (a + b)) hx hy
theorem rel_subSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (subSat s w x y) (IntSpec.subSat s X Y) :=
  rel_ival2 h0 hw s (fun a b => clampI s w (a - b)) hx hy
theorem rel_max (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (max s w x y) (IntSpec.max s X Y) := by
  cases s; · exact rel_umax hx hy
  · exact rel_smax h0 hw hx hy
theorem rel_min (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (min s w x y) (IntSpec.min s X Y) := by
  cases s; · exact rel_umin hx hy
  · exact rel_smin h0 hw hx hy
theorem rel_max3 (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (max3 s w x y z) (IntSpec.max3 s X Y Z) :=
  rel_max h0 hw s (rel_max h0 hw s hx hy) hz
theorem rel_min3 (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (min3 s w x y z) (IntSpec.min3 s X Y Z) :=
  rel_min h0 hw s (rel_min h0 hw s hx hy) hz
theorem rel_median3 (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (median3 s w x y z) (IntSpec.median3 s X Y Z) :=
  rel_max h0 hw s (rel_min h0 hw s hx hy) (rel_min h0 hw s (rel_max h0 hw s hx hy) hz)
theorem rel_clamp (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (clamp s w x y z) (IntSpec.clamp s X Y Z) :=
  rel_min h0 hw s (rel_max h0 hw s hx hy) hz
theorem rel_airAbs (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) :
    Rel w (airAbs s w x) (IntSpec.airAbs s X) := by
  cases s; · exact hx
  · exact rel_abs h0 hw hx
theorem rel_absDiff (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (absDiff s w x y) (IntSpec.absDiff s X Y) :=
  rel_ival2 h0 hw s (fun a b => (a - b).natAbs) hx hy
theorem rel_mulHi (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (mulHi s w x y) (IntSpec.mulHi s X Y) :=
  rel_ival2 h0 hw s (fun a b => (a * b) >>> w) hx hy
theorem rel_madHi (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (madHi s w x y z) (IntSpec.madHi s X Y Z) :=
  rel_add hw (rel_mulHi h0 hw s hx hy) hz
theorem rel_madSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (madSat s w x y z) (IntSpec.madSat s X Y Z) := by
  rw [madSat, IntSpec.madSat, IntSpec.sat, hx.ival h0 hw, hy.ival h0 hw, hz.ival h0 hw]
  exact rel_ofInt hw _
theorem rel_hadd (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (hadd s w x y) (IntSpec.hadd s X Y) :=
  rel_ival2 h0 hw s (fun a b => (a + b) >>> 1) hx hy
theorem rel_rhadd (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (rhadd s w x y) (IntSpec.rhadd s X Y) :=
  rel_ival2 h0 hw s (fun a b => (a + b + 1) >>> 1) hx hy

theorem low24_eq (hx : Rel w x X) (s : Bool) : low24 s x = IntSpec.low24 s X := by
  have h : (x &&& 0xFFFFFF).toNat = X.toNat % 2 ^ 24 := by
    rw [UInt64.toNat_and, show (0xFFFFFF : UInt64).toNat = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hx]
  simp only [low24, IntSpec.low24, h]

theorem rel_mul24 (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (mul24 s w x y) (IntSpec.mul24 s X Y) := by
  rw [mul24, IntSpec.mul24, low24_eq hx, low24_eq hy]; exact rel_ofInt hw _

theorem rel_mad24 (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (mad24 s w x y z) (IntSpec.mad24 s X Y Z) :=
  rel_add hw (rel_mul24 hw s hx hy) hz

theorem rel_rotate (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (fshl w x x y) (IntSpec.rotate X Y) :=
  rel_fshl h0 hw hx hx hy

theorem extractBits_eq (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (off bits : Nat)
    (h : off + bits ≤ w) :
    extractBits s w x off bits = some (u64 (IntSpec.extractBits s X off bits)) := by
  unfold extractBits IntSpec.extractBits
  rw [ite_eq_right (by omega)]
  by_cases hb : bits = 0
  · simp [hb, u64]
  rw [ite_eq_right hb, ite_eq_right hb]
  have hb64 : bits ≤ 64 := by omega
  have hoff : off.toUInt64.toNat = off := by simp; omega
  have hv : ((x >>> off.toUInt64) &&& mask bits).toNat = (X >>> off).toNat % 2 ^ bits := by
    rw [toNat_and_mask hb64, UInt64.toNat_shiftRight, hoff,
      Nat.mod_eq_of_lt (show off < 64 by omega), BitVec.toNat_ushiftRight, hx]
  have hm : msb bits ((x >>> off.toUInt64) &&& mask bits) = decide (2 ^ (bits - 1) ≤ (X >>> off).toNat % 2 ^ bits) := by
    simp only [msb, UInt64.le_iff_toNat_le, toNat_top (by omega) hb64, hv]
  simp only [hm, hv]
  congr 1
  split
  · exact (rel_ofInt hw _).eq_u64
  · apply Rel.eq_u64
    have h1 := Nat.mod_lt (X >>> off).toNat (Nat.two_pow_pos bits)
    have h2 : 2 ^ bits ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Rel, hv, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm

theorem insertBits_eq (hw : w ≤ 64) (hb : Rel w b B) (hx : Rel w x X) (off bits : Nat)
    (h : off + bits ≤ w) (h2 : off < w) :
    insertBits w b x off bits = some (u64 (IntSpec.insertBits B X off bits)) := by
  unfold insertBits IntSpec.insertBits
  rw [ite_eq_right (by omega)]
  have hoff : off.toUInt64.toNat = off := by simp; omega
  have hm : Rel w (shlE w (mask bits) off.toUInt64)
      (BitVec.ofNat w ((2 ^ bits - 1) * 2 ^ off)) := by
    rw [Rel, shlE, toNat_and_mask hw, UInt64.toNat_shiftLeft, hoff,
      Nat.mod_eq_of_lt (show off < 64 by omega), toNat_mask (show bits ≤ 64 by omega),
      Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), BitVec.toNat_ofNat]
  have hs := rel_shl hw hx (y := off.toUInt64) (by omega)
  rw [hoff] at hs
  dsimp only
  congr 1
  exact (rel_or (rel_and hb (rel_not hw hm)) (rel_and hs hm)).eq_u64

end Proofs

end AIRLean.Sem.Int
