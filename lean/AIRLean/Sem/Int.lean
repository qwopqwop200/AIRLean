import AIRLean.Sem.IntSpec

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
open IntSpec
open PoisonOr (poison value)

/-! ## Encoding -/

/-- `x` holds the bit vector `X`. -/
def Rel (w : Nat) (x : UInt64) (X : BitVec w) : Prop := x.toNat = X.toNat

/-- The encoding of a bit vector of width `w ≤ 64`. -/
def u64 {w : Nat} (X : BitVec w) : UInt64 := UInt64.ofNat X.toNat

/-- The executable value of a specification result. -/
def ofW (w : Nat) : IntW w → Val
  | poison => .poison (.int w)
  | value v => .int w (u64 v)

@[inline] def ok (w : Nat) (r : UInt64) : R Val := .ok (.int w r)
@[inline] def pois (w : Nat) : R Val := .ok (.poison (.int w))

/-- `2^(w-1)`: the sign bit of width `w`. -/
@[inline] def top (w : Nat) : UInt64 := (1 : UInt64) <<< (w - 1).toUInt64

@[inline] def msb (w : Nat) (x : UInt64) : Bool := top w ≤ x
@[inline] def addE (w : Nat) (x y : UInt64) : UInt64 := (x + y) &&& mask w
@[inline] def subE (w : Nat) (x y : UInt64) : UInt64 := (x - y) &&& mask w
@[inline] def mulE (w : Nat) (x y : UInt64) : UInt64 := (x * y) &&& mask w
@[inline] def negE (w : Nat) (x : UInt64) : UInt64 := (0 - x) &&& mask w
@[inline] def notE (w : Nat) (x : UInt64) : UInt64 := mask w - x
@[inline] def shlE (w : Nat) (x y : UInt64) : UInt64 := (x <<< y) &&& mask w
/-- Arithmetic shift right, as `BitVec.sshiftRight_eq_of_msb_true` computes it. -/
@[inline] def ashrE (w : Nat) (x y : UInt64) : UInt64 :=
  if msb w x then notE w (notE w x >>> y) else x >>> y
@[inline] def absE (w : Nat) (x : UInt64) : UInt64 := if msb w x then negE w x else x

/-- `x * y > l` on the full product, without a wider type: the 64-bit product wrapped if
dividing it by `x` does not give `y` back. -/
@[inline] def mulGt (x y l : UInt64) : Bool := x != 0 && ((x * y) / x != y || x * y > l)

/-- Signed division and remainder by cases on the signs, as `BitVec.sdiv` and `BitVec.srem`. -/
def sdivE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x / y
  | false, true => negE w (x / negE w y)
  | true, false => negE w (negE w x / y)
  | true, true => negE w x / negE w y

def sremE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x % y
  | false, true => x % negE w y
  | true, false => negE w (negE w x % y)
  | true, true => negE w (negE w x % negE w y)

section Lemmas
variable {w : Nat} {x y r : UInt64} {X Y : BitVec w}

theorem two_pow_le64 (hw : w ≤ 64) : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw

theorem toNat_mask (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  unfold mask
  split
  · have : w = 64 := by omega
    subst this; rfl
  · have h1 : w.toUInt64.toNat = w := by simp; omega
    have h2 : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h3 : ((1 : UInt64) <<< w.toUInt64).toNat = 2 ^ w := by
      simp only [UInt64.toNat_shiftLeft, h1, UInt64.toNat_one,
        Nat.mod_eq_of_lt (show w < 64 by omega), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt h2]
    rw [UInt64.toNat_sub_of_le, h3]
    · rfl
    · rw [UInt64.le_iff_toNat_le, h3]; simp; exact Nat.one_le_two_pow

theorem toNat_and_mask (hw : w ≤ 64) (r : UInt64) :
    (r &&& mask w).toNat = r.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, toNat_mask hw, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_top (h0 : 0 < w) (hw : w ≤ 64) : (top w).toNat = 2 ^ (w - 1) := by
  have h1 : (w - 1).toUInt64.toNat = w - 1 := by simp; omega
  have h2 : 2 ^ (w - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [top, UInt64.toNat_shiftLeft, h1, UInt64.toNat_one,
    Nat.mod_eq_of_lt (show w - 1 < 64 by omega), Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt h2]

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
  have hl := hx.lt
  unfold Rel at *
  rw [notE, UInt64.toNat_sub_of_le, toNat_mask hw, BitVec.toNat_not, hx]
  rw [UInt64.le_iff_toNat_le, toNat_mask hw]; omega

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
  have hx' : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hx
    · exact h
  have hl := l.toNat_lt
  have hx0 : (x != 0) = true := by simpa using hx
  rw [hx0, Bool.true_and]
  by_cases hp : x.toNat * y.toNat < 2 ^ 64
  · have hm : (x * y).toNat = x.toNat * y.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hp]
    have hd : (x * y) / x = y := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, hm, Nat.mul_div_cancel_left _ hx']
    simp [hd, UInt64.lt_iff_toNat_lt, hm]
  · have hd : (x * y) / x ≠ y := by
      intro h
      have h2 := congrArg UInt64.toNat h
      rw [UInt64.toNat_div, UInt64.toNat_mul] at h2
      have h3 := Nat.div_mul_le_self (x.toNat * y.toNat % 2 ^ 64) x.toNat
      rw [h2] at h3
      have h4 := Nat.mod_lt (x.toNat * y.toNat) (show 2 ^ 64 > 0 by decide)
      rw [Nat.mul_comm] at h3
      omega
    have hb : ((x * y) / x != y) = true := by simpa using hd
    rw [hb, Bool.true_or, eq_comm, decide_eq_true_iff]
    omega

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

end Lemmas

/-! ## Binary operations

Each takes the width `w` (`1 ≤ w ≤ 64`) and two operands holding values of width `w`. -/

def add (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := addE w x y
  if f.nsw && (msb w x == msb w y && !(msb w r == msb w x)) || f.nuw && r < x then pois w
  else ok w r

def sub (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := subE w x y
  if f.nsw && ((!msb w x && msb w y && msb w r) || (msb w x && !msb w y && !msb w r))
      || f.nuw && x < y then pois w
  else ok w r

def mul (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let ax := absE w x
  let ay := absE w y
  if f.nsw && (if msb w x == msb w y then mulGt ax ay (top w - 1) else mulGt ax ay (top w))
      || f.nuw && mulGt x y (mask w) then pois w
  else ok w (mulE w x y)

@[inline] def and (w : Nat) (x y : UInt64) : R Val := ok w (x &&& y)
@[inline] def or (w : Nat) (x y : UInt64) : R Val := ok w (x ||| y)
@[inline] def xor (w : Nat) (x y : UInt64) : R Val := ok w (x ^^^ y)

def shl (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else
    let r := shlE w x y
    if f.nsw && ashrE w r y != x || f.nuw && r >>> y != x then pois w else ok w r

def lshr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else
    let r := x >>> y
    if f.exact && shlE w r y != x then pois w else ok w r

def ashr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else if f.exact && shlE w (x >>> y) y != x then pois w else ok w (ashrE w x y)

def udiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if f.exact && x % y != 0 then pois w else ok w (x / y)

def urem (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero else ok w (x % y)

def sdiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else if f.exact && sremE w x y != 0 then pois w else ok w (sdivE w x y)

def srem (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else ok w (sremE w x y)

section Proofs
variable {w : Nat}

theorem add_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    add f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.add f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  have hr := rel_add hw hx hy
  simp only [add, IntSpec.add, hx.msb h0 hw, hy.msb h0 hw, hr.msb h0 hw, uadd_ovf hw hx hy,
    BitVec.saddOverflow_eq]
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem sub_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    sub f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.sub f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  have hr := rel_sub hw hx hy
  simp only [sub, IntSpec.sub, hx.msb h0 hw, hy.msb h0 hw, hr.msb h0 hw, hx.ult hy,
    BitVec.ssubOverflow_eq, BitVec.usubOverflow_eq, ← BitVec.ult_eq_decide_lt]
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem mul_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    mul f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.mul f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  have hr := rel_mul hw hx hy
  have hu : mulGt (u64 X) (u64 Y) (mask w) = X.umulOverflow Y := by
    unfold Rel at hx hy
    rw [mulGt_eq, toNat_mask hw, hx, hy, BitVec.umulOverflow]
    have := Nat.one_le_two_pow (n := w)
    simp only [decide_eq_decide]; omega
  simp only [mul, smul_ovf h0 hw hx hy, hu, IntSpec.mul]
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem and_eq (hw : w ≤ 64) (X Y : BitVec w) :
    and w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.and X Y)) := by
  simp [and, IntSpec.and, ok, ofW, (rel_and (rel_u64 hw X) (rel_u64 hw Y)).eq_u64]

theorem or_eq (hw : w ≤ 64) (X Y : BitVec w) :
    or w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.or X Y)) := by
  simp [or, IntSpec.or, ok, ofW, (rel_or (rel_u64 hw X) (rel_u64 hw Y)).eq_u64]

theorem xor_eq (hw : w ≤ 64) (X Y : BitVec w) :
    xor w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.xor X Y)) := by
  simp [xor, IntSpec.xor, ok, ofW, (rel_xor (rel_u64 hw X) (rel_u64 hw Y)).eq_u64]

theorem shl_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    shl f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.shl f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases hs : w ≤ Y.toNat
  · simp [shl, IntSpec.shl, (width_le hw hy).mpr hs, hs, pois, ofW]
  have hs64 : (u64 Y).toNat < 64 := by rw [hy]; omega
  have hr := rel_shl hw hx hs64
  have h1 := rel_ashr h0 hw hr hs64
  have h2 := rel_lshr hr hs64
  rw [hy] at hr h1 h2
  simp only [shl, IntSpec.shl, (width_le hw hy), hs, ite_false, h1.bne hx, h2.bne hx,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem lshr_eq (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    lshr f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.lshr f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases hs : w ≤ Y.toNat
  · simp [lshr, IntSpec.lshr, (width_le hw hy).mpr hs, hs, pois, ofW]
  have hs64 : (u64 Y).toNat < 64 := by rw [hy]; omega
  have hr := rel_lshr hx hs64
  have h1 := rel_shl hw hr hs64
  rw [hy] at hr h1
  simp only [lshr, IntSpec.lshr, (width_le hw hy), hs, ite_false, h1.bne hx,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem ashr_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    ashr f w (u64 X) (u64 Y) = .ok (ofW w (IntSpec.ashr f X Y)) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases hs : w ≤ Y.toNat
  · simp [ashr, IntSpec.ashr, (width_le hw hy).mpr hs, hs, pois, ofW]
  have hs64 : (u64 Y).toNat < 64 := by rw [hy]; omega
  have hr := rel_ashr h0 hw hx hs64
  have h1 := rel_shl hw (rel_lshr hx hs64) hs64
  rw [hy] at hr h1
  simp only [ashr, IntSpec.ashr, (width_le hw hy), hs, ite_false, h1.bne hx,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  split <;> simp [pois, ok, ofW, hr.eq_u64]

theorem map_pure (v : IntW w) : (pure v : Except Fault (IntW w)).map (ofW w) = .ok (ofW w v) :=
  rfl

theorem udiv_eq (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    udiv f w (u64 X) (u64 Y) = (IntSpec.udiv f X Y).map (ofW w) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases h : Y = 0
  · rw [udiv, IntSpec.udiv, ite_eq_left ((hy.eq_iff rel_zero).mpr h), ite_eq_left h]; rfl
  · have h' : ¬ u64 Y = 0 := fun e => h ((hy.eq_iff rel_zero).mp e)
    simp only [udiv, IntSpec.udiv, h, h', ite_false, (rel_umod hx hy).bne rel_zero, map_pure]
    split <;> rename_i hc <;> simp [hc, pois, ok, ofW, (rel_udiv hx hy).eq_u64]

theorem urem_eq (hw : w ≤ 64) (X Y : BitVec w) :
    urem w (u64 X) (u64 Y) = (IntSpec.urem X Y).map (ofW w) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases h : Y = 0
  · rw [urem, IntSpec.urem, ite_eq_left ((hy.eq_iff rel_zero).mpr h), ite_eq_left h]; rfl
  · have h' : ¬ u64 Y = 0 := fun e => h ((hy.eq_iff rel_zero).mp e)
    simp only [urem, IntSpec.urem, h, h', ite_false, map_pure]
    simp [ok, ofW, (rel_umod hx hy).eq_u64]

theorem sdiv_eq (h0 : 0 < w) (hw : w ≤ 64) (f : IntFlags) (X Y : BitVec w) :
    sdiv f w (u64 X) (u64 Y) = (IntSpec.sdiv f X Y).map (ofW w) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases h : Y = 0
  · rw [sdiv, IntSpec.sdiv, ite_eq_left ((hy.eq_iff rel_zero).mpr h), ite_eq_left h]; rfl
  have h' : ¬ u64 Y = 0 := fun e => h ((hy.eq_iff rel_zero).mp e)
  have ho : (u64 X = top w ∧ u64 Y = mask w) ↔ (X = BitVec.intMin w ∧ Y = BitVec.allOnes w) := by
    rw [hx.eq_iff (rel_top h0 hw), hy.eq_iff (rel_mask hw)]
  by_cases h2 : X = BitVec.intMin w ∧ Y = BitVec.allOnes w
  · rw [sdiv, IntSpec.sdiv, ite_eq_right h', ite_eq_right h, ite_eq_left (ho.mpr h2), ite_eq_left h2]; rfl
  · have h2' : ¬ (u64 X = top w ∧ u64 Y = mask w) := fun e => h2 (ho.mp e)
    rw [sdiv, IntSpec.sdiv, ite_eq_right h', ite_eq_right h, ite_eq_right h2', ite_eq_right h2]
    simp only [
      (rel_srem h0 hw hx hy).bne rel_zero, map_pure]
    split <;> rename_i hc <;> simp [hc, pois, ok, ofW, (rel_sdiv h0 hw hx hy).eq_u64]

theorem srem_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    srem w (u64 X) (u64 Y) = (IntSpec.srem X Y).map (ofW w) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  by_cases h : Y = 0
  · rw [srem, IntSpec.srem, ite_eq_left ((hy.eq_iff rel_zero).mpr h), ite_eq_left h]; rfl
  have h' : ¬ u64 Y = 0 := fun e => h ((hy.eq_iff rel_zero).mp e)
  have ho : (u64 X = top w ∧ u64 Y = mask w) ↔ (X = BitVec.intMin w ∧ Y = BitVec.allOnes w) := by
    rw [hx.eq_iff (rel_top h0 hw), hy.eq_iff (rel_mask hw)]
  by_cases h2 : X = BitVec.intMin w ∧ Y = BitVec.allOnes w
  · rw [srem, IntSpec.srem, ite_eq_right h', ite_eq_right h, ite_eq_left (ho.mpr h2), ite_eq_left h2]; rfl
  · have h2' : ¬ (u64 X = top w ∧ u64 Y = mask w) := fun e => h2 (ho.mp e)
    rw [srem, IntSpec.srem, ite_eq_right h', ite_eq_right h, ite_eq_right h2', ite_eq_right h2]
    simp only [
      map_pure]
    simp [ok, ofW, (rel_srem h0 hw hx hy).eq_u64]

end Proofs

/-! ## Comparisons and casts -/

/-- Signed less-than: `BitVec.slt_eq_ult`. -/
@[inline] def slt (w : Nat) (x y : UInt64) : Bool := (msb w x != msb w y) ^^ decide (x < y)

def icmp (p : IR.ICmp) (w : Nat) (x y : UInt64) : Bool :=
  match p with
  | .eq => x == y
  | .ne => x != y
  | .ugt => y < x
  | .uge => y ≤ x
  | .ult => x < y
  | .ule => x ≤ y
  | .sgt => slt w y x
  | .sge => !slt w x y
  | .slt => slt w x y
  | .sle => !slt w y x

/-- `trunc` to width `v`. `zext` leaves the bits unchanged. -/
@[inline] def trunc (v : Nat) (x : UInt64) : UInt64 := x &&& mask v

/-- `sext` from width `w` to width `v ≥ w`. -/
@[inline] def sext (w v : Nat) (x : UInt64) : UInt64 := if msb w x then x + (mask v - mask w) else x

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

/-! ## LLVM intrinsics -/

@[inline] def umax (x y : UInt64) : UInt64 := if y ≤ x then x else y
@[inline] def umin (x y : UInt64) : UInt64 := if x ≤ y then x else y
@[inline] def smax (w : Nat) (x y : UInt64) : UInt64 := if !slt w x y then x else y
@[inline] def smin (w : Nat) (x y : UInt64) : UInt64 := if !slt w y x then x else y

def abs (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == top w then pois w else ok w (absE w x)

/-- Bit `i` of `x`. -/
@[inline] def bit (x : UInt64) (i : Nat) : Bool := (x >>> i.toUInt64) &&& 1 != 0

/-- `BitVec.cpopNatRec` on `UInt64`. -/
def cpopE (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => cpopE x n (acc + ((x >>> n.toUInt64) &&& 1))

/-- `BitVec.clzAuxRec`: the first set bit from bit `n` down. -/
def clzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x 0 then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (n + 1) then (w - 1 - (n + 1)).toUInt64 else clzE w x n

/-- `clzE` of the reversed bits (`BitVec.ctz = clz ∘ reverse`): the first set bit from bit
`w - 1 - n` up. -/
def ctzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x (w - 1) then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (w - 1 - (n + 1)) then (w - 1 - (n + 1)).toUInt64 else ctzE w x n

@[inline] def ctpop (w : Nat) (x : UInt64) : UInt64 := cpopE x w 0

def ctlz (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == 0 then pois w else ok w (clzE w x (w - 1))

def cttz (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == 0 then pois w else ok w (ctzE w x (w - 1))

/-- Bits `0 .. n-1` of `x` reversed into bits `w-1 .. w-n` of `acc`. -/
def revE (w : Nat) (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    revE w x n (acc ||| (((x >>> n.toUInt64) &&& 1) <<< (w - 1 - n).toUInt64))

@[inline] def bitreverse (w : Nat) (x : UInt64) : UInt64 := revE w x w 0

/-- `IntSpec.bswapNat` on `UInt64`. -/
def bswapE : Nat → UInt64 → UInt64
  | 0, _ => 0
  | k + 1, x => ((x &&& 255) <<< (8 * k).toUInt64) ||| bswapE k (x >>> 8)

@[inline] def bswap (w : Nat) (x : UInt64) : UInt64 := bswapE (w / 8) x

/-- `with.overflow`: the struct `{ iw, i1 }`. -/
@[inline] def pair (w : Nat) (r : UInt64) (o : Bool) : Val :=
  .agg #[.int w r, .int 1 (if o then 1 else 0)]

def saddo (w : Nat) (x y : UInt64) : Val :=
  let r := addE w x y
  pair w r (msb w x == msb w y && !(msb w r == msb w x))
def uaddo (w : Nat) (x y : UInt64) : Val := let r := addE w x y; pair w r (r < x)
def ssubo (w : Nat) (x y : UInt64) : Val :=
  let r := subE w x y
  pair w r ((!msb w x && msb w y && msb w r) || (msb w x && !msb w y && !msb w r))
def usubo (w : Nat) (x y : UInt64) : Val := pair w (subE w x y) (x < y)
def smulo (w : Nat) (x y : UInt64) : Val :=
  let ax := absE w x
  let ay := absE w y
  pair w (mulE w x y)
    (if msb w x == msb w y then mulGt ax ay (top w - 1) else mulGt ax ay (top w))
def umulo (w : Nat) (x y : UInt64) : Val := pair w (mulE w x y) (mulGt x y (mask w))

def fshl (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64
  if s = 0 then x else shlE w x s ||| (y >>> (w.toUInt64 - s))

def fshr (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64
  if s = 0 then y else shlE w x (w.toUInt64 - s) ||| (y >>> s)

/-! ## Integer-valued intrinsics

Saturating and widening intrinsics compute on `Int` (exact, slower than `UInt64`; they are rare
on address paths) and wrap the result to `w` bits. -/

/-- The value of `x` as a signed (`s`) or unsigned integer. -/
@[inline] def ival (s : Bool) (w : Nat) (x : UInt64) : Int :=
  if s && msb w x then (x.toNat : Int) - 2 ^ w else x.toNat

/-- `i` modulo `2^w`. -/
@[inline] def ofInt (w : Nat) (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ w).toNat

@[inline] def addSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x + ival s w y))
@[inline] def subSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x - ival s w y))

/-! ## AIR intrinsics -/

@[inline] def max (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smax w x y else umax x y
@[inline] def min (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smin w x y else umin x y
@[inline] def max3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := max s w (max s w x y) z
@[inline] def min3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := min s w (min s w x y) z
@[inline] def median3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  max s w (min s w x y) (min s w (max s w x y) z)
@[inline] def clamp (s : Bool) (w : Nat) (x lo hi : UInt64) : UInt64 := min s w (max s w x lo) hi
@[inline] def airAbs (s : Bool) (w : Nat) (x : UInt64) : UInt64 := if s then absE w x else x
@[inline] def absDiff (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (ival s w x - ival s w y).natAbs
@[inline] def mulHi (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x * ival s w y) >>> w)
@[inline] def madHi (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := addE w (mulHi s w x y) z
@[inline] def madSat (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x * ival s w y + ival s w z))
@[inline] def hadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x + ival s w y) >>> 1)
@[inline] def rhadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x + ival s w y + 1) >>> 1)
@[inline] def low24 (s : Bool) (x : UInt64) : Int :=
  let v := (x &&& 0xFFFFFF).toNat
  if s && 2 ^ 23 ≤ v then (v : Int) - 2 ^ 24 else v
@[inline] def mul24 (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (low24 s x * low24 s y)
@[inline] def mad24 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  addE w (mul24 s w x y) z

/-- `extract_bits`; `none` (unsupported) when `off + bits > w`, which Metal leaves undefined. -/
def extractBits (s : Bool) (w : Nat) (x : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits then none
  else if bits = 0 then some 0
  else
    let v := (x >>> off.toUInt64) &&& mask bits
    some (if s && msb bits v then ofInt w ((v.toNat : Int) - 2 ^ bits) else v)

/-- `insert_bits`; `none` when `off + bits > w` or `off ≥ w`. -/
def insertBits (w : Nat) (base ins : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits ∨ w ≤ off then none
  else
    let m := shlE w (mask bits) off.toUInt64
    some ((base &&& notE w m) ||| (shlE w ins off.toUInt64 &&& m))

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

theorem abs_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    abs p w (u64 X) = .ok (ofW w (IntSpec.abs p X)) := by
  have hx := rel_u64 hw X
  simp only [abs, IntSpec.abs, hx.beq (rel_top h0 hw)]
  split <;> simp [pois, ok, ofW, (rel_abs h0 hw hx).eq_u64]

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

theorem rel_clzE (hw : w ≤ 64) (hx : Rel w x X) (n : Nat) (hn : n < w) :
    Rel w (clzE w x n) (BitVec.clzAuxRec X n) := by
  induction n with
  | zero =>
    simp only [clzE, BitVec.clzAuxRec, bit_eq hx (show 0 < 64 by omega)]
    exact rel_ite Iff.rfl (rel_natw hw _ (by omega)) (rel_natw hw _ (by omega))
  | succ n ih =>
    simp only [clzE, BitVec.clzAuxRec, bit_eq hx (show n + 1 < 64 by omega)]
    exact rel_ite Iff.rfl (rel_natw hw _ (by omega)) (ih (by omega))

theorem rel_ctzE (hw : w ≤ 64) (hx : Rel w x X) (n : Nat) (hn : n < w) :
    Rel w (ctzE w x n) (BitVec.clzAuxRec X.reverse n) := by
  induction n with
  | zero =>
    rw [ctzE, BitVec.clzAuxRec, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    simp only [show 0 < w by omega, decide_true, Bool.true_and, Nat.sub_zero]
    exact rel_ite (by rw [bit_eq hx (by omega)]) (rel_natw hw _ (by omega))
      (rel_natw hw _ (by omega))
  | succ n ih =>
    rw [ctzE, BitVec.clzAuxRec, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    simp only [show n + 1 < w by omega, decide_true, Bool.true_and]
    exact rel_ite (by rw [bit_eq hx (by omega)]) (rel_natw hw _ (by omega)) (ih (by omega))

theorem ctlz_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    ctlz p w (u64 X) = .ok (ofW w (IntSpec.ctlz p X)) := by
  have hx := rel_u64 hw X
  simp only [ctlz, IntSpec.ctlz, hx.beq rel_zero]
  split <;> rename_i hc <;> simp [hc, pois, ok, ofW, BitVec.clz, (rel_clzE hw hx (w - 1) (by omega)).eq_u64]

theorem cttz_eq (h0 : 0 < w) (hw : w ≤ 64) (p : Bool) (X : BitVec w) :
    cttz p w (u64 X) = .ok (ofW w (IntSpec.cttz p X)) := by
  have hx := rel_u64 hw X
  simp only [cttz, IntSpec.cttz, hx.beq rel_zero]
  split <;> rename_i hc <;> simp [hc, pois, ok, ofW, BitVec.ctz, BitVec.clz, (rel_ctzE hw hx (w - 1) (by omega)).eq_u64]

theorem saddo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    saddo w (u64 X) (u64 Y) = ofPair w (IntSpec.saddo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_add hw hx hy
  simp [saddo, IntSpec.saddo, ofPair, hx.msb h0 hw, hy.msb h0 hw, hr.eq_u64,
    (rel_u64 hw (X + Y)).msb h0 hw, BitVec.saddOverflow_eq]

theorem uaddo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    uaddo w (u64 X) (u64 Y) = ofPair w (IntSpec.uaddo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_add hw hx hy
  have ho := uadd_ovf hw hx hy
  simp only [uaddo, IntSpec.uaddo, ofPair, hr.eq_u64, ← ho]

theorem ssubo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    ssubo w (u64 X) (u64 Y) = ofPair w (IntSpec.ssubo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_sub hw hx hy
  simp only [ssubo, IntSpec.ssubo, ofPair, hx.msb h0 hw, hy.msb h0 hw, hr.eq_u64,
    (rel_u64 hw (X - Y)).msb h0 hw, BitVec.ssubOverflow_eq]

theorem usubo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    usubo w (u64 X) (u64 Y) = ofPair w (IntSpec.usubo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y; have hr := rel_sub hw hx hy
  simp only [usubo, IntSpec.usubo, ofPair, hr.eq_u64, BitVec.usubOverflow_eq,
    ← BitVec.ult_eq_decide_lt, ← hx.ult hy]

theorem smulo_eq (h0 : 0 < w) (hw : w ≤ 64) (X Y : BitVec w) :
    smulo w (u64 X) (u64 Y) = ofPair w (IntSpec.smulo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  simp only [smulo, IntSpec.smulo, ofPair, (rel_mul hw hx hy).eq_u64, smul_ovf h0 hw hx hy]

theorem umulo_eq (hw : w ≤ 64) (X Y : BitVec w) :
    umulo w (u64 X) (u64 Y) = ofPair w (IntSpec.umulo X Y) := by
  have hx := rel_u64 hw X; have hy := rel_u64 hw Y
  have hu : mulGt (u64 X) (u64 Y) (mask w) = X.umulOverflow Y := by
    unfold Rel at hx hy
    rw [mulGt_eq, toNat_mask hw, hx, hy, BitVec.umulOverflow]
    have := Nat.one_le_two_pow (n := w)
    simp only [decide_eq_decide]; omega
  simp only [umulo, IntSpec.umulo, ofPair, (rel_mul hw hx hy).eq_u64, hu]

theorem toNat_modw (h0 : 0 < w) (hw : w ≤ 64) (z : UInt64) :
    (z % w.toUInt64).toNat = z.toNat % w := by
  rw [UInt64.toNat_mod]; congr; simp; omega

theorem rel_fshl (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (fshl w x y z) (IntSpec.fshl X Y Z) := by
  unfold fshl IntSpec.fshl
  have hs := toNat_modw h0 hw z
  have hsw : z.toNat % w < w := Nat.mod_lt _ h0
  rw [hz] at hs hsw
  dsimp only
  have hc : z % w.toUInt64 = 0 ↔ Z.toNat % w = 0 := by rw [← UInt64.toNat_inj, hs]; simp
  refine rel_ite' hc (fun _ => hx) (fun h00 => ?_)
  rw [hc] at h00
  have h1 : (w.toUInt64 - z % w.toUInt64).toNat = w - Z.toNat % w := by
    rw [UInt64.toNat_sub_of_le, hs]; · simp; omega
    rw [UInt64.le_iff_toNat_le, hs]; simp; omega
  have ha := rel_shl hw hx (y := z % w.toUInt64) (by rw [hs]; omega)
  have hb := rel_lshr hy (y := w.toUInt64 - z % w.toUInt64) (by rw [h1]; omega)
  rw [hs] at ha; rw [h1] at hb
  exact rel_or ha hb

theorem rel_fshr (h0 : 0 < w) (hw : w ≤ 64) (hx : Rel w x X) (hy : Rel w y Y) (hz : Rel w z Z) :
    Rel w (fshr w x y z) (IntSpec.fshr X Y Z) := by
  unfold fshr IntSpec.fshr
  have hs := toNat_modw h0 hw z
  have hsw : z.toNat % w < w := Nat.mod_lt _ h0
  rw [hz] at hs hsw
  dsimp only
  have hc : z % w.toUInt64 = 0 ↔ Z.toNat % w = 0 := by rw [← UInt64.toNat_inj, hs]; simp
  refine rel_ite' hc (fun _ => hy) (fun h00 => ?_)
  rw [hc] at h00
  have h1 : (w.toUInt64 - z % w.toUInt64).toNat = w - Z.toNat % w := by
    rw [UInt64.toNat_sub_of_le, hs]; · simp; omega
    rw [UInt64.le_iff_toNat_le, hs]; simp; omega
  have ha := rel_shl hw hx (y := w.toUInt64 - z % w.toUInt64) (by rw [h1]; omega)
  have hb := rel_lshr hy (y := z % w.toUInt64) (by rw [hs]; omega)
  rw [h1] at ha; rw [hs] at hb
  exact rel_or ha hb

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

theorem rel_addSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (addSat s w x y) (IntSpec.addSat s X Y) := by
  rw [addSat, IntSpec.addSat, IntSpec.sat, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_subSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (subSat s w x y) (IntSpec.subSat s X Y) := by
  rw [subSat, IntSpec.subSat, IntSpec.sat, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_max (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (max s w x y) (IntSpec.max s X Y) := by
  cases s
  · exact rel_umax hx hy
  · exact rel_smax h0 hw hx hy

theorem rel_min (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (min s w x y) (IntSpec.min s X Y) := by
  cases s
  · exact rel_umin hx hy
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
  cases s
  · exact hx
  · exact rel_abs h0 hw hx

theorem rel_absDiff (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (absDiff s w x y) (IntSpec.absDiff s X Y) := by
  rw [absDiff, IntSpec.absDiff, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_mulHi (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (mulHi s w x y) (IntSpec.mulHi s X Y) := by
  rw [mulHi, IntSpec.mulHi, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_madHi (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (madHi s w x y z) (IntSpec.madHi s X Y Z) :=
  rel_add hw (rel_mulHi h0 hw s hx hy) hz

theorem rel_madSat (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y)
    (hz : Rel w z Z) : Rel w (madSat s w x y z) (IntSpec.madSat s X Y Z) := by
  rw [madSat, IntSpec.madSat, IntSpec.sat, hx.ival h0 hw, hy.ival h0 hw, hz.ival h0 hw]
  exact rel_ofInt hw _

theorem rel_hadd (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (hadd s w x y) (IntSpec.hadd s X Y) := by
  rw [hadd, IntSpec.hadd, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

theorem rel_rhadd (h0 : 0 < w) (hw : w ≤ 64) (s : Bool) (hx : Rel w x X) (hy : Rel w y Y) :
    Rel w (rhadd s w x y) (IntSpec.rhadd s X Y) := by
  rw [rhadd, IntSpec.rhadd, hx.ival h0 hw, hy.ival h0 hw]; exact rel_ofInt hw _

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


/-! ## Values

The evaluator's entry points. Operands are `Val`s of one integer type, scalars or vectors
(lane by lane). Poison operands give poison, except where LangRef makes them undefined behaviour
(a poison divisor). `undef` operands, widths outside `1..64` (i128) and malformed operands are
`Fault.unsupported`: the checker cannot decide them. -/

namespace V
open IR

@[inline] def unsupported {α : Type} (what : String) : R α := .error (.unsupported what)

@[inline] def okW (w : Nat) : Bool := 0 < w && w ≤ 64

/-- The lanes of a vector operand, `n` copies of a scalar one. -/
def lanes (n : Nat) : Val → Option (Array Val)
  | .vec xs => if xs.size = n then some xs else none
  | .poison (.vec m t) => if m = n then some (Array.replicate n (.poison t)) else none
  | v => some (Array.replicate n v)

/-- The vector length of the operands, if any is a vector. -/
def vecLen (args : Array Val) : Option Nat :=
  args.findSome? fun
    | .vec xs => some xs.size
    | .poison (.vec n _) => some n
    | _ => none

/-- Apply `f` lane by lane when an operand is a vector. -/
def lift (f : Array Val → R Val) (args : Array Val) : R Val :=
  match vecLen args with
  | none => f args
  | some n =>
    match args.mapM (lanes n) with
    | none => unsupported "vector operands of different lengths"
    | some ls => do
      let mut out := #[]
      for i in [0:n] do
        out := out.push (← f (ls.map fun l => l[i]!))
      return .vec out

/-- The width and bits of integer operands of one width; `none` if one is poison. -/
def ints (args : Array Val) : R (Option (Nat × Array UInt64)) := do
  let mut w? : Option Nat := none
  let mut xs := #[]
  let mut pois := false
  for a in args do
    let (w, x?) ← match a with
      | .int w x => pure (w, some x)
      | .poison (.int w) => pure (w, none)
      | .undef _ => unsupported "undef integer operand"
      | _ => unsupported "non-integer operand"
    if !okW w then unsupported s!"i{w}"
    if let some w0 := w? then
      if w0 ≠ w then unsupported "operands of different widths"
    w? := some w
    match x? with
    | some x => xs := xs.push x
    | none => pois := true
  match w? with
  | none => unsupported "no operands"
  | some w => return if pois then none else some (w, xs)

/-- The width of the integer operands (poison included). -/
def width (args : Array Val) : R Nat := do
  match (args[0]? : Option Val) with
  | some (.int w _) | some (.poison (.int w)) => pure w
  | _ => unsupported "non-integer operand"

/-- A pure element-wise operation of result width = operand width: poison in, poison out. -/
def pure1 (f : Nat → Array UInt64 → R Val) (args : Array Val) : R Val :=
  lift (fun a => do
    match ← ints a with
    | some (w, xs) => f w xs
    | none => pure (.poison (.int (← width a)))) args

def binS (op : BinOp) (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  match op with
  | .add => add f w x y
  | .sub => sub f w x y
  | .mul => mul f w x y
  | .and => and w x y
  | .or => or w x y
  | .xor => xor w x y
  | .shl => shl f w x y
  | .lshr => lshr f w x y
  | .ashr => ashr f w x y
  | .udiv => udiv f w x y
  | .urem => urem w x y
  | .sdiv => sdiv f w x y
  | .srem => srem w x y
  | _ => unsupported "float operation on integers"

def isDiv : BinOp → Bool
  | .udiv | .urem | .sdiv | .srem => true
  | _ => false

/-- An integer binary instruction. -/
def binop (op : BinOp) (f : IntFlags) (a b : Val) : R Val :=
  lift (fun args => do
    let (a, b) := (args[0]!, args[1]!)
    match ← ints #[a, b] with
    | some (w, xs) => binS op f w xs[0]! xs[1]!
    | none =>
      let w ← width #[a]
      if isDiv op then
        match b with
        | .poison _ => .error (.poisonUse "divisor")
        | .int _ 0 => .error .divByZero
        | _ => pure (.poison (.int w))
      else pure (.poison (.int w))) #[a, b]

@[inline] def ofBool (b : Bool) : Val := .int 1 (if b then 1 else 0)

def icmpV (p : ICmp) (a b : Val) : R Val :=
  lift (fun args => do
    match ← ints args with
    | some (w, xs) => pure (ofBool (icmp p w xs[0]! xs[1]!))
    | none => pure (.poison (.int 1))) #[a, b]

/-- `select c, a, b` of result type `ty`: `c` is `i1` or a vector of `i1`. The arms may be of any
type; a poison condition gives poison. -/
def select (ty : Ty) (c a b : Val) : R Val :=
  let pick (c a b : Val) (t : Ty) : R Val :=
    match c with
    | .int 1 x => pure (if x != 0 then a else b)
    | .poison _ => pure (.poison t)
    | .undef _ => unsupported "undef select condition"
    | _ => unsupported "select condition"
  match ty, c with
  | .vec n t, .vec _ | .vec n t, .poison (.vec _ _) =>
    match lanes n c, lanes n a, lanes n b with
    | some cs, some as, some bs => do
      let mut out := #[]
      for i in [0:n] do
        out := out.push (← pick cs[i]! as[i]! bs[i]! t)
      return .vec out
    | _, _, _ => unsupported "select operands"
  | _, _ => pick c a b ty

/-- `trunc`, `zext` and `sext` to width `v`. -/
def cast (op : CastOp) (v : Nat) (a : Val) : R Val :=
  lift (fun args => do
    let w ← width args
    if !(okW w && okW v) then unsupported s!"i{w} to i{v}"
    let valid := match op with
      | .trunc => v < w
      | .zext | .sext => w < v
      | _ => false
    if !valid then unsupported "cast widths"
    match ← ints args with
    | none => pure (.poison (.int v))
    | some (w, xs) =>
      pure (.int v (match op with
        | .trunc => trunc v xs[0]!
        | .sext => sext w v xs[0]!
        | _ => xs[0]!))) #[a]

/-- `freeze`: poison and undef become `c` (its low bits). -/
def freeze (c : UInt64) (a : Val) : R Val :=
  lift (fun args =>
    match args[0]! with
    | .int w x => pure (.int w x)
    | .poison (.int w) | .undef (.int w) =>
      if okW w then pure (.int w (c &&& mask w)) else unsupported s!"i{w}"
    | _ => unsupported "freeze of a non-integer") #[a]

/-- An `i1` constant flag operand (`llvm.abs`, `llvm.ctlz`, `air.clz`). -/
def flag (v : Option Val) : R Bool :=
  match v with
  | some (.int 1 x) => pure (x != 0)
  | _ => unsupported "intrinsic flag operand"

def ok1 (w : Nat) (r : UInt64) : R Val := pure (.int w r)

/-- Scalar `llvm.{s,u}{add,sub,mul}.with.overflow` returning `{ iW, i1 }`. -/
def withOverflow1 (b : String) (a : Array Val) : R Val := do
  if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
    unsupported s!"llvm.{b}.with.overflow"
  else
  match ← ints a with
  | none => pure (.agg #[.poison (.int (← width a)), .poison (.int 1)])
  | some (w, xs) =>
    let (x, y) := (xs[0]!, xs[1]!)
    match b with
    | "sadd" => pure (saddo w x y)
    | "uadd" => pure (uaddo w x y)
    | "ssub" => pure (ssubo w x y)
    | "usub" => pure (usubo w x y)
    | "smul" => pure (smulo w x y)
    | "umul" => pure (umulo w x y)
    | _ => unsupported s!"llvm.{b}.with.overflow"

/-- Vector `llvm.{s,u}{add,sub,mul}.with.overflow` returning `{ <n x iW>, <n x i1> }`. -/
def withOverflowVec (b : String) (a : Array Val) (n : Nat) : R Val :=
  if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
    unsupported s!"llvm.{b}.with.overflow"
  else
  match a.mapM (lanes n) with
  | none => unsupported "vector operands of different lengths"
  | some ls => do
    let mut vals := #[]
    let mut ovfs := #[]
    for i in [0:n] do
      match ← withOverflow1 b (ls.map fun l => l[i]!) with
      | .agg xs =>
        if xs.size == 2 then vals := vals.push xs[0]!; ovfs := ovfs.push xs[1]!
        else unsupported s!"llvm.{b}.with.overflow"
      | _ => unsupported s!"llvm.{b}.with.overflow"
    return .agg #[.vec vals, .vec ovfs]

def llvmIntr (base : String) (rest : List String) (args : Array Val) : R Val := do
  let a := args.extract 0 2
  match base, rest with
  | "smax", _ => pure1 (fun w xs => ok1 w (smax w xs[0]! xs[1]!)) a
  | "smin", _ => pure1 (fun w xs => ok1 w (smin w xs[0]! xs[1]!)) a
  | "umax", _ => pure1 (fun w xs => ok1 w (umax xs[0]! xs[1]!)) a
  | "umin", _ => pure1 (fun w xs => ok1 w (umin xs[0]! xs[1]!)) a
  | "abs", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => abs p w xs[0]!) #[a0]
    | none => unsupported "llvm.abs"
  | "ctpop", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (ctpop w xs[0]!)) #[a0]
    | none => unsupported "llvm.ctpop"
  | "ctlz", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => ctlz p w xs[0]!) #[a0]
    | none => unsupported "llvm.ctlz"
  | "cttz", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => cttz p w xs[0]!) #[a0]
    | none => unsupported "llvm.cttz"
  | "bitreverse", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (bitreverse w xs[0]!)) #[a0]
    | none => unsupported "llvm.bitreverse"
  | "bswap", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs =>
        if w % 16 = 0 then ok1 w (bswap w xs[0]!) else unsupported "bswap width") #[a0]
    | none => unsupported "llvm.bswap"
  | "fshl", _ => pure1 (fun w xs => ok1 w (fshl w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "fshr", _ => pure1 (fun w xs => ok1 w (fshr w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "expect", _ =>
    match args[0]? with
    | some a0 => pure a0
    | none => unsupported "llvm.expect"
  | b, "with" :: "overflow" :: _ => do
    if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
      unsupported s!"llvm.{b}.with.overflow"
    else
    match vecLen a with
    | some n => withOverflowVec b a n
    | none =>
      match ← ints a with
      | none => pure (.agg #[.poison (.int (← width a)), .poison (.int 1)])
      | some (w, xs) =>
        let (x, y) := (xs[0]!, xs[1]!)
        match b with
        | "sadd" => pure (saddo w x y)
        | "uadd" => pure (uaddo w x y)
        | "ssub" => pure (ssubo w x y)
        | "usub" => pure (usubo w x y)
        | "smul" => pure (smulo w x y)
        | "umul" => pure (umulo w x y)
        | _ => unsupported s!"llvm.{b}.with.overflow"
  | b, "sat" :: _ =>
    match b with
    | "sadd" => pure1 (fun w xs => ok1 w (addSat true w xs[0]! xs[1]!)) a
    | "uadd" => pure1 (fun w xs => ok1 w (addSat false w xs[0]! xs[1]!)) a
    | "ssub" => pure1 (fun w xs => ok1 w (subSat true w xs[0]! xs[1]!)) a
    | "usub" => pure1 (fun w xs => ok1 w (subSat false w xs[0]! xs[1]!)) a
    | _ => unsupported s!"llvm.{b}.sat"
  | b, _ => unsupported s!"llvm.{b}"

/-- The `i32` operand `v` as a natural number (`extract_bits`, `insert_bits`). -/
def natArg (v : Option Val) : R (Option Nat) :=
  match v with
  | some (.int _ x) => pure (some x.toNat)
  | some (.poison _) => pure none
  | _ => unsupported "bit-field operand"

/-- Scalar `air.extract_bits`. -/
def extractBits1 (s : Bool) (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[1]?, ← natArg args[2]?, ← ints #[args[0]!] with
  | some off, some bits, some (_, xs) =>
    match extractBits s w xs[0]! off bits with
    | some r => ok1 w r
    | none => unsupported "extract_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

/-- Scalar `air.insert_bits`. -/
def insertBits1 (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[2]?, ← natArg args[3]?, ← ints #[args[0]!, args[1]!] with
  | some off, some bits, some (_, xs) =>
    match insertBits w xs[0]! xs[1]! off bits with
    | some r => ok1 w r
    | none => unsupported "insert_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

def airIntr (fam : String) (s : Bool) (args : Array Val) : R Val := do
  let a2 := args.extract 0 2
  let a3 := args.extract 0 3
  match fam with
  | "max" => pure1 (fun w xs => ok1 w (max s w xs[0]! xs[1]!)) a2
  | "min" => pure1 (fun w xs => ok1 w (min s w xs[0]! xs[1]!)) a2
  | "max3" => pure1 (fun w xs => ok1 w (max3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "min3" => pure1 (fun w xs => ok1 w (min3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "median3" => pure1 (fun w xs => ok1 w (median3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "clamp" => pure1 (fun w xs => ok1 w (clamp s w xs[0]! xs[1]! xs[2]!)) a3
  | "abs" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (airAbs s w xs[0]!)) #[a0]
    | none => unsupported "air.abs"
  | "abs_diff" => pure1 (fun w xs => ok1 w (absDiff s w xs[0]! xs[1]!)) a2
  | "popcount" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (ctpop w xs[0]!)) #[a0]
    | none => unsupported "air.popcount"
  | "clz" | "ctz" => do
    -- the `i1` operand: a zero argument is undefined when it is set (as `llvm.ctlz`)
    let p ← if args.size > 1 then flag args[1]? else pure false
    match args[0]? with
    | some a0 =>
      pure1 (fun w xs =>
        if p && xs[0]! == 0 then unsupported s!"air.{fam}(0, true)"
        else ok1 w (if fam == "clz" then clzE w xs[0]! (w - 1) else ctzE w xs[0]! (w - 1)))
        #[a0]
    | none => unsupported s!"air.{fam}"
  | "reverse_bits" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (bitreverse w xs[0]!)) #[a0]
    | none => unsupported "air.reverse_bits"
  | "mul_hi" => pure1 (fun w xs => ok1 w (mulHi s w xs[0]! xs[1]!)) a2
  | "mad_hi" => pure1 (fun w xs => ok1 w (madHi s w xs[0]! xs[1]! xs[2]!)) a3
  | "add_sat" => pure1 (fun w xs => ok1 w (addSat s w xs[0]! xs[1]!)) a2
  | "sub_sat" => pure1 (fun w xs => ok1 w (subSat s w xs[0]! xs[1]!)) a2
  | "mad_sat" => pure1 (fun w xs => ok1 w (madSat s w xs[0]! xs[1]! xs[2]!)) a3
  | "hadd" => pure1 (fun w xs => ok1 w (hadd s w xs[0]! xs[1]!)) a2
  | "rhadd" => pure1 (fun w xs => ok1 w (rhadd s w xs[0]! xs[1]!)) a2
  | "rotate" => pure1 (fun w xs => ok1 w (fshl w xs[0]! xs[0]! xs[1]!)) a2
  | "mul24" => pure1 (fun w xs => ok1 w (mul24 s w xs[0]! xs[1]!)) a2
  | "mad24" => pure1 (fun w xs => ok1 w (mad24 s w xs[0]! xs[1]! xs[2]!)) a3
  | "extract_bits" =>
    match vecLen args with
    | some _ => lift (extractBits1 s) (args.extract 0 3)
    | none => extractBits1 s args
  | "insert_bits" =>
    match vecLen args with
    | some _ => lift insertBits1 (args.extract 0 4)
    | none => insertBits1 args
  | f => unsupported s!"air.{f}"

/-- A call of an integer intrinsic by its full name (`llvm.smax.i32`, `air.min.s.v4i32`). -/
def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest => llvmIntr base rest args
  | "air" :: fam :: rest => airIntr fam (rest.dropLast.contains "s") args
  | _ => unsupported name

end V

/-! ## Wide integers (`64 < w ≤ 128`, e.g. `i128`)

Exact two's-complement arithmetic, comparisons, casts, and core LLVM intrinsics for `Val.wide`.
Kept separate from `Int.V` so the hot 1..64-bit `UInt64` path and its `BitVec` proofs stay untouched. -/

namespace Wide
open AIRLean.IR AIRLean.Sem

def isWide : Val → Bool
  | .wide .. => true
  | .poison (.int w) | .undef (.int w) => okWide w
  | .poison (.vec _ (.int w)) | .undef (.vec _ (.int w)) => okWide w
  | .vec es => es.attach.any fun ⟨e, _⟩ => isWide e
  | _ => false

def hasWide (args : Array Val) : Bool := args.any isWide

private def sminVal (w : Nat) : Int := -(2 ^ (w - 1) : Int)
private def smaxVal (w : Nat) : Int := (2 ^ (w - 1) : Int) - 1
private def umaxVal (w : Nat) : Nat := 2 ^ w - 1

/-- Scalar binary operation on two `w`-bit wide integers (`64 < w ≤ 128`). -/
def binS (op : BinOp) (f : IntFlags) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : R Val :=
  let ua := wideToNat w lo1 hi1
  let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1
  let sb := wideToInt w lo2 hi2
  let hiMask := mask (w - 64)
  let pois := pure (.poison (.int w))
  let checkSigned (s : Int) : R Val :=
    if f.nsw && (s < sminVal w || s > smaxVal w) then pois else pure (wideOfInt w s)
  match op with
  | .add =>
    let u := ua + ub
    let s := sa + sb
    if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfNat w u)
  | .sub =>
    let s := sa - sb
    if (f.nuw && ua < ub) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfInt w s)
  | .mul =>
    let u := ua * ub
    let s := sa * sb
    if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfNat w u)
  | .and => pure (.wide w (lo1 &&& lo2) ((hi1 &&& hi2) &&& hiMask))
  | .or  => pure (.wide w (lo1 ||| lo2) ((hi1 ||| hi2) &&& hiMask))
  | .xor => pure (.wide w (lo1 ^^^ lo2) ((hi1 ^^^ hi2) &&& hiMask))
  | .shl =>
    if ub ≥ w then pois
    else
      let u := ua <<< ub
      let s := sa * (2 ^ ub : Int)
      if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
      else pure (wideOfNat w u)
  | .lshr =>
    if ub ≥ w then pois
    else if f.exact && ua % (2 ^ ub) ≠ 0 then pois
    else pure (wideOfNat w (ua >>> ub))
  | .ashr =>
    if ub ≥ w then pois
    else if f.exact && ua % (2 ^ ub) ≠ 0 then pois
    else pure (wideOfInt w (Int.ediv sa (2 ^ ub : Int)))
  | .udiv =>
    if ub == 0 then .error .divByZero
    else if f.exact && ua % ub ≠ 0 then pois
    else pure (wideOfNat w (ua / ub))
  | .urem =>
    if ub == 0 then .error .divByZero
    else pure (wideOfNat w (ua % ub))
  | .sdiv =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else if f.exact && sa.tmod sb ≠ 0 then pois
    else checkSigned (sa.tdiv sb)
  | .srem =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else pure (wideOfInt w (sa.tmod sb))
  | _ => .error (.unsupported "float operation on wide integers")

/-- Comparison of two `w`-bit wide integers. -/
def icmp (p : ICmp) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  let ua := wideToNat w lo1 hi1
  let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1
  let sb := wideToInt w lo2 hi2
  match p with
  | .eq  => ua == ub
  | .ne  => ua != ub
  | .ugt => ua > ub
  | .uge => ua ≥ ub
  | .ult => ua < ub
  | .ule => ua ≤ ub
  | .sgt => sa > sb
  | .sge => sa ≥ sb
  | .slt => sa < sb
  | .sle => sa ≤ sb

/-- Scalar integer binary op handling `.wide` and poison operands (for `MonitorDriver`). -/
def binop (op : BinOp) (f : IntFlags) (a b : Val) : R Val :=
  V.lift (fun args =>
    match args[0]!, args[1]! with
    | .wide w lo1 hi1, .wide w' lo2 hi2 =>
      if w == w' && okWide w then binS op f w lo1 hi1 lo2 hi2
      else .error (.unsupported "wide integer operands of different widths")
    | .wide w _ _, .poison (.int w') =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op then .error (.poisonUse "divisor") else pure (.poison (.int w))
    | .poison (.int w), .wide w' lo2 hi2 =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op && wideToNat w lo2 hi2 == 0 then .error .divByZero
      else pure (.poison (.int w))
    | .poison (.int w), .poison (.int w') =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op then .error (.poisonUse "divisor") else pure (.poison (.int w))
    | _, _ => .error (.unsupported "wide integer binary operands")) #[a, b]

/-- Comparison handling `.wide` and poison operands (for `MonitorDriver`). -/
def icmpV (p : ICmp) (a b : Val) : R Val :=
  V.lift (fun args =>
    match args[0]!, args[1]! with
    | .wide w lo1 hi1, .wide w' lo2 hi2 =>
      if w == w' && okWide w then pure (V.ofBool (icmp p w lo1 hi1 lo2 hi2))
      else .error (.unsupported "wide icmp of different widths")
    | .wide w _ _, .poison (.int w') | .poison (.int w), .wide w' _ _
    | .poison (.int w), .poison (.int w') =>
      if w == w' then pure (.poison (.int 1))
      else .error (.unsupported "wide icmp of different widths")
    | _, _ => .error (.unsupported "wide icmp operands")) #[a, b]

/-- Scalar cast (`zext`/`sext`/`trunc`) where source or destination is wide (`64 < w ≤ 128`). -/
def cast1 (op : CastOp) (srcW dstW : Nat) (x : Val) : R Val :=
  let okS := 0 < srcW && srcW ≤ 128
  let okD := 0 < dstW && dstW ≤ 128
  if !(okS && okD) then .error (.unsupported s!"i{srcW} to i{dstW}")
  else match op, x with
  | .zext, .int w a =>
    if w == srcW && w < dstW && okWide dstW then pure (.wide dstW (a &&& mask w) 0)
    else .error (.unsupported "zext widths")
  | .sext, .int w a =>
    if w == srcW && w < dstW && okWide dstW then
      let u := (a &&& mask w).toNat
      let sv : Int := if u ≥ 2 ^ (w - 1) then (u : Int) - (2 ^ w : Int) else u
      pure (wideOfInt dstW sv)
    else .error (.unsupported "sext widths")
  | .trunc, .wide w lo hi =>
    if w == srcW && dstW < w && dstW ≤ 64 then pure (.int dstW (lo &&& mask dstW))
    else if w == srcW && dstW < w && okWide dstW then
      pure (wideOfNat dstW (wideToNat w lo hi))
    else .error (.unsupported "trunc widths")
  | .zext, .wide w lo hi =>
    if w == srcW && w < dstW && okWide dstW then pure (wideOfNat dstW (wideToNat w lo hi))
    else .error (.unsupported "zext widths")
  | .sext, .wide w lo hi =>
    if w == srcW && w < dstW && okWide dstW then pure (wideOfInt dstW (wideToInt w lo hi))
    else .error (.unsupported "sext widths")
  | _, .poison (.int w) =>
    let valid := match op with | .trunc => dstW < w | .zext | .sext => w < dstW | _ => false
    if w == srcW && valid then pure (.poison (.int dstW))
    else .error (.unsupported "cast widths")
  | _, _ => .error (.unsupported "wide integer cast operands")

/-- Vector/scalar cast handling wide integers (for `MonitorDriver`). -/
def cast (op : CastOp) (dstW : Nat) (a : Val) : R Val :=
  V.lift (fun args =>
    match args[0]! with
    | .wide w lo hi => cast1 op w dstW (.wide w lo hi)
    | .int w b => cast1 op w dstW (.int w b)
    | .poison (.int w) => cast1 op w dstW (.poison (.int w))
    | _ => .error (.unsupported "wide integer cast operands")) #[a]

private def ctpopNat (w x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc + 1 else acc) 0

private def ctlzNat (w x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if (x >>> k) &&& 1 == 1 then acc else go k (acc + 1)
  go w 0

private def cttzNat (w x : Nat) : Nat :=
  let rec go (i : Nat) : Nat → Nat
    | 0 => w
    | k + 1 => if (x >>> i) &&& 1 == 1 then i else go (i + 1) k
  go 0 w

private def bitrevNat (w x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc ||| (1 <<< (w - 1 - i)) else acc) 0

private def bswapNat (w x : Nat) : Nat :=
  let nb := w / 8
  (List.range nb).foldl (fun acc i =>
    let b := (x >>> (8 * i)) &&& 0xFF
    acc ||| (b <<< (8 * (nb - 1 - i)))) 0

private def widePair (v : Val) : Option (Nat × Nat × Int) :=
  match v with
  | .wide w lo hi => if okWide w then some (w, wideToNat w lo hi, wideToInt w lo hi) else none
  | _ => none

private def wideWidth (v : Val) : Option Nat :=
  match v with
  | .wide w _ _ | .poison (.int w) => if okWide w then some w else none
  | _ => none

/-- Validate wide-integer operands of one width (`64 < w ≤ 128`): returns `(w, none)` when all
operands are well-typed wide integers/poison of matching width and at least one is poison, or
`(w, some pairs)` when none is poison. Rejects `.undef`, non-integers, invalid widths, and width
mismatches. -/
private def wideInts (what : String) (args : Array Val) : R (Nat × Option (Array (Nat × Int))) := do
  let mut w? : Option Nat := none
  let mut xs : Array (Nat × Int) := #[]
  let mut pois := false
  for a in args do
    let (w, x?) ← match a with
      | .wide w lo hi =>
        if okWide w then pure (w, some (wideToNat w lo hi, wideToInt w lo hi))
        else .error (.unsupported what)
      | .poison (.int w) =>
        if okWide w then pure (w, none)
        else .error (.unsupported what)
      | _ => .error (.unsupported what)
    if let some w0 := w? then
      if w0 != w then .error (.unsupported what)
    w? := some w
    match x? with
    | some x => xs := xs.push x
    | none => pois := true
  match w? with
  | none => .error (.unsupported what)
  | some w => return (w, if pois then none else some xs)

/-- Core LLVM integer intrinsics on wide integers (`64 < w ≤ 128`). -/
def llvmIntr1 (base : String) (rest : List String) (args : Array Val) : R Val := do
  match base, rest with
  | "expect", _ =>
    match args[0]? with
    | some v => pure v
    | none => .error (.unsupported "llvm.expect")
  | "smax", _ | "smin", _ | "umax", _ | "umin", _ =>
    let what := s!"llvm.{base}"
    match args[0]?, args[1]? with
    | some a, some b =>
      match ← wideInts what #[a, b] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        pure (match base with
          | "smax" => wideOfInt w (if sa ≥ sb then sa else sb)
          | "smin" => wideOfInt w (if sa ≤ sb then sa else sb)
          | "umax" => wideOfNat w (if ua ≥ ub then ua else ub)
          | _      => wideOfNat w (if ua ≤ ub then ua else ub))
    | _, _ => .error (.unsupported what)
  | "abs", _ =>
    let p ← V.flag args[1]?
    match args[0]? with
    | some a => match widePair a with
      | some (w, _, sa) =>
        if p && sa == sminVal w then pure (.poison (.int w))
        else pure (wideOfNat w sa.natAbs)
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported "llvm.abs")
    | none => .error (.unsupported "llvm.abs")
  | "ctpop", _ | "bitreverse", _ | "bswap", _ =>
    match args[0]? with
    | some a => match widePair a with
      | some (w, ua, _) =>
        match base with
        | "ctpop" => pure (wideOfNat w (ctpopNat w ua))
        | "bitreverse" => pure (wideOfNat w (bitrevNat w ua))
        | _ => if w % 16 == 0 then pure (wideOfNat w (bswapNat w ua))
               else .error (.unsupported "bswap width")
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported s!"llvm.{base}")
    | none => .error (.unsupported s!"llvm.{base}")
  | "ctlz", _ | "cttz", _ =>
    let p ← V.flag args[1]?
    match args[0]? with
    | some a => match widePair a with
      | some (w, ua, _) =>
        if p && ua == 0 then pure (.poison (.int w))
        else pure (wideOfNat w (if base == "ctlz" then ctlzNat w ua else cttzNat w ua))
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported s!"llvm.{base}")
    | none => .error (.unsupported s!"llvm.{base}")
  | "fshl", _ | "fshr", _ =>
    let what := s!"llvm.{base}"
    match args[0]?, args[1]?, args[2]? with
    | some a, some b, some c =>
      match ← wideInts what #[a, b, c] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, _) := xs[0]!
        let (ub, _) := xs[1]!
        let (uc, _) := xs[2]!
        let sh := uc % w
        let cat := (ua <<< w) ||| ub
        let r := if base == "fshl" then (cat <<< sh) >>> w else cat >>> sh
        pure (wideOfNat w r)
    | _, _, _ => .error (.unsupported what)
  | b, "with" :: "overflow" :: _ =>
    let what := s!"llvm.{b}.with.overflow"
    if !["uadd", "sadd", "usub", "ssub", "umul", "smul"].contains b then
      .error (.unsupported what)
    else match args[0]?, args[1]? with
    | some x, some y =>
      match ← wideInts what #[x, y] with
      | (w, none) => pure (.agg #[.poison (.int w), .poison (.int 1)])
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        let (res, ovf) : Val × Bool := match b with
          | "uadd" => (wideOfNat w (ua + ub), decide (ua + ub ≥ 2 ^ w))
          | "sadd" => (wideOfInt w (sa + sb), decide (sa + sb < sminVal w || sa + sb > smaxVal w))
          | "usub" => (wideOfInt w ((ua : Int) - ub), decide (ua < ub))
          | "ssub" => (wideOfInt w (sa - sb), decide (sa - sb < sminVal w || sa - sb > smaxVal w))
          | "umul" => (wideOfNat w (ua * ub), decide (ua * ub ≥ 2 ^ w))
          | _      => (wideOfInt w (sa * sb), decide (sa * sb < sminVal w || sa * sb > smaxVal w))
        pure (.agg #[res, V.ofBool ovf])
    | _, _ => .error (.unsupported what)
  | b, "sat" :: _ =>
    let what := s!"llvm.{b}.sat"
    if !["uadd", "usub", "sadd", "ssub"].contains b then
      .error (.unsupported what)
    else match args[0]?, args[1]? with
    | some x, some y =>
      match ← wideInts what #[x, y] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        match b with
        | "uadd" => pure (wideOfNat w (if ua + ub ≤ umaxVal w then ua + ub else umaxVal w))
        | "usub" => pure (wideOfNat w (if ua < ub then 0 else ua - ub))
        | "sadd" =>
          let s := sa + sb
          pure (wideOfInt w (if s < sminVal w then sminVal w else if s > smaxVal w then smaxVal w else s))
        | _ =>
          let s := sa - sb
          pure (wideOfInt w (if s < sminVal w then sminVal w else if s > smaxVal w then smaxVal w else s))
    | _, _ => .error (.unsupported what)
  | b, _ => .error (.unsupported s!"llvm.{b}")

def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest =>
    match rest with
    | "with" :: "overflow" :: _ =>
      match V.vecLen (args.extract 0 2) with
      | some n =>
        match (args.extract 0 2).mapM (V.lanes n) with
        | none => .error (.unsupported "vector operands of different lengths")
        | some ls => do
          let mut vals := #[]
          let mut ovfs := #[]
          for i in [0:n] do
            match ← llvmIntr1 base rest (ls.map fun l => l[i]!) with
            | .agg xs =>
              if xs.size == 2 then vals := vals.push xs[0]!; ovfs := ovfs.push xs[1]!
              else .error (.unsupported name)
            | _ => .error (.unsupported name)
          return .agg #[.vec vals, .vec ovfs]
      | none => llvmIntr1 base rest args
    | _ =>
      if base == "abs" || base == "ctlz" || base == "cttz" then
        match args[0]? with
        | none => .error (.unsupported name)
        | some a0 =>
          match V.vecLen #[a0] with
          | some n => do
            let p ← V.flag args[1]?
            let flg : Val := .int 1 (if p then 1 else 0)
            match V.lanes n a0 with
            | some ls => .vec <$> ls.mapM fun x => llvmIntr1 base rest #[x, flg]
            | none => .error (.unsupported name)
          | none => llvmIntr1 base rest args
      else V.lift (llvmIntr1 base rest) args
  | _ => .error (.unsupported name)

end Wide

end AIRLean.Sem.Int
