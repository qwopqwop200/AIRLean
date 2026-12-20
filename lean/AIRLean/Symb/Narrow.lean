/-!
# Narrow arithmetic of zero-extended values (stage C's term builder, `airlean/symb/bv.py`)

The search's term builder computes an operation whose operands are zero extensions or constants
at the width its result needs, and zero-extends the result (`bv._narrow`): a sum of values below
`2^a` and `2^b` at `max a b + 1` bits, a product at `a + b` bits, `x <<< c` at `a + c` bits, a
quotient by a nonzero value or a remainder at the operands' width, a comparison at the operands'
width. It also turns a division by `2^j` into a shift and a remainder into a mask. Every query
the search sends to `symbcheck`, and every row it enumerates, is over such terms: these theorems
say the narrow term has the wide term's value, so an answer about it is one about the wide
operation. `u.setWidth k` is the Python `_low(t, k)` (exact: `u < 2^k`), `(...).setWidth w` the
zero extension back. Linked to the Python by `tests/symb/test_symb.py`
(`test_narrowed_operations_mean_the_wide_ones`, every value of 1-, 3- and 4-bit inputs).
-/

namespace AIRLean.Symb.Narrow

theorem toNat_setWidth_of_lt {w k : Nat} (u : BitVec w) (h : u.toNat < 2 ^ k) :
    (u.setWidth k).toNat = u.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem pow_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- A `k`-bit result, zero-extended to `w ≥ k` bits, with the value of `x` is `x`. -/
theorem ext_eq {w k : Nat} (hk : k ≤ w) (r : BitVec k) (x : BitVec w) (hr : r.toNat = x.toNat) :
    r.setWidth w = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (pow_le_of_le hk)), hr]

theorem narrow_add {w a b k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a) (hv : v.toNat < 2 ^ b)
    (hab : max a b + 1 ≤ k) (hk : k ≤ w) :
    (u.setWidth k + v.setWidth k).setWidth w = u + v := by
  have hs : u.toNat + v.toNat < 2 ^ k := by
    have h2 : 2 ^ (max a b + 1) ≤ 2 ^ k := pow_le_of_le hab
    have ha' : 2 ^ a ≤ 2 ^ max a b := pow_le_of_le (Nat.le_max_left a b)
    have hb' : 2 ^ b ≤ 2 ^ max a b := pow_le_of_le (Nat.le_max_right a b)
    rw [Nat.pow_succ] at h2
    omega
  have hw : 2 ^ k ≤ 2 ^ w := pow_le_of_le hk
  apply ext_eq hk
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_setWidth_of_lt u (by omega),
    toNat_setWidth_of_lt v (by omega), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]

theorem narrow_mul {w a b k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a) (hv : v.toNat < 2 ^ b)
    (hab : a + b ≤ k) (hk : k ≤ w) :
    (u.setWidth k * v.setWidth k).setWidth w = u * v := by
  have hp : u.toNat * v.toNat < 2 ^ k := by
    have h1 : u.toNat * v.toNat < 2 ^ a * 2 ^ b := by
      rcases Nat.eq_zero_or_pos v.toNat with h0 | h0
      · rw [h0, Nat.mul_zero]; exact Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu h0)
          (Nat.mul_le_mul_left _ (Nat.le_of_lt hv))
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (pow_le_of_le hab)
  have hw : 2 ^ k ≤ 2 ^ w := pow_le_of_le hk
  have hu' : u.toNat < 2 ^ k :=
    Nat.lt_of_lt_of_le hu (pow_le_of_le (by omega))
  have hv' : v.toNat < 2 ^ k :=
    Nat.lt_of_lt_of_le hv (pow_le_of_le (by omega))
  apply ext_eq hk
  rw [BitVec.toNat_mul, BitVec.toNat_mul, toNat_setWidth_of_lt u hu', toNat_setWidth_of_lt v hv',
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]

theorem narrow_shl {w a c k : Nat} (u : BitVec w) (hu : u.toNat < 2 ^ a) (hac : a + c ≤ k)
    (hk : k ≤ w) : (u.setWidth k <<< c).setWidth w = u <<< c := by
  have hp : u.toNat <<< c < 2 ^ k := by
    rw [Nat.shiftLeft_eq]
    have h1 : u.toNat * 2 ^ c < 2 ^ a * 2 ^ c :=
      Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos c)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (pow_le_of_le hac)
  have hw : 2 ^ k ≤ 2 ^ w := pow_le_of_le hk
  have hu' : u.toNat < 2 ^ k := Nat.lt_of_lt_of_le hu (pow_le_of_le (by omega))
  apply ext_eq hk
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_setWidth_of_lt u hu',
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)]

theorem narrow_udiv {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hk : k ≤ w) : (u.setWidth k / v.setWidth k).setWidth w = u / v := by
  apply ext_eq hk
  rw [BitVec.toNat_udiv, BitVec.toNat_udiv, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

/-- The SMT-LIB quotient (`Node.sem`'s `udiv`) by a nonzero divisor is Lean's. -/
theorem smtUDiv_of_ne {w : Nat} (u v : BitVec w) (hv : v ≠ 0#w) : u.smtUDiv v = u / v := by
  simp [BitVec.smtUDiv, hv]

theorem narrow_urem {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hk : k ≤ w) : (u.setWidth k % v.setWidth k).setWidth w = u % v := by
  apply ext_eq hk
  rw [BitVec.toNat_umod, BitVec.toNat_umod, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_ult {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k).ult (v.setWidth k) = u.ult v := by
  simp only [BitVec.ult, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_ule {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k).ule (v.setWidth k) = u.ule v := by
  simp only [BitVec.ule, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_eq {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k == v.setWidth k) = (u == v) := by
  rcases Bool.eq_false_or_eq_true (u == v) with h | h
  · rw [h, beq_iff_eq]; rw [beq_iff_eq] at h; rw [h]
  · rw [h]
    simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
    intro he
    apply h
    apply BitVec.eq_of_toNat_eq
    rw [← toNat_setWidth_of_lt u hu, ← toNat_setWidth_of_lt v hv, he]

/-- A comparison with a constant the other side cannot reach is decided. -/
theorem ult_of_lt_pow {w a : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a)
    (hv : 2 ^ a - 1 < v.toNat) : u.ult v = true := by
  simp only [BitVec.ult, decide_eq_true_eq]
  omega

theorem udiv_twoPow {w : Nat} (u : BitVec w) (j : Nat) (hj : j < w) :
    u / BitVec.ofNat w (2 ^ j) = u >>> j := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by omega) hj
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow]

theorem urem_twoPow {w : Nat} (u : BitVec w) (j : Nat) (hj : j < w) :
    u % BitVec.ofNat w (2 ^ j) = u &&& BitVec.ofNat w (2 ^ j - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by omega) hj
  rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (show 2 ^ j - 1 < 2 ^ w by have := Nat.two_pow_pos w; omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem narrow_and {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hk : k ≤ w) : (u.setWidth k &&& v.setWidth k).setWidth w = u &&& v := by
  apply ext_eq hk
  rw [BitVec.toNat_and, BitVec.toNat_and, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_or {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hk : k ≤ w) : (u.setWidth k ||| v.setWidth k).setWidth w = u ||| v := by
  apply ext_eq hk
  rw [BitVec.toNat_or, BitVec.toNat_or, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_xor {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hk : k ≤ w) : (u.setWidth k ^^^ v.setWidth k).setWidth w = u ^^^ v := by
  apply ext_eq hk
  rw [BitVec.toNat_xor, BitVec.toNat_xor, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_lshr {w k : Nat} (u : BitVec w) (c : Nat) (hu : u.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k >>> c).setWidth w = u >>> c := by
  apply ext_eq hk
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_setWidth_of_lt u hu]

theorem narrow_sub {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hvu : v.toNat ≤ u.toNat) (hk : k ≤ w) :
    (u.setWidth k - v.setWidth k).setWidth w = u - v := by
  have hw : 2 ^ k ≤ 2 ^ w := pow_le_of_le hk
  apply ext_eq hk
  rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]
  have h1 : (2 ^ k - v.toNat + u.toNat) % 2 ^ k = u.toNat - v.toNat := by
    rw [show 2 ^ k - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 ^ w - v.toNat + u.toNat) % 2 ^ w = u.toNat - v.toNat := by
    rw [show 2 ^ w - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

theorem toInt_of_lt_half {w : Nat} (x : BitVec w) (hw : 0 < w) (hx : x.toNat < 2 ^ (w - 1)) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ w := by
    have : 2 ^ w = 2 * 2 ^ (w - 1) := by
      cases w with
      | zero => omega
      | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  simp [h2]

theorem narrow_slt {w k : Nat} (u v : BitVec w) (hk0 : 0 < k) (hk : k ≤ w)
    (hu : u.toNat < 2 ^ (k - 1)) (hv : v.toNat < 2 ^ (k - 1)) :
    (u.setWidth k).slt (v.setWidth k) = u.slt v := by
  have hpow : 2 ^ (k - 1) ≤ 2 ^ k := pow_le_of_le (by omega)
  have hpowW : 2 ^ (k - 1) ≤ 2 ^ (w - 1) := pow_le_of_le (by omega)
  have hu' : (u.setWidth k).toNat = u.toNat := toNat_setWidth_of_lt u (by omega)
  have hv' : (v.setWidth k).toNat = v.toNat := toNat_setWidth_of_lt v (by omega)
  simp only [BitVec.slt]
  rw [toInt_of_lt_half (u.setWidth k) hk0 (by omega),
      toInt_of_lt_half (v.setWidth k) hk0 (by omega),
      toInt_of_lt_half u (by omega) (by omega),
      toInt_of_lt_half v (by omega) (by omega), hu', hv']

theorem narrow_sle {w k : Nat} (u v : BitVec w) (hk0 : 0 < k) (hk : k ≤ w)
    (hu : u.toNat < 2 ^ (k - 1)) (hv : v.toNat < 2 ^ (k - 1)) :
    (u.setWidth k).sle (v.setWidth k) = u.sle v := by
  have hpow : 2 ^ (k - 1) ≤ 2 ^ k := pow_le_of_le (by omega)
  have hpowW : 2 ^ (k - 1) ≤ 2 ^ (w - 1) := pow_le_of_le (by omega)
  have hu' : (u.setWidth k).toNat = u.toNat := toNat_setWidth_of_lt u (by omega)
  have hv' : (v.setWidth k).toNat = v.toNat := toNat_setWidth_of_lt v (by omega)
  simp only [BitVec.sle]
  rw [toInt_of_lt_half (u.setWidth k) hk0 (by omega),
      toInt_of_lt_half (v.setWidth k) hk0 (by omega),
      toInt_of_lt_half u (by omega) (by omega),
      toInt_of_lt_half v (by omega) (by omega), hu', hv']

end AIRLean.Symb.Narrow
