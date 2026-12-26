/-!
# Narrow arithmetic of zero-extended values (`Symb/Narrow.lean`)

Proves that Stage C's narrowed operations on zero-extended bit-vectors (`narrow_add`, `narrow_mul`,
`narrow_shl`, `narrow_udiv`, `narrow_urem`, `narrow_and`, `narrow_or`, `narrow_xor`, `narrow_lshr`,
`narrow_sub`, `narrow_eq`, `narrow_ult`, `narrow_ule`, `narrow_slt`, `narrow_sle`, `udiv_twoPow`,
`urem_twoPow`, `ult_of_lt_pow`) agree with the full-width operations.
-/

namespace AIRLean.Symb.Narrow

theorem toNat_setWidth_of_lt {w k : Nat} (u : BitVec w) (h : u.toNat < 2 ^ k) :
    (u.setWidth k).toNat = u.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem pow_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem ext_eq {w k : Nat} (hk : k ≤ w) (r : BitVec k) (x : BitVec w) (hr : r.toNat = x.toNat) :
    r.setWidth w = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (pow_le_of_le hk)), hr])

theorem narrow_add {w a b k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a) (hv : v.toNat < 2 ^ b)
    (hab : max a b + 1 ≤ k) (hk : k ≤ w) : (u.setWidth k + v.setWidth k).setWidth w = u + v := by
  have h2 := pow_le_of_le hab; rw [Nat.pow_succ] at h2
  have := pow_le_of_le (Nat.le_max_left a b); have := pow_le_of_le (Nat.le_max_right a b); have := pow_le_of_le hk
  exact ext_eq hk _ _ (by rw [BitVec.toNat_add, BitVec.toNat_add, toNat_setWidth_of_lt u (by omega), toNat_setWidth_of_lt v (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])

theorem narrow_mul {w a b k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a) (hv : v.toNat < 2 ^ b)
    (hab : a + b ≤ k) (hk : k ≤ w) : (u.setWidth k * v.setWidth k).setWidth w = u * v := by
  have h1 : u.toNat * v.toNat < 2 ^ (a + b) := by
    rw [Nat.pow_add]
    rcases Nat.eq_zero_or_pos v.toNat with h0 | h0
    · rw [h0, Nat.mul_zero]; exact Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu h0) (Nat.mul_le_mul_left _ (Nat.le_of_lt hv))
  have hp := Nat.lt_of_lt_of_le h1 (pow_le_of_le hab); have := pow_le_of_le hk
  exact ext_eq hk _ _ (by rw [BitVec.toNat_mul, BitVec.toNat_mul,
    toNat_setWidth_of_lt u (Nat.lt_of_lt_of_le hu (pow_le_of_le (by omega))),
    toNat_setWidth_of_lt v (Nat.lt_of_lt_of_le hv (pow_le_of_le (by omega))),
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)])

theorem narrow_shl {w a c k : Nat} (u : BitVec w) (hu : u.toNat < 2 ^ a) (hac : a + c ≤ k)
    (hk : k ≤ w) : (u.setWidth k <<< c).setWidth w = u <<< c := by
  have hp : u.toNat <<< c < 2 ^ k := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_lt_of_le (by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos c)) (pow_le_of_le hac)
  have := pow_le_of_le hk
  exact ext_eq hk _ _ (by rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    toNat_setWidth_of_lt u (Nat.lt_of_lt_of_le hu (pow_le_of_le (by omega))),
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega)])

private theorem narrow_bin_nat {w k : Nat} (f : ∀ {n}, BitVec n → BitVec n → BitVec n) (g : Nat → Nat → Nat)
    (hfg : ∀ {n} (a b : BitVec n), (f a b).toNat = g a.toNat b.toNat)
    (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (f (u.setWidth k) (v.setWidth k)).setWidth w = f u v :=
  ext_eq hk _ _ (by rw [hfg, hfg, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv])

theorem narrow_udiv {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k / v.setWidth k).setWidth w = u / v := narrow_bin_nat (· / ·) (· / ·) (fun _ _ => BitVec.toNat_udiv) u v hu hv hk

theorem smtUDiv_of_ne {w : Nat} (u v : BitVec w) (hv : v ≠ 0#w) : u.smtUDiv v = u / v := by simp [BitVec.smtUDiv, hv]

theorem narrow_urem {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k % v.setWidth k).setWidth w = u % v := narrow_bin_nat (· % ·) (· % ·) (fun _ _ => BitVec.toNat_umod) u v hu hv hk

theorem narrow_and {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k &&& v.setWidth k).setWidth w = u &&& v := narrow_bin_nat (· &&& ·) (· &&& ·) (fun a b => BitVec.toNat_and a b) u v hu hv hk

theorem narrow_or {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k ||| v.setWidth k).setWidth w = u ||| v := narrow_bin_nat (· ||| ·) (· ||| ·) (fun a b => BitVec.toNat_or a b) u v hu hv hk

theorem narrow_xor {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k ^^^ v.setWidth k).setWidth w = u ^^^ v := narrow_bin_nat (· ^^^ ·) (· ^^^ ·) (fun a b => BitVec.toNat_xor a b) u v hu hv hk

theorem narrow_lshr {w k : Nat} (u : BitVec w) (c : Nat) (hu : u.toNat < 2 ^ k) (hk : k ≤ w) :
    (u.setWidth k >>> c).setWidth w = u >>> c :=
  ext_eq hk _ _ (by rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_setWidth_of_lt u hu])

theorem narrow_ult {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k).ult (v.setWidth k) = u.ult v := by simp only [BitVec.ult, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_ule {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k).ule (v.setWidth k) = u.ule v := by simp only [BitVec.ule, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv]

theorem narrow_eq {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k) :
    (u.setWidth k == v.setWidth k) = (u == v) := by
  by_cases h : u = v
  · subst h; simp
  · have hne : u.setWidth k ≠ v.setWidth k := fun he =>
      h (BitVec.eq_of_toNat_eq (by rw [← toNat_setWidth_of_lt u hu, ← toNat_setWidth_of_lt v hv, he]))
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

theorem ult_of_lt_pow {w a : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ a) (hv : 2 ^ a - 1 < v.toNat) :
    u.ult v = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega

theorem udiv_twoPow {w : Nat} (u : BitVec w) (j : Nat) (hj : j < w) : u / BitVec.ofNat w (2 ^ j) = u >>> j :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj), Nat.shiftRight_eq_div_pow])

theorem urem_twoPow {w : Nat} (u : BitVec w) (j : Nat) (hj : j < w) :
    u % BitVec.ofNat w (2 ^ j) = u &&& BitVec.ofNat w (2 ^ j - 1) :=
  BitVec.eq_of_toNat_eq (by
    have hp := Nat.pow_lt_pow_right (by omega : 1 < 2) hj
    have hp1 : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ w), Nat.and_two_pow_sub_one_eq_mod])

theorem narrow_sub {w k : Nat} (u v : BitVec w) (hu : u.toNat < 2 ^ k) (hv : v.toNat < 2 ^ k)
    (hvu : v.toNat ≤ u.toNat) (hk : k ≤ w) : (u.setWidth k - v.setWidth k).setWidth w = u - v := by
  have := pow_le_of_le hk
  have hsub : ∀ p, u.toNat < p → (p - v.toNat + u.toNat) % p = u.toNat - v.toNat := fun p hp => by
    rw [show p - v.toNat + u.toNat = (u.toNat - v.toNat) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ext_eq hk _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_setWidth_of_lt u hu, toNat_setWidth_of_lt v hv,
    hsub (2 ^ k) hu, hsub (2 ^ w) (by omega)])

theorem toInt_of_lt_half {w : Nat} (x : BitVec w) (hw : 0 < w) (hx : x.toNat < 2 ^ (w - 1)) :
    x.toInt = (x.toNat : Int) := by
  have : 2 ^ w = 2 * 2 ^ (w - 1) := by cases w with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * x.toNat < 2 ^ w by omega]

private theorem narrow_scmp {w k : Nat} (u v : BitVec w) (hk0 : 0 < k) (hk : k ≤ w)
    (hu : u.toNat < 2 ^ (k - 1)) (hv : v.toNat < 2 ^ (k - 1)) :
    (u.setWidth k).toInt = u.toInt ∧ (v.setWidth k).toInt = v.toInt := by
  have := pow_le_of_le (by omega : k - 1 ≤ k); have := pow_le_of_le (by omega : k - 1 ≤ w - 1)
  have hu' := toNat_setWidth_of_lt (k := k) u (by omega); have hv' := toNat_setWidth_of_lt (k := k) v (by omega)
  exact ⟨by rw [toInt_of_lt_half _ hk0 (by omega), toInt_of_lt_half _ (by omega) (by omega), hu'],
         by rw [toInt_of_lt_half _ hk0 (by omega), toInt_of_lt_half _ (by omega) (by omega), hv']⟩

theorem narrow_slt {w k : Nat} (u v : BitVec w) (hk0 : 0 < k) (hk : k ≤ w)
    (hu : u.toNat < 2 ^ (k - 1)) (hv : v.toNat < 2 ^ (k - 1)) :
    (u.setWidth k).slt (v.setWidth k) = u.slt v := by
  obtain ⟨h1, h2⟩ := narrow_scmp u v hk0 hk hu hv; simp only [BitVec.slt, h1, h2]

theorem narrow_sle {w k : Nat} (u v : BitVec w) (hk0 : 0 < k) (hk : k ≤ w)
    (hu : u.toNat < 2 ^ (k - 1)) (hv : v.toNat < 2 ^ (k - 1)) :
    (u.setWidth k).sle (v.setWidth k) = u.sle v := by
  obtain ⟨h1, h2⟩ := narrow_scmp u v hk0 hk hu hv; simp only [BitVec.sle, h1, h2]

end AIRLean.Symb.Narrow
