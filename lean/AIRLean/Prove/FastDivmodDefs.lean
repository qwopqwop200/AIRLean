namespace AIRLean.Prove.FastDivmod

def fastDivCheckB (d m s : Nat) : Bool :=
  decide (0 < d) && decide (2 ^ (32 + s) ≤ d * m) &&
  decide ((2 ^ 32 - 1) * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s))

def fastDivBV32CheckB (d m s : Nat) : Bool :=
  fastDivCheckB d m s && decide (d < 2 ^ 32) && decide (m < 2 ^ 32) && decide (s < 32)

def fastDivBV32 (m s : Nat) (x : BitVec 32) : BitVec 32 :=
  ((x.setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s)).setWidth 32

def fastRemBV32 (d m s : Nat) (x : BitVec 32) : BitVec 32 :=
  x - fastDivBV32 m s x * BitVec.ofNat 32 d

def fastDivBV32AddCheckB (d mLow s : Nat) : Bool :=
  fastDivCheckB d (2 ^ 32 + mLow) s &&
  decide (d < 2 ^ 32) && decide (mLow < 2 ^ 32) && decide (1 ≤ s) && decide (s < 32)

def fastDivBV32Add (mLow s : Nat) (x : BitVec 32) : BitVec 32 :=
  let q0 : BitVec 32 := ((x.setWidth 64 * BitVec.ofNat 64 mLow) >>> 32).setWidth 32
  (q0 + ((x - q0) >>> 1)) >>> (s - 1)

def candidateDivisor32 (m s : Nat) : Option Nat :=
  if m == 0 || decide (32 ≤ s) then none
  else
    let d := (2 ^ (32 + s) + m - 1) / m
    if decide (0 < d) && decide (d < 2 ^ 32) then some d else none

def recoverUnsignedDiv32 (m s : Nat) : Option Nat :=
  match candidateDivisor32 m s with | some d => if fastDivBV32CheckB d m s then some d else none | none => none

def recoverUnsignedDiv32Add (mLow s : Nat) : Option Nat :=
  match candidateDivisor32 (2 ^ 32 + mLow) s with | some d => if fastDivBV32AddCheckB d mLow s then some d else none | none => none

def fastSDivCheckB (d m s : Nat) : Bool :=
  decide (0 < d) && decide (d < 2 ^ 31) && decide (2 ^ (32 + s) < d * m) &&
  decide ((2 ^ 31 - 1) * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s)) &&
  decide (2 ^ 31 * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s) + d)

def fastSDivBV32CheckB (d m s : Nat) : Bool :=
  fastSDivCheckB d m s && decide (m < 2 ^ 32) && decide (s < 32)

def fastSDivBV32 (m s : Nat) (x : BitVec 32) : BitVec 32 :=
  ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).setWidth 32 + (x >>> 31)

def recoverSignedDiv32 (m s : Nat) : Option Nat :=
  match candidateDivisor32 m s with | some d => if fastSDivBV32CheckB d m s then some d else none | none => none

theorem fastDiv_sound {d m s x : Nat} (hchk : fastDivCheckB d m s = true) (hx : x < 2 ^ 32) :
    (x * m) / 2 ^ (32 + s) = x / d := by
  simp only [fastDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hd, hlo⟩, herr⟩ := hchk
  let P := 2 ^ (32 + s); let e := d * m - P; let q := x / d; let r := x % d
  have hPpos : 0 < P := Nat.two_pow_pos _
  have hqr : x = q * d + r := by have := Nat.div_add_mod x d; rw [Nat.mul_comm] at this; exact this.symm
  have hr : r < d := Nat.mod_lt x hd
  have hmul : x * m * d = q * P * d + (r * P + x * e) := by
    have hdm : d * m = P + e := by omega
    calc x * m * d = x * (d * m) := by rw [Nat.mul_assoc, Nat.mul_comm m d]
      _ = (q * d + r) * P + x * e := by rw [hdm, Nat.mul_add, hqr]
      _ = q * P * d + (r * P + x * e) := by rw [Nat.add_mul, Nat.mul_assoc q d P, Nat.mul_comm d P, ← Nat.mul_assoc q P d, Nat.add_assoc]
  have hlower : q * P ≤ x * m := Nat.le_of_mul_le_mul_right (by omega) hd
  have hxe : x * e < P := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e (by omega)) herr
  have hrP : r * P + P ≤ d * P := by simpa [Nat.add_mul] using Nat.mul_le_mul_right P hr
  have hupper_d : x * m * d < (q + 1) * P * d := by
    have : (q + 1) * P * d = q * P * d + d * P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm P d]
    omega
  have hupper : x * m < (q + 1) * P := Nat.lt_of_mul_lt_mul_right hupper_d
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hPpos).mpr hupper))
    ((Nat.le_div_iff_mul_le hPpos).mpr hlower)

theorem fastDivBV32_sound {d m s : Nat} (hchk : fastDivBV32CheckB d m s = true) (x : BitVec 32) :
    fastDivBV32 m s x = x / BitVec.ofNat 32 d := by
  simp only [fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdiv, hd32⟩, hm32⟩, _⟩ := hchk
  have hx := x.isLt
  have hxm64 : x.toNat * m < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hm32) (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [fastDivBV32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide)),
    Nat.mod_eq_of_lt hxm64, Nat.mod_eq_of_lt hd32, fastDiv_sound hdiv hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem fastDivBV32Add_sound {d mLow s : Nat} (hchk : fastDivBV32AddCheckB d mLow s = true) (x : BitVec 32) :
    fastDivBV32Add mLow s x = x / BitVec.ofNat 32 d := by
  simp only [fastDivBV32AddCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hdiv, hd32⟩, hm32⟩, hs1⟩, _⟩ := hchk
  have hx := x.isLt
  have hxm64 : x.toNat * mLow < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hm32) (by decide)
  let q0n := (x.toNat * mLow) / 2 ^ 32
  have hq0_le : q0n ≤ x.toNat := by
    have h1 := Nat.div_le_div_right (c := 2 ^ 32) (Nat.mul_le_mul_left x.toNat (Nat.le_of_lt hm32))
    rwa [Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 32)] at h1
  have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by cases s with | zero => omega | succ s' => simp [Nat.pow_succ, Nat.mul_comm]
  have hdiv_step : (x.toNat + q0n) / 2 / 2 ^ (s - 1) = (x.toNat * (2 ^ 32 + mLow)) / 2 ^ (32 + s) := by
    rw [Nat.div_div_eq_div_mul, hpow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1; rw [Nat.mul_add, Nat.add_comm (x.toNat * 2 ^ 32), Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]; omega
  apply BitVec.eq_of_toNat_eq; unfold fastDivBV32Add; dsimp only
  have hq0_toNat : (((x.setWidth 64 * BitVec.ofNat 64 mLow) >>> 32).setWidth 32).toNat = q0n := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide)),
      Nat.mod_eq_of_lt hxm64, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_udiv,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hq0_toNat]
  have hsub_mod : (2 ^ 32 - q0n + x.toNat) % 2 ^ 32 = x.toNat - q0n := by
    rw [show 2 ^ 32 - q0n + x.toNat = 2 ^ 32 + (x.toNat - q0n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_mod, Nat.pow_one, Nat.mod_eq_of_lt (by omega), show q0n + (x.toNat - q0n) / 2 = (x.toNat + q0n) / 2 by omega,
    hdiv_step, fastDiv_sound hdiv hx, Nat.mod_eq_of_lt hd32]

end AIRLean.Prove.FastDivmod
