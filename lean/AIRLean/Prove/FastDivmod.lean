import AIRLean.Prove.FastDivmodDefs
import AIRLean.Sem.FloatProofDiv
import AIRLean.Sem.FloatProofApple

namespace AIRLean.Prove.FastDivmod
open AIRLean.IR (FKind)
open AIRLean.Sem AIRLean.Sem.Float AIRLean.Sem.FloatProof
open AIRLean.Sem.FloatSpec (fmt)
open Float.Model (Format)
open Float.Model.UnpackedFloat (Sign)

/-! ## Part 1: Granlund-Montgomery 32-bit Unsigned & Signed `FastDivmod` -/

private theorem bv32_sub_udiv_mul_eq_umod {d : Nat} (hd32 : d < 2 ^ 32) (x : BitVec 32) :
    x - x / BitVec.ofNat 32 d * BitVec.ofNat 32 d = x % BitVec.ofNat 32 d := by
  have hx := x.isLt
  have hdm : x.toNat / d * d + x.toNat % d = x.toNat := by
    have := Nat.div_add_mod x.toNat d; rw [Nat.mul_comm] at this; exact this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (by omega : x.toNat / d * d < 2 ^ 32),
    show 2 ^ 32 - x.toNat / d * d + x.toNat = 2 ^ 32 + (x.toNat % d) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem fastRem_sound {d m s x : Nat} (hchk : fastDivCheckB d m s = true) (hx : x < 2 ^ 32) :
    x - ((x * m) / 2 ^ (32 + s)) * d = x % d := by
  rw [fastDiv_sound hchk hx]; have := Nat.div_add_mod x d; rw [Nat.mul_comm] at this; omega

theorem fastRemBV32_sound {d m s : Nat} (hchk : fastDivBV32CheckB d m s = true) (x : BitVec 32) :
    fastRemBV32 d m s x = x % BitVec.ofNat 32 d := by
  unfold fastRemBV32; rw [fastDivBV32_sound hchk x]
  simp only [fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact bv32_sub_udiv_mul_eq_umod hchk.1.1.2 x

theorem fastRemBV32Add_sound {d mLow s : Nat} (hchk : fastDivBV32AddCheckB d mLow s = true) (x : BitVec 32) :
    x - fastDivBV32Add mLow s x * BitVec.ofNat 32 d = x % BitVec.ofNat 32 d := by
  rw [fastDivBV32Add_sound hchk x]
  simp only [fastDivBV32AddCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact bv32_sub_udiv_mul_eq_umod hchk.1.1.1.2 x

theorem recoverUnsignedDiv32_sound {m s d : Nat} (hrec : recoverUnsignedDiv32 m s = some d) (x : BitVec 32) :
    fastDivBV32 m s x = x / BitVec.ofNat 32 d := by
  unfold recoverUnsignedDiv32 at hrec
  cases hc : candidateDivisor32 m s <;> simp only [hc] at hrec
  · cases hrec
  · split at hrec
    · next hchk => cases hrec; exact fastDivBV32_sound hchk x
    · cases hrec

theorem recoverUnsignedDiv32Add_sound {mLow s d : Nat}
    (hrec : recoverUnsignedDiv32Add mLow s = some d) (x : BitVec 32) :
    fastDivBV32Add mLow s x = x / BitVec.ofNat 32 d := by
  unfold recoverUnsignedDiv32Add at hrec
  cases hc : candidateDivisor32 (2 ^ 32 + mLow) s <;> simp only [hc] at hrec
  · cases hrec
  · split at hrec
    · next hchk => cases hrec; exact fastDivBV32Add_sound hchk x
    · cases hrec

private theorem gm_mul_identity {d m P x : Nat} (hlo : P ≤ d * m) :
    x * m * d = (x / d) * P * d + ((x % d) * P + x * (d * m - P)) := by
  have hqr : x = (x / d) * d + x % d := by have := Nat.div_add_mod x d; rw [Nat.mul_comm] at this; exact this.symm
  have hdm : d * m = P + (d * m - P) := by omega
  calc x * m * d = x * (d * m) := by rw [Nat.mul_assoc, Nat.mul_comm m d]
    _ = x * (P + (d * m - P)) := by conv => lhs; rhs; rw [hdm]
    _ = x * P + x * (d * m - P) := Nat.mul_add x P _
    _ = ((x / d) * d + x % d) * P + x * (d * m - P) := by conv => lhs; lhs; lhs; rw [hqr]
    _ = (x / d) * P * d + ((x % d) * P + x * (d * m - P)) := by
      rw [Nat.add_mul, Nat.mul_assoc (x / d) d P, Nat.mul_comm d P, ← Nat.mul_assoc (x / d) P d, Nat.add_assoc]

private theorem gm_div_bounds {P q num d : Nat} (hP : 0 < P) (hd : 0 < d)
    (hlo : q * P * d ≤ num * d) (hhi : num * d < (q + 1) * P * d) : num / P = q :=
  Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hP).mpr (Nat.lt_of_mul_lt_mul_right hhi)))
    ((Nat.le_div_iff_mul_le hP).mpr (Nat.le_of_mul_le_mul_right hlo hd))

private theorem gm_rem_mul_le {r d P : Nat} (hr : r < d) : r * P + P ≤ d * P := by
  simpa [Nat.add_mul] using Nat.mul_le_mul_right P hr

private theorem gm_succ_mul (q P d : Nat) : (q + 1) * P * d = q * P * d + d * P := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm P d]

private theorem fastSDivPos_nat {d m s x : Nat}
    (hchk : fastSDivCheckB d m s = true) (hx : x < 2 ^ 31) : (x * m) / 2 ^ (32 + s) = x / d := by
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hd, _⟩, hlo⟩, herrPos⟩, _⟩ := hchk
  have hmul := gm_mul_identity (P := 2 ^ (32 + s)) (x := x) (Nat.le_of_lt hlo)
  have hxe : x * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) herrPos
  have hrP := gm_rem_mul_le (P := 2 ^ (32 + s)) (Nat.mod_lt x hd)
  have hs := gm_succ_mul (x / d) (2 ^ (32 + s)) d
  exact gm_div_bounds (Nat.two_pow_pos _) hd (by omega) (by omega)

private theorem fastSDivNeg_nat {d m s y : Nat}
    (hchk : fastSDivCheckB d m s = true) (hy1 : 1 ≤ y) (hyle : y ≤ 2 ^ 31) :
    (y * m - 1) / 2 ^ (32 + s) = y / d := by
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hd, hd31⟩, hlo⟩, _⟩, herrNeg⟩ := hchk
  have hPge32 : 2 ^ 32 ≤ 2 ^ (32 + s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm1 : 1 ≤ m := by cases m with | zero => simp at hlo | succ _ => omega
  have hym1 : 1 ≤ y * m := Nat.mul_pos hy1 hm1
  have hmul := gm_mul_identity (P := 2 ^ (32 + s)) (x := y) (Nat.le_of_lt hlo)
  have hsubd : (y * m - 1) * d + d = y * m * d := by
    calc (y * m - 1) * d + d = (y * m - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
      _ = y * m * d := by rw [Nat.sub_add_cancel hym1]
  have hd_le_rem : d ≤ (y % d) * 2 ^ (32 + s) + y * (d * m - 2 ^ (32 + s)) := by
    cases hr0 : y % d with
    | zero =>
      have hqr : y = y / d * d := by have := Nat.div_add_mod y d; rw [hr0, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
      have hq1 : 1 ≤ y / d := by cases hq : y / d with | zero => rw [hq, Nat.zero_mul] at hqr; omega | succ _ => omega
      have : 1 * d ≤ (y / d) * d := Nat.mul_le_mul_right d hq1
      have : y * 1 ≤ y * (d * m - 2 ^ (32 + s)) := Nat.mul_le_mul_left y (by omega)
      omega
    | succ r' =>
      have : 1 * 2 ^ (32 + s) ≤ (r' + 1) * 2 ^ (32 + s) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hye : y * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s) + d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hyle) herrNeg
  have hrP := gm_rem_mul_le (P := 2 ^ (32 + s)) (Nat.mod_lt y hd)
  have hs := gm_succ_mul (y / d) (2 ^ (32 + s)) d
  exact gm_div_bounds (Nat.two_pow_pos _) hd (by omega) (by omega)

private theorem int_bmod_self {z : Int} {n : Nat}
    (hlo : -((2 ^ n : Nat) : Int) ≤ z) (hhi : z < ((2 ^ n : Nat) : Int)) : z.bmod (2 ^ (n + 1)) = z := by
  have hpow : (2 ^ (n + 1) : Nat) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [Int.bmod_def]
  by_cases hneg : z < 0
  · have hmod : z % ((2 ^ (n + 1) : Nat) : Int) = z + ((2 ^ (n + 1) : Nat) : Int) := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; split <;> omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; split <;> omega

private theorem bv64_setWidth32_toInt (v : BitVec 64)
    (hlo : -((2 ^ 31 : Nat) : Int) ≤ v.toInt) (hhi : v.toInt < ((2 ^ 31 : Nat) : Int)) :
    (v.setWidth 32).toInt = v.toInt := by
  rw [BitVec.toInt_setWidth]
  have hmod : (v.toNat : Int) % ((2 ^ 32 : Nat) : Int) = v.toInt % ((2 ^ 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split
    · rfl
    · calc (v.toNat : Int) % ((2 ^ 32 : Nat) : Int)
          = (((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) + ((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) := by
            congr 1; omega
        _ = ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) := Int.add_mul_emod_self_left _ _ _
  rw [show (v.toNat : Int).bmod (2 ^ 32) = v.toInt.bmod (2 ^ 32) by simp only [Int.bmod_def, hmod]]
  exact int_bmod_self (n := 31) hlo hhi

private theorem int_ediv_neg_pos (a P : Nat) (ha : 1 ≤ a) (hP : 0 < P) :
    (-(a : Int)) / (P : Int) = -(((a - 1) / P + 1 : Nat) : Int) := by
  let q := (a - 1) / P; let r := (a - 1) % P
  have hdiv : P * q + r = a - 1 := Nat.div_add_mod (a - 1) P
  have hmod : r < P := Nat.mod_lt (a - 1) hP
  have hmul : (P : Int) * (-((q + 1 : Nat) : Int)) = -(((P * q + P : Nat) : Int)) := by
    rw [Int.mul_neg, ← Int.natCast_mul, Nat.mul_add, Nat.mul_one]
  have ha_eq : -(a : Int) = ((P - 1 - r : Nat) : Int) + (-((q + 1 : Nat) : Int)) * (P : Int) := by
    rw [Int.mul_comm, hmul]; omega
  rw [ha_eq, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

theorem fastSDivBV32_sound {d m s : Nat} (hchk : fastSDivBV32CheckB d m s = true) (x : BitVec 32) :
    fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d) := by
  simp only [fastSDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hsdiv0, hm32⟩, hs32⟩ := hchk
  have hsdiv := hsdiv0
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hsdiv
  obtain ⟨⟨⟨⟨hd0, hd31⟩, hlo⟩, _⟩, _⟩ := hsdiv
  have hPge32 : 2 ^ 32 ≤ 2 ^ (32 + s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd2 : 2 ≤ d := by match d with | 0 => omega | 1 => simp at hlo; omega | _ + 2 => omega
  have hd_nz : BitVec.ofNat 32 d ≠ 0#32 := fun h => by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at this; omega
  have hd_msb : (BitVec.ofNat 32 d).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), decide_eq_false_iff_not]; omega
  have hd_toInt : (BitVec.ofNat 32 d).toInt = (d : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)]; split <;> omega
  have hx_lo : -((2 ^ 31 : Nat) : Int) ≤ x.toInt := by simpa using x.le_toInt
  have hx_hi : x.toInt < ((2 ^ 31 : Nat) : Int) := by simpa using x.toInt_lt
  have hsext : (x.signExtend 64).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend]; simp only [show min 64 32 = 32 by decide]; exact int_bmod_self (n := 31) hx_lo hx_hi
  have hm_toInt : (BitVec.ofNat 64 m).toInt = (m : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]; split <;> omega
  have hprod_toInt : (x.signExtend 64 * BitVec.ofNat 64 m).toInt = x.toInt * (m : Int) := by
    rw [BitVec.toInt_mul, hsext, hm_toInt]
    refine int_bmod_self (n := 63) ?_ ?_
    · by_cases hneg : x.toInt < 0
      · have hmul : (-x.toInt).toNat * m ≤ 2 ^ 31 * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [show x.toInt = -(((-x.toInt).toNat : Nat) : Int) by omega, Int.neg_mul, ← Int.natCast_mul]; omega
      · have := Int.mul_nonneg (a := x.toInt) (b := (m : Int)) (by omega) (by omega); omega
    · by_cases hneg : x.toInt < 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (a := x.toInt) (b := (m : Int)) (by omega) (by omega); omega
      · have hmul : x.toInt.toNat * m ≤ (2 ^ 31 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [show x.toInt = (x.toInt.toNat : Int) by omega, ← Int.natCast_mul]; omega
  have hsh_toInt : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt =
      (x.toInt * (m : Int)) / ((2 ^ (32 + s) : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, hprod_toInt, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  have hsdiv_eq : (x.smtSDiv (BitVec.ofNat 32 d)).toInt = x.toInt.tdiv (d : Int) := by
    have hsmt : x.smtSDiv (BitVec.ofNat 32 d) = x.sdiv (BitVec.ofNat 32 d) := by
      unfold BitVec.smtSDiv BitVec.sdiv; cases x.msb <;> simp [hd_msb, BitVec.smtUDiv, hd_nz]
    rw [hsmt, BitVec.toInt_sdiv, hd_toInt]
    by_cases hneg : x.toInt < 0
    · let y := (-x.toInt).toNat
      have hle : ((y / d : Nat) : Int) ≤ ((2 ^ 31 : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_trans (Nat.div_le_self _ _) (by omega))
      have hnn : (0 : Int) ≤ ((y / d : Nat) : Int) := Int.natCast_nonneg _
      rw [show x.toInt = -(y : Int) by omega, Int.neg_tdiv, show (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) from rfl]
      exact int_bmod_self (n := 31) (by omega) (by omega)
    · let y := x.toInt.toNat
      have hlt : ((y / d : Nat) : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have hnn : (0 : Int) ≤ ((y / d : Nat) : Int) := Int.natCast_nonneg _
      rw [show x.toInt = (y : Int) by omega, show (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) from rfl]
      exact int_bmod_self (n := 31) (by omega) (by omega)
  apply BitVec.eq_of_toInt_eq; rw [hsdiv_eq]; unfold fastSDivBV32
  by_cases hneg : x.toInt < 0
  · have hxge : 2 ^ 31 ≤ x.toNat := by rw [BitVec.toInt_eq_toNat_cond] at hneg; split at hneg <;> omega
    have hsign : (x >>> 31) = 1#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt_le hxge (by have := x.isLt; omega))
    let y := (-x.toInt).toNat
    have hy1 : 1 ≤ y := by omega
    have hyle : y ≤ 2 ^ 31 := by omega
    have hxy : x.toInt = -(y : Int) := by omega
    have hm1 : 1 ≤ m := by cases m with | zero => simp at hlo | succ _ => omega
    have hq64 : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt = -(((y / d + 1 : Nat) : Int)) := by
      rw [hsh_toInt, hxy, Int.neg_mul, ← Int.natCast_mul,
        int_ediv_neg_pos (y * m) (2 ^ (32 + s)) (Nat.mul_pos hy1 hm1) (Nat.two_pow_pos _),
        fastSDivNeg_nat hsdiv0 hy1 hyle]
    have hyd_le : ((y / d : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr (by
      have := Nat.le_trans (Nat.div_le_div_right hyle) (Nat.div_le_div_left hd2 (by decide : 0 < 2)); omega)
    have hyd_nn : (0 : Int) ≤ ((y / d : Nat) : Int) := Int.natCast_nonneg _
    have hq_cast : ((y / d + 1 : Nat) : Int) = ((y / d : Nat) : Int) + 1 := Int.natCast_add _ 1
    have hq32 := bv64_setWidth32_toInt ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s))
      (by rw [hq64, hq_cast]; omega) (by rw [hq64, hq_cast]; omega)
    rw [hsign, BitVec.toInt_add, hq32, hq64, show (1#32 : BitVec 32).toInt = 1 from rfl, hxy,
      Int.neg_tdiv, show (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) from rfl, hq_cast,
      int_bmod_self (n := 31) (by omega) (by omega)]; omega
  · have hxlt : x.toNat < 2 ^ 31 := by rw [BitVec.toInt_eq_toNat_cond] at hneg; split at hneg <;> omega
    have hsign : (x >>> 31) = 0#32 := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hxlt)
    have hxn : x.toInt = (x.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hq64 : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt = ((x.toNat / d : Nat) : Int) := by
      rw [hsh_toInt, hxn, ← Int.natCast_mul,
        show ((x.toNat * m : Nat) : Int) / ((2 ^ (32 + s) : Nat) : Int) = (((x.toNat * m) / 2 ^ (32 + s) : Nat) : Int) from rfl,
        fastSDivPos_nat hsdiv0 hxlt]
    have hxd_lt : ((x.toNat / d : Nat) : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxlt)
    have hxd_nn : (0 : Int) ≤ ((x.toNat / d : Nat) : Int) := Int.natCast_nonneg _
    have hq32 := bv64_setWidth32_toInt ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s))
      (by rw [hq64]; omega) (by rw [hq64]; omega)
    rw [hsign, BitVec.add_zero, hq32, hq64, hxn]; rfl

theorem recoverSignedDiv32_sound {m s d : Nat} (hrec : recoverSignedDiv32 m s = some d) (x : BitVec 32) :
    fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d) := by
  unfold recoverSignedDiv32 at hrec
  cases hc : candidateDivisor32 m s <;> simp only [hc] at hrec
  · cases hrec
  · split at hrec
    · next hchk => cases hrec; exact fastSDivBV32_sound hchk x
    · cases hrec

/-! ## Part 2: Bit-Exact Sign-Bit Involutions (`fneg`, `fabs`) -/

theorem fneg_fneg_id (k : FKind) (x : UInt64) : Sem.Float.fneg k (Sem.Float.fneg k x) = x := by
  unfold Sem.Float.fneg; rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

theorem fabs_fabs_id (k : FKind) (x : UInt64) : Sem.Float.fabs k (Sem.Float.fabs k x) = Sem.Float.fabs k x := by
  unfold Sem.Float.fabs; rw [UInt64.and_assoc, UInt64.and_self]

theorem fabs_fneg_id (k : FKind) (x : UInt64) : Sem.Float.fabs k (Sem.Float.fneg k x) = Sem.Float.fabs k x := by
  unfold Sem.Float.fabs Sem.Float.fneg
  have hdisj : Sem.Float.signBit k &&& Sem.Float.absMask k = 0 := by cases k <;> decide
  apply UInt64.toNat_inj.1; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
  have hbit := congrArg (fun u : UInt64 => u.toNat.testBit i) hdisj
  simp only [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit] at hbit
  cases h1 : (Sem.Float.absMask k).toNat.testBit i <;> simp_all

/-! ## Part 3: Core IEEE `pack ∘ unpack = id` for Non-NaN Bit Patterns -/

private theorem fits_of_fkind : (k : FKind) → Fits k
  | .half => fits_half | .bfloat => fits_bfloat | .float => fits_float | .double => fits_double

theorem pack_unpack_non_nan (k : FKind) (b : UInt64)
    (hb : b.toNat < 2 ^ k.bits) (hn : isNaN k b = false) :
    FloatSpec.pack k (FloatSpec.unpack k b) = b := by
  have hk := fits_of_fkind k
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  obtain ⟨-, -, hA, -⟩ := fields hk b
  rcases classify hk b hb with ⟨_, hna, _, _⟩ | ⟨hu, _, hi, _⟩ | ⟨hu, _, _, hz, _⟩ |
    ⟨m, e, hpos, hu, _, hi, _, _, _, hc, _⟩
  · simp [hn] at hna
  · rw [hu]; exact (inf_self hk b hb hi).symm
  · rw [hu]; simp only [AIRLean.Sem.Float.isZero, beq_iff_eq] at hz
    have hbd := bits_decomp (fmt k) b.toNat hx
    have hA0 : fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat = 0 := by rw [← hA, hz]; rfl
    rw [hA0, Nat.add_zero] at hbd
    apply UInt64.toNat_inj.1; simp [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedZero_toNat, ← hbd]
  · rw [hu]
    have hlt_inf : fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat < infN (fmt k) := by
      have hna' : ¬ (infBits k < (b &&& absMask k)) := by simpa [AIRLean.Sem.Float.isNaN] using hn
      have hne' : (b &&& absMask k) ≠ infBits k := by simpa [AIRLean.Sem.Float.isInf] using hi
      rw [UInt64.lt_iff_toNat_lt] at hna'
      have hne_n : (b &&& absMask k).toNat ≠ (infBits k).toNat := fun h => hne' (UInt64.toNat_inj.1 h)
      have hI : (infBits k).toNat = infN (fmt k) := by rw [hk.inf, Nat.shiftLeft_eq]
      rw [hA, hI] at hna' hne_n; omega
    have hcomb : (e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m =
        fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat := by
      have hd := unpack_decode (fmt k) b.toNat hx; rw [← FloatSpec.unpack, hu] at hd; unfold decode at hd
      by_cases h1 : fE (fmt k) b.toNat = 2 ^ (fmt k).exponentBits - 1
      · simp [h1] at hd; split at hd <;> cases hd
      · simp only [h1, ↓reduceIte] at hd
        by_cases h2 : fE (fmt k) b.toNat = 0
        · simp only [h2, ↓reduceDIte] at hd
          by_cases h3 : fM (fmt k) b.toNat = 0
          · simp [h3] at hd
          · simp only [h3, ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq] at hd
            obtain ⟨-, rfl, rfl⟩ := hd; simp [h2]
        · simp only [h2, ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq] at hd
          obtain ⟨-, rfl, rfl⟩ := hd
          rw [show (((fE (fmt k) b.toNat : Int) - 1 + (fmt k).minExponent) - (fmt k).minExponent).toNat =
            fE (fmt k) b.toNat - 1 by omega]
          have : (fE (fmt k) b.toNat - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit + 2 ^ (fmt k).mantissaBitsWithoutImplicit =
              fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
    apply UInt64.toNat_inj.1
    simp only [FloatSpec.pack]
    rw [pack_finite (fmt k) _ m e hpos hc.1 hc.2, hcomb, ite_eq_right (by omega), ← bits_decomp (fmt k) b.toNat hx]; simp

/-! ## Part 4: Bit-Exact `bf16 ↔ f32` Cast Round-Trip -/

private theorem rneU_scale (k : FKind) (ng : Bool) (m : Nat) (e : Int) (j : Nat) (ej : Int)
    (hej : ej = e - (j : Int)) : rneU k ng (m * 2 ^ j) ej = rneU k ng m e := by
  subst hej; simp only [rneU]; rw [rneN_scale (fmt k) (sOf ng) m e j]

private theorem pack_round_eq_rneU (k : FKind) (s : Sign) (m : Nat) (e : Int) (hpos : 0 < m) :
    FloatSpec.pack k (Float.Model.UnpackedFloat.round (fmt k) s m e) = rneU k (decide (s = .negative)) m e := by
  simp only [FloatSpec.pack, rneU, sOf_decide]; rw [round_pack (fmt k) s m e hpos]

private theorem canon_bf16_to_f32 {m : Nat} {e : Int} (hc : Canon FloatSpec.bfloat16 m e) :
    Canon Format.binary32 (m * 2 ^ 16) (e - 16) := by
  unfold Canon at hc ⊢
  rcases hc with ⟨he, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
  · change (-133 : Int) ≤ e at he; change 2 ^ 7 ≤ m at hlo; change m < 2 ^ 8 at hhi
    exact ⟨by change (-149 : Int) ≤ e - 16; omega, Or.inl (by change 2 ^ 23 ≤ m * 2 ^ 16 ∧ m * 2 ^ 16 < 2 ^ 24; omega)⟩
  · change m < 2 ^ 7 at hhi
    exact ⟨by change (-149 : Int) ≤ -133 - 16; omega, Or.inr ⟨by decide, by change m * 2 ^ 16 < 2 ^ 23; omega⟩⟩

private theorem shl16_toNat (x : UInt64) (hx : x.toNat < 2 ^ 16) : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
  rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem unpack_pack_finite (k : FKind) (s : Sign) (m : Nat) (e : Int) (hpos : 0 < m)
    (hc : Canon (fmt k) m e) (hub : e + 3 ≤ (fmt k).minExponent + 2 ^ (fmt k).exponentBits) :
    FloatSpec.unpack k (FloatSpec.pack k (.finite s m e hpos)) = .finite s m e hpos := by
  have hk := fits_of_fkind k; have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have hcast : ((2 ^ (fmt k).exponentBits : Nat) : Int) = (2 : Int) ^ (fmt k).exponentBits := by simp [Int.natCast_pow]
  let mag := (e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m
  have hlt_inf : mag < infN (fmt k) := by
    unfold infN; rcases hc with ⟨he, ⟨_, hhi⟩ | ⟨rfl, hhi⟩⟩
    · have hpow : 2 ^ ((fmt k).mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by rw [Nat.pow_succ]; omega
      have hmul := Nat.mul_le_mul_right (2 ^ (fmt k).mantissaBitsWithoutImplicit) (show (e - (fmt k).minExponent).toNat + 2 ≤ 2 ^ (fmt k).exponentBits - 1 by omega)
      rw [Nat.add_mul] at hmul; omega
    · have h4 := two_le_pow_eb (fmt k)
      have h1 := Nat.mul_le_mul_right (2 ^ (fmt k).mantissaBitsWithoutImplicit) (show 1 ≤ 2 ^ (fmt k).exponentBits - 1 by omega)
      simp only [mag, Int.sub_self, Int.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h1 ⊢; omega
  have hpack_nat : (FloatSpec.pack k (.finite s m e hpos)).toNat = sgnN (fmt k) s + mag := by
    simp only [FloatSpec.pack]; rw [pack_finite (fmt k) s m e hpos hc.1 hc.2, ite_eq_right (by omega)]
    obtain ⟨hS, hI, -, -⟩ := bounds hk
    have : sgnN (fmt k) s ≤ 2 ^ 63 := by cases s <;> simp [sgnN] at hS ⊢ <;> omega
    simp [mag, Nat.mod_eq_of_lt (by omega : sgnN (fmt k) s + mag < 2 ^ 64)]
  have hinf_lt : infN (fmt k) < 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
    unfold infN; rw [Nat.pow_add, Nat.mul_comm]; have := two_le_pow_eb (fmt k)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hB
  have hmag_lt : mag < 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by omega
  have hlt_bits : (FloatSpec.pack k (.finite s m e hpos)).toNat < 2 ^ (fmt k).numBits := by
    rw [hpack_nat]
    have hpow : 2 ^ (fmt k).numBits = 2 * 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
      simp only [Format.numBits]
      rw [show 1 + (fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit = ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) + 1 by omega, Nat.pow_succ]; omega
    have : sgnN (fmt k) s ≤ 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by cases s <;> simp [sgnN, Nat.add_comm]
    omega
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt_bits]
  have hsgn_eq : fS (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat = s := by
    rw [hpack_nat]; unfold fS; rw [Nat.shiftRight_eq_div_pow]
    cases s
    · simp only [sgnN, Nat.add_comm (fmt k).exponentBits]
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hmag_lt]; rfl
    · simp only [sgnN, Nat.zero_add]; rw [Nat.div_eq_of_lt hmag_lt]; rfl
  have hE_eq : fE (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat = mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
    rw [hpack_nat]; unfold fE; rw [Nat.shiftRight_eq_div_pow]
    have hdiv_lt : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit < 2 ^ (fmt k).exponentBits :=
      (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.pow_add, Nat.mul_comm] at hmag_lt; exact hmag_lt)
    cases s
    · simp only [sgnN]; rw [Nat.add_comm (fmt k).exponentBits, Nat.pow_add, Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit),
        Nat.add_comm (2 ^ (fmt k).exponentBits * _), Nat.add_mul_div_right _ _ hB, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hdiv_lt
    · simp only [sgnN, Nat.zero_add]; exact Nat.mod_eq_of_lt hdiv_lt
  have hM_eq : fM (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat = mag % 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
    rw [hpack_nat]; unfold fM
    cases s
    · simp only [sgnN]; rw [Nat.add_comm (fmt k).exponentBits, Nat.pow_add, Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit),
        Nat.add_comm (2 ^ (fmt k).exponentBits * _), Nat.add_mul_mod_self_right]
    · simp only [sgnN, Nat.zero_add]
  unfold decode; simp only [hsgn_eq, hE_eq, hM_eq]
  have hE_lt : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit < 2 ^ (fmt k).exponentBits - 1 := (Nat.div_lt_iff_lt_mul hB).mpr hlt_inf
  simp only [show mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit ≠ 2 ^ (fmt k).exponentBits - 1 by omega, ↓reduceIte]
  rcases hc with ⟨he, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
  · have hpow : 2 ^ ((fmt k).mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by rw [Nat.pow_succ]; omega
    have hdiv_m : m / 2 ^ (fmt k).mantissaBitsWithoutImplicit = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod_m : m % 2 ^ (fmt k).mantissaBitsWithoutImplicit = m - 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
      have := Nat.div_add_mod m (2 ^ (fmt k).mantissaBitsWithoutImplicit); rw [hdiv_m, Nat.mul_one] at this; omega
    have hdiv_mag : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit = (e - (fmt k).minExponent).toNat + 1 := by
      show ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) / _ = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, hdiv_m]; omega
    have hmod_mag : mag % 2 ^ (fmt k).mantissaBitsWithoutImplicit = m - 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
      show ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) % _ = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, hmod_m]
    simp only [hdiv_mag, hmod_mag, show (e - (fmt k).minExponent).toNat + 1 ≠ 0 by omega,
      ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq, true_and]; constructor <;> omega
  · have hmag_eq : mag = m := by simp [mag]
    have hm_ne0 : m ≠ 0 := by omega
    simp only [hmag_eq, Nat.div_eq_of_lt hhi, Nat.mod_eq_of_lt hhi, ↓reduceDIte, hm_ne0]

private theorem unpack_pack_zero (k : FKind) (s : Sign) :
    FloatSpec.unpack k (FloatSpec.pack k (.zero s)) = .zero s := by
  have hk := fits_of_fkind k; have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have h4 := two_le_pow_eb (fmt k); have hlt64 := sgn_toNat hk s
  have hnat : (FloatSpec.pack k (.zero s)).toNat = sgnN (fmt k) s := by
    simp [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedZero_toNat, Nat.mod_eq_of_lt hlt64]
  have hlt : (FloatSpec.pack k (.zero s)).toNat < 2 ^ (fmt k).numBits := by
    rw [hnat]; cases s
    · simp only [sgnN, Format.numBits]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · simp only [sgnN]; exact Nat.two_pow_pos _
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt, hnat]; unfold decode fS fE fM
  cases s
  · simp only [sgnN, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    have hdiv1 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) = 1 := Nat.div_self (Nat.two_pow_pos _)
    have hdiv2 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ (fmt k).mantissaBitsWithoutImplicit % 2 ^ (fmt k).exponentBits = 0 := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ hB, Nat.mod_self]
    have hmod2 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) %
        2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 := by rw [Nat.pow_add, Nat.mul_mod_left]
    simp [hdiv1, hdiv2, hmod2, show (0 : Nat) ≠ 2 ^ (fmt k).exponentBits - 1 by omega]
  · simp [sgnN, show (0 : Nat) ≠ 2 ^ (fmt k).exponentBits - 1 by omega]

private theorem unpack_pack_inf (k : FKind) (s : Sign) :
    FloatSpec.unpack k (FloatSpec.pack k (.infinity s)) = .infinity s := by
  have hk := fits_of_fkind k; have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have h4 := two_le_pow_eb (fmt k); obtain ⟨hS, hI, -, -⟩ := bounds hk
  have hlt64 : sgnN (fmt k) s + infN (fmt k) < 2 ^ 64 := by
    have : sgnN (fmt k) s ≤ 2 ^ 63 := by cases s <;> simp [sgnN] at hS ⊢ <;> omega
    omega
  have hnat : (FloatSpec.pack k (.infinity s)).toNat = sgnN (fmt k) s + infN (fmt k) := by
    simp [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedInfinity_toNat, Nat.mod_eq_of_lt hlt64]
  have hinf_lt : infN (fmt k) < 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by
    unfold infN; rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right (by omega) hB
  have hlt : (FloatSpec.pack k (.infinity s)).toNat < 2 ^ (fmt k).numBits := by
    rw [hnat]
    have hpow : 2 ^ (fmt k).numBits = 2 * 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by
      simp only [Format.numBits]
      rw [show 1 + (fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit = ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) + 1 by omega, Nat.pow_succ]; omega
    have : sgnN (fmt k) s ≤ 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by cases s <;> simp [sgnN]
    omega
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt, hnat]; unfold decode fS fE fM
  cases s
  · simp only [sgnN, infN, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    have hd1 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hinf_lt]
    have hd2 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ (fmt k).mantissaBitsWithoutImplicit % 2 ^ (fmt k).exponentBits = 2 ^ (fmt k).exponentBits - 1 := by
      rw [Nat.pow_add, Nat.add_mul_div_right _ _ hB, Nat.mul_div_cancel _ hB, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) %
        2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 := by
      rw [Nat.pow_add, Nat.add_mul_mod_self_right, Nat.mul_mod_left]
    simp [hd1, hd2, hm2]
  · simp only [sgnN, infN, Nat.zero_add, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    simp [Nat.div_eq_of_lt hinf_lt, Nat.mul_div_cancel _ hB, Nat.mod_eq_of_lt (by omega : 2 ^ (fmt k).exponentBits - 1 < 2 ^ (fmt k).exponentBits), Nat.mul_mod_left]

theorem bf16_roundtrip_spec_non_nan (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    FloatSpec.cvt .float .bfloat (FloatSpec.cvt .bfloat .float x) = x := by
  have hpack := pack_unpack_non_nan .bfloat x hx hn
  rcases classify fits_bfloat x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, hub⟩
  · simp [hn] at hna
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, unpack_pack_inf]; rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, unpack_pack_zero]; rw [← hu]; exact hpack
  · have hc32 := canon_bf16_to_f32 hc; have hpos32 : 0 < m * 2 ^ 16 := Nat.mul_pos hpos (by decide)
    have hstep1 : FloatSpec.cvt .bfloat .float x =
        FloatSpec.pack .float (.finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32) := by
      simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
      rw [pack_round_eq_rneU .float _ m e hpos, pack_canon (k := .float) _ (m * 2 ^ 16) (e - 16) hpos32 hc32,
        rneU_scale .float _ m e 16 (e - 16) (by omega)]
    have hub32 : e - 16 + 3 ≤ (fmt .float).minExponent + 2 ^ (fmt .float).exponentBits := by
      change e + 3 ≤ (-133 : Int) + 2 ^ 8 at hub; change e - 16 + 3 ≤ (-149 : Int) + 2 ^ 8; omega
    rw [hstep1]; simp only [FloatSpec.cvt, unpack_pack_finite .float _ _ _ hpos32 hc32 hub32, FloatSpec.roundTo]
    rw [pack_round_eq_rneU .bfloat _ (m * 2 ^ 16) (e - 16) hpos32,
      rneU_scale .bfloat _ m e 16 (e - 16) (by omega), ← pack_canon (k := .bfloat) _ m e hpos hc, ← hu]
    exact hpack

private theorem fpext_bf16_f32_eq_spec (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    fpext .bfloat .float ftz x = FloatSpec.cvt .bfloat .float x := by
  unfold fpext fcvt rndFor
  simp only [show (FKind.bfloat == FKind.float) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact cvtR_eq fits_bfloat fits_float x hx

private theorem fpext_bf16_f32_lt_32 (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    (fpext .bfloat .float ftz x).toNat < 2 ^ 32 := by
  rw [fpext_bf16_f32_eq_spec ftz x hx]; simp only [FloatSpec.cvt, FloatSpec.pack, fmt]
  have hlt : (Float.Model.UnpackedFloat.pack Format.binary32
      (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).toNat < 2 ^ 32 := by
    simpa [Format.numBits] using (Float.Model.UnpackedFloat.pack Format.binary32
      (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).isLt
  have hlt64 : (Float.Model.UnpackedFloat.pack Format.binary32
      (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).toNat < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]; exact hlt

theorem bf16_roundtrip_non_nan (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    cvtR .float .bfloat (roundE .bfloat) (fpext .bfloat .float ftz x) = x := by
  rw [cvtR_eq fits_float fits_bfloat _ (fpext_bf16_f32_lt_32 ftz x hx), fpext_bf16_f32_eq_spec ftz x hx]
  exact bf16_roundtrip_spec_non_nan x hx hn

private theorem cvt_bf16_f32_eq_shl16 (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    FloatSpec.cvt .bfloat .float x = x <<< 16 := by
  have hshl := shl16_toNat x hx; have hbd := bits_decomp FloatSpec.bfloat16 x.toNat hx
  apply UInt64.toNat_inj.1; rw [hshl]
  rcases classify fits_bfloat x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, hi, _⟩ | ⟨hu, _, _, hz, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, hub⟩
  · simp [hn] at hna
  · have hself := inf_self fits_bfloat x hx hi; simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
    generalize hs : fS (fmt .bfloat) x.toNat = s at hself ⊢; rw [hself]; cases s <;> decide
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]; obtain ⟨-, -, hA, -⟩ := fields fits_bfloat x
    simp only [AIRLean.Sem.Float.isZero, beq_iff_eq] at hz
    have hA0 : fE FloatSpec.bfloat16 x.toNat * 2 ^ 7 + fM FloatSpec.bfloat16 x.toNat = 0 := by dsimp only [fmt] at hA; rw [← hA, hz]; rfl
    rw [hA0, Nat.add_zero] at hbd; rw [hbd]; cases fS FloatSpec.bfloat16 x.toNat <;> decide
  · have hc32 := canon_bf16_to_f32 hc; have hpos32 : 0 < m * 2 ^ 16 := Nat.mul_pos hpos (by decide)
    have hstep1 : FloatSpec.cvt .bfloat .float x =
        FloatSpec.pack .float (.finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32) := by
      simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
      rw [pack_round_eq_rneU .float _ m e hpos, pack_canon (k := .float) _ (m * 2 ^ 16) (e - 16) hpos32 hc32,
        rneU_scale .float _ m e 16 (e - 16) (by omega)]
    have heq_e : (e - 16 - Format.binary32.minExponent).toNat = (e - FloatSpec.bfloat16.minExponent).toNat := by
      change (e - 16 - (-149 : Int)).toNat = (e - (-133 : Int)).toNat; omega
    have hlt_inf32 : (e - 16 - Format.binary32.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16 < infN Format.binary32 := by
      unfold infN; rcases hc with ⟨_, ⟨_, hhi⟩ | ⟨rfl, hhi⟩⟩
      · change e + 3 ≤ (-133 : Int) + 2 ^ 8 at hub; change m < 2 ^ 8 at hhi
        change (e - 16 - (-149 : Int)).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23; omega
      · change m < 2 ^ 7 at hhi
        change (-133 - 16 - (-149 : Int)).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23; omega
    have hlt_inf16 : (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m < infN FloatSpec.bfloat16 := by
      have h1 : (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23 := by
        rw [← heq_e]; exact hlt_inf32
      change (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m < (2 ^ 8 - 1) * 2 ^ 7; omega
    have hpack16 : x.toNat = sgnN FloatSpec.bfloat16 (fS FloatSpec.bfloat16 x.toNat) + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m) := by
      have hp := congrArg UInt64.toNat (pack_unpack_non_nan .bfloat x hx hn)
      rw [hu] at hp; simp only [FloatSpec.pack, fmt] at hp
      rw [pack_finite FloatSpec.bfloat16 _ m e hpos hc.1 hc.2, ite_eq_right (Nat.not_le.mpr hlt_inf16)] at hp
      have : sgnN FloatSpec.bfloat16 (fS FloatSpec.bfloat16 x.toNat) + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m) < 2 ^ 64 := by
        cases fS FloatSpec.bfloat16 x.toNat <;> simp [sgnN, infN] at hlt_inf16 ⊢ <;> omega
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this] at hp; exact hp.symm
    rw [hstep1]; simp only [FloatSpec.pack, fmt]
    rw [pack_finite Format.binary32 _ (m * 2 ^ 16) (e - 16) hpos32 hc32.1 hc32.2, ite_eq_right (Nat.not_le.mpr hlt_inf32)]
    have : sgnN Format.binary32 (fS FloatSpec.bfloat16 x.toNat) + ((e - 16 - Format.binary32.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) < 2 ^ 64 := by
      cases fS FloatSpec.bfloat16 x.toNat <;> simp [sgnN, infN] at hlt_inf32 ⊢ <;> omega
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
    generalize hs : fS FloatSpec.bfloat16 x.toNat = s at hpack16 ⊢; rw [hpack16, heq_e]
    cases s
    · change 2 ^ 31 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) = (2 ^ 15 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m)) * 2 ^ 16; omega
    · change 0 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) = (0 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m)) * 2 ^ 16; omega

private theorem shl16_exp_eq_zero (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    (((x <<< 16) &&& 0x7F800000) == 0) = ((x &&& 0x7F80) == 0) := by
  have hdiv : (x.toNat * 2 ^ 16) / 2 ^ 23 = x.toNat / 2 ^ 7 := by
    rw [show (2 ^ 23 : Nat) = 2 ^ 16 * 2 ^ 7 by decide, Nat.mul_comm x.toNat (2 ^ 16), Nat.mul_div_mul_left _ _ (by decide)]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    uand_mask (x <<< 16) 0x7F800000 8 23 (by decide), uand_mask x 0x7F80 8 7 (by decide), shl16_toNat x hx]
  simp only [UInt64.toNat_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hdiv]; omega

private theorem bfOf_shl16_self (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    bfOf (x <<< 16) x = flush .bfloat x := by
  have hshl_shr : (x <<< 16) >>> 16 = x := UInt64.toNat_inj.1 (by
    rw [UInt64.toNat_shiftRight, shl16_toNat x hx, show (16 : UInt64).toNat % 64 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)])
  unfold bfOf flush isSub infBits fracMask signBit; dsimp only; rw [shl16_exp_eq_zero x hx, hshl_shr]
  by_cases hexp : (x &&& 0x7F80 == 0) = true
  · simp only [hexp, ↓reduceIte, Bool.true_and]
    by_cases hfr : (x &&& 0x7F != 0) = true
    · simp only [hfr, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hfr; simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      have hexp' : x &&& 0x7F80 = 0 := beq_iff_eq.mp hexp
      have hfr0 : x &&& 0x7F = 0 := by simpa [bne_eq_false_iff_eq] using hfr
      apply UInt64.toNat_inj.1; apply Nat.eq_of_testBit_eq; intro i
      simp only [UInt64.toNat_and, Nat.testBit_and]
      have hze := congrArg (fun u : UInt64 => u.toNat.testBit i) hexp'
      have hzf := congrArg (fun u : UInt64 => u.toNat.testBit i) hfr0
      simp only [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit] at hze hzf
      by_cases hi : i < 16
      · have hpart : ∀ j < 16, ((0x8000 : Nat).testBit j || (0x7F80 : Nat).testBit j || (0x7F : Nat).testBit j) = true := by decide
        have hm := hpart i hi; cases hxbit : x.toNat.testBit i <;> simp_all
      · have hxhi : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ i)))
        simp [hxhi]
  · simp only [Bool.not_eq_true] at hexp; simp [hexp]

private theorem cvt_self_non_nan (k : FKind) (y : UInt64)
    (hy : y.toNat < 2 ^ k.bits) (hn : isNaN k y = false) : FloatSpec.cvt k k y = y := by
  have hpack := pack_unpack_non_nan k y hy hn
  rcases classify (fits_of_fkind k) y hy with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]; rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]; rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, round_canon (fmt k) _ m e hpos hc]; rw [← hu]; exact hpack

private theorem flush_shl16 (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    flush .float (x <<< 16) = (flush .bfloat x) <<< 16 := by
  have hshl := shl16_toNat x hx
  have hsub : isSub .float (x <<< 16) = isSub .bfloat x := by
    unfold isSub infBits fracMask; rw [shl16_exp_eq_zero x hx]
    have hfr : (((x <<< 16) &&& 0x7FFFFF) != 0) = ((x &&& 0x7F) != 0) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
        uand_mask (x <<< 16) 0x7FFFFF 23 0 (by decide), uand_mask x 0x7F 7 0 (by decide), hshl]
      simp only [UInt64.toNat_zero, Nat.shiftRight_zero, Nat.shiftLeft_zero]
      rw [show (2 ^ 23 : Nat) = 2 ^ 7 * 2 ^ 16 by decide, Nat.mul_mod_mul_right]; omega
    rw [hfr]
  unfold flush; rw [hsub]
  by_cases hs : isSub .bfloat x = true
  · simp only [hs, ↓reduceIte, signBit]
    apply UInt64.toNat_inj.1
    rw [uand_mask (x <<< 16) 0x80000000 1 31 (by decide), hshl, UInt64.toNat_shiftLeft,
      uand_mask x 0x8000 1 15 (by decide)]
    have hdiv : (x.toNat * 2 ^ 16) / 2 ^ 31 = x.toNat / 2 ^ 15 := by
      rw [show (2 ^ 31 : Nat) = 2 ^ 16 * 2 ^ 15 by decide, Nat.mul_comm x.toNat (2 ^ 16), Nat.mul_div_mul_left _ _ (by decide)]
    simp only [show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hdiv]
    have : x.toNat / 2 ^ 15 % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [hs]

private theorem isNaN_flush_bfloat (x : UInt64) (hn : isNaN .bfloat x = false) :
    isNaN .bfloat (flush .bfloat x) = false := by
  unfold flush; split
  · unfold isNaN absMask infBits signBit
    rw [UInt64.and_assoc, show (0x8000 : UInt64) &&& 0x7FFF = 0 by decide, UInt64.and_zero]; decide
  · exact hn

private theorem isNaN_shl16 (x : UInt64) (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    isNaN .float (x <<< 16) = false := by
  unfold isNaN absMask infBits at hn ⊢
  rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt] at hn ⊢
  rw [uand_mask (x <<< 16) 0x7FFFFFFF 31 0 (by decide), shl16_toNat x hx]
  rw [uand_mask x 0x7FFF 15 0 (by decide)] at hn
  simp only [Nat.shiftRight_zero, Nat.shiftLeft_zero] at hn ⊢
  rw [show (2 ^ 31 : Nat) = 2 ^ 15 * 2 ^ 16 by decide, Nat.mul_mod_mul_right]
  change ¬ 0x7F80 < x.toNat % 2 ^ 15 at hn; change ¬ 0x7F800000 < x.toNat % 2 ^ 15 * 2 ^ 16; omega

private theorem roundtrip_shl16 (y : UInt64) (hy : y.toNat < 2 ^ 16) (hn : isNaN .bfloat y = false) :
    bfOf (FloatSpec.cvt .float .float (y <<< 16)) (FloatSpec.cvt .float .bfloat (y <<< 16)) = flush .bfloat y := by
  have hy32 : (y <<< 16).toNat < 2 ^ 32 := by rw [shl16_toNat y hy]; omega
  rw [cvt_self_non_nan .float _ hy32 (isNaN_shl16 y hy hn), ← cvt_bf16_f32_eq_shl16 y hy hn,
    bf16_roundtrip_spec_non_nan y hy hn, cvt_bf16_f32_eq_shl16 y hy hn]
  exact bfOf_shl16_self y hy

theorem bf16_roundtrip_apple_flush (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    fptrunc .float .bfloat ftz (fpext .bfloat .float ftz x) = flush .bfloat x := by
  have hfp : fpext .bfloat .float ftz x = x <<< 16 := by
    rw [fpext_bf16_f32_eq_spec ftz x hx, cvt_bf16_f32_eq_shl16 x hx hn]
  rw [Sem.FloatProof.Apple.fptrunc_eq .float .bfloat ftz _ (fpext_bf16_f32_lt_32 ftz x hx), hfp]
  simp only [show (FKind.bfloat == FKind.float) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases ftz with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Sem.FloatProof.Apple.cvtS]
    exact roundtrip_shl16 x hx hn
  | true =>
    simp only [Bool.true_and, show (FKind.float == FKind.float) = true by decide, ↓reduceIte,
      Sem.FloatProof.Apple.cvtS, flush_shl16 x hx]
    rw [roundtrip_shl16 (flush .bfloat x) (flush_lt x hx) (isNaN_flush_bfloat x hn)]
    unfold flush; by_cases hs : isSub .bfloat x = true
    · simp only [hs, ↓reduceIte]
      have hnsub : isSub .bfloat (x &&& signBit .bfloat) = false := by
        unfold isSub fracMask signBit
        have hz : (x &&& 0x8000) &&& 0x7F = 0 := by
          rw [UInt64.and_assoc, show (0x8000 : UInt64) &&& 0x7F = 0 by decide, UInt64.and_zero]
        rw [hz]; simp
      simp [hnsub]
    · simp [hs]

theorem bf16_roundtrip_apple_non_sub (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) (hns : isSub .bfloat x = false) :
    fptrunc .float .bfloat ftz (fpext .bfloat .float ftz x) = x := by
  rw [bf16_roundtrip_apple_flush ftz x hx hn]; unfold flush; simp [hns]

/-! ## Part 5: Bit-Exact `+1.0` Unit Multiplication and Division Identities -/

private theorem unpack_one (k : FKind) :
    FloatSpec.unpack k (one k) =
      .finite .positive (2 ^ (fmt k).mantissaBitsWithoutImplicit)
        (-((fmt k).mantissaBitsWithoutImplicit : Int)) (Nat.two_pow_pos _) := by cases k <;> rfl

private theorem canon_one (k : FKind) :
    Canon (fmt k) (2 ^ (fmt k).mantissaBitsWithoutImplicit) (-((fmt k).mantissaBitsWithoutImplicit : Int)) := by
  cases k <;> exact ⟨by decide, Or.inl ⟨Nat.le_refl _, by decide⟩⟩

private theorem one_lt_bits (k : FKind) : (one k).toNat < 2 ^ k.bits := by cases k <;> decide
private theorem sign_mul_pos (s : Sign) : s * .positive = s := by cases s <;> rfl
private theorem sign_pos_mul (s : Sign) : .positive * s = s := by cases s <;> rfl
private theorem sign_div_pos (s : Sign) : s / .positive = s := by cases s <;> rfl

theorem spec_mul_one_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : FloatSpec.mul k x (one k) = x := by
  have hpack := pack_unpack_non_nan k x hx hn; simp only [FloatSpec.mul, unpack_one]
  rcases classify (fits_of_fkind k) x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]; rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]; rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]
    rw [rwa_eq_round _ _ _ _ (canon_mul hpos (Nat.two_pow_pos _) hc (canon_one k)),
      show e + -((fmt k).mantissaBitsWithoutImplicit : Int) = e - (fmt k).mantissaBitsWithoutImplicit by omega,
      pack_round_eq_rneU k _ _ _ (Nat.mul_pos hpos (Nat.two_pow_pos _)),
      rneU_scale k _ m e (fmt k).mantissaBitsWithoutImplicit _ rfl,
      ← pack_canon (k := k) _ m e hpos hc, ← hu]
    exact hpack

theorem spec_one_mul_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : FloatSpec.mul k (one k) x = x := by
  have hpack := pack_unpack_non_nan k x hx hn; simp only [FloatSpec.mul, unpack_one]
  rcases classify (fits_of_fkind k) x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]; rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]; rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]
    rw [rwa_eq_round _ _ _ _ (canon_mul (Nat.two_pow_pos _) hpos (canon_one k) hc),
      Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit) m,
      show -((fmt k).mantissaBitsWithoutImplicit : Int) + e = e - (fmt k).mantissaBitsWithoutImplicit by omega,
      pack_round_eq_rneU k _ _ _ (Nat.mul_pos hpos (Nat.two_pow_pos _)),
      rneU_scale k _ m e (fmt k).mantissaBitsWithoutImplicit _ rfl,
      ← pack_canon (k := k) _ m e hpos hc, ← hu]
    exact hpack

theorem spec_div_one_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : FloatSpec.div k x (one k) = x := by
  have hpack := pack_unpack_non_nan k x hx hn; simp only [FloatSpec.div, unpack_one]
  rcases classify (fits_of_fkind k) x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.div, sign_div_pos]; rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.div, sign_div_pos]; rw [← hu]; exact hpack
  · rw [hu]
    let j := (fmt k).mantissaBitsWithoutImplicit; let K := (fmt k).mantissaBits + 1 + j
    have hj_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hlog_j : (2 ^ j).log2 = j := (Nat.log2_eq_iff (Nat.ne_of_gt hj_pos)).mpr
      ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)⟩
    have hspec := Sem.FloatProof.Div.spec_div (fmt k) (fS (fmt k) x.toNat) .positive
      m (2 ^ j) e (-(j : Int)) hpos hj_pos K (by omega) (by rw [hlog_j]; omega)
    have hXdiv : Sem.FloatProof.Div.Xdiv m (2 ^ j) K = m * 2 ^ (K - j + 1) := by
      unfold Sem.FloatProof.Div.Xdiv
      rw [show m * 2 ^ K = (m * 2 ^ (K - j)) * 2 ^ j by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)],
        Nat.mul_div_cancel _ hj_pos, Nat.mul_mod_left]
      simp only [↓reduceIte, Nat.add_zero]
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc, Nat.mul_comm (2 ^ (K - j)) 2]
    have hpack_eq : FloatSpec.pack k (Float.Model.UnpackedFloat.div (fmt k)
        (.finite (fS (fmt k) x.toNat) m e hpos) (.finite .positive (2 ^ j) (-(j : Int)) hj_pos)) =
        rneU k (decide (fS (fmt k) x.toNat = .negative)) m e := UInt64.toNat_inj.1 (by
      simp only [FloatSpec.pack, rneU, sOf_decide]
      rw [hspec, sign_div_pos, hXdiv, show e - -(j : Int) - (K : Int) - 1 = e - ((K - j + 1 : Nat) : Int) by omega,
        rneN_scale (fmt k) _ m e (K - j + 1)])
    rw [hpack_eq, ← pack_canon (k := k) _ m e hpos hc, ← hu]; exact hpack

theorem mulR_one_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : mulR k (roundE k) x (one k) = x := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> simp_all <;> decide
  rw [mulR_eq (fits_of_fkind k) h24 x (one k) hx (one_lt_bits k)]; exact spec_mul_one_non_nan k x hx hn

theorem one_mulR_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : mulR k (roundE k) (one k) x = x := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> simp_all <;> decide
  rw [mulR_eq (fits_of_fkind k) h24 (one k) x (one_lt_bits k) hx]; exact spec_one_mul_non_nan k x hx hn

theorem divR_one_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) : divR k (roundE k) x (one k) = x := by
  have h := Sem.FloatProof.Div.div_eq k hk x (one k) hx (one_lt_bits k)
  simp only [ieeeBin, specBin] at h; rw [h]; exact spec_div_one_non_nan k x hx hn

private theorem flush_one (k : FKind) : flush k (one k) = one k := by cases k <;> decide

private theorem not_tiny_bin_one_f32 (op : FBin) (hop : op = .mul ∨ op = .div) (x : UInt64) :
    tinyFix .float x (fun _ => tinyBin op .float x (one .float)) = x := by
  unfold tinyFix
  by_cases hmin : (x &&& absMask .float == fracMask .float + 1) = true
  · simp only [hmin, Bool.true_and]; simp only [absMask, fracMask, beq_iff_eq] at hmin
    have hexp : (x &&& infBits .float) = 0x00800000 := by
      have := congrArg (· &&& 0x7F800000) hmin
      rwa [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7F800000 = 0x7F800000 by decide] at this
    have hfr : (x &&& fracMask .float) = 0 := by
      have := congrArg (· &&& 0x7FFFFF) hmin
      rwa [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7FFFFF = 0x7FFFFF by decide] at this
    have hmant : mant .float x = 0x800000 := by unfold mant; rw [hexp, hfr]; decide
    have hexpo : expo .float x = -149 := by unfold expo; rw [hexp]; decide
    have htiny : tinyBin op .float x (one .float) = false := by
      rcases hop with rfl | rfl <;> (unfold tinyBin; rw [hmant, hexpo]; decide)
    simp [htiny]
  · simp [hmin]

private theorem bf_mul_one_non_sub (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) (hns : isSub .bfloat x = false) :
    mulR .bfloat roundBf x (one .bfloat) = x := by
  have hpack := pack_unpack_non_nan .bfloat x hx hn; unfold mulR
  simp only [hn, show isNaN .bfloat (one .bfloat) = false by decide,
    show isInf .bfloat (one .bfloat) = false by decide, show isZero .bfloat (one .bfloat) = false by decide,
    show neg .bfloat (one .bfloat) = false by decide, show mant .bfloat (one .bfloat) = 128 by decide,
    show expo .bfloat (one .bfloat) = -7 by decide, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
  rcases classify fits_bfloat x hx with ⟨_, hna', _, _⟩ | ⟨hu, _, hi, hz⟩ | ⟨hu, _, hi, _, hm0⟩ |
    ⟨m, e, hpos, hu, _, hi, hz, hm, he, hc, _⟩
  · simp [hn] at hna'
  · simp only [hi, hz, ↓reduceIte, Bool.false_eq_true]; rw [neg_eq fits_bfloat x, infOf_eq fits_bfloat, ← hu]; exact hpack
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    have hm0' : mant .bfloat x = 0 := UInt64.toNat_inj.1 hm0
    rw [hm0']; simp only [UInt64.zero_mul, roundBf, roundE, roundG, beq_self_eq_true, ↓reduceIte]
    rw [neg_eq fits_bfloat x]; rw [hu] at hpack
    cases hs : fS (fmt .bfloat) x.toNat <;> (rw [hs] at hpack; rw [← hpack]; decide)
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    have hm_lt : m < 2 ^ 8 := by
      rcases hc.2 with ⟨_, h⟩ | ⟨_, h⟩
      · change m < 2 ^ 8 at h; exact h
      · change m < 2 ^ 7 at h; omega
    have hprod_toNat : (mant .bfloat x * 128).toNat = m * 2 ^ 7 := by
      rw [UInt64.toNat_mul, hm, show (128 : UInt64).toNat = 2 ^ 7 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [neg_eq fits_bfloat x]; unfold roundBf
    rw [roundE_pack fits_float _ _ _ (by rw [hprod_toNat]; omega),
      roundE_pack fits_bfloat _ _ _ (by rw [hprod_toNat]; omega), hprod_toNat, he]
    simp only [show m * 2 ^ 7 ≠ 0 by omega, ↓reduceIte]
    have h32 : FloatSpec.pack .float (Float.Model.UnpackedFloat.round (fmt .float)
        (fS (fmt .bfloat) x.toNat) (m * 2 ^ 7) (e + -7)) = x <<< 16 := by
      rw [← cvt_bf16_f32_eq_shl16 x hx hn]; simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
      rw [pack_round_eq_rneU .float _ (m * 2 ^ 7) (e + -7) (by omega),
        rneU_scale .float _ m e 7 (e + -7) (by omega), pack_round_eq_rneU .float _ m e hpos]
    have h16 : FloatSpec.pack .bfloat (Float.Model.UnpackedFloat.round (fmt .bfloat)
        (fS (fmt .bfloat) x.toNat) (m * 2 ^ 7) (e + -7)) = x := by
      rw [pack_round_eq_rneU .bfloat _ (m * 2 ^ 7) (e + -7) (by omega),
        rneU_scale .bfloat _ m e 7 (e + -7) (by omega), ← pack_canon (k := .bfloat) _ m e hpos hc, ← hu]
      exact hpack
    rw [h32, h16]
    have hexp_ne0 : (((x <<< 16) &&& 0x7F800000) == 0) = false := by
      rw [shl16_exp_eq_zero x hx]
      by_cases h0 : (x &&& 0x7F80 == 0) = true
      · exfalso; have hfr_ne0 : (x &&& 0x7F != 0) = true := by
          unfold isZero absMask at hz
          have hz' : x &&& 0x7FFF ≠ 0 := by simpa [beq_eq_false_iff_ne] using hz
          have h0' : x &&& 0x7F80 = 0 := beq_iff_eq.mp h0
          rw [bne_iff_ne]; intro hfr0; apply hz'; apply UInt64.toNat_inj.1; apply Nat.eq_of_testBit_eq; intro i
          simp only [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit]
          have he0 := congrArg (fun u : UInt64 => u.toNat.testBit i) h0'
          have hf0 := congrArg (fun u : UInt64 => u.toNat.testBit i) hfr0
          simp only [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit] at he0 hf0
          by_cases hi : i < 15
          · have hpart : ∀ j < 15, ((0x7F80 : Nat).testBit j || (0x7F : Nat).testBit j) = true := by decide
            have hsplit := hpart i hi; cases hxbit : x.toNat.testBit i <;> simp_all
          · have hm0 : (0x7FFF : Nat).testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x7FFF < 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by omega : 15 ≤ i)))
            simp [hm0]
        unfold isSub infBits fracMask at hns; simp [h0, hfr_ne0] at hns
      · exact Bool.eq_false_iff.mpr h0
    simp [hexp_ne0]

theorem binop_mul_one_non_nan (k : FKind) (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false)
    (hns : (ftz && k == .float) || k == .bfloat → isSub k x = false) :
    (binop .mul k ftz x (one k)).bits = x := by
  cases k with
  | half => simp only [binop, ieeeBin]; exact mulR_one_non_nan .half (by decide) x hx hn
  | double => simp only [binop, specBin]; exact spec_mul_one_non_nan .double x hx hn
  | float =>
    simp only [binop, ieeeBin]
    cases ftz with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact mulR_one_non_nan .float (by decide) x hx hn
    | true =>
      have hflx : flush .float x = x := by unfold flush; simp [hns (by decide)]
      simp only [↓reduceIte, hflx, flush_one]
      rw [mulR_one_non_nan .float (by decide) x hx hn, hflx]
      exact not_tiny_bin_one_f32 .mul (.inl rfl) x
  | bfloat =>
    have hnsub : isSub .bfloat x = false := hns (by cases ftz <;> decide)
    have hflx : flush .bfloat x = x := by unfold flush; simp [hnsub]
    simp only [binop, ieeeBin, hflx, flush_one, ite_self]; exact bf_mul_one_non_sub x hx hn hnsub

theorem binop_div_one_non_nan (k : FKind) (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false)
    (hns : (ftz && k == .float) || k == .bfloat → isSub k x = false) :
    (binop .div k ftz x (one k)).bits = x := by
  cases k with
  | half => simp only [binop, ieeeBin]; exact divR_one_non_nan .half (by decide) x hx hn
  | double => simp only [binop, specBin]; exact spec_div_one_non_nan .double x hx hn
  | float =>
    simp only [binop, ieeeBin]
    cases ftz with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact divR_one_non_nan .float (by decide) x hx hn
    | true =>
      have hflx : flush .float x = x := by unfold flush; simp [hns (by decide)]
      simp only [↓reduceIte, hflx, flush_one]
      rw [divR_one_non_nan .float (by decide) x hx hn, hflx]
      exact not_tiny_bin_one_f32 .div (.inr rfl) x
  | bfloat =>
    have hnsub : isSub .bfloat x = false := hns (by cases ftz <;> decide)
    have hflx : flush .bfloat x = x := by unfold flush; simp [hnsub]
    simp only [binop, hflx, flush_one, ite_self]
    rw [Sem.FloatProof.Div.bf_div x (one .bfloat) hx (one_lt_bits .bfloat)]
    simp only [specBin]
    have hx_shl_lt : (x <<< 16).toNat < 2 ^ 32 := by
      have hx16 : x.toNat < 2 ^ 16 := hx
      rw [shl16_toNat x hx16]; omega
    rw [show one .bfloat <<< 16 = one .float by decide,
      spec_div_one_non_nan .float (x <<< 16) hx_shl_lt (isNaN_shl16 x hx hn),
      spec_div_one_non_nan .bfloat x hx hn, bfOf_shl16_self x hx]
    exact hflx

end AIRLean.Prove.FastDivmod
