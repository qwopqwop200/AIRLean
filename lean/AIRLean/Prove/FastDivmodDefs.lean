/-!
# Runtime Granlund-Montgomery `FastDivmod` helpers (`FastDivmodDefs`)

Lightweight executable definitions for 32-bit unsigned and signed Granlund-Montgomery
reciprocal division checks and divisor recovery, decoupled from the `FloatProof*`
proof stack in `AIRLean.Prove.FastDivmod` so `Symb.Simp` and `VerifiedRewrites`
do not pull float proofs into `airlean-bin`.
-/

namespace AIRLean.Prove.FastDivmod

/-- Decidable Granlund-Montgomery sufficient condition for `(x * m) / 2^(32 + s) = x / d` across
all 32-bit unsigned dividends `x < 2^32`:
* `0 < d`,
* `2^(32 + s) ≤ d * m` (multiplier over-approximates `2^(32 + s) / d`),
* `(2^32 - 1) * (d * m - 2^(32 + s)) < 2^(32 + s)` (cumulative rounding error over `x < 2^32`
  never reaches `1 / d`). -/
def fastDivCheckB (d m s : Nat) : Bool :=
  decide (0 < d) &&
  decide (2 ^ (32 + s) ≤ d * m) &&
  decide ((2 ^ 32 - 1) * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s))

/-- Decidable check for standard 32-bit magic multiplier strength reduction (fits in 64-bit
intermediate product `x * m < 2^64` without overflow). -/
def fastDivBV32CheckB (d m s : Nat) : Bool :=
  fastDivCheckB d m s && decide (d < 2 ^ 32) && decide (m < 2 ^ 32) && decide (s < 32)

/-- Strength-reduced 32-bit unsigned division via 64-bit widening multiply and shift. -/
def fastDivBV32 (m s : Nat) (x : BitVec 32) : BitVec 32 :=
  ((x.setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s)).setWidth 32

/-- Strength-reduced 32-bit unsigned remainder `x - fastDivBV32 m s x * d`. -/
def fastRemBV32 (d m s : Nat) (x : BitVec 32) : BitVec 32 :=
  x - fastDivBV32 m s x * BitVec.ofNat 32 d

/-- Decidable check for the 33-bit Granlund-Montgomery add-shift variant (`m = 2^32 + mLow`,
`1 ≤ s < 32`), covering divisors like `d = 7` where the exact magic multiplier exceeds `2^32 - 1`. -/
def fastDivBV32AddCheckB (d mLow s : Nat) : Bool :=
  fastDivCheckB d (2 ^ 32 + mLow) s &&
  decide (d < 2 ^ 32) && decide (mLow < 2 ^ 32) && decide (1 ≤ s) && decide (s < 32)

/-- Granlund-Montgomery add-shift 32-bit unsigned division (LLVM/Metal codegen for `d = 7`, etc.):
`q0 = mulhi(x, mLow); res = (q0 + ((x - q0) >>> 1)) >>> (s - 1)`. -/
def fastDivBV32Add (mLow s : Nat) (x : BitVec 32) : BitVec 32 :=
  let q0 : BitVec 32 := ((x.setWidth 64 * BitVec.ofNat 64 mLow) >>> 32).setWidth 32
  (q0 + ((x - q0) >>> 1)) >>> (s - 1)

/-- Unique candidate 32-bit divisor `d = ceil(2^(32 + s) / m) = (2^(32 + s) + m - 1) / m`
that a reciprocal magic multiplier `m` and extra shift `s < 32` can stand for.
Returns `none` when `m = 0`, `s ≥ 32`, or `d` falls outside `1 .. 2^32 - 1`. -/
def candidateDivisor32 (m s : Nat) : Option Nat :=
  if m == 0 || decide (32 ≤ s) then none
  else
    let d := (2 ^ (32 + s) + m - 1) / m
    if decide (0 < d) && decide (d < 2 ^ 32) then some d else none

/-- Recover and verify the unique 32-bit unsigned divisor `d` represented by standard
32-bit Granlund-Montgomery multiply-shift `fastDivBV32 m s`. -/
def recoverUnsignedDiv32 (m s : Nat) : Option Nat :=
  match candidateDivisor32 m s with
  | some d => if fastDivBV32CheckB d m s then some d else none
  | none => none

/-- Recover and verify the unique 32-bit unsigned divisor `d` represented by the 33-bit
Granlund-Montgomery add-shift pattern `fastDivBV32Add mLow s` (`m = 2^32 + mLow`). -/
def recoverUnsignedDiv32Add (mLow s : Nat) : Option Nat :=
  match candidateDivisor32 (2 ^ 32 + mLow) s with
  | some d => if fastDivBV32AddCheckB d mLow s then some d else none
  | none => none

/-- Decidable Granlund-Montgomery sufficient condition for signed 32-bit reciprocal division
`((sext64 x * m) >>>a (32 + s)).trunc32 + (x >>> 31) = x.smtSDiv d` across ALL `x : BitVec 32`:
* `0 < d < 2^31` (positive 32-bit signed divisor),
* `2^(32 + s) < d * m` (strictly greater so exact negative multiples do not underflow the floor),
* `(2^31 - 1) * (d * m - 2^(32 + s)) < 2^(32 + s)` (non-negative half `0 ≤ x < 2^31`),
* `2^31 * (d * m - 2^(32 + s)) < 2^(32 + s) + d` (negative half `-2^31 ≤ x < 0`). -/
def fastSDivCheckB (d m s : Nat) : Bool :=
  decide (0 < d) &&
  decide (d < 2 ^ 31) &&
  decide (2 ^ (32 + s) < d * m) &&
  decide ((2 ^ 31 - 1) * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s)) &&
  decide (2 ^ 31 * (d * m - 2 ^ (32 + s)) < 2 ^ (32 + s) + d)

/-- Decidable check for 32-bit signed reciprocal multiply-shift (`m < 2^32`, `s < 32`) where the
64-bit signed product `x.toInt * m` never overflows `[-2^63, 2^63 - 1]`. -/
def fastSDivBV32CheckB (d m s : Nat) : Bool :=
  fastSDivCheckB d m s && decide (m < 2 ^ 32) && decide (s < 32)

/-- Strength-reduced 32-bit signed division via 64-bit sign-extended multiply, arithmetic right
shift, and sign-bit correction: `((sext64 x * m) >>>a (32 + s)).trunc32 + (x >>> 31)`. -/
def fastSDivBV32 (m s : Nat) (x : BitVec 32) : BitVec 32 :=
  ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).setWidth 32 + (x >>> 31)

/-- Recover and verify the unique positive 32-bit signed divisor `d` represented by
`fastSDivBV32 m s`. -/
def recoverSignedDiv32 (m s : Nat) : Option Nat :=
  match candidateDivisor32 m s with
  | some d => if fastSDivBV32CheckB d m s then some d else none
  | none => none

/-- **Granlund-Montgomery division soundness (`Nat`)**: whenever `fastDivCheckB d m s = true`,
`(x * m) / 2^(32 + s) = x / d` for EVERY `x < 2^32`. -/
theorem fastDiv_sound {d m s x : Nat}
    (hchk : fastDivCheckB d m s = true) (hx : x < 2 ^ 32) :
    (x * m) / 2 ^ (32 + s) = x / d := by
  simp only [fastDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hd, hlo⟩, herr⟩ := hchk
  let P := 2 ^ (32 + s)
  let e := d * m - P
  have hPpos : 0 < P := Nat.two_pow_pos (32 + s)
  have hdm : d * m = P + e := by omega
  let q := x / d
  let r := x % d
  have hqr : x = q * d + r := by
    have := Nat.div_add_mod x d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr : r < d := Nat.mod_lt x hd
  have hmul : x * m * d = q * P * d + (r * P + x * e) := by
    calc x * m * d = x * (d * m) := by rw [Nat.mul_assoc, Nat.mul_comm m d]
      _ = x * (P + e) := by rw [hdm]
      _ = x * P + x * e := Nat.mul_add x P e
      _ = (q * d + r) * P + x * e := by rw [hqr]
      _ = q * d * P + r * P + x * e := by rw [Nat.add_mul]
      _ = q * P * d + (r * P + x * e) := by
        rw [Nat.mul_assoc q d P, Nat.mul_comm d P, ← Nat.mul_assoc q P d, Nat.add_assoc]
  have hlower_d : q * P * d ≤ x * m * d := by omega
  have hlower : q * P ≤ x * m := Nat.le_of_mul_le_mul_right hlower_d hd
  have hxe : x * e < P := by
    have hxle : x ≤ 2 ^ 32 - 1 := by omega
    have hmul_le : x * e ≤ (2 ^ 32 - 1) * e := Nat.mul_le_mul_right e hxle
    exact Nat.lt_of_le_of_lt hmul_le herr
  have hrP : r * P + P ≤ d * P := by
    have hr1 : r + 1 ≤ d := hr
    have h1 := Nat.mul_le_mul_right P hr1
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  have hupper_d : x * m * d < (q + 1) * P * d := by
    have h1 : (q + 1) * P * d = q * P * d + d * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm P d]
    omega
  have hupper : x * m < (q + 1) * P := Nat.lt_of_mul_lt_mul_right hupper_d
  have hdiv_ge : q ≤ (x * m) / P := (Nat.le_div_iff_mul_le hPpos).mpr hlower
  have hdiv_lt : (x * m) / P < q + 1 := (Nat.div_lt_iff_lt_mul hPpos).mpr hupper
  exact Nat.le_antisymm (Nat.le_of_lt_succ hdiv_lt) hdiv_ge


/-- **BitVec 32 Granlund-Montgomery division soundness**: for every `x : BitVec 32`,
`fastDivBV32 m s x = x / BitVec.ofNat 32 d` whenever `fastDivBV32CheckB d m s = true`. -/
theorem fastDivBV32_sound {d m s : Nat} (hchk : fastDivBV32CheckB d m s = true)
    (x : BitVec 32) :
    fastDivBV32 m s x = x / BitVec.ofNat 32 d := by
  simp only [fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdiv, hd32⟩, hm32⟩, _⟩ := hchk
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hxm64 : x.toNat * m < 2 ^ 64 := by
    have h1 : x.toNat * m < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hx hm32
    exact Nat.lt_of_lt_of_le h1 (by decide)
  have hm64 : m < 2 ^ 64 := Nat.lt_trans hm32 (by decide)
  have hnat := fastDiv_sound hdiv hx
  apply BitVec.eq_of_toNat_eq
  simp only [fastDivBV32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hm64,
    Nat.mod_eq_of_lt hxm64, Nat.mod_eq_of_lt hd32, hnat]
  have hq : x.toNat / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  exact Nat.mod_eq_of_lt hq


/-- **BitVec 32 add-shift Granlund-Montgomery division soundness**: covers 33-bit magic
multipliers (`m = 2^32 + mLow`, e.g. `d = 7`, `mLow = 0x24924925`, `s = 3`) without 64-bit
overflow. -/
theorem fastDivBV32Add_sound {d mLow s : Nat} (hchk : fastDivBV32AddCheckB d mLow s = true)
    (x : BitVec 32) :
    fastDivBV32Add mLow s x = x / BitVec.ofNat 32 d := by
  simp only [fastDivBV32AddCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hdiv, hd32⟩, hm32⟩, hs1⟩, _⟩ := hchk
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hxm64 : x.toNat * mLow < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hm32) (by decide)
  have hm64 : mLow < 2 ^ 64 := Nat.lt_trans hm32 (by decide)
  let q0n := (x.toNat * mLow) / 2 ^ 32
  have hq0_le : q0n ≤ x.toNat := by
    have hmul_le : x.toNat * mLow ≤ x.toNat * 2 ^ 32 :=
      Nat.mul_le_mul_left x.toNat (Nat.le_of_lt hm32)
    have h1 := Nat.div_le_div_right (c := 2 ^ 32) hmul_le
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 32)] at h1
    exact h1
  have hq0_lt : q0n < 2 ^ 32 := Nat.lt_of_le_of_lt hq0_le hx
  have hnat := fastDiv_sound hdiv hx
  have havg_eq : q0n + (x.toNat - q0n) / 2 = (x.toNat + q0n) / 2 := by omega
  have havg_lt : q0n + (x.toNat - q0n) / 2 < 2 ^ 32 := by omega
  have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
    cases s with
    | zero => omega
    | succ s' => simp [Nat.pow_succ, Nat.mul_comm]
  have hdiv_step : (x.toNat + q0n) / 2 / 2 ^ (s - 1) = (x.toNat * (2 ^ 32 + mLow)) / 2 ^ (32 + s) := by
    rw [Nat.div_div_eq_div_mul, hpow]
    have hsplit : (x.toNat * (2 ^ 32 + mLow)) / 2 ^ 32 = x.toNat + q0n := by
      rw [Nat.mul_add, Nat.add_comm (x.toNat * 2 ^ 32),
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]
      omega
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hsplit]
  apply BitVec.eq_of_toNat_eq
  unfold fastDivBV32Add
  dsimp only
  have hq0_toNat : (((x.setWidth 64 * BitVec.ofNat 64 mLow) >>> 32).setWidth 32).toNat = q0n := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hm64,
      Nat.mod_eq_of_lt hxm64, Nat.mod_eq_of_lt hq0_lt]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_udiv,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hq0_toNat]
  have hsub_mod : (2 ^ 32 - q0n + x.toNat) % 2 ^ 32 = x.toNat - q0n := by
    have h1 : 2 ^ 32 - q0n + x.toNat = 2 ^ 32 + (x.toNat - q0n) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_mod, Nat.pow_one, Nat.mod_eq_of_lt havg_lt, havg_eq, hdiv_step, hnat,
    Nat.mod_eq_of_lt hd32]


end AIRLean.Prove.FastDivmod
