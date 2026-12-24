import AIRLean.Sem.FloatProofDiv
import AIRLean.Sem.FloatProofApple

/-!
# Granlund-Montgomery `FastDivmod` & Exact Float Cast / Unit Identities

Formalizes two families of bit-exact compiler strength-reduction and algebraic rewrite rules
ubiquitous in Metal / MLX / ggml GPU kernels:

1. **Granlund-Montgomery 32-bit `FastDivmod` & inverse reciprocal recovery** (`fastDivCheckB`,
   `fastDiv_sound`, `fastRem_sound`, `fastDivBV32_sound`, `fastRemBV32_sound`,
   `fastDivBV32Add_sound`, `fastRemBV32Add_sound`, `candidateDivisor32`,
   `recoverUnsignedDiv32`, `recoverUnsignedDiv32_sound`, `recoverUnsignedDiv32Add`,
   `recoverUnsignedDiv32Add_sound`, `fastSDivCheckB`, `fastSDivBV32CheckB`, `fastSDivBV32`,
   `fastSDivBV32_sound`, `recoverSignedDiv32`, `recoverSignedDiv32_sound`):
   Verifies that replacing `x / d` with `((x * m) >>> (32 + s))` (and `x % d` with
   `x - q * d`) is exact for ALL 32-bit unsigned dividends `x < 2^32` whenever
   `d > 0`, `2^(32 + s) ≤ d * m`, and `(2^32 - 1) * (d * m - 2^(32 + s)) < 2^(32 + s)`.
   Covers standard 32-bit magic multipliers (`m < 2^32`, e.g. `d = 3, 5, 10, 12, 64, 128`),
   the 33-bit Granlund-Montgomery add-shift variant (`m = 2^32 + mLow`, e.g. `d = 7`),
   inverse divisor recovery (`candidateDivisor32`), and signed 32-bit reciprocal division
   `((sext64 x * m) >>>a (32 + s)).trunc32 + (x >>> 31) = x.smtSDiv d`.

2. **Bit-exact float sign-bit, `bf16 ↔ f32` cast round-trip, and `1.0` unit `mul`/`div` rules**
   (modeled on VeriTile `CastExact` over `AIRLean.Sem.Float` / `Sem.FloatSpec`):
   * `fneg_fneg_id`, `fabs_fabs_id`, `fabs_fneg_id` — bitwise exact for all 4 `FKind`s (`half`,
     `bfloat`, `float`, `double`) on ALL bit patterns including NaNs and `-0.0`.
   * `bf16_roundtrip_non_nan`, `bf16_roundtrip_spec_non_nan` — IEEE `bfloat → f32 → bfloat`
     round-trip is bit-exact identity on every non-NaN `bfloat` (preserving `-0.0`, subnormals,
     normals, `±Inf`).
   * `bf16_roundtrip_apple_flush`, `bf16_roundtrip_apple_non_sub` — Apple GPU `fptrunc` (`roundBf`)
     round-trip flushes subnormals (`= flush .bfloat x`) and is bit-exact identity on all non-NaN,
     non-subnormal `bfloat` values (`±0.0`, normals, `±Inf`).
   * `mulR_one_non_nan`, `one_mulR_non_nan`, `divR_one_non_nan`, `spec_mul_one_non_nan`,
     `spec_one_mul_non_nan`, `spec_div_one_non_nan`, `binop_mul_one_non_nan`,
     `binop_div_one_non_nan` — multiplying or dividing any non-NaN IEEE float by `+1.0` (`one k`)
     is bit-exact identity (preserving `-0.0`, subnormals, normals, `±Inf`), with exact Apple FTZ
     side conditions for `binop`.
-/

namespace AIRLean.Prove.FastDivmod
open AIRLean.IR (FKind)
open AIRLean.Sem
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof
open Float.Model (Format)
open Float.Model.UnpackedFloat (Sign)

/-! ## Part 1: Granlund-Montgomery 32-bit Unsigned `FastDivmod` -/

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

/-- **Granlund-Montgomery remainder soundness (`Nat`)**: under `fastDivCheckB d m s = true`,
`x - ((x * m) / 2^(32 + s)) * d = x % d` for EVERY `x < 2^32`. -/
theorem fastRem_sound {d m s x : Nat}
    (hchk : fastDivCheckB d m s = true) (hx : x < 2 ^ 32) :
    x - ((x * m) / 2 ^ (32 + s)) * d = x % d := by
  rw [fastDiv_sound hchk hx]
  have hdm := Nat.div_add_mod x d
  rw [Nat.mul_comm] at hdm
  omega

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

/-- **BitVec 32 Granlund-Montgomery remainder soundness**: for every `x : BitVec 32`,
`fastRemBV32 d m s x = x % BitVec.ofNat 32 d` whenever `fastDivBV32CheckB d m s = true`. -/
theorem fastRemBV32_sound {d m s : Nat} (hchk : fastDivBV32CheckB d m s = true)
    (x : BitVec 32) :
    fastRemBV32 d m s x = x % BitVec.ofNat 32 d := by
  unfold fastRemBV32
  rw [fastDivBV32_sound hchk x]
  simp only [fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨-, hd32⟩, -⟩, -⟩ := hchk
  have hx : x.toNat < 2 ^ 32 := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt hd32]
  have hqd_le : x.toNat / d * d ≤ x.toNat := by
    have := Nat.div_add_mod x.toNat d
    rw [Nat.mul_comm] at this
    omega
  have hqd_lt : x.toNat / d * d < 2 ^ 32 := Nat.lt_of_le_of_lt hqd_le hx
  rw [Nat.mod_eq_of_lt hqd_lt]
  have hsub : 2 ^ 32 - x.toNat / d * d + x.toNat = 2 ^ 32 + (x.toNat - x.toNat / d * d) := by
    omega
  rw [hsub, Nat.add_mod_left]
  have hrem : x.toNat - x.toNat / d * d = x.toNat % d := by
    have := Nat.div_add_mod x.toNat d
    rw [Nat.mul_comm] at this
    omega
  rw [hrem]
  have hrem_lt : x.toNat % d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  exact Nat.mod_eq_of_lt hrem_lt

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

/-- **BitVec 32 add-shift Granlund-Montgomery remainder soundness**. -/
theorem fastRemBV32Add_sound {d mLow s : Nat} (hchk : fastDivBV32AddCheckB d mLow s = true)
    (x : BitVec 32) :
    x - fastDivBV32Add mLow s x * BitVec.ofNat 32 d = x % BitVec.ofNat 32 d := by
  rw [fastDivBV32Add_sound hchk x]
  simp only [fastDivBV32AddCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨-, hd32⟩, -⟩, -⟩, -⟩ := hchk
  have hx : x.toNat < 2 ^ 32 := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt hd32]
  have hqd_le : x.toNat / d * d ≤ x.toNat := by
    have := Nat.div_add_mod x.toNat d
    rw [Nat.mul_comm] at this
    omega
  have hqd_lt : x.toNat / d * d < 2 ^ 32 := Nat.lt_of_le_of_lt hqd_le hx
  rw [Nat.mod_eq_of_lt hqd_lt]
  have hsub : 2 ^ 32 - x.toNat / d * d + x.toNat = 2 ^ 32 + (x.toNat - x.toNat / d * d) := by
    omega
  rw [hsub, Nat.add_mod_left]
  have hrem : x.toNat - x.toNat / d * d = x.toNat % d := by
    have := Nat.div_add_mod x.toNat d
    rw [Nat.mul_comm] at this
    omega
  rw [hrem]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)

/-! ### Part 1B: Inverse Reciprocal-Divisor Recovery & Signed 32-bit `FastDivmod` -/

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

/-- **Inverse reciprocal unsigned 32-bit division soundness**: whenever
`recoverUnsignedDiv32 m s = some d`, `fastDivBV32 m s x = x / BitVec.ofNat 32 d` for EVERY
`x : BitVec 32`. -/
theorem recoverUnsignedDiv32_sound {m s d : Nat}
    (hrec : recoverUnsignedDiv32 m s = some d) (x : BitVec 32) :
    fastDivBV32 m s x = x / BitVec.ofNat 32 d := by
  unfold recoverUnsignedDiv32 at hrec
  cases hc : candidateDivisor32 m s with
  | none => simp [hc] at hrec
  | some d0 =>
    simp only [hc] at hrec
    split at hrec
    · next hchk =>
      simp only [Option.some.injEq] at hrec
      subst hrec
      exact fastDivBV32_sound hchk x
    · cases hrec

/-- Recover and verify the unique 32-bit unsigned divisor `d` represented by the 33-bit
Granlund-Montgomery add-shift pattern `fastDivBV32Add mLow s` (`m = 2^32 + mLow`). -/
def recoverUnsignedDiv32Add (mLow s : Nat) : Option Nat :=
  match candidateDivisor32 (2 ^ 32 + mLow) s with
  | some d => if fastDivBV32AddCheckB d mLow s then some d else none
  | none => none

/-- **Inverse reciprocal 33-bit add-shift unsigned division soundness**: whenever
`recoverUnsignedDiv32Add mLow s = some d`, `fastDivBV32Add mLow s x = x / BitVec.ofNat 32 d`
for EVERY `x : BitVec 32`. -/
theorem recoverUnsignedDiv32Add_sound {mLow s d : Nat}
    (hrec : recoverUnsignedDiv32Add mLow s = some d) (x : BitVec 32) :
    fastDivBV32Add mLow s x = x / BitVec.ofNat 32 d := by
  unfold recoverUnsignedDiv32Add at hrec
  cases hc : candidateDivisor32 (2 ^ 32 + mLow) s with
  | none => simp [hc] at hrec
  | some d0 =>
    simp only [hc] at hrec
    split at hrec
    · next hchk =>
      simp only [Option.some.injEq] at hrec
      subst hrec
      exact fastDivBV32Add_sound hchk x
    · cases hrec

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

private theorem fastSDivPos_nat {d m s x : Nat}
    (hchk : fastSDivCheckB d m s = true) (hx : x < 2 ^ 31) :
    (x * m) / 2 ^ (32 + s) = x / d := by
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hd, _⟩, hlo⟩, herrPos⟩, _⟩ := hchk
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
    have hxle : x ≤ 2 ^ 31 - 1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e hxle) herrPos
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

private theorem fastSDivNeg_nat {d m s y : Nat}
    (hchk : fastSDivCheckB d m s = true) (hy1 : 1 ≤ y) (hyle : y ≤ 2 ^ 31) :
    (y * m - 1) / 2 ^ (32 + s) = y / d := by
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hd, hd31⟩, hlo⟩, _⟩, herrNeg⟩ := hchk
  let P := 2 ^ (32 + s)
  let e := d * m - P
  have hPpos : 0 < P := Nat.two_pow_pos (32 + s)
  have hPge32 : 2 ^ 32 ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
  have he1 : 1 ≤ e := by omega
  have hdm : d * m = P + e := by omega
  have hm1 : 1 ≤ m := by
    cases m with
    | zero => simp at hlo
    | succ _ => omega
  have hym1 : 1 ≤ y * m := Nat.mul_pos hy1 hm1
  let q := y / d
  let r := y % d
  have hqr : y = q * d + r := by
    have := Nat.div_add_mod y d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr : r < d := Nat.mod_lt y hd
  have hmul : y * m * d = q * P * d + (r * P + y * e) := by
    calc y * m * d = y * (d * m) := by rw [Nat.mul_assoc, Nat.mul_comm m d]
      _ = y * (P + e) := by rw [hdm]
      _ = y * P + y * e := Nat.mul_add y P e
      _ = (q * d + r) * P + y * e := by rw [hqr]
      _ = q * d * P + r * P + y * e := by rw [Nat.add_mul]
      _ = q * P * d + (r * P + y * e) := by
        rw [Nat.mul_assoc q d P, Nat.mul_comm d P, ← Nat.mul_assoc q P d, Nat.add_assoc]
  have hsubd : (y * m - 1) * d + d = y * m * d := by
    have h1 : y * m - 1 + 1 = y * m := by omega
    calc (y * m - 1) * d + d = (y * m - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
      _ = y * m * d := by rw [h1]
  have hd_le_rem : d ≤ r * P + y * e := by
    cases hr0 : r with
    | zero =>
      have hqr0 : y = q * d := by rw [hqr, hr0, Nat.add_zero]
      have hq1 : 1 ≤ q := by
        cases hq : q with
        | zero => rw [hq, Nat.zero_mul] at hqr0; omega
        | succ _ => omega
      have hdy : d ≤ y := by
        have h1 : 1 * d ≤ q * d := Nat.mul_le_mul_right d hq1
        omega
      have hye : y ≤ y * e := by
        have h1 : y * 1 ≤ y * e := Nat.mul_le_mul_left y he1
        omega
      omega
    | succ r' =>
      have hrP : P ≤ (r' + 1) * P := by
        have h1 : 1 * P ≤ (r' + 1) * P := Nat.mul_le_mul_right P (by omega)
        omega
      omega
  have hlower_d : q * P * d ≤ (y * m - 1) * d := by omega
  have hlower : q * P ≤ y * m - 1 := Nat.le_of_mul_le_mul_right hlower_d hd
  have hye : y * e < P + d :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e hyle) herrNeg
  have hrP : r * P + P ≤ d * P := by
    have hr1 : r + 1 ≤ d := hr
    have h1 := Nat.mul_le_mul_right P hr1
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  have hupper_d : (y * m - 1) * d < (q + 1) * P * d := by
    have h1 : (q + 1) * P * d = q * P * d + d * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm P d]
    omega
  have hupper : y * m - 1 < (q + 1) * P := Nat.lt_of_mul_lt_mul_right hupper_d
  have hdiv_ge : q ≤ (y * m - 1) / P := (Nat.le_div_iff_mul_le hPpos).mpr hlower
  have hdiv_lt : (y * m - 1) / P < q + 1 := (Nat.div_lt_iff_lt_mul hPpos).mpr hupper
  exact Nat.le_antisymm (Nat.le_of_lt_succ hdiv_lt) hdiv_ge

private theorem int_bmod_self {z : Int} {n : Nat}
    (hlo : -((2 ^ n : Nat) : Int) ≤ z) (hhi : z < ((2 ^ n : Nat) : Int)) :
    z.bmod (2 ^ (n + 1)) = z := by
  have hpow : (2 ^ (n + 1) : Nat) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hhalf : ((2 ^ (n + 1) + 1) / 2 : Nat) = 2 ^ n := by omega
  rw [Int.bmod_def]
  by_cases hneg : z < 0
  · have hmod : z % ((2 ^ (n + 1) : Nat) : Int) = z + ((2 ^ (n + 1) : Nat) : Int) := by
      rw [← Int.add_emod_right z ((2 ^ (n + 1) : Nat) : Int)]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega
  · have hmod : z % ((2 ^ (n + 1) : Nat) : Int) = z :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega

private theorem bv64_setWidth32_toInt (v : BitVec 64)
    (hlo : -((2 ^ 31 : Nat) : Int) ≤ v.toInt) (hhi : v.toInt < ((2 ^ 31 : Nat) : Int)) :
    (v.setWidth 32).toInt = v.toInt := by
  rw [BitVec.toInt_setWidth]
  have hmod : (v.toNat : Int) % ((2 ^ 32 : Nat) : Int) = v.toInt % ((2 ^ 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · have hsub : (v.toNat : Int) =
          ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) + ((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int) := by
        omega
      calc (v.toNat : Int) % ((2 ^ 32 : Nat) : Int)
          = (((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) + ((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int)) %
              ((2 ^ 32 : Nat) : Int) := by rw [← hsub]
        _ = ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) :=
            Int.add_mul_emod_self_left _ _ _
  have hbmod : (v.toNat : Int).bmod (2 ^ 32) = v.toInt.bmod (2 ^ 32) := by
    simp only [Int.bmod_def, hmod]
  rw [hbmod]
  exact int_bmod_self (n := 31) hlo hhi

private theorem int_ediv_neg_pos (a P : Nat) (ha : 1 ≤ a) (hP : 0 < P) :
    (-(a : Int)) / (P : Int) = -(((a - 1) / P + 1 : Nat) : Int) := by
  let q : Nat := (a - 1) / P
  let r : Nat := (a - 1) % P
  have hdiv : P * q + r = a - 1 := Nat.div_add_mod (a - 1) P
  have hmod : r < P := Nat.mod_lt (a - 1) hP
  have hmul_int : (P : Int) * (-((q + 1 : Nat) : Int)) = -(((P * q + P : Nat) : Int)) := by
    rw [Int.mul_neg, ← Int.natCast_mul, Nat.mul_add, Nat.mul_one]
  have ha_eq : -(a : Int) = ((P - 1 - r : Nat) : Int) + (-((q + 1 : Nat) : Int)) * (P : Int) := by
    rw [Int.mul_comm, hmul_int]
    omega
  rw [ha_eq, Int.add_mul_ediv_right _ _ (by omega)]
  have hrem_nn : (0 : Int) ≤ ((P - 1 - r : Nat) : Int) := by omega
  have hrem_lt : ((P - 1 - r : Nat) : Int) < (P : Int) := by omega
  rw [Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, Int.zero_add]

/-- **BitVec 32 signed Granlund-Montgomery division soundness**: for every `x : BitVec 32`,
`fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d)` whenever `fastSDivBV32CheckB d m s = true`. -/
theorem fastSDivBV32_sound {d m s : Nat} (hchk : fastSDivBV32CheckB d m s = true)
    (x : BitVec 32) :
    fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d) := by
  simp only [fastSDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hsdiv, hm32⟩, hs32⟩ := hchk
  have hsdiv0 := hsdiv
  simp only [fastSDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hsdiv
  obtain ⟨⟨⟨⟨hd0, hd31⟩, hlo⟩, herrPos⟩, herrNeg⟩ := hsdiv
  have hPge32 : 2 ^ 32 ≤ 2 ^ (32 + s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd2 : 2 ≤ d := by
    match d with
    | 0 => omega
    | 1 => simp at hlo; omega
    | _ + 2 => omega
  have hd_nz : BitVec.ofNat 32 d ≠ 0#32 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at this
    omega
  have hd_msb : (BitVec.ofNat 32 d).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), decide_eq_false_iff_not]
    omega
  have hd_toInt : (BitVec.ofNat 32 d).toInt = (d : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)]
    split <;> omega
  have hx_lo : -((2 ^ 31 : Nat) : Int) ≤ x.toInt := by
    have := x.le_toInt; simpa using this
  have hx_hi : x.toInt < ((2 ^ 31 : Nat) : Int) := by
    have := x.toInt_lt; simpa using this
  have hsext : (x.signExtend 64).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend]
    simp only [show min 64 32 = 32 by decide]
    exact int_bmod_self (n := 31) hx_lo hx_hi
  have hm_toInt : (BitVec.ofNat 64 m).toInt = (m : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
    split <;> omega
  have hprod_toInt : (x.signExtend 64 * BitVec.ofNat 64 m).toInt = x.toInt * (m : Int) := by
    rw [BitVec.toInt_mul, hsext, hm_toInt]
    have hlo64 : -((2 ^ 63 : Nat) : Int) ≤ x.toInt * (m : Int) := by
      by_cases hneg : x.toInt < 0
      · let y : Nat := (-x.toInt).toNat
        have hxy : x.toInt = -(y : Int) := by omega
        have hyle : y ≤ 2 ^ 31 := by omega
        have hmul : y * m ≤ 2 ^ 31 * (2 ^ 32 - 1) :=
          Nat.mul_le_mul hyle (by omega)
        rw [hxy, Int.neg_mul, ← Int.natCast_mul]
        omega
      · have : 0 ≤ x.toInt * (m : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
    have hhi64 : x.toInt * (m : Int) < ((2 ^ 63 : Nat) : Int) := by
      by_cases hneg : x.toInt < 0
      · have : x.toInt * (m : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      · let y : Nat := x.toInt.toNat
        have hxy : x.toInt = (y : Int) := by omega
        have hyle : y < 2 ^ 31 := by omega
        have hmul : y * m ≤ (2 ^ 31 - 1) * (2 ^ 32 - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [hxy, ← Int.natCast_mul]
        omega
    exact int_bmod_self (n := 63) hlo64 hhi64
  have hsh_toInt :
      ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt =
        (x.toInt * (m : Int)) / ((2 ^ (32 + s) : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, hprod_toInt, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  have hsdiv_eq : (x.smtSDiv (BitVec.ofNat 32 d)).toInt = x.toInt.tdiv (d : Int) := by
    have hsmt : x.smtSDiv (BitVec.ofNat 32 d) = x.sdiv (BitVec.ofNat 32 d) := by
      unfold BitVec.smtSDiv BitVec.sdiv
      cases x.msb <;> simp [hd_msb, BitVec.smtUDiv, hd_nz]
    rw [hsmt, BitVec.toInt_sdiv, hd_toInt]
    have hlo32 : -((2 ^ 31 : Nat) : Int) ≤ x.toInt.tdiv (d : Int) := by
      by_cases hneg : x.toInt < 0
      · let y : Nat := (-x.toInt).toNat
        have hxy : x.toInt = -(y : Int) := by omega
        have hyle : y ≤ 2 ^ 31 := by omega
        have hle : y / d ≤ 2 ^ 31 := Nat.le_trans (Nat.div_le_self _ _) hyle
        rw [hxy, Int.neg_tdiv]
        have hdiv_cast : (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) := rfl
        rw [hdiv_cast]
        have hle' : ((y / d : Nat) : Int) ≤ ((2 ^ 31 : Nat) : Int) := Int.ofNat_le.mpr hle
        omega
      · have : 0 ≤ x.toInt.tdiv (d : Int) := Int.tdiv_nonneg (by omega) (by omega)
        omega
    have hhi32 : x.toInt.tdiv (d : Int) < ((2 ^ 31 : Nat) : Int) := by
      by_cases hneg : x.toInt < 0
      · let y : Nat := (-x.toInt).toNat
        have hxy : x.toInt = -(y : Int) := by omega
        rw [hxy, Int.neg_tdiv]
        have hdiv_cast : (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) := rfl
        rw [hdiv_cast]
        have hnn : (0 : Int) ≤ ((y / d : Nat) : Int) := Int.natCast_nonneg _
        omega
      · let y : Nat := x.toInt.toNat
        have hxy : x.toInt = (y : Int) := by omega
        have hylt : y < 2 ^ 31 := by omega
        have hlt : y / d < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hylt
        rw [hxy]
        have hdiv_cast : (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) := rfl
        rw [hdiv_cast]
        exact Int.ofNat_lt.mpr hlt
    exact int_bmod_self (n := 31) hlo32 hhi32
  apply BitVec.eq_of_toInt_eq
  rw [hsdiv_eq]
  unfold fastSDivBV32
  by_cases hneg : x.toInt < 0
  · -- Negative case: -2^31 ≤ x.toInt < 0
    have hsign : (x >>> 31) = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      have hxge : 2 ^ 31 ≤ x.toNat := by
        rw [BitVec.toInt_eq_toNat_cond] at hneg
        split at hneg <;> omega
      have hxlt : x.toNat < 2 ^ 32 := x.isLt
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt_le hxge (by omega)
    let y : Nat := (-x.toInt).toNat
    have hy1 : 1 ≤ y := by omega
    have hyle : y ≤ 2 ^ 31 := by omega
    have hxy : x.toInt = -(y : Int) := by omega
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hlo
      | succ _ => omega
    have hq64 : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt =
        -(((y / d + 1 : Nat) : Int)) := by
      rw [hsh_toInt, hxy, Int.neg_mul, ← Int.natCast_mul,
        int_ediv_neg_pos (y * m) (2 ^ (32 + s)) (Nat.mul_pos hy1 hm1) (Nat.two_pow_pos _),
        fastSDivNeg_nat hsdiv0 hy1 hyle]
    have hyd_le : y / d ≤ 2 ^ 30 := by
      have h1 : y / d ≤ 2 ^ 31 / 2 := Nat.le_trans (Nat.div_le_div_right hyle) (Nat.div_le_div_left hd2 (by decide))
      omega
    have hyd_le_int : ((y / d : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr hyd_le
    have hyd_nn_int : (0 : Int) ≤ ((y / d : Nat) : Int) := Int.natCast_nonneg _
    have hq_cast : ((y / d + 1 : Nat) : Int) = ((y / d : Nat) : Int) + 1 := Int.natCast_add _ 1
    have hq64_lo : -((2 ^ 31 : Nat) : Int) ≤ ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt := by
      rw [hq64, hq_cast]; omega
    have hq64_hi : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt < ((2 ^ 31 : Nat) : Int) := by
      rw [hq64, hq_cast]; omega
    have hq32 : (((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).setWidth 32).toInt =
        -(((y / d + 1 : Nat) : Int)) := by
      rw [bv64_setWidth32_toInt _ hq64_lo hq64_hi, hq64]
    rw [hsign, BitVec.toInt_add, hq32]
    have h1int : (1#32 : BitVec 32).toInt = 1 := rfl
    rw [h1int, hxy, Int.neg_tdiv]
    have hdiv_cast : (y : Int).tdiv (d : Int) = ((y / d : Nat) : Int) := rfl
    rw [hdiv_cast, hq_cast]
    have hadd_bmod : (-(((y / d : Nat) : Int) + 1) + 1).bmod (2 ^ 32) = -(((y / d : Nat) : Int) + 1) + 1 :=
      int_bmod_self (n := 31) (by omega) (by omega)
    rw [hadd_bmod]
    omega
  · -- Non-negative case: 0 ≤ x.toInt < 2^31
    have hsign : (x >>> 31) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have hxlt : x.toNat < 2 ^ 31 := by
        rw [BitVec.toInt_eq_toNat_cond] at hneg
        split at hneg <;> omega
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hxlt
    have hxlt : x.toNat < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg
      split at hneg <;> omega
    have hxn : x.toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hq64 : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt =
        ((x.toNat / d : Nat) : Int) := by
      rw [hsh_toInt, hxn, ← Int.natCast_mul]
      have hdiv_cast : ((x.toNat * m : Nat) : Int) / ((2 ^ (32 + s) : Nat) : Int) =
          (((x.toNat * m) / 2 ^ (32 + s) : Nat) : Int) := rfl
      rw [hdiv_cast, fastSDivPos_nat hsdiv0 hxlt]
    have hxd_lt : x.toNat / d < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxlt
    have hxd_lt_int : ((x.toNat / d : Nat) : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hxd_lt
    have hxd_nn_int : (0 : Int) ≤ ((x.toNat / d : Nat) : Int) := Int.natCast_nonneg _
    have hq64_lo : -((2 ^ 31 : Nat) : Int) ≤ ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt := by
      rw [hq64]; omega
    have hq64_hi : ((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).toInt < ((2 ^ 31 : Nat) : Int) := by
      rw [hq64]; omega
    have hq32 : (((x.signExtend 64 * BitVec.ofNat 64 m).sshiftRight (32 + s)).setWidth 32).toInt =
        ((x.toNat / d : Nat) : Int) := by
      rw [bv64_setWidth32_toInt _ hq64_lo hq64_hi, hq64]
    rw [hsign, BitVec.add_zero, hq32, hxn]
    rfl

/-- **Inverse reciprocal signed 32-bit division soundness**: whenever
`recoverSignedDiv32 m s = some d`, `fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d)` for EVERY
`x : BitVec 32`. -/
theorem recoverSignedDiv32_sound {m s d : Nat}
    (hrec : recoverSignedDiv32 m s = some d) (x : BitVec 32) :
    fastSDivBV32 m s x = x.smtSDiv (BitVec.ofNat 32 d) := by
  unfold recoverSignedDiv32 at hrec
  cases hc : candidateDivisor32 m s with
  | none => simp [hc] at hrec
  | some d0 =>
    simp only [hc] at hrec
    split at hrec
    · next hchk =>
      simp only [Option.some.injEq] at hrec
      subst hrec
      exact fastSDivBV32_sound hchk x
    · cases hrec

/-! ## Part 2: Bit-Exact Sign-Bit Involutions (`fneg`, `fabs`) -/

/-- **`fneg` involution**: `fneg k (fneg k x) = x` bit-for-bit across all 4 `FKind`s (`half`,
`bfloat`, `float`, `double`), including NaN payloads and `-0.0`. -/
theorem fneg_fneg_id (k : FKind) (x : UInt64) :
    Sem.Float.fneg k (Sem.Float.fneg k x) = x := by
  unfold Sem.Float.fneg
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

/-- **`fabs` idempotence**: `fabs k (fabs k x) = fabs k x` bit-for-bit across all 4 `FKind`s. -/
theorem fabs_fabs_id (k : FKind) (x : UInt64) :
    Sem.Float.fabs k (Sem.Float.fabs k x) = Sem.Float.fabs k x := by
  unfold Sem.Float.fabs
  rw [UInt64.and_assoc, UInt64.and_self]

/-- **`fabs` absorbs `fneg`**: `fabs k (fneg k x) = fabs k x` bit-for-bit across all 4 `FKind`s,
including NaNs and signed zeros. -/
theorem fabs_fneg_id (k : FKind) (x : UInt64) :
    Sem.Float.fabs k (Sem.Float.fneg k x) = Sem.Float.fabs k x := by
  unfold Sem.Float.fabs Sem.Float.fneg
  have hdisj : Sem.Float.signBit k &&& Sem.Float.absMask k = 0 := by
    cases k <;> decide
  apply UInt64.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
  have hbit : ((Sem.Float.signBit k).toNat.testBit i && (Sem.Float.absMask k).toNat.testBit i) = false := by
    have := congrArg (fun u : UInt64 => u.toNat.testBit i) hdisj
    simpa [UInt64.toNat_and, Nat.testBit_and] using this
  cases h1 : (Sem.Float.absMask k).toNat.testBit i
  · simp
  · rw [h1, Bool.and_true] at hbit
    simp [hbit]

/-! ## Part 3: Core IEEE `pack ∘ unpack = id` for Non-NaN Bit Patterns -/

private theorem fits_of_fkind : (k : FKind) → Fits k
  | .half => fits_half
  | .bfloat => fits_bfloat
  | .float => fits_float
  | .double => fits_double

/-- Packing an unpacked non-NaN IEEE bit pattern recovers the exact original `UInt64` bits across
all 4 formats (`half`, `bfloat`, `float`, `double`), preserving `-0.0`, subnormals, normals, and
`±Inf`. -/
theorem pack_unpack_non_nan (k : FKind) (b : UInt64)
    (hb : b.toNat < 2 ^ k.bits) (hn : isNaN k b = false) :
    FloatSpec.pack k (FloatSpec.unpack k b) = b := by
  have hk := fits_of_fkind k
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  obtain ⟨-, -, hA, -⟩ := fields hk b
  rcases classify hk b hb with ⟨_, hna, _, _⟩ | ⟨hu, _, hi, _⟩ | ⟨hu, _, _, hz, _⟩ |
    ⟨m, e, hpos, hu, _, hi, _, _, _, hc, _⟩
  · simp [hn] at hna
  · rw [hu]
    exact (inf_self hk b hb hi).symm
  · rw [hu]
    simp only [AIRLean.Sem.Float.isZero, beq_iff_eq] at hz
    have hA0 : fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat = 0 := by
      rw [← hA, hz]; rfl
    have hbd := bits_decomp (fmt k) b.toNat hx
    rw [hA0, Nat.add_zero] at hbd
    apply UInt64.toNat_inj.1
    simp only [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedZero_toNat, ← hbd]
    simp
  · rw [hu]
    have hI_nat : (infBits k).toNat = infN (fmt k) := by rw [hk.inf, Nat.shiftLeft_eq]
    have hlt_inf : fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat <
        infN (fmt k) := by
      have hna' : ¬ (infBits k < (b &&& absMask k)) := by
        simpa [AIRLean.Sem.Float.isNaN] using hn
      have hne' : (b &&& absMask k) ≠ infBits k := by
        simpa [AIRLean.Sem.Float.isInf] using hi
      have hle : (b &&& absMask k).toNat ≤ (infBits k).toNat := by
        rw [UInt64.lt_iff_toNat_lt] at hna'; omega
      have hne_n : (b &&& absMask k).toNat ≠ (infBits k).toNat := fun h =>
        hne' (UInt64.toNat_inj.1 h)
      rw [hA, hI_nat] at hle hne_n
      omega
    have hcomb : (e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m =
        fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + fM (fmt k) b.toNat := by
      have hdecode := unpack_decode (fmt k) b.toNat hx
      rw [← FloatSpec.unpack, hu] at hdecode
      unfold decode at hdecode
      by_cases h1 : fE (fmt k) b.toNat = 2 ^ (fmt k).exponentBits - 1
      · simp [h1] at hdecode
        split at hdecode <;> cases hdecode
      · simp only [h1, ↓reduceIte] at hdecode
        by_cases h2 : fE (fmt k) b.toNat = 0
        · simp only [h2, ↓reduceDIte] at hdecode
          by_cases h3 : fM (fmt k) b.toNat = 0
          · simp [h3] at hdecode
          · simp only [h3, ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq] at hdecode
            obtain ⟨-, rfl, rfl⟩ := hdecode
            simp [h2]
        · simp only [h2, ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq] at hdecode
          obtain ⟨-, rfl, rfl⟩ := hdecode
          have hsub : (((fE (fmt k) b.toNat : Int) - 1 + (fmt k).minExponent) - (fmt k).minExponent).toNat =
              fE (fmt k) b.toNat - 1 := by omega
          rw [hsub]
          have hmul : (fE (fmt k) b.toNat - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit +
              2 ^ (fmt k).mantissaBitsWithoutImplicit =
              fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
            have hsucc : fE (fmt k) b.toNat - 1 + 1 = fE (fmt k) b.toNat := by omega
            calc (fE (fmt k) b.toNat - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit +
                    2 ^ (fmt k).mantissaBitsWithoutImplicit
                = (fE (fmt k) b.toNat - 1 + 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
                  rw [Nat.add_mul, Nat.one_mul]
              _ = fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by rw [hsucc]
          omega
    have hbd := bits_decomp (fmt k) b.toNat hx
    apply UInt64.toNat_inj.1
    simp only [FloatSpec.pack]
    rw [pack_finite (fmt k) _ m e hpos hc.1 hc.2, hcomb, ite_eq_right (by omega), ← hbd]
    simp

/-! ## Part 4: Bit-Exact `bf16 ↔ f32` Cast Round-Trip (VeriTile `CastExact`) -/

private theorem rneU_scale (k : FKind) (ng : Bool) (m : Nat) (e : Int) (j : Nat) (ej : Int)
    (hej : ej = e - (j : Int)) :
    rneU k ng (m * 2 ^ j) ej = rneU k ng m e := by
  subst hej
  simp only [rneU]
  rw [rneN_scale (fmt k) (sOf ng) m e j]

private theorem pack_round_eq_rneU (k : FKind) (s : Sign) (m : Nat) (e : Int) (hpos : 0 < m) :
    FloatSpec.pack k (Float.Model.UnpackedFloat.round (fmt k) s m e) =
      rneU k (decide (s = .negative)) m e := by
  simp only [FloatSpec.pack, rneU, sOf_decide]
  rw [round_pack (fmt k) s m e hpos]

private theorem canon_bf16_to_f32 {m : Nat} {e : Int} (hc : Canon FloatSpec.bfloat16 m e) :
    Canon Format.binary32 (m * 2 ^ 16) (e - 16) := by
  unfold Canon at hc ⊢
  rcases hc with ⟨he, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
  · change (-133 : Int) ≤ e at he
    change 2 ^ 7 ≤ m at hlo
    change m < 2 ^ 8 at hhi
    refine ⟨by change (-149 : Int) ≤ e - 16; omega, Or.inl ?_⟩
    change 2 ^ 23 ≤ m * 2 ^ 16 ∧ m * 2 ^ 16 < 2 ^ 24
    omega
  · change m < 2 ^ 7 at hhi
    refine ⟨by change (-149 : Int) ≤ -133 - 16; omega, Or.inr ⟨by decide, ?_⟩⟩
    change m * 2 ^ 16 < 2 ^ 23
    omega

private theorem unpack_pack_finite (k : FKind) (s : Sign) (m : Nat) (e : Int) (hpos : 0 < m)
    (hc : Canon (fmt k) m e) (hub : e + 3 ≤ (fmt k).minExponent + 2 ^ (fmt k).exponentBits) :
    FloatSpec.unpack k (FloatSpec.pack k (.finite s m e hpos)) = .finite s m e hpos := by
  have hk := fits_of_fkind k
  have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have hcast : ((2 ^ (fmt k).exponentBits : Nat) : Int) = (2 : Int) ^ (fmt k).exponentBits := by
    simp [Int.natCast_pow]
  have hlt_inf : (e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m <
      infN (fmt k) := by
    unfold infN
    rcases hc with ⟨he, ⟨_, hhi⟩ | ⟨rfl, hhi⟩⟩
    · have hX : (e - (fmt k).minExponent).toNat + 2 ≤ 2 ^ (fmt k).exponentBits - 1 := by omega
      have hpow : 2 ^ ((fmt k).mantissaBitsWithoutImplicit + 1) =
          2 * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by rw [Nat.pow_succ]; omega
      have hmul := Nat.mul_le_mul_right (2 ^ (fmt k).mantissaBitsWithoutImplicit) hX
      rw [Nat.add_mul] at hmul
      omega
    · have h4 := two_le_pow_eb (fmt k)
      have h1 : 1 * 2 ^ (fmt k).mantissaBitsWithoutImplicit ≤
          (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [Int.sub_self, Int.toNat_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h1 ⊢
      omega
  have hpack_nat : (FloatSpec.pack k (.finite s m e hpos)).toNat =
      sgnN (fmt k) s + ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) := by
    simp only [FloatSpec.pack]
    rw [pack_finite (fmt k) s m e hpos hc.1 hc.2, ite_eq_right (by omega)]
    have hlt64 : sgnN (fmt k) s + ((e - (fmt k).minExponent).toNat *
        2 ^ (fmt k).mantissaBitsWithoutImplicit + m) < 2 ^ 64 := by
      obtain ⟨hS, hI, -, -⟩ := bounds hk
      have hsle : sgnN (fmt k) s ≤ 2 ^ 63 := by cases s <;> simp [sgnN] at hS ⊢ <;> omega
      omega
    simp [Nat.mod_eq_of_lt hlt64]
  have hinf_lt : infN (fmt k) < 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
    unfold infN
    rw [Nat.pow_add, Nat.mul_comm]
    have h4 := two_le_pow_eb (fmt k)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hB
  have hlt_bits : (FloatSpec.pack k (.finite s m e hpos)).toNat < 2 ^ (fmt k).numBits := by
    rw [hpack_nat]
    have hpow : 2 ^ (fmt k).numBits =
        2 * 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
      simp only [Format.numBits]
      rw [show 1 + (fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit =
        ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) + 1 by omega, Nat.pow_succ]
      omega
    have hsle : sgnN (fmt k) s ≤ 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
      cases s <;> simp [sgnN, Nat.add_comm]
    omega
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt_bits]
  let mag := (e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m
  have hmag_lt : mag < 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by omega
  have hsgn_eq : fS (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat = s := by
    rw [hpack_nat]
    unfold fS
    rw [Nat.shiftRight_eq_div_pow]
    cases s
    · simp only [sgnN, Nat.add_comm (fmt k).exponentBits]
      have hdiv : (2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) + mag) /
          2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hmag_lt]
      rw [hdiv]; rfl
    · simp only [sgnN, Nat.zero_add]
      have hdiv0 : ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) /
          2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) = 0 :=
        Nat.div_eq_of_lt hmag_lt
      rw [hdiv0]; rfl
  have hE_eq : fE (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat =
      mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
    rw [hpack_nat]
    unfold fE
    rw [Nat.shiftRight_eq_div_pow]
    have hdiv_lt : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit < 2 ^ (fmt k).exponentBits :=
      (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.pow_add, Nat.mul_comm] at hmag_lt; exact hmag_lt)
    cases s
    · simp only [sgnN]
      rw [Nat.add_comm (fmt k).exponentBits, Nat.pow_add,
        Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit),
        Nat.add_comm (2 ^ (fmt k).exponentBits * _), Nat.add_mul_div_right _ _ hB, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hdiv_lt
    · simp only [sgnN, Nat.zero_add]
      exact Nat.mod_eq_of_lt hdiv_lt
  have hM_eq : fM (fmt k) (FloatSpec.pack k (.finite s m e hpos)).toNat =
      mag % 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
    rw [hpack_nat]
    unfold fM
    cases s
    · simp only [sgnN]
      rw [Nat.add_comm (fmt k).exponentBits, Nat.pow_add,
        Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit),
        Nat.add_comm (2 ^ (fmt k).exponentBits * _), Nat.add_mul_mod_self_right]
    · simp only [sgnN, Nat.zero_add]; rfl
  unfold decode
  simp only [hsgn_eq, hE_eq, hM_eq]
  have hE_lt : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit < 2 ^ (fmt k).exponentBits - 1 := by
    unfold infN at hlt_inf
    exact (Nat.div_lt_iff_lt_mul hB).mpr hlt_inf
  have hE_ne_max : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit ≠ 2 ^ (fmt k).exponentBits - 1 := by omega
  simp only [hE_ne_max, ↓reduceIte]
  rcases hc with ⟨he, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
  · have hpow : 2 ^ ((fmt k).mantissaBitsWithoutImplicit + 1) =
        2 * 2 ^ (fmt k).mantissaBitsWithoutImplicit := by rw [Nat.pow_succ]; omega
    have hdiv_m : m / 2 ^ (fmt k).mantissaBitsWithoutImplicit = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod_m : m % 2 ^ (fmt k).mantissaBitsWithoutImplicit = m - 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
      have := Nat.div_add_mod m (2 ^ (fmt k).mantissaBitsWithoutImplicit)
      rw [hdiv_m, Nat.mul_one] at this; omega
    have hdiv_mag : mag / 2 ^ (fmt k).mantissaBitsWithoutImplicit = (e - (fmt k).minExponent).toNat + 1 := by
      show ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) /
        2 ^ (fmt k).mantissaBitsWithoutImplicit = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, hdiv_m]
      omega
    have hmod_mag : mag % 2 ^ (fmt k).mantissaBitsWithoutImplicit = m - 2 ^ (fmt k).mantissaBitsWithoutImplicit := by
      show ((e - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m) %
        2 ^ (fmt k).mantissaBitsWithoutImplicit = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, hmod_m]
    have hne0 : (e - (fmt k).minExponent).toNat + 1 ≠ 0 := by omega
    simp only [hdiv_mag, hmod_mag, hne0, ↓reduceDIte, Float.Model.UnpackedFloat.finite.injEq, true_and]
    constructor <;> omega
  · have hmag_eq : mag = m := by
      show ((fmt k).minExponent - (fmt k).minExponent).toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit + m = m
      simp
    have hm_ne0 : m ≠ 0 := by omega
    simp only [hmag_eq, Nat.div_eq_of_lt hhi, Nat.mod_eq_of_lt hhi, ↓reduceDIte, hm_ne0]

private theorem unpack_pack_zero (k : FKind) (s : Sign) :
    FloatSpec.unpack k (FloatSpec.pack k (.zero s)) = .zero s := by
  have hk := fits_of_fkind k
  have hlt : (FloatSpec.pack k (.zero s)).toNat < 2 ^ (fmt k).numBits := by
    simp only [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedZero_toNat]
    have hlt64 := sgn_toNat hk s
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    cases s
    · simp only [sgnN, Format.numBits]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · simp only [sgnN]
      exact Nat.two_pow_pos _
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt]
  have hnat : (FloatSpec.pack k (.zero s)).toNat = sgnN (fmt k) s := by
    simp only [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedZero_toNat]
    have hlt64 := sgn_toNat hk s
    simp [Nat.mod_eq_of_lt hlt64]
  rw [hnat]
  have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have h4 := two_le_pow_eb (fmt k)
  unfold decode fS fE fM
  cases s
  · simp only [sgnN, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    have hdiv1 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) = 1 :=
      Nat.div_self (Nat.two_pow_pos _)
    have hdiv2 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ (fmt k).mantissaBitsWithoutImplicit % 2 ^ (fmt k).exponentBits = 0 := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ hB, Nat.mod_self]
    have hmod2 : 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) %
        2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 := by
      rw [Nat.pow_add, Nat.mul_mod_left]
    simp only [hdiv1, hdiv2, hmod2]
    have hne : (0 : Nat) ≠ 2 ^ (fmt k).exponentBits - 1 := by omega
    simp [hne]
  · simp only [sgnN, Nat.zero_shiftRight, Nat.zero_mod]
    have hne : (0 : Nat) ≠ 2 ^ (fmt k).exponentBits - 1 := by omega
    simp [hne]

private theorem unpack_pack_inf (k : FKind) (s : Sign) :
    FloatSpec.unpack k (FloatSpec.pack k (.infinity s)) = .infinity s := by
  have hk := fits_of_fkind k
  have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have h4 := two_le_pow_eb (fmt k)
  have hlt64 : sgnN (fmt k) s + infN (fmt k) < 2 ^ 64 := by
    obtain ⟨hS, hI, -, -⟩ := bounds hk
    have hsle : sgnN (fmt k) s ≤ 2 ^ 63 := by cases s <;> simp [sgnN] at hS ⊢ <;> omega
    omega
  have hnat : (FloatSpec.pack k (.infinity s)).toNat = sgnN (fmt k) s + infN (fmt k) := by
    simp only [FloatSpec.pack, Float.Model.UnpackedFloat.pack, packedInfinity_toNat]
    simp [Nat.mod_eq_of_lt hlt64]
  have hinf_lt : infN (fmt k) < 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by
    unfold infN; rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hB
  have hlt : (FloatSpec.pack k (.infinity s)).toNat < 2 ^ (fmt k).numBits := by
    rw [hnat]
    have hpow : 2 ^ (fmt k).numBits =
        2 * 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by
      simp only [Format.numBits]
      rw [show 1 + (fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit =
        ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) + 1 by omega, Nat.pow_succ]
      omega
    have hsle : sgnN (fmt k) s ≤ 2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) := by
      cases s <;> simp [sgnN]
    omega
  rw [FloatSpec.unpack, unpack_decode (fmt k) _ hlt, hnat]
  unfold decode fS fE fM
  cases s
  · simp only [sgnN, infN, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    have hdiv1 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hinf_lt]
    have hdiv2 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) /
        2 ^ (fmt k).mantissaBitsWithoutImplicit % 2 ^ (fmt k).exponentBits =
        2 ^ (fmt k).exponentBits - 1 := by
      rw [Nat.pow_add, Nat.add_mul_div_right _ _ hB, Nat.mul_div_cancel _ hB, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod2 : (2 ^ ((fmt k).exponentBits + (fmt k).mantissaBitsWithoutImplicit) +
        (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit) %
        2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 := by
      rw [Nat.pow_add, Nat.add_mul_mod_self_right, Nat.mul_mod_left]
    simp only [hdiv1, hdiv2, hmod2]
    simp
  · simp only [sgnN, infN, Nat.zero_add, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm (fmt k).mantissaBitsWithoutImplicit (fmt k).exponentBits]
    simp only [Nat.div_eq_of_lt hinf_lt, Nat.mul_div_cancel _ hB, Nat.mod_eq_of_lt (by omega : 2 ^ (fmt k).exponentBits - 1 < 2 ^ (fmt k).exponentBits),
      Nat.mul_mod_left]
    simp

/-- **IEEE `bf16 → f32 → bf16` bit-exact round-trip (`FloatSpec`)**: converting any non-NaN
`bfloat` bit pattern to `f32` and back to `bfloat` returns the exact original bits `x` (preserving
`-0.0`, all subnormals, all normals, and `±Inf`). -/
theorem bf16_roundtrip_spec_non_nan (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    FloatSpec.cvt .float .bfloat (FloatSpec.cvt .bfloat .float x) = x := by
  have hpack := pack_unpack_non_nan .bfloat x hx hn
  rcases classify fits_bfloat x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, hub⟩
  · simp [hn] at hna
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, unpack_pack_inf]
    rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, unpack_pack_zero]
    rw [← hu]; exact hpack
  · have hc32 : Canon Format.binary32 (m * 2 ^ 16) (e - 16) := canon_bf16_to_f32 hc
    have hpos32 : 0 < m * 2 ^ 16 := Nat.mul_pos hpos (by decide)
    have hstep1 : FloatSpec.cvt .bfloat .float x =
        FloatSpec.pack .float (.finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32) := by
      simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
      rw [pack_round_eq_rneU .float _ m e hpos,
        pack_canon (k := .float) _ (m * 2 ^ 16) (e - 16) hpos32 hc32,
        rneU_scale .float _ m e 16 (e - 16) (by omega)]
    rw [hstep1]
    have hub32 : e - 16 + 3 ≤ (fmt .float).minExponent + 2 ^ (fmt .float).exponentBits := by
      change e + 3 ≤ (-133 : Int) + 2 ^ 8 at hub
      change e - 16 + 3 ≤ (-149 : Int) + 2 ^ 8
      omega
    have hunp : FloatSpec.unpack .float
        (FloatSpec.pack .float (.finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32)) =
        .finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32 :=
      unpack_pack_finite .float _ _ _ hpos32 hc32 hub32
    simp only [FloatSpec.cvt, hunp, FloatSpec.roundTo]
    rw [pack_round_eq_rneU .bfloat _ (m * 2 ^ 16) (e - 16) hpos32,
      rneU_scale .bfloat _ m e 16 (e - 16) (by omega),
      ← pack_canon (k := .bfloat) _ m e hpos hc, ← hu]
    exact hpack

private theorem fpext_bf16_f32_eq_spec (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    fpext .bfloat .float ftz x = FloatSpec.cvt .bfloat .float x := by
  unfold fpext fcvt rndFor
  simp only [show (FKind.bfloat == FKind.float) = false by decide, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  exact cvtR_eq fits_bfloat fits_float x hx

private theorem fpext_bf16_f32_lt_32 (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    (fpext .bfloat .float ftz x).toNat < 2 ^ 32 := by
  rw [fpext_bf16_f32_eq_spec ftz x hx]
  simp only [FloatSpec.cvt, FloatSpec.pack, fmt]
  have hbv := (Float.Model.UnpackedFloat.pack Format.binary32
    (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).isLt
  have hlt : (Float.Model.UnpackedFloat.pack Format.binary32
      (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).toNat < 2 ^ 32 := by
    simpa [Format.numBits] using hbv
  have hlt64 : (Float.Model.UnpackedFloat.pack Format.binary32
      (FloatSpec.roundTo Format.binary32 (FloatSpec.unpack .bfloat x))).toNat < 2 ^ 64 :=
    Nat.lt_trans hlt (by decide)
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  exact hlt

/-- **Bit-exact `bf16 → f32 → bf16` round-trip (`Sem.Float` IEEE rounding)**:
converting any non-NaN `bfloat` to `f32` (`fpext .bfloat .float`) and back to `bfloat`
(`cvtR .float .bfloat (roundE .bfloat)`) is the bit-exact identity `x`, preserving `-0.0`,
all subnormals, all normals, and `±Inf`. -/
theorem bf16_roundtrip_non_nan (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    cvtR .float .bfloat (roundE .bfloat) (fpext .bfloat .float ftz x) = x := by
  have hlt := fpext_bf16_f32_lt_32 ftz x hx
  rw [cvtR_eq fits_float fits_bfloat _ hlt, fpext_bf16_f32_eq_spec ftz x hx]
  exact bf16_roundtrip_spec_non_nan x hx hn

/-- Exact bit-shift characterization of `FloatSpec.cvt .bfloat .float x` for non-NaN `bfloat` `x`:
every non-NaN `bfloat` widens to `f32` by shifting left 16 bits (`x <<< 16`). -/
private theorem cvt_bf16_f32_eq_shl16 (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    FloatSpec.cvt .bfloat .float x = x <<< 16 := by
  have hshl_toNat : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hshl_lt : (x <<< 16).toNat < 2 ^ 32 := by rw [hshl_toNat]; omega
  have hbd := bits_decomp FloatSpec.bfloat16 x.toNat hx
  apply UInt64.toNat_inj.1
  rw [hshl_toNat]
  rcases classify fits_bfloat x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, hi, _⟩ | ⟨hu, _, _, hz, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, hub⟩
  · simp [hn] at hna
  · have hself := inf_self fits_bfloat x hx hi
    simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
    generalize hs : fS (fmt .bfloat) x.toNat = s
    rw [hs] at hself
    rw [hself]
    cases s <;> decide
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
    obtain ⟨-, -, hA, -⟩ := fields fits_bfloat x
    simp only [AIRLean.Sem.Float.isZero, beq_iff_eq] at hz
    have hA0 : fE FloatSpec.bfloat16 x.toNat * 2 ^ 7 + fM FloatSpec.bfloat16 x.toNat = 0 := by
      dsimp only [fmt] at hA
      rw [← hA, hz]; rfl
    rw [hA0, Nat.add_zero] at hbd
    rw [hbd]
    cases fS FloatSpec.bfloat16 x.toNat <;> decide
  · have hc32 := canon_bf16_to_f32 hc
    have hpos32 : 0 < m * 2 ^ 16 := Nat.mul_pos hpos (by decide)
    have hstep1 : FloatSpec.cvt .bfloat .float x =
        FloatSpec.pack .float (.finite (fS (fmt .bfloat) x.toNat) (m * 2 ^ 16) (e - 16) hpos32) := by
      simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
      rw [pack_round_eq_rneU .float _ m e hpos,
        pack_canon (k := .float) _ (m * 2 ^ 16) (e - 16) hpos32 hc32,
        rneU_scale .float _ m e 16 (e - 16) (by omega)]
    rw [hstep1]
    have hlt_inf32 : (e - 16 - Format.binary32.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16 <
        infN Format.binary32 := by
      unfold infN
      rcases hc with ⟨_, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
      · change e + 3 ≤ (-133 : Int) + 2 ^ 8 at hub
        change 2 ^ 7 ≤ m at hlo
        change m < 2 ^ 8 at hhi
        change (e - 16 - (-149 : Int)).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23
        omega
      · change m < 2 ^ 7 at hhi
        change (-133 - 16 - (-149 : Int)).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23
        omega
    have heq_e : (e - 16 - Format.binary32.minExponent).toNat = (e - FloatSpec.bfloat16.minExponent).toNat := by
      change (e - 16 - (-149 : Int)).toNat = (e - (-133 : Int)).toNat; omega
    have hlt_inf16 : (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m < infN FloatSpec.bfloat16 := by
      have h1 : (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16 < (2 ^ 8 - 1) * 2 ^ 23 := by
        rw [← heq_e]; exact hlt_inf32
      change (e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m < (2 ^ 8 - 1) * 2 ^ 7
      omega
    have hpack16 : x.toNat =
        sgnN FloatSpec.bfloat16 (fS FloatSpec.bfloat16 x.toNat) +
          ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m) := by
      have hp := pack_unpack_non_nan .bfloat x hx hn
      rw [hu] at hp
      have htn := congrArg UInt64.toNat hp
      simp only [FloatSpec.pack, fmt] at htn
      rw [pack_finite FloatSpec.bfloat16 _ m e hpos hc.1 hc.2,
        ite_eq_right (Nat.not_le.mpr hlt_inf16)] at htn
      have hlt64 : sgnN FloatSpec.bfloat16 (fS FloatSpec.bfloat16 x.toNat) +
          ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m) < 2 ^ 64 := by
        cases fS FloatSpec.bfloat16 x.toNat <;> simp [sgnN, infN] at hlt_inf16 ⊢ <;> omega
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at htn
      exact htn.symm
    simp only [FloatSpec.pack, fmt]
    rw [pack_finite Format.binary32 _ (m * 2 ^ 16) (e - 16) hpos32 hc32.1 hc32.2,
      ite_eq_right (Nat.not_le.mpr hlt_inf32)]
    have hlt64 : sgnN Format.binary32 (fS FloatSpec.bfloat16 x.toNat) +
        ((e - 16 - Format.binary32.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) < 2 ^ 64 := by
      cases fS FloatSpec.bfloat16 x.toNat <;> simp [sgnN, infN] at hlt_inf32 ⊢ <;> omega
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    generalize hs : fS FloatSpec.bfloat16 x.toNat = s at hpack16 ⊢
    rw [hpack16, heq_e]
    cases s
    · change 2 ^ 31 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) =
        (2 ^ 15 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m)) * 2 ^ 16
      omega
    · change 0 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 23 + m * 2 ^ 16) =
        (0 + ((e - FloatSpec.bfloat16.minExponent).toNat * 2 ^ 7 + m)) * 2 ^ 16
      omega

private theorem shl16_exp_eq_zero (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    (((x <<< 16) &&& 0x7F800000) == 0) = ((x &&& 0x7F80) == 0) := by
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have ha32 := uand_mask (x <<< 16) 0x7F800000 8 23 (by decide)
  have ha16 := uand_mask x 0x7F80 8 7 (by decide)
  have hdiv : (x.toNat * 2 ^ 16) / 2 ^ 23 = x.toNat / 2 ^ 7 := by
    rw [show (2 ^ 23 : Nat) = 2 ^ 16 * 2 ^ 7 by decide, Nat.mul_comm x.toNat (2 ^ 16),
      Nat.mul_div_mul_left _ _ (by decide)]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    ha32, ha16, hshl]
  simp only [UInt64.toNat_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hdiv]
  omega

private theorem shl16_sign_eq (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    (((x <<< 16) &&& 0x80000000) != 0) = ((x &&& 0x8000) != 0) := by
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hs32 := uand_mask (x <<< 16) 0x80000000 1 31 (by decide)
  have hs16 := uand_mask x 0x8000 1 15 (by decide)
  have hdiv : (x.toNat * 2 ^ 16) / 2 ^ 31 = x.toNat / 2 ^ 15 := by
    rw [show (2 ^ 31 : Nat) = 2 ^ 16 * 2 ^ 15 by decide, Nat.mul_comm x.toNat (2 ^ 16),
      Nat.mul_div_mul_left _ _ (by decide)]
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    hs32, hs16, hshl]
  simp only [UInt64.toNat_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hdiv]
  omega

private theorem bfOf_shl16_self (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    bfOf (x <<< 16) x = flush .bfloat x := by
  have hshl_shr : (x <<< 16) >>> 16 = x := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16)]
  unfold bfOf flush isSub infBits fracMask signBit
  dsimp only
  rw [shl16_exp_eq_zero x hx, hshl_shr]
  by_cases hexp : (x &&& 0x7F80 == 0) = true
  · simp only [hexp, ↓reduceIte, Bool.true_and]
    have hexp' : x &&& 0x7F80 = 0 := beq_iff_eq.mp hexp
    by_cases hfr : (x &&& 0x7F != 0) = true
    · simp only [hfr, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hfr
      have hfr0 : x &&& 0x7F = 0 := by simpa [bne_eq_false_iff_eq] using hfr
      simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      apply UInt64.toNat_inj.1
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [UInt64.toNat_and, Nat.testBit_and]
      have hze : (x.toNat &&& 0x7F80).testBit i = false := by
        have := congrArg (fun u : UInt64 => u.toNat.testBit i) hexp'
        simpa [UInt64.toNat_and] using this
      have hzf : (x.toNat &&& 0x7F).testBit i = false := by
        have := congrArg (fun u : UInt64 => u.toNat.testBit i) hfr0
        simpa [UInt64.toNat_and] using this
      rw [Nat.testBit_and] at hze hzf
      by_cases hi : i < 16
      · have hpart : ∀ j < 16,
            ((0x8000 : Nat).testBit j || (0x7F80 : Nat).testBit j || (0x7F : Nat).testBit j) = true := by
          decide
        have hm := hpart i hi
        cases hxbit : x.toNat.testBit i <;> simp_all
      · have hxhi : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hxhi]
  · simp only [Bool.not_eq_true] at hexp
    simp [hexp]

private theorem cvt_self_non_nan (k : FKind) (y : UInt64)
    (hy : y.toNat < 2 ^ k.bits) (hn : isNaN k y = false) :
    FloatSpec.cvt k k y = y := by
  have hk := fits_of_fkind k
  have hpack := pack_unpack_non_nan k y hy hn
  rcases classify hk y hy with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]; rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]; rw [← hu]; exact hpack
  · simp only [FloatSpec.cvt, hu, FloatSpec.roundTo, round_canon (fmt k) _ m e hpos hc]
    rw [← hu]; exact hpack

private theorem flush_shl16 (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    flush .float (x <<< 16) = (flush .bfloat x) <<< 16 := by
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hsub : isSub .float (x <<< 16) = isSub .bfloat x := by
    unfold isSub infBits fracMask
    rw [shl16_exp_eq_zero x hx]
    have hfr : (((x <<< 16) &&& 0x7FFFFF) != 0) = ((x &&& 0x7F) != 0) := by
      have hf32 := uand_mask (x <<< 16) 0x7FFFFF 23 0 (by decide)
      have hf16 := uand_mask x 0x7F 7 0 (by decide)
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj,
        ← UInt64.toNat_inj, hf32, hf16, hshl]
      simp only [UInt64.toNat_zero, Nat.shiftRight_zero, Nat.shiftLeft_zero]
      have hmod : (x.toNat * 2 ^ 16) % 2 ^ 23 = (x.toNat % 2 ^ 7) * 2 ^ 16 := by
        rw [show (2 ^ 23 : Nat) = 2 ^ 7 * 2 ^ 16 by decide, Nat.mul_mod_mul_right]
      rw [hmod]
      omega
    rw [hfr]
  unfold flush
  rw [hsub]
  by_cases hs : isSub .bfloat x = true
  · simp only [hs, ↓reduceIte, signBit]
    have hs32 := uand_mask (x <<< 16) 0x80000000 1 31 (by decide)
    have hs16 := uand_mask x 0x8000 1 15 (by decide)
    apply UInt64.toNat_inj.1
    rw [hs32, hshl, UInt64.toNat_shiftLeft, hs16]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    have hdiv : (x.toNat * 2 ^ 16) / 2 ^ 31 = x.toNat / 2 ^ 15 := by
      rw [show (2 ^ 31 : Nat) = 2 ^ 16 * 2 ^ 15 by decide, Nat.mul_comm x.toNat (2 ^ 16),
        Nat.mul_div_mul_left _ _ (by decide)]
    simp only [h16, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hdiv]
    have hlt2 : x.toNat / 2 ^ 15 % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [hs]

private theorem isNaN_flush_bfloat (x : UInt64) (hn : isNaN .bfloat x = false) :
    isNaN .bfloat (flush .bfloat x) = false := by
  unfold flush
  split
  · unfold isNaN absMask infBits signBit
    have hz : (x &&& 0x8000) &&& 0x7FFF = 0 := by
      rw [UInt64.and_assoc, show (0x8000 : UInt64) &&& 0x7FFF = 0 by decide, UInt64.and_zero]
    rw [hz]; decide
  · exact hn

private theorem isNaN_shl16 (x : UInt64) (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    isNaN .float (x <<< 16) = false := by
  have hshl : (x <<< 16).toNat = x.toNat * 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have ha32 := uand_mask (x <<< 16) 0x7FFFFFFF 31 0 (by decide)
  have ha16 := uand_mask x 0x7FFF 15 0 (by decide)
  unfold isNaN absMask infBits at hn ⊢
  rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt] at hn ⊢
  rw [ha32, hshl]
  rw [ha16] at hn
  simp only [Nat.shiftRight_zero, Nat.shiftLeft_zero] at hn ⊢
  have hmod : (x.toNat * 2 ^ 16) % 2 ^ 31 = (x.toNat % 2 ^ 15) * 2 ^ 16 := by
    rw [show (2 ^ 31 : Nat) = 2 ^ 15 * 2 ^ 16 by decide, Nat.mul_mod_mul_right]
  rw [hmod]
  change ¬ 0x7F80 < x.toNat % 2 ^ 15 at hn
  change ¬ 0x7F800000 < x.toNat % 2 ^ 15 * 2 ^ 16
  omega

/-- **Apple GPU `bf16 → f32 → bf16` round-trip (`fptrunc` / `roundBf`)**:
because Apple's `roundBf` flushes `f32` subnormals to signed zero, round-tripping any non-NaN
`bfloat` through `fpext`/`fptrunc` equals `flush .bfloat x` bit-for-bit. -/
theorem bf16_roundtrip_apple_flush (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) :
    fptrunc .float .bfloat ftz (fpext .bfloat .float ftz x) = flush .bfloat x := by
  have hlt := fpext_bf16_f32_lt_32 ftz x hx
  have hfp : fpext .bfloat .float ftz x = x <<< 16 := by
    rw [fpext_bf16_f32_eq_spec ftz x hx, cvt_bf16_f32_eq_shl16 x hx hn]
  have htr := Sem.FloatProof.Apple.fptrunc_eq .float .bfloat ftz (fpext .bfloat .float ftz x) hlt
  rw [htr, hfp]
  simp only [show (FKind.bfloat == FKind.float) = false by decide,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases ftz with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Sem.FloatProof.Apple.cvtS]
    have hlt32 : (x <<< 16).toNat < 2 ^ 32 := by rw [← hfp]; exact hlt
    have hn32 : isNaN .float (x <<< 16) = false := isNaN_shl16 x hx hn
    rw [cvt_self_non_nan .float _ hlt32 hn32, ← cvt_bf16_f32_eq_shl16 x hx hn,
      bf16_roundtrip_spec_non_nan x hx hn, cvt_bf16_f32_eq_shl16 x hx hn]
    exact bfOf_shl16_self x hx
  | true =>
    simp only [Bool.true_and, show (FKind.float == FKind.float) = true by decide, ↓reduceIte,
      Sem.FloatProof.Apple.cvtS, flush_shl16 x hx]
    let y := flush .bfloat x
    have hy_lt : y.toNat < 2 ^ 16 := flush_lt x hx
    have hy_nn : isNaN .bfloat y = false := isNaN_flush_bfloat x hn
    have hy_shl_lt : (y <<< 16).toNat < 2 ^ 32 := by
      rw [← cvt_bf16_f32_eq_shl16 y hy_lt hy_nn, ← fpext_bf16_f32_eq_spec false y hy_lt]
      exact fpext_bf16_f32_lt_32 false y hy_lt
    have hy_shl_nn : isNaN .float (y <<< 16) = false := isNaN_shl16 y hy_lt hy_nn
    rw [cvt_self_non_nan .float _ hy_shl_lt hy_shl_nn, ← cvt_bf16_f32_eq_shl16 y hy_lt hy_nn,
      bf16_roundtrip_spec_non_nan y hy_lt hy_nn, cvt_bf16_f32_eq_shl16 y hy_lt hy_nn,
      bfOf_shl16_self y hy_lt]
    -- `flush .bfloat (flush .bfloat x) = flush .bfloat x`
    dsimp only [y]
    unfold flush
    by_cases hs : isSub .bfloat x = true
    · simp only [hs, ↓reduceIte]
      have hnsub : isSub .bfloat (x &&& signBit .bfloat) = false := by
        unfold isSub fracMask signBit
        have hz : (x &&& 0x8000) &&& 0x7F = 0 := by
          rw [UInt64.and_assoc, show (0x8000 : UInt64) &&& 0x7F = 0 by decide, UInt64.and_zero]
        rw [hz]; simp
      simp [hnsub]
    · simp [hs]

/-- **Apple GPU `bf16 → f32 → bf16` bit-exact round-trip on non-subnormals**:
for every non-NaN, non-subnormal `bfloat` (`±0.0`, normals, `±Inf`),
`fptrunc .float .bfloat ftz (fpext .bfloat .float ftz x) = x`. -/
theorem bf16_roundtrip_apple_non_sub (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) (hns : isSub .bfloat x = false) :
    fptrunc .float .bfloat ftz (fpext .bfloat .float ftz x) = x := by
  rw [bf16_roundtrip_apple_flush ftz x hx hn]
  unfold flush
  simp [hns]

/-! ## Part 5: Bit-Exact `+1.0` Unit Multiplication and Division Identities -/

private theorem unpack_one (k : FKind) :
    FloatSpec.unpack k (one k) =
      .finite .positive (2 ^ (fmt k).mantissaBitsWithoutImplicit)
        (-((fmt k).mantissaBitsWithoutImplicit : Int))
        (Nat.two_pow_pos _) := by
  cases k <;> rfl

private theorem canon_one (k : FKind) :
    Canon (fmt k) (2 ^ (fmt k).mantissaBitsWithoutImplicit)
      (-((fmt k).mantissaBitsWithoutImplicit : Int)) := by
  cases k <;> refine ⟨by decide, Or.inl ⟨Nat.le_refl _, by decide⟩⟩

private theorem one_lt_bits (k : FKind) : (one k).toNat < 2 ^ k.bits := by
  cases k <;> decide

private theorem sign_mul_pos (s : Sign) : s * .positive = s := by
  cases s <;> rfl

private theorem sign_pos_mul (s : Sign) : .positive * s = s := by
  cases s <;> rfl

private theorem sign_div_pos (s : Sign) : s / .positive = s := by
  cases s <;> rfl

/-- **IEEE right unit multiplication (`FloatSpec`)**: `x * (+1.0) = x` bit-for-bit across ALL 4
formats (`half`, `bfloat`, `float`, `double`) for every non-NaN `x` (preserving `-0.0`, subnormals,
normals, and `±Inf`). -/
theorem spec_mul_one_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    FloatSpec.mul k x (one k) = x := by
  have hk := fits_of_fkind k
  have hpack := pack_unpack_non_nan k x hx hn
  simp only [FloatSpec.mul, unpack_one]
  rcases classify hk x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]
    rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]
    rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_mul_pos]
    have hcm := canon_mul hpos (Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit) hc (canon_one k)
    rw [rwa_eq_round _ _ _ _ hcm]
    have hpos_p : 0 < m * 2 ^ (fmt k).mantissaBitsWithoutImplicit :=
      Nat.mul_pos hpos (Nat.two_pow_pos _)
    rw [show e + -((fmt k).mantissaBitsWithoutImplicit : Int) =
      e - (fmt k).mantissaBitsWithoutImplicit by omega]
    rw [pack_round_eq_rneU k _ _ _ hpos_p, rneU_scale k _ m e (fmt k).mantissaBitsWithoutImplicit _ rfl,
      ← pack_canon (k := k) _ m e hpos hc, ← hu]
    exact hpack

/-- **IEEE left unit multiplication (`FloatSpec`)**: `(+1.0) * x = x` bit-for-bit across ALL 4
formats (`half`, `bfloat`, `float`, `double`) for every non-NaN `x`. -/
theorem spec_one_mul_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    FloatSpec.mul k (one k) x = x := by
  have hk := fits_of_fkind k
  have hpack := pack_unpack_non_nan k x hx hn
  simp only [FloatSpec.mul, unpack_one]
  rcases classify hk x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]
    rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]
    rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.mul, sign_pos_mul]
    have hcm := canon_mul (Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit) hpos (canon_one k) hc
    rw [rwa_eq_round _ _ _ _ hcm]
    rw [Nat.mul_comm (2 ^ (fmt k).mantissaBitsWithoutImplicit) m,
      show -((fmt k).mantissaBitsWithoutImplicit : Int) + e =
        e - (fmt k).mantissaBitsWithoutImplicit by omega]
    have hpos_p : 0 < m * 2 ^ (fmt k).mantissaBitsWithoutImplicit :=
      Nat.mul_pos hpos (Nat.two_pow_pos _)
    rw [pack_round_eq_rneU k _ _ _ hpos_p, rneU_scale k _ m e (fmt k).mantissaBitsWithoutImplicit _ rfl,
      ← pack_canon (k := k) _ m e hpos hc, ← hu]
    exact hpack

private theorem log2_two_pow_eq (j : Nat) : (2 ^ j).log2 = j := by
  rw [Nat.log2_eq_iff (Nat.ne_of_gt (Nat.two_pow_pos j))]
  exact ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)⟩

/-- **IEEE unit division (`FloatSpec`)**: `x / (+1.0) = x` bit-for-bit across ALL 4 formats
(`half`, `bfloat`, `float`, `double`) for every non-NaN `x` (preserving `-0.0`, subnormals,
normals, and `±Inf`). -/
theorem spec_div_one_non_nan (k : FKind) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    FloatSpec.div k x (one k) = x := by
  have hk := fits_of_fkind k
  have hpack := pack_unpack_non_nan k x hx hn
  simp only [FloatSpec.div, unpack_one]
  rcases classify hk x hx with ⟨_, hna, _, _⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _, _⟩ |
    ⟨m, e, hpos, hu, _, _, _, _, _, hc, _⟩
  · simp [hn] at hna
  · simp only [hu, Float.Model.UnpackedFloat.div, sign_div_pos]
    rw [← hu]; exact hpack
  · simp only [hu, Float.Model.UnpackedFloat.div, sign_div_pos]
    rw [← hu]; exact hpack
  · rw [hu]
    let j := (fmt k).mantissaBitsWithoutImplicit
    let K := (fmt k).mantissaBits + 1 + j
    have hj_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hlog_j : (2 ^ j).log2 = j := log2_two_pow_eq j
    have hK1 : 1 ≤ K := by omega
    have hK : ((fmt k).mantissaBits : Int) + 1 + (2 ^ j).log2 - m.log2 ≤ K := by
      rw [hlog_j]; omega
    have hspec := Sem.FloatProof.Div.spec_div (fmt k) (fS (fmt k) x.toNat) .positive
      m (2 ^ j) e (-(j : Int)) hpos hj_pos K hK1 hK
    have hXdiv : Sem.FloatProof.Div.Xdiv m (2 ^ j) K = m * 2 ^ (K - j + 1) := by
      unfold Sem.FloatProof.Div.Xdiv
      have hpow : m * 2 ^ K = (m * 2 ^ (K - j)) * 2 ^ j := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow, Nat.mul_div_cancel _ hj_pos, Nat.mul_mod_left]
      simp only [↓reduceIte, Nat.add_zero]
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc, Nat.mul_comm (2 ^ (K - j)) 2]
    have hexp : e - -(j : Int) - (K : Int) - 1 = e - ((K - j + 1 : Nat) : Int) := by omega
    have hpack_eq : FloatSpec.pack k (Float.Model.UnpackedFloat.div (fmt k)
        (.finite (fS (fmt k) x.toNat) m e hpos)
        (.finite .positive (2 ^ j) (-(j : Int)) hj_pos)) =
        rneU k (decide (fS (fmt k) x.toNat = .negative)) m e := by
      apply UInt64.toNat_inj.1
      simp only [FloatSpec.pack, rneU, sOf_decide]
      rw [hspec, sign_div_pos, hXdiv, hexp, rneN_scale (fmt k) _ m e (K - j + 1)]
    rw [hpack_eq, ← pack_canon (k := k) _ m e hpos hc, ← hu]
    exact hpack

/-- **Executable `mulR` right unit**: `mulR k (roundE k) x (one k) = x` for every non-NaN `x` in
`half`, `bfloat`, and `float`. -/
theorem mulR_one_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    mulR k (roundE k) x (one k) = x := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> simp_all <;> decide
  rw [mulR_eq (fits_of_fkind k) h24 x (one k) hx (one_lt_bits k)]
  exact spec_mul_one_non_nan k x hx hn

/-- **Executable `mulR` left unit**: `mulR k (roundE k) (one k) x = x` for every non-NaN `x` in
`half`, `bfloat`, and `float`. -/
theorem one_mulR_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    mulR k (roundE k) (one k) x = x := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> simp_all <;> decide
  rw [mulR_eq (fits_of_fkind k) h24 (one k) x (one_lt_bits k) hx]
  exact spec_one_mul_non_nan k x hx hn

/-- **Executable `divR` unit**: `divR k (roundE k) x (one k) = x` for every non-NaN `x` in
`half`, `bfloat`, and `float`. -/
theorem divR_one_non_nan (k : FKind) (hk : k ≠ .double) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false) :
    divR k (roundE k) x (one k) = x := by
  have h := Sem.FloatProof.Div.div_eq k hk x (one k) hx (one_lt_bits k)
  simp only [ieeeBin, specBin] at h
  rw [h]
  exact spec_div_one_non_nan k x hx hn

private theorem flush_one (k : FKind) : flush k (one k) = one k := by
  cases k <;> decide

private theorem not_tiny_mul_one_f32 (x : UInt64) :
    tinyFix .float x (fun _ => tinyBin .mul .float x (one .float)) = x := by
  unfold tinyFix
  by_cases hmin : (x &&& absMask .float == fracMask .float + 1) = true
  · simp only [hmin, Bool.true_and]
    simp only [absMask, fracMask, beq_iff_eq] at hmin
    have habs : (x &&& 0x7FFFFFFF) = 0x00800000 := hmin
    have hexp : (x &&& infBits .float) = 0x00800000 := by
      have : (x &&& 0x7FFFFFFF) &&& 0x7F800000 = 0x00800000 &&& 0x7F800000 :=
        congrArg (· &&& 0x7F800000) habs
      rw [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7F800000 = 0x7F800000 by decide] at this
      exact this
    have hfr : (x &&& fracMask .float) = 0 := by
      have : (x &&& 0x7FFFFFFF) &&& 0x7FFFFF = 0x00800000 &&& 0x7FFFFF :=
        congrArg (· &&& 0x7FFFFF) habs
      rw [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7FFFFF = 0x7FFFFF by decide] at this
      exact this
    have hmant : mant .float x = 0x800000 := by
      unfold mant; rw [hexp, hfr]; decide
    have hexpo : expo .float x = -149 := by
      unfold expo; rw [hexp]; decide
    have htiny : tinyBin .mul .float x (one .float) = false := by
      unfold tinyBin; rw [hmant, hexpo]; decide
    simp [htiny]
  · simp [hmin]

private theorem not_tiny_div_one_f32 (x : UInt64) :
    tinyFix .float x (fun _ => tinyBin .div .float x (one .float)) = x := by
  unfold tinyFix
  by_cases hmin : (x &&& absMask .float == fracMask .float + 1) = true
  · simp only [hmin, Bool.true_and]
    simp only [absMask, fracMask, beq_iff_eq] at hmin
    have habs : (x &&& 0x7FFFFFFF) = 0x00800000 := hmin
    have hexp : (x &&& infBits .float) = 0x00800000 := by
      have : (x &&& 0x7FFFFFFF) &&& 0x7F800000 = 0x00800000 &&& 0x7F800000 :=
        congrArg (· &&& 0x7F800000) habs
      rw [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7F800000 = 0x7F800000 by decide] at this
      exact this
    have hfr : (x &&& fracMask .float) = 0 := by
      have : (x &&& 0x7FFFFFFF) &&& 0x7FFFFF = 0x00800000 &&& 0x7FFFFF :=
        congrArg (· &&& 0x7FFFFF) habs
      rw [UInt64.and_assoc, show (0x7FFFFFFF : UInt64) &&& 0x7FFFFF = 0x7FFFFF by decide] at this
      exact this
    have hmant : mant .float x = 0x800000 := by
      unfold mant; rw [hexp, hfr]; decide
    have hexpo : expo .float x = -149 := by
      unfold expo; rw [hexp]; decide
    have htiny : tinyBin .div .float x (one .float) = false := by
      unfold tinyBin; rw [hmant, hexpo]; decide
    simp [htiny]
  · simp [hmin]

private theorem bf_mul_one_non_sub (x : UInt64)
    (hx : x.toNat < 2 ^ 16) (hn : isNaN .bfloat x = false) (hns : isSub .bfloat x = false) :
    mulR .bfloat roundBf x (one .bfloat) = x := by
  have hpack := pack_unpack_non_nan .bfloat x hx hn
  unfold mulR
  have hna1 : isNaN .bfloat (one .bfloat) = false := by decide
  have hinf1 : isInf .bfloat (one .bfloat) = false := by decide
  have hz1 : isZero .bfloat (one .bfloat) = false := by decide
  have hneg1 : neg .bfloat (one .bfloat) = false := by decide
  have hm1 : mant .bfloat (one .bfloat) = 128 := by decide
  have he1 : expo .bfloat (one .bfloat) = -7 := by decide
  simp only [hn, hna1, hinf1, hz1, hneg1, hm1, he1, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Bool.bne_false]
  rcases classify fits_bfloat x hx with ⟨_, hna', _, _⟩ | ⟨hu, _, hi, hz⟩ | ⟨hu, _, hi, _, hm0⟩ |
    ⟨m, e, hpos, hu, _, hi, hz, hm, he, hc, _⟩
  · simp [hn] at hna'
  · simp only [hi, hz, ↓reduceIte, Bool.false_eq_true]
    rw [neg_eq fits_bfloat x, infOf_eq fits_bfloat, ← hu]
    exact hpack
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    have hm0' : mant .bfloat x = 0 := UInt64.toNat_inj.1 hm0
    rw [hm0']
    simp only [UInt64.zero_mul, roundBf, roundE, roundG, beq_self_eq_true, ↓reduceIte]
    rw [neg_eq fits_bfloat x]
    rw [hu] at hpack
    cases hs : fS (fmt .bfloat) x.toNat
    · rw [hs] at hpack
      have hx_eq : x = 0x8000 := by
        rw [← hpack]; decide
      rw [hx_eq]; decide
    · rw [hs] at hpack
      have hx_eq : x = 0 := by
        rw [← hpack]; decide
      rw [hx_eq]; decide
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    have hm_lt : m < 2 ^ 8 := by
      rcases hc.2 with ⟨_, h⟩ | ⟨_, h⟩
      · change m < 2 ^ 8 at h; exact h
      · change m < 2 ^ 7 at h; omega
    have hprod_toNat : (mant .bfloat x * 128).toNat = m * 2 ^ 7 := by
      rw [UInt64.toNat_mul, hm]
      have h128 : (128 : UInt64).toNat = 2 ^ 7 := rfl
      rw [h128, Nat.mod_eq_of_lt (by omega)]
    have hprod_lt : (mant .bfloat x * 128).toNat < 2 ^ 63 := by rw [hprod_toNat]; omega
    rw [neg_eq fits_bfloat x]
    unfold roundBf
    rw [roundE_pack fits_float _ _ _ hprod_lt, roundE_pack fits_bfloat _ _ _ hprod_lt,
      hprod_toNat, he]
    have hne0 : m * 2 ^ 7 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have h32 : FloatSpec.pack .float (Float.Model.UnpackedFloat.round (fmt .float)
        (fS (fmt .bfloat) x.toNat) (m * 2 ^ 7) (e + -7)) = x <<< 16 := by
      rw [← cvt_bf16_f32_eq_shl16 x hx hn]
      simp only [FloatSpec.cvt, hu, FloatSpec.roundTo]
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
      · exfalso
        have hfr_ne0 : (x &&& 0x7F != 0) = true := by
          unfold isZero absMask at hz
          have hz' : x &&& 0x7FFF ≠ 0 := by simpa [beq_eq_false_iff_ne] using hz
          have h0' : x &&& 0x7F80 = 0 := beq_iff_eq.mp h0
          rw [bne_iff_ne]
          intro hfr0
          apply hz'
          apply UInt64.toNat_inj.1
          apply Nat.eq_of_testBit_eq
          intro i
          simp only [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_zero, Nat.zero_testBit]
          have he0 : (x.toNat &&& 0x7F80).testBit i = false := by
            have := congrArg (fun u : UInt64 => u.toNat.testBit i) h0'
            simpa [UInt64.toNat_and] using this
          have hf0 : (x.toNat &&& 0x7F).testBit i = false := by
            have := congrArg (fun u : UInt64 => u.toNat.testBit i) hfr0
            simpa [UInt64.toNat_and] using this
          rw [Nat.testBit_and] at he0 hf0
          by_cases hi : i < 15
          · have hpart : ∀ j < 15, ((0x7F80 : Nat).testBit j || (0x7F : Nat).testBit j) = true := by
              decide
            have hsplit := hpart i hi
            cases hxbit : x.toNat.testBit i <;> simp_all
          · have hm0 : (0x7FFF : Nat).testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x7FFF < 2 ^ 15)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hm0]
        unfold isSub infBits fracMask at hns
        simp [h0, hfr_ne0] at hns
      · exact Bool.eq_false_iff.mpr h0
    simp [hexp_ne0]

/-- **Apple `binop .mul` right unit**: `(binop .mul k ftz x (one k)).bits = x` for every non-NaN
`x` across all 4 formats (`half`, `bfloat`, `float`, `double`), requiring `isSub k x = false` only
when Apple FTZ / `roundBf` flushes subnormals (`(ftz && k == .float) || k == .bfloat`). -/
theorem binop_mul_one_non_nan (k : FKind) (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false)
    (hns : (ftz && k == .float) || k == .bfloat → isSub k x = false) :
    (binop .mul k ftz x (one k)).bits = x := by
  cases k with
  | half =>
    simp only [binop, ieeeBin]
    exact mulR_one_non_nan .half (by decide) x hx hn
  | double =>
    simp only [binop, specBin]
    exact spec_mul_one_non_nan .double x hx hn
  | float =>
    simp only [binop, ieeeBin]
    cases ftz with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact mulR_one_non_nan .float (by decide) x hx hn
    | true =>
      have hnsub : isSub .float x = false := hns (by decide)
      have hflx : flush .float x = x := by unfold flush; simp [hnsub]
      simp only [↓reduceIte, hflx, flush_one]
      rw [mulR_one_non_nan .float (by decide) x hx hn, hflx]
      exact not_tiny_mul_one_f32 x
  | bfloat =>
    have hnsub : isSub .bfloat x = false := hns (by cases ftz <;> decide)
    have hflx : flush .bfloat x = x := by unfold flush; simp [hnsub]
    simp only [binop, ieeeBin, hflx, flush_one, ite_self]
    exact bf_mul_one_non_sub x hx hn hnsub

/-- **Apple `binop .div` unit**: `(binop .div k ftz x (one k)).bits = x` for every non-NaN `x`
across all 4 formats (`half`, `bfloat`, `float`, `double`), requiring `isSub k x = false` only
when Apple FTZ / `roundBf` flushes subnormals (`(ftz && k == .float) || k == .bfloat`). -/
theorem binop_div_one_non_nan (k : FKind) (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) (hn : isNaN k x = false)
    (hns : (ftz && k == .float) || k == .bfloat → isSub k x = false) :
    (binop .div k ftz x (one k)).bits = x := by
  cases k with
  | half =>
    simp only [binop, ieeeBin]
    exact divR_one_non_nan .half (by decide) x hx hn
  | double =>
    simp only [binop, specBin]
    exact spec_div_one_non_nan .double x hx hn
  | float =>
    simp only [binop, ieeeBin]
    cases ftz with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact divR_one_non_nan .float (by decide) x hx hn
    | true =>
      have hnsub : isSub .float x = false := hns (by decide)
      have hflx : flush .float x = x := by unfold flush; simp [hnsub]
      simp only [↓reduceIte, hflx, flush_one]
      rw [divR_one_non_nan .float (by decide) x hx hn, hflx]
      exact not_tiny_div_one_f32 x
  | bfloat =>
    have hnsub : isSub .bfloat x = false := hns (by cases ftz <;> decide)
    have hflx : flush .bfloat x = x := by unfold flush; simp [hnsub]
    simp only [binop, hflx, flush_one, ite_self]
    rw [Sem.FloatProof.Div.bf_div x (one .bfloat) hx (one_lt_bits .bfloat)]
    simp only [specBin]
    have hone_shl : one .bfloat <<< 16 = one .float := by decide
    have hx_shl_lt : (x <<< 16).toNat < 2 ^ 32 := by
      rw [← cvt_bf16_f32_eq_shl16 x hx hn, ← fpext_bf16_f32_eq_spec false x hx]
      exact fpext_bf16_f32_lt_32 false x hx
    rw [hone_shl, spec_div_one_non_nan .float (x <<< 16) hx_shl_lt (isNaN_shl16 x hx hn),
      spec_div_one_non_nan .bfloat x hx hn, bfOf_shl16_self x hx]
    exact hflx

end AIRLean.Prove.FastDivmod
