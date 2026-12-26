import AIRLean.Prove.Roundoff
import AIRLean.Prove.ProofUtil
import AIRLean.Sem.Float
import AIRLean.Sem.FloatSpec
import AIRLean.Sem.FloatProofApple

/-!
# Soundness bridge between `Sem.Float` / `Sem.FloatSpec` and `Prove/Roundoff.lean`

Closes the `hrnd` hypothesis between `DyEst.round_sound` / `DyEst.roundFmtChecked?` /
`DyEst.fmaRoundFmtChecked?` and the bit-exact executable float semantics (`Sem.Float.roundE`,
`Sem.Float.roundBf`, `Sem.Float.fz32`) and IEEE-754 specification (`Sem.FloatSpec`).

## Main results
* Format parameter bridges tying `Dy.unitRoundoff`, `Dy.subnormalEta`, `Dy.ftzTau`,
  `Dy.appleRoundEta`, `Dy.maxFinite`, and `Dy.rneOverflow` to `Sem.Float` / `Sem.FloatSpec`:
  `dy_unitRoundoff_eq_half_ulp`, `dy_subnormalEta_eq_half_minSubnormal`, `dy_ftzTau_eq_minNormal`,
  `dy_maxFinite_eq_format`, `dy_rneOverflow_eq_format`.
* Exact IEEE-754 RNE error and non-overflow theorem for `Sem.Float.roundE` (`roundE_exact_error_bound`)
  and Apple Silicon FTZ (`roundE_fz32_exact_error_bound`).
* Apple Silicon `Sem.Float.roundBf` flushing theorems:
  - `apple_bfloat_flush_bound`: any finite value flushed by `Sem.Float.roundBf` incurs error
    `< (Dy.appleRoundEta .bfloat false).toRat = 2^-126`.
  - `apple_bfloat_subnormalEta_insufficient`: refutes the naive IEEE subnormal bound `2^-134` at
    the concrete witness `x = 2^-127`.
  - `roundBf_exact_error_bound`: full rounding error + non-overflow theorem for `Sem.Float.roundBf`.
* End-to-end `DyEst` discharge theorems:
  `roundE_hrnd_of_exact_bound`, `roundE_fz32_hrnd_bridge`, `roundBf_hrnd_bridge`,
  `fmaRoundFmtChecked?_hrnd_bridge`, `fmaRoundFmtChecked?_bfloat_viaF32_bridge`.
-/

namespace AIRLean.Prove
open AIRLean.IR
open AIRLean.Sem
open AIRLean.Prove.ProofUtil
open Float.Model
open Float.Model.UnpackedFloat

/-! ## Local rational helpers (pure Lean 4, zero Mathlib) -/

private theorem two_zpow_mono {a b : Int} (hab : a ≤ b) :
    (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (b - a) := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ b - a by omega)]
    change (1 : Rat) ≤ (2 : Rat) ^ (b - a).toNat
    induction (b - a).toNat with
    | zero => decide
    | succ _ ih => rw [Rat.pow_succ]; have := Rat.mul_le_mul_of_nonneg_right ih (by decide : (0 : Rat) ≤ 2); grind
  have hmul := Rat.mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg a)
  rw [← Rat.zpow_add two_rat_ne_zero, show a + (b - a) = b by omega, Rat.mul_one] at hmul
  exact hmul

private theorem two_zpow_natCast (n : Nat) :
    (((2 : Nat) ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by rw [Rat.natCast_pow]; rfl

private theorem natCast_le_rat {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  simpa only [Rat.intCast_natCast] using (Rat.intCast_le_intCast (a := (a : Int)) (b := (b : Int))).mpr (by omega)

private theorem natCast_lt_rat {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  simpa only [Rat.intCast_natCast] using (Rat.intCast_lt_intCast (a := (a : Int)) (b := (b : Int))).mpr (by omega)

private theorem natCast_nonneg_rat (a : Nat) : (0 : Rat) ≤ (a : Rat) := by
  simpa using natCast_le_rat (Nat.zero_le a)

private theorem rat_mul_lt_mul_of_pos_rightB {x y z : Rat} (hxy : x < y) (hz : 0 < z) :
    x * z < y * z := by
  have := Rat.mul_pos (show 0 < y - x by grind) hz; grind

/-! ## 1. Format parameter bridges (`Dy` ↔ `Sem.Float` / `Sem.FloatSpec`) -/

theorem prec_eq_fmt_mantissaBits (fk : FKind) :
    Float.prec fk = (FloatSpec.fmt fk).mantissaBits := by
  cases fk <;> rfl

theorem emin_eq_fmt_minExponent (fk : FKind) :
    Float.emin fk = (FloatSpec.fmt fk).minExponent := by
  cases fk <;> decide

/-- `Dy.unitRoundoff fk = 1 / 2^(Float.prec fk)` (half a unit in the last place of `[1, 2)`). -/
theorem dy_unitRoundoff_eq_half_ulp (fk : FKind) :
    (Dy.unitRoundoff fk).toRat = (1 : Rat) / ((2 : Rat) ^ Float.prec fk) := by
  have hinv : ∀ n : Nat, 0 < n → (Dy.pow2 (-(n : Int))).toRat = (1 : Rat) / ((2 : Rat) ^ n) := by
    intro n hn
    rw [Dy.pow2_toRat]
    change (2 : Rat) ^ (-(n : Int)) = (1 : Rat) * ((2 : Rat) ^ n)⁻¹
    rw [Rat.one_mul]
    cases n with
    | zero => omega
    | succ k => rfl
  cases fk with
  | half => exact hinv 11 (by decide)
  | bfloat => exact hinv 8 (by decide)
  | float => exact hinv 24 (by decide)
  | double => exact hinv 53 (by decide)

/-- `Dy.unitRoundoff fk = 1 / 2^((FloatSpec.fmt fk).mantissaBits)`. -/
theorem dy_unitRoundoff_eq_fmt_prec (fk : FKind) :
    (Dy.unitRoundoff fk).toRat = (1 : Rat) / ((2 : Rat) ^ (FloatSpec.fmt fk).mantissaBits) := by
  rw [← prec_eq_fmt_mantissaBits]
  exact dy_unitRoundoff_eq_half_ulp fk

/-- `Dy.subnormalEta fk = 2^(Float.emin fk - 1)` (half the smallest positive subnormal). -/
theorem dy_subnormalEta_eq_half_minSubnormal (fk : FKind) :
    (Dy.subnormalEta fk).toRat = (2 : Rat) ^ (Float.emin fk - 1) := by
  cases fk <;> (simp only [Dy.subnormalEta, Dy.pow2_toRat, Float.emin]; rfl)

theorem dy_subnormalEta_eq_fmt_minExponent (fk : FKind) :
    (Dy.subnormalEta fk).toRat = (2 : Rat) ^ ((FloatSpec.fmt fk).minExponent - 1) := by
  rw [← emin_eq_fmt_minExponent]
  exact dy_subnormalEta_eq_half_minSubnormal fk

/-- `Dy.ftzTau fk = 2^(Float.emin fk + Float.prec fk - 1)` (smallest positive normal `2^(1 - emax)`). -/
theorem dy_ftzTau_eq_minNormal (fk : FKind) :
    (Dy.ftzTau fk).toRat = (2 : Rat) ^ (Float.emin fk + (Float.prec fk : Int) - 1) := by
  cases fk <;> (simp only [Dy.ftzTau, Dy.pow2_toRat, Float.emin, Float.prec]; rfl)

theorem dy_subnormalEta_le_ftzTau (fk : FKind) :
    (Dy.subnormalEta fk).toRat ≤ (Dy.ftzTau fk).toRat := by
  rw [dy_subnormalEta_eq_half_minSubnormal, dy_ftzTau_eq_minNormal]
  apply two_zpow_mono
  cases fk <;> decide

theorem dy_subnormalEta_le_appleRoundEta (fk : FKind) (ftz : Bool) :
    (Dy.subnormalEta fk).toRat ≤ (Dy.appleRoundEta fk ftz).toRat := by
  cases fk with
  | half => exact Rat.le_refl
  | bfloat => exact dy_subnormalEta_le_ftzTau .bfloat
  | float =>
    cases ftz
    · exact Rat.le_refl
    · exact dy_subnormalEta_le_ftzTau .float
  | double =>
    cases ftz
    · exact Rat.le_refl
    · exact dy_subnormalEta_le_ftzTau .double

/-- `Dy.maxFinite fk = (2^p - 1) * 2^(emax - p + 1)` matching IEEE-754 format parameters. -/
theorem dy_maxFinite_eq_format (fk : FKind) :
    (Dy.maxFinite fk).toRat =
      (((2 : Nat) ^ Float.prec fk - 1 : Nat) : Rat) *
        (2 : Rat) ^ ((Dy.emaxBits fk : Int) - (Float.prec fk : Int) + 1) := by
  cases fk <;> rfl

/-- `Dy.rneOverflow fk = 2^(emax + 1) - 2^(emax - p)` (exact IEEE-754 RNE overflow threshold). -/
theorem dy_rneOverflow_eq_format (fk : FKind) :
    (Dy.rneOverflow fk).toRat =
      (2 : Rat) ^ ((Dy.emaxBits fk : Int) + 1) -
        (2 : Rat) ^ ((Dy.emaxBits fk : Int) - (Float.prec fk : Int)) := by
  have hgen : ∀ (p emax : Nat),
      ((((2 : Nat) ^ (p + 1) - 1 : Nat) : Int) : Rat) * (2 : Rat) ^ ((emax : Int) - (p : Int)) =
        (2 : Rat) ^ ((emax : Int) + 1) - (2 : Rat) ^ ((emax : Int) - (p : Int)) := by
    intro p emax
    have hge : 1 ≤ (2 : Nat) ^ (p + 1) := Nat.one_le_two_pow
    have hsub : (((2 : Nat) ^ (p + 1) - 1 : Nat) : Int) = (((2 : Nat) ^ (p + 1) : Nat) : Int) - 1 := by
      omega
    rw [hsub, Rat.intCast_sub, Rat.intCast_one, Rat.intCast_natCast, two_zpow_natCast]
    have hpow : (2 : Rat) ^ ((p + 1 : Nat) : Int) * (2 : Rat) ^ ((emax : Int) - (p : Int)) =
        (2 : Rat) ^ ((emax : Int) + 1) := by
      rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    calc ((2 : Rat) ^ ((p + 1 : Nat) : Int) - 1) * (2 : Rat) ^ ((emax : Int) - (p : Int))
        = (2 : Rat) ^ ((p + 1 : Nat) : Int) * (2 : Rat) ^ ((emax : Int) - (p : Int)) -
          (2 : Rat) ^ ((emax : Int) - (p : Int)) := by grind
      _ = (2 : Rat) ^ ((emax : Int) + 1) - (2 : Rat) ^ ((emax : Int) - (p : Int)) := by rw [hpow]
  cases fk with
  | half => exact hgen 11 15
  | bfloat => exact hgen 8 127
  | float => exact hgen 24 127
  | double => exact hgen 53 1023

/-! ## 2. Exact rational denotation of `Sem.Float` bit patterns -/

/-- Exact rational value of a signed dyadic `(-1)^ng * m * 2^e`. -/
def signedDyRat (ng : Bool) (m : Nat) (e : Int) : Rat :=
  let mag : Rat := (m : Rat) * (2 : Rat) ^ e
  if ng then -mag else mag

theorem signedDyRat_abs (ng : Bool) (m : Nat) (e : Int) :
    (signedDyRat ng m e).abs = (m : Rat) * (2 : Rat) ^ e := by
  have hnn : 0 ≤ (m : Rat) * (2 : Rat) ^ e :=
    Rat.mul_nonneg (natCast_nonneg_rat m) (two_zpow_nonneg e)
  cases ng <;> simp only [signedDyRat, ↓reduceIte, Bool.false_eq_true]
  · exact rat_abs_of_nonneg hnn
  · rw [rat_abs_neg, rat_abs_of_nonneg hnn]

theorem signedDyRat_sub_abs (ng : Bool) (a b : Rat) :
    ((if ng then -a else a) - (if ng then -b else b)).abs = (a - b).abs := by
  cases ng
  · simp
  · simp only [↓reduceIte]; rw [show -a - -b = -(a - b) by grind, rat_abs_neg]

/-- Rational denotation of an `UnpackedFloat` (`none` for NaN and infinities). -/
def unpackedToRat? : FloatSpec.UF → Option Rat
  | .notANumber => none
  | .infinity _ => none
  | .zero _ => some 0
  | .finite s m e _ =>
    let mag : Rat := (m : Rat) * (2 : Rat) ^ e
    some (match s with | .positive => mag | .negative => -mag)

/-- Rational denotation of an IEEE/Apple bit pattern `b` in format `fk`. -/
def floatBitsToRat? (fk : FKind) (b : UInt64) : Option Rat :=
  unpackedToRat? (FloatSpec.unpack fk b)

theorem floatBitsToRat?_zeroOf (fk : FKind) (ng : Bool) :
    floatBitsToRat? fk (Float.zeroOf fk ng) = some 0 := by
  have h : Float.zeroOf fk ng = FloatSpec.pack fk (.zero (if ng then .negative else .positive)) := by
    have hk := FloatProof.fits fk
    have h0 := FloatProof.Apple.zeroOf_eq hk (if ng then .negative else .positive)
    cases ng <;> simpa using h0
  cases fk <;> cases ng <;> decide

/-! ## 3. Exact IEEE-754 RNE error bound and non-overflow of `Sem.Float.roundE` -/

/-- Exact rounding error of `FloatProof.sigN`: `|sigN m e q * 2^q - m * 2^e| ≤ 2^(q - 1)`. -/
theorem sigN_err_bound (m : Nat) (e q : Int) :
    ((FloatProof.sigN m e q : Rat) * (2 : Rat) ^ q - (m : Rat) * (2 : Rat) ^ e).abs ≤
      (2 : Rat) ^ (q - 1) := by
  unfold FloatProof.sigN
  by_cases hqe : q ≤ e
  · simp only [hqe, ↓reduceIte]
    have hpow : (((2 : Nat) ^ (e - q).toNat : Nat) : Rat) * (2 : Rat) ^ q = (2 : Rat) ^ e := by
      rw [two_zpow_natCast, ← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    have heq : ((m * 2 ^ (e - q).toNat : Nat) : Rat) * (2 : Rat) ^ q = (m : Rat) * (2 : Rat) ^ e := by
      rw [Rat.natCast_mul, Rat.mul_assoc, hpow]
    rw [heq, show ((m : Rat) * (2 : Rat) ^ e - (m : Rat) * (2 : Rat) ^ e).abs = 0 by unfold Rat.abs; grind]
    exact two_zpow_nonneg (q - 1)
  · simp only [hqe, ↓reduceIte]
    let n : Nat := (q - e).toNat
    have hn1 : 1 ≤ n := by omega
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    have hdivmod : m / 2 ^ n * 2 ^ n + m % 2 ^ n = m := by
      have := Nat.div_add_mod m (2 ^ n); rw [Nat.mul_comm] at this; exact this
    have hpow_q : (2 : Rat) ^ q = (((2 : Nat) ^ n : Nat) : Rat) * (2 : Rat) ^ e := by
      rw [show q = e + (n : Int) by omega, two_zpow_natCast, ← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    have hpow_q1 : (2 : Rat) ^ (q - 1) = (((2 : Nat) ^ (n - 1) : Nat) : Rat) * (2 : Rat) ^ e := by
      rw [show q - 1 = e + ((n - 1 : Nat) : Int) by omega, two_zpow_natCast, ← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    have hdivR : ((m / 2 ^ n : Nat) : Rat) * (((2 : Nat) ^ n : Nat) : Rat) + ((m % 2 ^ n : Nat) : Rat) = (m : Rat) := by
      simpa [Rat.natCast_add, Rat.natCast_mul] using congrArg (fun k : Nat => (k : Rat)) hdivmod
    have h2nR : (((2 : Nat) ^ n : Nat) : Rat) = 2 * (((2 : Nat) ^ (n - 1) : Nat) : Rat) := by
      simpa [Rat.natCast_mul] using congrArg (fun k : Nat => (k : Rat)) h2n
    split
    · rename_i hup
      have hge : 2 ^ (n - 1) ≤ m % 2 ^ n := by
        change m % 2 ^ n > 2 ^ (n - 1) ∨ (m % 2 ^ n = 2 ^ (n - 1) ∧ m / 2 ^ n % 2 = 1) at hup
        rcases hup with hgt | ⟨heq, _⟩ <;> omega
      have hgeR := natCast_le_rat hge
      have hltR := natCast_le_rat (Nat.le_of_lt (Nat.mod_lt m (Nat.two_pow_pos n)))
      change (((m / 2 ^ n + 1 : Nat) : Rat) * (2 : Rat) ^ q - (m : Rat) * (2 : Rat) ^ e).abs ≤ _
      rw [show ((m / 2 ^ n + 1 : Nat) : Rat) * (2 : Rat) ^ q - (m : Rat) * (2 : Rat) ^ e =
        ((((2 : Nat) ^ n : Nat) : Rat) - ((m % 2 ^ n : Nat) : Rat)) * (2 : Rat) ^ e by
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, hpow_q]; grind,
        hpow_q1, rat_abs_of_nonneg (Rat.mul_nonneg (by grind) (two_zpow_nonneg e))]
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (two_zpow_nonneg e)
    · rename_i hdn
      have hle : m % 2 ^ n ≤ 2 ^ (n - 1) := by
        by_cases hgt : m % 2 ^ n > 2 ^ (n - 1)
        · exact absurd (Or.inl hgt) hdn
        · omega
      change (((m / 2 ^ n : Nat) : Rat) * (2 : Rat) ^ q - (m : Rat) * (2 : Rat) ^ e).abs ≤ _
      rw [show ((m / 2 ^ n : Nat) : Rat) * (2 : Rat) ^ q - (m : Rat) * (2 : Rat) ^ e =
        -(((m % 2 ^ n : Nat) : Rat) * (2 : Rat) ^ e) by rw [hpow_q]; grind,
        rat_abs_neg, hpow_q1, rat_abs_of_nonneg (Rat.mul_nonneg (natCast_nonneg_rat _) (two_zpow_nonneg e))]
      exact Rat.mul_le_mul_of_nonneg_right (natCast_le_rat hle) (two_zpow_nonneg e)

/-- Half-ULP bound at `qN`: `2^(qN - 1) ≤ unitRoundoff * (m * 2^e) + subnormalEta`. -/
theorem qN_half_ulp_bound (fk : FKind) (m : Nat) (e : Int) (hm : 0 < m) :
    (2 : Rat) ^ (FloatProof.qN (FloatSpec.fmt fk) m e - 1) ≤
      (Dy.unitRoundoff fk).toRat * ((m : Rat) * (2 : Rat) ^ e) +
      (Dy.subnormalEta fk).toRat := by
  let f := FloatSpec.fmt fk
  unfold FloatProof.qN
  by_cases hsub : (m.log2 : Int) + 1 + e - (f.mantissaBits : Int) ≤ f.minExponent
  · rw [show max ((m.log2 : Int) + 1 + e - (f.mantissaBits : Int)) f.minExponent = f.minExponent by omega,
      ← dy_subnormalEta_eq_fmt_minExponent fk]
    have := Rat.mul_nonneg (Dy.unitRoundoff_nonneg fk) (Rat.mul_nonneg (natCast_nonneg_rat m) (two_zpow_nonneg e))
    grind
  · rw [show max ((m.log2 : Int) + 1 + e - (f.mantissaBits : Int)) f.minExponent =
      (m.log2 : Int) + 1 + e - (f.mantissaBits : Int) by omega]
    have hlogR : (2 : Rat) ^ (m.log2 : Int) ≤ (m : Rat) := by
      rw [← two_zpow_natCast]; exact natCast_le_rat (Nat.log2_self_le (Nat.ne_of_gt hm))
    have hunit : (Dy.unitRoundoff fk).toRat = (2 : Rat) ^ (-(f.mantissaBits : Int)) := by
      rw [dy_unitRoundoff_eq_fmt_prec fk]
      have hpos : (0 : Nat) < f.mantissaBits := by cases fk <;> decide
      change (1 : Rat) * ((2 : Rat) ^ f.mantissaBits)⁻¹ = _
      rw [Rat.one_mul]; cases hm' : f.mantissaBits with | zero => omega | succ _ => rfl
    rw [show (2 : Rat) ^ ((m.log2 : Int) + 1 + e - (f.mantissaBits : Int) - 1) =
        (2 : Rat) ^ (-(f.mantissaBits : Int)) * ((2 : Rat) ^ (m.log2 : Int) * (2 : Rat) ^ e) by
        rw [← Rat.zpow_add two_rat_ne_zero, ← Rat.zpow_add two_rat_ne_zero]; congr 1; omega, ← hunit]
    have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hlogR (two_zpow_nonneg e))
      (Dy.unitRoundoff_nonneg fk)
    have := Dy.subnormalEta_nonneg fk; grind

/-- Non-overflow of `FloatProof.rneN` whenever `m * 2^e < Dy.rneOverflow fk`. -/
theorem rneN_no_overflow (fk : FKind) (m : Nat) (e : Int) (hm : 0 < m)
    (hnoOvf : (m : Rat) * (2 : Rat) ^ e < (Dy.rneOverflow fk).toRat) :
    (FloatProof.qN (FloatSpec.fmt fk) m e - (FloatSpec.fmt fk).minExponent).toNat *
      2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit +
      FloatProof.sigN m e (FloatProof.qN (FloatSpec.fmt fk) m e) <
      FloatProof.infN (FloatSpec.fmt fk) := by
  let f := FloatSpec.fmt fk
  let q := FloatProof.qN f m e
  let r := FloatProof.sigN m e q
  change (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r < FloatProof.infN f
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    cases fk <;> decide
  have hQmax_eq : ((Dy.emaxBits fk : Int) - (Float.prec fk : Int) + 1 - f.minExponent).toNat =
      2 ^ f.exponentBits - 3 := by
    cases fk <;> decide
  let qMax : Int := (Dy.emaxBits fk : Int) - (Float.prec fk : Int) + 1
  have hqMax_ge : f.minExponent ≤ qMax := by cases fk <;> decide
  have hB : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have h2B : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [hP, Nat.pow_succ]; omega
  have hr_le : r ≤ 2 ^ f.mantissaBits := by
    apply FloatProof.sig_le m e q f.mantissaBits
    unfold q FloatProof.qN; omega
  have hq_le_max : q ≤ qMax := by
    by_cases hgt : qMax < q
    · exfalso
      have hq_gt_min : f.minExponent < q := by omega
      have hq_eq : q = (m.log2 : Int) + 1 + e - (f.mantissaBits : Int) := by
        unfold q FloatProof.qN at hq_gt_min ⊢; omega
      have hp_eq : (f.mantissaBits : Int) = (Float.prec fk : Int) := by
        rw [← prec_eq_fmt_mantissaBits]
      have hlog_ge : (Dy.emaxBits fk : Int) + 1 ≤ (m.log2 : Int) + e := by
        unfold qMax at hgt; omega
      have hlog : 2 ^ m.log2 ≤ m := Nat.log2_self_le (Nat.ne_of_gt hm)
      have hlogR : (2 : Rat) ^ (m.log2 : Int) ≤ (m : Rat) := by
        rw [← two_zpow_natCast]; exact natCast_le_rat hlog
      have hge1 : (2 : Rat) ^ ((Dy.emaxBits fk : Int) + 1) ≤ (m : Rat) * (2 : Rat) ^ e := by
        have h1 : (2 : Rat) ^ ((Dy.emaxBits fk : Int) + 1) ≤ (2 : Rat) ^ ((m.log2 : Int) + e) :=
          two_zpow_mono hlog_ge
        conv at h1 => rhs; rw [Rat.zpow_add two_rat_ne_zero]
        exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hlogR (two_zpow_nonneg e))
      have hovf := dy_rneOverflow_eq_format fk
      have hsub_pos := two_zpow_pos ((Dy.emaxBits fk : Int) - (Float.prec fk : Int))
      grind
    · omega
  by_cases hlt_max : q < qMax
  · have hq_diff : (q - f.minExponent).toNat ≤ 2 ^ f.exponentBits - 4 := by
      have : q - f.minExponent ≤ qMax - f.minExponent - 1 := by omega
      have h4 : 4 ≤ 2 ^ f.exponentBits := FloatProof.two_le_pow_eb f
      omega
    have hmul : (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit ≤
        (2 ^ f.exponentBits - 4) * 2 ^ f.mantissaBitsWithoutImplicit :=
      Nat.mul_le_mul_right _ hq_diff
    have hinf : FloatProof.infN f =
        (2 ^ f.exponentBits - 4) * 2 ^ f.mantissaBitsWithoutImplicit +
        3 * 2 ^ f.mantissaBitsWithoutImplicit := by
      have h4 : 4 ≤ 2 ^ f.exponentBits := FloatProof.two_le_pow_eb f
      unfold FloatProof.infN
      rw [← Nat.add_mul]
      congr 1; omega
    omega
  · have hq_eq : q = qMax := by omega
    have hr_lt : r < 2 ^ f.mantissaBits := by
      by_cases hreq : r = 2 ^ f.mantissaBits
      · exfalso
        have herr := sigN_err_bound m e q
        have hiff := (rat_abs_le_iff _ _).mp herr
        have hrq : (r : Rat) * (2 : Rat) ^ q = (2 : Rat) ^ ((Dy.emaxBits fk : Int) + 1) := by
          rw [hreq, two_zpow_natCast, ← Rat.zpow_add two_rat_ne_zero]
          congr 1
          rw [← prec_eq_fmt_mantissaBits fk, hq_eq]
          unfold qMax; omega
        have hq1 : q - 1 = (Dy.emaxBits fk : Int) - (Float.prec fk : Int) := by
          rw [hq_eq]; unfold qMax; omega
        rw [hrq, hq1] at hiff
        have hovf := dy_rneOverflow_eq_format fk
        grind
      · omega
    have hinf : FloatProof.infN f =
        (2 ^ f.exponentBits - 3) * 2 ^ f.mantissaBitsWithoutImplicit +
        2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      have h4 : 4 ≤ 2 ^ f.exponentBits := FloatProof.two_le_pow_eb f
      unfold FloatProof.infN
      rw [← Nat.add_mul]
      congr 1; omega
    have hq_diff : (q - f.minExponent).toNat = 2 ^ f.exponentBits - 3 := by
      rw [hq_eq]; exact hQmax_eq
    rw [hq_diff, hinf]
    omega

private theorem sigN_ge_pow_of_q_eq {m : Nat} {e q : Int} {p : Nat}
    (hm : 0 < m) (hq : q = (m.log2 : Int) + e - (p : Int)) :
    2 ^ p ≤ FloatProof.sigN m e q := by
  have hlog := Nat.log2_self_le (Nat.ne_of_gt hm)
  unfold FloatProof.sigN
  by_cases hqe : q ≤ e
  · simp only [hqe, ↓reduceIte]
    rw [show p = m.log2 + (e - q).toNat by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hlog
  · simp only [hqe, ↓reduceIte]
    have h1 : 2 ^ (q - e).toNat * 2 ^ p ≤ m := by
      rw [← Nat.pow_add, show (q - e).toNat + p = m.log2 by omega]; exact hlog
    have h2 : 2 ^ p ≤ m / 2 ^ (q - e).toNat :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rw [Nat.mul_comm]; exact h1)
    split <;> omega

private theorem fE_sgnN_add (fk : FKind) (s : Sign) {E M : Nat}
    (hE : E < 2 ^ (FloatSpec.fmt fk).exponentBits) (hM : M < 2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit) :
    FloatProof.fE (FloatSpec.fmt fk)
      (FloatProof.sgnN (FloatSpec.fmt fk) s + (E * 2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit + M)) = E := by
  let f := FloatSpec.fmt fk
  have hB : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  unfold FloatProof.fE; rw [Nat.shiftRight_eq_div_pow]
  cases s with
  | positive =>
    simp only [FloatProof.sgnN, Nat.zero_add]
    rw [Nat.mul_comm E, Nat.mul_add_div hB, Nat.div_eq_of_lt hM, Nat.add_zero, Nat.mod_eq_of_lt hE]
  | negative =>
    simp only [FloatProof.sgnN, Nat.pow_add]
    rw [← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ f.mantissaBitsWithoutImplicit),
      Nat.mul_add_div hB, Nat.div_eq_of_lt hM, Nat.add_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hE]

/-- Decoding a non-overflowing `FloatProof.finN` yields the exact rational `±(r * 2^q)`. -/
private theorem floatBitsToRat?_finN (fk : FKind) (s : Sign) (q : Int) (r : Nat)
    (hq : (FloatSpec.fmt fk).minExponent ≤ q)
    (hr1 : r ≤ 2 ^ (FloatSpec.fmt fk).mantissaBits)
    (hr2 : q ≠ (FloatSpec.fmt fk).minExponent → 2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit ≤ r)
    (hnoOvf : r = 0 ∨ (q - (FloatSpec.fmt fk).minExponent).toNat *
      2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit + r < FloatProof.infN (FloatSpec.fmt fk)) :
    floatBitsToRat? fk (FloatProof.finN (FloatSpec.fmt fk) s q r).toUInt64 =
      some (match s with
        | .positive => (r : Rat) * (2 : Rat) ^ q
        | .negative => -((r : Rat) * (2 : Rat) ^ q)) := by
  let f := FloatSpec.fmt fk
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by cases fk <;> decide
  have hB : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have h2B : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by rw [hP, Nat.pow_succ]; omega
  have hE4 : 4 ≤ 2 ^ f.exponentBits := FloatProof.two_le_pow_eb f
  have h64 : 2 ^ f.numBits ≤ 2 ^ 64 := by cases fk <;> decide
  have hnum : f.numBits = f.exponentBits + f.mantissaBitsWithoutImplicit + 1 := by cases fk <;> decide
  have hpack : ∀ (E M : Nat), E < 2 ^ f.exponentBits - 1 → M < 2 ^ f.mantissaBitsWithoutImplicit →
      floatBitsToRat? fk (FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)).toUInt64 =
        unpackedToRat? (if E = 0 then (if hM0 : M = 0 then .zero s else .finite s M f.minExponent (by omega))
          else .finite s (2 ^ f.mantissaBitsWithoutImplicit + M) ((E : Int) - 1 + f.minExponent) (by omega)) := by
    intro E M hE hM
    have hPowEM : E * 2 ^ f.mantissaBitsWithoutImplicit + M < 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
      have h1 := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) (show E + 1 ≤ 2 ^ f.exponentBits by omega)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1; omega
    have hx_lt : FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M) < 2 ^ f.numBits := by
      cases s <;> simp only [FloatProof.sgnN, hnum, Nat.pow_succ] <;> omega
    have hfM : FloatProof.fM f (FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)) = M := by
      unfold FloatProof.fM
      have h1 : (FloatProof.sgnN f s + E * 2 ^ f.mantissaBitsWithoutImplicit) % 2 ^ f.mantissaBitsWithoutImplicit = 0 := by
        cases s with
        | positive => simpa [FloatProof.sgnN] using Nat.mul_mod_left E (2 ^ f.mantissaBitsWithoutImplicit)
        | negative => simp only [FloatProof.sgnN, Nat.pow_add, ← Nat.add_mul]; exact Nat.mul_mod_left _ _
      rw [← Nat.add_assoc, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hM]
    have hfE : FloatProof.fE f (FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)) = E :=
      fE_sgnN_add fk s (show E < 2 ^ f.exponentBits by omega) hM
    have hfS : FloatProof.fS f (FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)) = s := by
      unfold FloatProof.fS
      rw [Nat.shiftRight_eq_div_pow, Nat.add_comm f.mantissaBitsWithoutImplicit f.exponentBits]
      cases s with
      | positive => simp only [FloatProof.sgnN, Nat.zero_add, Nat.div_eq_of_lt hPowEM]; simp
      | negative =>
        have hdiv : (2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)) /
            2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) = 1 := by
          have := Nat.add_div_left (E * 2 ^ f.mantissaBitsWithoutImplicit + M) (Nat.two_pow_pos (f.exponentBits + f.mantissaBitsWithoutImplicit))
          rw [Nat.div_eq_of_lt hPowEM] at this; omega
        simp only [FloatProof.sgnN, hdiv]; decide
    have htoNat : (FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M)).toUInt64.toNat =
        FloatProof.sgnN f s + (E * 2 ^ f.mantissaBitsWithoutImplicit + M) := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    unfold floatBitsToRat? FloatSpec.unpack
    change unpackedToRat? (UnpackedFloat.unpack f (BitVec.ofNat f.numBits _)) = _
    rw [htoNat, FloatProof.unpack_decode f _ hx_lt]
    simp only [FloatProof.decode, hfM, hfE, hfS, show E ≠ 2 ^ f.exponentBits - 1 by omega, ↓reduceIte, ↓reduceDIte]
    split
    · split <;> rfl
    · rfl
  by_cases hr0 : r = 0
  · subst hr0; simp only [FloatProof.finN, ↓reduceIte]
    have h0 := hpack 0 0 (by omega) hB
    simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, unpackedToRat?] at h0
    rw [h0]; cases s <;> simp
  · have hbits_lt : (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r < FloatProof.infN f := by
      rcases hnoOvf with h0 | hlt
      · exact absurd h0 hr0
      · exact hlt
    have hnotInf : ¬ FloatProof.infN (FloatSpec.fmt fk) ≤
        (q - (FloatSpec.fmt fk).minExponent).toNat * 2 ^ (FloatSpec.fmt fk).mantissaBitsWithoutImplicit + r := by
      dsimp only [f] at hbits_lt; omega
    simp only [FloatProof.finN, hr0, ↓reduceIte, hnotInf]
    let T : Nat := (q - f.minExponent).toNat
    have hbits_ltT : T * 2 ^ f.mantissaBitsWithoutImplicit + r < FloatProof.infN f := hbits_lt
    have hE_of_eq : ∀ {E M : Nat}, E * 2 ^ f.mantissaBitsWithoutImplicit + M =
        T * 2 ^ f.mantissaBitsWithoutImplicit + r → E < 2 ^ f.exponentBits - 1 := fun {E M} heq => by
      by_cases hge : 2 ^ f.exponentBits - 1 ≤ E
      · have := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) hge; unfold FloatProof.infN at hbits_ltT; omega
      · omega
    by_cases hr_sub : r < 2 ^ f.mantissaBitsWithoutImplicit
    · have hq_min : q = f.minExponent := by
        by_cases hne : q = f.minExponent
        · exact hne
        · have := hr2 hne; dsimp only [f] at hr_sub; omega
      have h := hpack 0 r (by omega) hr_sub
      simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte, ↓reduceDIte, hr0, unpackedToRat?] at h
      rw [hq_min, Int.sub_self, Int.toNat_zero, Nat.zero_mul, Nat.zero_add]; exact h
    · by_cases hr_norm : r < 2 ^ f.mantissaBits
      · let M := r - 2 ^ f.mantissaBitsWithoutImplicit
        have heq : (T + 1) * 2 ^ f.mantissaBitsWithoutImplicit + M = T * 2 ^ f.mantissaBitsWithoutImplicit + r := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h := hpack (T + 1) M (hE_of_eq heq) (by omega)
        have hT1 : ((T + 1 : Nat) : Int) - 1 + f.minExponent = q := by dsimp only [T, f]; omega
        have hMr : 2 ^ f.mantissaBitsWithoutImplicit + M = r := by omega
        rw [heq] at h
        simp only [show T + 1 ≠ 0 by omega, ↓reduceIte, hMr, hT1, unpackedToRat?] at h
        exact h
      · have hreq : r = 2 ^ f.mantissaBits := by dsimp only [f] at hr_norm ⊢; omega
        have heq : (T + 2) * 2 ^ f.mantissaBitsWithoutImplicit + 0 = T * 2 ^ f.mantissaBitsWithoutImplicit + r := by
          rw [Nat.add_mul, hreq, h2B]; omega
        have h := hpack (T + 2) 0 (hE_of_eq heq) hB
        have hT2 : ((T + 2 : Nat) : Int) - 1 + f.minExponent = q + 1 := by dsimp only [T, f]; omega
        have hmag : ((2 ^ f.mantissaBitsWithoutImplicit + 0 : Nat) : Rat) * (2 : Rat) ^ (q + 1) = (r : Rat) * (2 : Rat) ^ q := by
          rw [Nat.add_zero, hreq, h2B, Rat.natCast_mul, Rat.zpow_add two_rat_ne_zero]
          change _ * (_ * (2 : Rat) ^ (1 : Int)) = _; rw [Rat.zpow_one]; grind
        rw [heq] at h
        simp only [show T + 2 ≠ 0 by omega, ↓reduceIte, hT2, unpackedToRat?, hmag] at h
        exact h

/-- **Exact IEEE-754 RNE rounding error & non-overflow theorem for `Sem.Float.roundE`**:
for any format `fk`, sign `ng`, mantissa `m < 2^63`, and exponent `e` whose exact magnitude
`m * 2^e` is strictly below `Dy.rneOverflow fk`, `Sem.Float.roundE fk ng m e false` produces a
finite float whose exact rational value `impl'` satisfies
`|impl' - x| ≤ unitRoundoff fk * |x| + subnormalEta fk`. -/
theorem roundE_exact_error_bound (fk : FKind) (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63)
    (hnoOvf : (signedDyRat ng m.toNat e).abs < (Dy.rneOverflow fk).toRat) :
    ∃ impl' : Rat,
      floatBitsToRat? fk (Float.roundE fk ng m e false) = some impl' ∧
      (impl' - signedDyRat ng m.toNat e).abs ≤
        (Dy.unitRoundoff fk).toRat * (signedDyRat ng m.toNat e).abs +
        (Dy.subnormalEta fk).toRat := by
  by_cases hm0 : m.toNat = 0
  · have hmZ : m = 0 := UInt64.toNat_inj.mp hm0
    subst hmZ
    have hzero : Float.roundE fk ng 0 e false = Float.zeroOf fk ng := by
      simp [Float.roundE, Float.roundG, Float.zeroOf]
    refine ⟨0, ?_, ?_⟩
    · rw [hzero]; exact floatBitsToRat?_zeroOf fk ng
    · have hs0 : signedDyRat ng (0 : UInt64).toNat e = 0 := by cases ng <;> simp [signedDyRat]
      rw [hs0]
      have h0 : ((0 : Rat) - 0).abs = 0 := by unfold Rat.abs; grind
      have h0' : (0 : Rat).abs = 0 := by decide
      rw [h0, h0', Rat.mul_zero, Rat.zero_add]
      exact Dy.subnormalEta_nonneg fk
  · have hm_pos : 0 < m.toNat := Nat.pos_of_ne_zero hm0
    have hk := FloatProof.fits fk
    obtain ⟨_, _, hp, heb⟩ := FloatProof.bounds hk
    let f := FloatSpec.fmt fk
    let s : Sign := if ng then .negative else .positive
    let q := FloatProof.qN f m.toNat e
    let r := FloatProof.sigN m.toNat e q
    have htoNat : (Float.roundE fk ng m e false).toNat = FloatProof.finN f s q r := by
      rw [FloatProof.roundE_eq hk]
      exact FloatProof.roundG_toNat f ng m e hm hp heb
    have hbits_eq : Float.roundE fk ng m e false = (FloatProof.finN f s q r).toUInt64 :=
      FloatProof.eq_of_toNat htoNat
    have hmag_lt : (m.toNat : Rat) * (2 : Rat) ^ e < (Dy.rneOverflow fk).toRat := by
      simpa [signedDyRat_abs] using hnoOvf
    have hnoOvfN := rneN_no_overflow fk m.toNat e hm_pos hmag_lt
    have hq_ge : f.minExponent ≤ q := by unfold q FloatProof.qN; omega
    have hr1 : r ≤ 2 ^ f.mantissaBits := FloatProof.sig_le m.toNat e q f.mantissaBits (by
      unfold q FloatProof.qN; omega)
    have hr2 : q ≠ f.minExponent → 2 ^ f.mantissaBitsWithoutImplicit ≤ r := fun hne => by
      have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by cases fk <;> decide
      exact sigN_ge_pow_of_q_eq hm_pos (by unfold q FloatProof.qN at hne ⊢; omega)
    have hrat := floatBitsToRat?_finN fk s q r hq_ge hr1 hr2 (Or.inr hnoOvfN)
    rw [← hbits_eq] at hrat
    let impl' : Rat := if ng then -((r : Rat) * (2 : Rat) ^ q) else (r : Rat) * (2 : Rat) ^ q
    have hrat' : floatBitsToRat? fk (Float.roundE fk ng m e false) = some impl' := by
      cases ng <;> simpa [s, impl'] using hrat
    refine ⟨impl', hrat', ?_⟩
    have herr1 := sigN_err_bound m.toNat e q
    have herr2 := qN_half_ulp_bound fk m.toNat e hm_pos
    have hdiff : (impl' - signedDyRat ng m.toNat e).abs =
        ((r : Rat) * (2 : Rat) ^ q - (m.toNat : Rat) * (2 : Rat) ^ e).abs :=
      signedDyRat_sub_abs ng ((r : Rat) * (2 : Rat) ^ q) ((m.toNat : Rat) * (2 : Rat) ^ e)
    rw [hdiff, signedDyRat_abs]
    exact Rat.le_trans herr1 herr2

/-! ## 4. Apple Silicon `Sem.Float.roundBf` & fp32 FTZ flushing bounds -/

/-- Whenever `Sem.Float.roundE .float` produces a zero or subnormal bit pattern (exponent field 0,
i.e. `&&& 0x7F800000 == 0`), the exact pre-rounding magnitude is strictly below `2^-126` (`ftzTau`). -/
theorem roundE_float_exp_zero_implies_lt_ftzTau (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63)
    (hfl : (Float.roundE .float ng m e false &&& 0x7F800000 == 0) = true) :
    (signedDyRat ng m.toNat e).abs < (Dy.ftzTau .bfloat).toRat := by
  rw [signedDyRat_abs]
  simp only [Dy.ftzTau, Dy.pow2_toRat]
  by_cases hlt : (m.toNat : Rat) * (2 : Rat) ^ e < (2 : Rat) ^ (-126 : Int)
  · exact hlt
  · exfalso
    have hge : (2 : Rat) ^ (-126 : Int) ≤ (m.toNat : Rat) * (2 : Rat) ^ e := by grind
    have hm_pos : 0 < m.toNat := by
      by_cases h0 : m.toNat = 0
      · rw [h0] at hge; have := two_zpow_pos (-126 : Int); simp at hge; grind
      · omega
    have hhiR : (m.toNat : Rat) < (2 : Rat) ^ ((m.toNat.log2 + 1 : Nat) : Int) := by
      rw [← two_zpow_natCast]; exact natCast_lt_rat (@Nat.lt_log2_self m.toNat)
    have hpow_lt : (2 : Rat) ^ (-126 : Int) < (2 : Rat) ^ ((m.toNat.log2 : Int) + 1 + e) := by
      have h1 := rat_mul_lt_mul_of_pos_rightB hhiR (two_zpow_pos e)
      rw [← Rat.zpow_add two_rat_ne_zero, show ((m.toNat.log2 + 1 : Nat) : Int) + e = (m.toNat.log2 : Int) + 1 + e by omega] at h1
      grind
    have hexp_ge : (-125 : Int) ≤ (m.toNat.log2 : Int) + 1 + e := by
      by_cases hle : (m.toNat.log2 : Int) + 1 + e ≤ -126
      · have := two_zpow_mono hle; grind
      · omega
    let f := FloatSpec.fmt .float
    let q := FloatProof.qN f m.toNat e
    let r := FloatProof.sigN m.toNat e q
    have hmin_eq : f.minExponent = -149 := by decide
    have hmant_eq : f.mantissaBits = 24 := by decide
    have hB_eq : f.mantissaBitsWithoutImplicit = 23 := by decide
    have hq_eq : q = (m.toNat.log2 : Int) + 1 + e - 24 := by unfold q FloatProof.qN; rw [hmin_eq, hmant_eq]; omega
    have hr_ge : 2 ^ 23 ≤ r := sigN_ge_pow_of_q_eq hm_pos (by omega)
    have hr_ne0 : r ≠ 0 := by omega
    have hk := FloatProof.fits .float; obtain ⟨_, _, hp, heb⟩ := FloatProof.bounds hk
    have htoNat : (Float.roundE .float ng m e false).toNat = FloatProof.finN f (if ng then .negative else .positive) q r := by
      rw [FloatProof.roundE_eq hk]; exact FloatProof.roundG_toNat f ng m e hm hp heb
    have hmask : (Float.roundE .float ng m e false &&& 0x7F800000).toNat = 0 := by
      simpa using congrArg UInt64.toNat (beq_iff_eq.mp hfl)
    have hfield := (FloatProof.fields hk (Float.roundE .float ng m e false)).2.1
    change (Float.roundE .float ng m e false &&& 0x7F800000).toNat =
      FloatProof.fE f (Float.roundE .float ng m e false).toNat * 2 ^ 23 at hfield
    rw [hmask, htoNat] at hfield
    have hfE0 : FloatProof.fE f (FloatProof.finN f (if ng then .negative else .positive) q r) = 0 := by omega
    unfold FloatProof.finN at hfE0; simp only [hr_ne0, ↓reduceIte] at hfE0
    let bits := (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r
    have hinf_eq : FloatProof.infN f = 255 * 2 ^ 23 := by decide
    let mag := if FloatProof.infN f ≤ bits then FloatProof.infN f else bits
    have hmag_ge : 2 ^ 23 ≤ mag := by
      unfold mag bits; split
      · rw [hinf_eq]; omega
      · rw [hB_eq]; omega
    have hmag_lt : mag < 2 ^ 31 := by
      unfold mag; split
      · rw [hinf_eq]; omega
      · rename_i hlt; rw [hinf_eq] at hlt; omega
    have hdiv_ge : 1 ≤ mag / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 23)).2 (by omega)
    have hdiv_lt : mag / 2 ^ 23 < 2 ^ 8 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 23)).2 (by omega)
    have hdm : mag / 2 ^ 23 * 2 ^ 23 + mag % 2 ^ 23 = mag := by
      have := Nat.div_add_mod mag (2 ^ 23); rw [Nat.mul_comm] at this; exact this
    have hfE_val := fE_sgnN_add .float (if ng then .negative else .positive)
      (E := mag / 2 ^ 23) (M := mag % 2 ^ 23) hdiv_lt (Nat.mod_lt mag (by decide))
    change FloatProof.fE f (FloatProof.sgnN f _ + (mag / 2 ^ 23 * 2 ^ 23 + mag % 2 ^ 23)) = mag / 2 ^ 23 at hfE_val
    rw [hdm] at hfE_val
    have hfin_eq : (if FloatProof.infN f ≤ bits then
          FloatProof.sgnN f (if ng then .negative else .positive) + FloatProof.infN f
        else FloatProof.sgnN f (if ng then .negative else .positive) + bits) =
        FloatProof.sgnN f (if ng then .negative else .positive) + mag := by unfold mag; split <;> rfl
    rw [hfin_eq, hfE_val] at hfE0; omega

/-- **Apple Silicon `bfloat` FTZ flush bound**: any finite value flushed to zero by
`Sem.Float.roundBf` (`roundE .float &&& 0x7F800000 == 0`) incurs error strictly below
`(Dy.appleRoundEta .bfloat false).toRat = 2^-126`. -/
theorem apple_bfloat_flush_bound (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63)
    (hfl : (Float.roundE .float ng m e false &&& 0x7F800000 == 0) = true) :
    Float.roundBf ng m e false = Float.zeroOf .bfloat ng ∧
    floatBitsToRat? .bfloat (Float.roundBf ng m e false) = some 0 ∧
    (0 - signedDyRat ng m.toNat e).abs ≤ (Dy.appleRoundEta .bfloat false).toRat := by
  have hrb : Float.roundBf ng m e false = Float.zeroOf .bfloat ng := by simp [Float.roundBf, hfl]
  have hlt := roundE_float_exp_zero_implies_lt_ftzTau ng m e hm hfl
  refine ⟨hrb, by rw [hrb]; exact floatBitsToRat?_zeroOf .bfloat ng, ?_⟩
  rw [show (0 : Rat) - signedDyRat ng m.toNat e = -signedDyRat ng m.toNat e by grind, rat_abs_neg,
    Dy.appleRoundEta_bfloat_eq_ftzTau]
  exact Rat.le_of_lt hlt

/-- **Refutation of naive IEEE `subnormalEta .bfloat` (`2^-134`) on Apple Silicon**:
at `x = 2^-127`, `Sem.Float.roundBf` flushes `x` to `0` (`0x0000`), incurring error `2^-127`
which strictly exceeds `unitRoundoff .bfloat * 2^-127 + subnormalEta .bfloat = 3 * 2^-135`. -/
theorem apple_bfloat_subnormalEta_insufficient :
    Float.roundBf false 1 (-127) false = 0 ∧
    floatBitsToRat? .bfloat (Float.roundBf false 1 (-127) false) = some 0 ∧
    ¬ ((0 - signedDyRat false 1 (-127)).abs ≤
        (Dy.unitRoundoff .bfloat).toRat * (signedDyRat false 1 (-127)).abs +
        (Dy.subnormalEta .bfloat).toRat) := by
  have hbits : Float.roundBf false 1 (-127) false = 0 := by decide
  refine ⟨hbits, by rw [hbits]; exact floatBitsToRat?_zeroOf .bfloat false, fun hle => ?_⟩
  have hval : signedDyRat false 1 (-127) = (2 : Rat) ^ (-127 : Int) := by simp [signedDyRat]
  have habs := rat_abs_of_nonneg (two_zpow_nonneg (-127 : Int))
  rw [hval, show (0 : Rat) - (2 : Rat) ^ (-127 : Int) = -((2 : Rat) ^ (-127 : Int)) by grind,
    rat_abs_neg, habs] at hle
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (two_zpow_nonneg 135)
  simp only [Dy.unitRoundoff, Dy.subnormalEta, Dy.pow2_toRat, Rat.add_mul, Rat.mul_assoc,
    ← Rat.zpow_add two_rat_ne_zero] at hmul
  have hbad : (2 : Rat) ^ (8 : Int) ≤ (2 : Rat) ^ (0 : Int) + (2 : Rat) ^ (1 : Int) := by simpa using hmul
  rw [show (2 : Rat) ^ (8 : Int) = 256 by rfl, show (2 : Rat) ^ (0 : Int) = 1 by rfl,
    show (2 : Rat) ^ (1 : Int) = 2 by rfl] at hbad
  grind

/-- **Full Apple Silicon `Sem.Float.roundBf` error & non-overflow theorem**:
for any `ng`, `m < 2^63`, `e` below `Dy.rneOverflow .bfloat`, `Sem.Float.roundBf` produces a
finite bfloat whose exact rational value `impl'` satisfies the Apple rounding bound with
`Dy.appleRoundEta .bfloat ftz = 2^-126`. -/
theorem roundBf_exact_error_bound (ftz : Bool) (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63)
    (hnoOvf : (signedDyRat ng m.toNat e).abs < (Dy.rneOverflow .bfloat).toRat) :
    ∃ impl' : Rat,
      floatBitsToRat? .bfloat (Float.roundBf ng m e false) = some impl' ∧
      (impl' - signedDyRat ng m.toNat e).abs ≤
        (Dy.unitRoundoff .bfloat).toRat * (signedDyRat ng m.toNat e).abs +
        (Dy.appleRoundEta .bfloat ftz).toRat := by
  by_cases hfl : (Float.roundE .float ng m e false &&& 0x7F800000 == 0) = true
  · obtain ⟨_, hrat, herr⟩ := apple_bfloat_flush_bound ng m e hm hfl
    refine ⟨0, hrat, ?_⟩
    have hnn : 0 ≤ (Dy.unitRoundoff .bfloat).toRat * (signedDyRat ng m.toNat e).abs :=
      Rat.mul_nonneg (Dy.unitRoundoff_nonneg .bfloat) Rat.abs_nonneg
    have heta : (Dy.appleRoundEta .bfloat false).toRat = (Dy.appleRoundEta .bfloat ftz).toRat := by
      simp [Dy.appleRoundEta]
    grind
  · have hflF : (Float.roundE .float ng m e false &&& 0x7F800000 == 0) = false := by
      cases hb : (Float.roundE .float ng m e false &&& 0x7F800000 == 0)
      · rfl
      · exact absurd hb hfl
    have hrb : Float.roundBf ng m e false = Float.roundE .bfloat ng m e false := by
      simp [Float.roundBf, hflF]
    obtain ⟨impl', hrat, herr⟩ := roundE_exact_error_bound .bfloat ng m e hm hnoOvf
    refine ⟨impl', by rw [hrb]; exact hrat, ?_⟩
    have hsub := dy_subnormalEta_le_appleRoundEta .bfloat ftz
    grind

/-- **Apple Silicon fp32 FTZ (`Float.fz32`) + `roundE` error & non-overflow theorem**:
for `.half`/`.float`/`.double`, `Float.fz32 fk ftz (Float.roundE fk ng m e false)` satisfies
`|impl' - x| ≤ unitRoundoff fk * |x| + appleRoundEta fk ftz`. -/
theorem roundE_fz32_exact_error_bound (fk : FKind) (ftz : Bool) (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63)
    (hnoOvf : (signedDyRat ng m.toNat e).abs < (Dy.rneOverflow fk).toRat) :
    ∃ impl' : Rat,
      floatBitsToRat? fk (Float.fz32 fk ftz (Float.roundE fk ng m e false)) = some impl' ∧
      (impl' - signedDyRat ng m.toNat e).abs ≤
        (Dy.unitRoundoff fk).toRat * (signedDyRat ng m.toNat e).abs +
        (Dy.appleRoundEta fk ftz).toRat := by
  by_cases hftz32 : (ftz && fk == .float) = true
  · simp only [Bool.and_eq_true] at hftz32
    have hftz : ftz = true := hftz32.1
    have hfk : fk = .float := by
      cases fk <;> first | rfl | exact absurd hftz32.2 (by decide)
    subst hftz hfk
    unfold Float.fz32
    simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]
    let r := Float.roundE .float ng m e false
    by_cases hsub : Float.isSub .float r = true
    · have hexp0 : (r &&& 0x7F800000 == 0) = true := by
        unfold Float.isSub Float.infBits at hsub
        simp only [Bool.and_eq_true] at hsub
        exact hsub.1
      have hlt := roundE_float_exp_zero_implies_lt_ftzTau ng m e hm hexp0
      have hfl_eq : Float.flush .float r = Float.zeroOf .float ng := by
        unfold Float.flush; simp only [hsub, ↓reduceIte]
        obtain ⟨X, hX, hr_eq⟩ := FloatProof.Apple.roundG_sgn
          (Float.prec .float) (Float.emin .float) (Float.infBits .float) (Float.signBit .float)
          ng m e false
        have hX' : X.toNat ≤ 0x7F800000 := hX
        change (Float.roundE .float ng m e false &&& Float.signBit .float) = Float.zeroOf .float ng
        rw [Float.roundE, hr_eq]
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, UInt64.toNat_add]
        cases ng <;> simp only [↓reduceIte, Bool.false_eq_true, Float.signBit, Float.zeroOf,
          UInt64.toNat_zero, UInt64.toNat_ofNat', Nat.zero_add]
        · rw [show (0x80000000 : UInt64).toNat = (2 ^ 1 - 1) <<< 31 by decide, FloatProof.and_mask,
            Nat.mod_eq_of_lt (by omega : X.toNat < 2 ^ 64), Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : X.toNat < 2 ^ 31)]; rfl
        · rw [show (0x80000000 : UInt64).toNat = 2 ^ 31 by decide,
            Nat.mod_eq_of_lt (by omega : 2 ^ 31 + X.toNat < 2 ^ 64)]
          conv => lhs; rhs; rw [show (2 ^ 31 : Nat) = (2 ^ 1 - 1) <<< 31 by decide]
          rw [FloatProof.and_mask, Nat.shiftRight_eq_div_pow,
            show (2 ^ 31 + X.toNat) / 2 ^ 31 = 1 by omega]; decide
      refine ⟨0, by rw [hfl_eq]; exact floatBitsToRat?_zeroOf .float ng, ?_⟩
      rw [show (0 : Rat) - signedDyRat ng m.toNat e = -signedDyRat ng m.toNat e by grind, rat_abs_neg]
      have := Rat.mul_nonneg (Dy.unitRoundoff_nonneg .float) (Rat.abs_nonneg (x := signedDyRat ng m.toNat e))
      have htau : (Dy.ftzTau .bfloat).toRat = (Dy.appleRoundEta .float true).toRat := rfl
      rw [← htau]; grind
    · have hsubF : Float.isSub .float r = false := by
        cases hb : Float.isSub .float r
        · rfl
        · exact absurd hb hsub
      have hfl_eq : Float.flush .float r = r := by simp [Float.flush, hsubF]
      rw [hfl_eq]
      obtain ⟨impl', hrat, herr⟩ := roundE_exact_error_bound .float ng m e hm hnoOvf
      refine ⟨impl', hrat, ?_⟩
      have hsub := dy_subnormalEta_le_appleRoundEta .float true
      grind
  · have hftz32F : (ftz && fk == .float) = false := by
      cases hb : (ftz && fk == .float)
      · rfl
      · exact absurd hb hftz32
    have hfz : Float.fz32 fk ftz (Float.roundE fk ng m e false) =
        Float.roundE fk ng m e false := by
      simp [Float.fz32, hftz32F]
    rw [hfz]
    obtain ⟨impl', hrat, herr⟩ := roundE_exact_error_bound fk ng m e hm hnoOvf
    refine ⟨impl', hrat, ?_⟩
    have hsub := dy_subnormalEta_le_appleRoundEta fk ftz
    grind

/-! ## 5. End-to-end `DyEst.roundFmtChecked?` and `DyEst.fmaRoundFmtChecked?` bridges -/

/-- **Bridge theorem for `DyEst.fmaRoundFmtChecked?`**:
for any format `fk`, discharges `e'.Holds impl' exact` and proves no-overflow for any FMA rounding
step meeting `DyEst.AppleFmaRoundStep fk ftz` (including single-step `roundE`/`fz32` for
`.half`/`.float`/`.double` and two-step `viaF32` for `.bfloat`). -/
theorem fmaRoundFmtChecked?_hrnd_bridge {e e' : DyEst} {fk : FKind} {ftz : Bool}
    {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hchk : e.fmaRoundFmtChecked? fk ftz = some e')
    (hstep : DyEst.AppleFmaRoundStep fk ftz impl impl') :
    e'.Holds impl' exact ∧
    (fk = .bfloat → impl.abs < (Dy.rneOverflow .float).toRat) ∧
    (fk ≠ .bfloat → impl.abs < (Dy.rneOverflow fk).toRat) :=
  DyEst.fmaRoundFmtChecked?_sound he hchk hstep

/-- **Concrete Apple `.bfloat` `viaF32` FMA bridge**:
for a pre-rounding exact FMA result `signedDyRat ng m eExp` (`m < 2^63`), when
`e.fmaRoundFmtChecked? .bfloat ftz = some e'`, the first fp32 FTZ rounding step
`r32 := Float.fz32 .float true (Float.roundE .float ng m eExp false)` is finite with rational value
`impl32` strictly below `Dy.rneOverflow .bfloat`, and any subsequent bfloat FTZ rounding step
(such as `cvtR .float .bfloat roundBf r32`) produces `impl'` satisfying `e'.Holds impl' exact`. -/
theorem fmaRoundFmtChecked?_bfloat_viaF32_bridge {e e' : DyEst} {ftz : Bool}
    {ng : Bool} {m : UInt64} {eExp : Int} {exact : Rat}
    (hm : m.toNat < 2 ^ 63)
    (he : e.Holds (signedDyRat ng m.toNat eExp) exact)
    (hchk : e.fmaRoundFmtChecked? .bfloat ftz = some e') :
    ∃ impl32 : Rat,
      floatBitsToRat? .float (Float.fz32 .float true (Float.roundE .float ng m eExp false)) =
        some impl32 ∧
      impl32.abs < (Dy.rneOverflow .bfloat).toRat ∧
      ∀ impl' : Rat,
        (impl' - impl32).abs ≤
          (Dy.unitRoundoff .bfloat).toRat * impl32.abs + (Dy.ftzTau .bfloat).toRat →
        e'.Holds impl' exact := by
  unfold DyEst.fmaRoundFmtChecked? at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hlt32
    split at hchk
    · rename_i hltBf
      simp only [Option.some.injEq] at hchk
      subst hchk
      have himpl := DyEst.implMaxAbs_sound he
      have hlt32R := Dy.ltB_sound hlt32
      have hnoOvf32 : (signedDyRat ng m.toNat eExp).abs < (Dy.rneOverflow .float).toRat := by
        grind
      obtain ⟨impl32, hrat32, herr32⟩ :=
        roundE_fz32_exact_error_bound .float true ng m eExp hm hnoOvf32
      have he32 : (e.roundFmt .float true).Holds impl32 exact :=
        DyEst.round_sound he (Dy.unitRoundoff_nonneg .float) (Dy.roundEta_nonneg .float true) (by
          simpa [Dy.roundEta, Dy.appleRoundEta] using herr32)
      have himpl32 := DyEst.implMaxAbs_sound he32
      have hltBfR := Dy.ltB_sound hltBf
      have hnoOvfBf : impl32.abs < (Dy.rneOverflow .bfloat).toRat := by
        grind
      refine ⟨impl32, hrat32, hnoOvfBf, fun impl' hbf => ?_⟩
      exact DyEst.round_sound he32 (Dy.unitRoundoff_nonneg .bfloat)
        (Dy.roundEta_nonneg .bfloat true) (by simpa [Dy.roundEta] using hbf)
    · cases hchk
  · cases hchk

end AIRLean.Prove
