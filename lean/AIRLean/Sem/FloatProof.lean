import AIRLean.Sem.Float

/-!
# The executable float operations equal the specification

`Sem.Float` computes IEEE results with `UInt64` bit manipulation; `Sem.FloatSpec` is Lean core's
logical float model (`Init/Data/Float/Model`). This file proves them equal bit for bit:

* `roundG_toNat`: the executable rounding (`roundG`, behind `roundE`), on an exact value, is
  round-to-nearest-even with gradual underflow and overflow to infinity, as a number (`rneN`);
  `round_pack`: so is core's `round` followed by `pack`.
* `classify`: the executable field extraction (`isNaN`, `isInf`, `isZero`, `mant`, `expo`, `neg`)
  agrees with core's `unpack` on every bit pattern.
* `cvt_eq` (all formats to all formats), `ofInt_eq` (magnitudes below `2^63`), `half_bin`
  (binary16 add, sub, mul) and `mul_eq` (bfloat16 and binary32 mul) follow.

The rest of the core (sticky-bit rounding: `FloatProof2`; add, sub, fma: `FloatProofAdd`;
div, sqrt: `FloatProofDiv`; rem, `truncI`: `FloatProofRem`) and the Apple layer
(`FloatProofApple`, `FloatProofLayer`) are proved in the files that import this one. Only the
approximate functions (host libm) are not modelled bit for bit.
-/

namespace AIRLean.Sem.FloatProof
open Float.Model Float.Model.UnpackedFloat

theorem shr_succ (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = ExtendedMantissa.shiftRightOne (em >>> n) := rfl

theorem shr_zero (em : ExtendedMantissa) : em >>> (0 : Nat) = em := rfl

/-- Shifting right by `n + 1` bits: the quotient, the round bit (bit `n`), and the sticky bit
(any lower bit, or the incoming sticky bit). -/
theorem shr_eq (m n : Nat) (st : Bool) :
    (⟨m, false, st⟩ : ExtendedMantissa) >>> (n + 1) =
      ⟨m / 2 ^ (n + 1), m / 2 ^ n % 2 != 0, m % 2 ^ n != 0 || st⟩ := by
  induction n with
  | zero => simp [shr_succ, shr_zero, ExtendedMantissa.shiftRightOne, Nat.mod_one]
  | succ n ih =>
    rw [shr_succ, ih]
    simp only [ExtendedMantissa.shiftRightOne, ExtendedMantissa.mk.injEq, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ, true_and]
    rw [Nat.mod_pow_succ (k := n)]
    cases h1 : m / 2 ^ n % 2 != 0 <;> cases h2 : m % 2 ^ n != 0 <;> simp_all

/-- The sign bit of the packed format as a number. -/
def sgnN (f : Format) : Sign → Nat
  | .negative => 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit)
  | .positive => 0

theorem packComponents_toNat (f : Format) (s : Sign) (E M : Nat) (hE : E < 2 ^ f.exponentBits)
    (hM : M < 2 ^ f.mantissaBitsWithoutImplicit) :
    (packComponents f s (BitVec.ofNat _ E) (BitVec.ofNat _ M)).toNat =
      sgnN f s + E * 2 ^ f.mantissaBitsWithoutImplicit + M := by
  have hs : (s.toBitVec).toNat * 2 ^ f.exponentBits * 2 ^ f.mantissaBitsWithoutImplicit =
      sgnN f s := by
    cases s <;> simp [Sign.toBitVec, sgnN, Nat.pow_add]
  simp only [packComponents, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hE,
    Nat.mod_eq_of_lt hM]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hE, ← Nat.shiftLeft_add_eq_or_of_lt hM]
  simp only [Nat.shiftLeft_eq, Nat.add_mul]
  omega

section format
variable (f : Format)

/-- The packed `+inf` without its sign: the exponent field all ones. -/
abbrev infN : Nat := (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit

theorem two_le_pow_eb : 4 ≤ 2 ^ f.exponentBits := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  simpa using this

theorem minExp_bias : f.minExponent + f.exponentBias + f.mantissaBitsWithoutImplicit = 1 := by
  have h1 : 1 ≤ 2 ^ (f.exponentBits - 1) := Nat.one_le_two_pow
  have h2 : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by
    simp [Int.natCast_pow]
  simp only [Format.minExponent, Format.exponentBias, Format.mantissaBits]
  omega

theorem packedInfinity_toNat (s : Sign) : (packedInfinity f s).toNat = sgnN f s + infN f := by
  have h4 := two_le_pow_eb f
  have : (-1#f.exponentBits) = BitVec.ofNat _ (2 ^ f.exponentBits - 1) := by
    rw [BitVec.neg_one_eq_allOnes]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 2 ^ f.exponentBits - 1 < 2 ^ f.exponentBits by omega)]
  rw [packedInfinity, this,
    show (0 : BitVec f.mantissaBitsWithoutImplicit) = BitVec.ofNat _ 0 from rfl,
    packComponents_toNat _ _ _ _ (by omega) (Nat.two_pow_pos _)]
  simp [infN]

theorem packedZero_toNat (s : Sign) : (packedZero f s).toNat = sgnN f s := by
  rw [packedZero, show (0 : BitVec f.exponentBits) = BitVec.ofNat _ 0 from rfl,
    show (0 : BitVec f.mantissaBitsWithoutImplicit) = BitVec.ofNat _ 0 from rfl,
    packComponents_toNat _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
  simp

/-- The bits of a finite value in canonical form (normal, or subnormal at the least exponent). -/
theorem pack_finite (s : Sign) (m : Nat) (q : Int) (h : 0 < m) (hq : f.minExponent ≤ q)
    (hc : (2 ^ f.mantissaBitsWithoutImplicit ≤ m ∧ m < 2 ^ (f.mantissaBitsWithoutImplicit + 1)) ∨
      (q = f.minExponent ∧ m < 2 ^ f.mantissaBitsWithoutImplicit)) :
    (UnpackedFloat.pack f (.finite s m q h)).toNat =
      if infN f ≤ (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + m
      then sgnN f s + infN f
      else sgnN f s + ((q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + m) := by
  have hb := minExp_bias f
  have h4 := two_le_pow_eb f
  have hB := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  generalize hX : (q - f.minExponent).toNat = X
  have hX' : q + ↑f.exponentBias + ↑f.mantissaBitsWithoutImplicit = X + 1 := by omega
  simp only [UnpackedFloat.pack, hX']
  rcases hc with ⟨hlo, hhi⟩ | ⟨hqe, hhi⟩
  · have hlog : m.log2 + 1 = f.mantissaBits := by
      rw [hP, Nat.add_right_cancel_iff, Nat.log2_eq_iff (by omega)]; exact ⟨hlo, hhi⟩
    simp only [hlog, ite_true]
    have hpow : 2 ^ (f.mantissaBitsWithoutImplicit + 1) = 2 * 2 ^ f.mantissaBitsWithoutImplicit :=
      by rw [Nat.pow_succ]; omega
    by_cases ho : 2 ^ f.exponentBits ≤ (X + 1 : Int).toNat + 1
    · rw [ite_eq_left ho, packedInfinity_toNat, ite_eq_left]
      have : 2 ^ f.exponentBits - 1 ≤ X + 1 := by omega
      calc infN f ≤ (X + 1) * 2 ^ f.mantissaBitsWithoutImplicit := Nat.mul_le_mul_right _ this
        _ ≤ _ := by rw [Nat.add_mul]; omega
    · rw [ite_eq_right ho, ite_eq_right]
      · have hm : BitVec.ofNat f.mantissaBitsWithoutImplicit m =
            BitVec.ofNat _ (m - 2 ^ f.mantissaBitsWithoutImplicit) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_sub_mod hlo]
        rw [hm, packComponents_toNat _ _ _ _ (by omega) (by omega)]
        simp only [show (↑X + 1 : Int).toNat = X + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      · intro hc
        have : X + 2 ≤ 2 ^ f.exponentBits - 1 := by omega
        have := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) this
        simp only [infN, Nat.add_mul] at hc this
        omega
  · have hX0 : X = 0 := by omega
    subst hX0
    have hlog : ¬ m.log2 + 1 = f.mantissaBits := by
      rw [hP]; intro h'
      have := (Nat.log2_lt (by omega)).2 hhi
      omega
    have ho : ¬ 2 ^ f.exponentBits ≤ ((0 : Nat) + 1 : Int).toNat + 1 := by simp; omega
    rw [ite_eq_right ho, ite_eq_right hlog, ite_eq_right]
    · rw [show (0#f.exponentBits) = BitVec.ofNat _ 0 from rfl,
        packComponents_toNat _ _ _ _ (Nat.two_pow_pos _) hhi]
      simp
    · simp only [infN, Nat.zero_mul, Nat.zero_add]
      intro hc
      have : 2 ^ f.mantissaBitsWithoutImplicit ≤
          (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

end format

theorem log2_shiftLeft {m : Nat} (h : 0 < m) (k : Nat) : (m <<< k).log2 = m.log2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : m <<< k ≠ 0 := by rw [Nat.shiftLeft_eq]; exact Nat.mul_ne_zero (by omega) (by simp)
    rw [Nat.shiftLeft_succ, Nat.log2_two_mul this, ih]; omega

theorem roundedMantissa_eq (q : Nat) (rb st : Bool) :
    (ExtendedMantissa.roundedMantissa ⟨q, rb, st⟩) =
      if rb = true ∧ (st = true ∨ q % 2 = 1) then q + 1 else q := by
  cases rb <;> cases st <;>
    simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]

/-- The round and sticky bits in terms of the dropped part `m % 2^(n+1)` against half a unit. -/
theorem round_bits_iff (m n : Nat) (odd : Prop) :
    ((m / 2 ^ n % 2 != 0) = true ∧ ((m % 2 ^ n != 0) = true ∨ odd)) ↔
      (m % 2 ^ (n + 1) > 2 ^ n ∨ (m % 2 ^ (n + 1) = 2 ^ n ∧ odd)) := by
  rw [Nat.mod_pow_succ]
  have h1 := Nat.mod_lt m (Nat.two_pow_pos n)
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h
  · simp only [h]; constructor
    · intro ⟨h2, _⟩; simp at h2
    · intro h3; exfalso; rcases h3 with h3 | ⟨h3, _⟩ <;> omega
  · simp only [h, Nat.mul_one]; constructor
    · intro ⟨_, h2⟩
      rcases h2 with h2 | h2
      · left; simp at h2; omega
      · by_cases h4 : m % 2 ^ n = 0
        · right; exact ⟨by omega, h2⟩
        · left; omega
    · intro h3; refine ⟨by simp, ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · left; simp; omega
      · right; exact h4

/-- Round-to-nearest-even of `m * 2^e` into format `f`, packed, as a number: the common reference
of the specification (`round`, `pack`) and of `Float.roundE`. -/
def rneN (f : Format) (s : Sign) (m : Nat) (e : Int) : Nat :=
  let q := max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent
  let r := if q ≤ e then m * 2 ^ (e - q).toNat else
    let n := (q - e).toNat
    if m % 2 ^ n > 2 ^ (n - 1) ∨ (m % 2 ^ n = 2 ^ (n - 1) ∧ m / 2 ^ n % 2 = 1) then m / 2 ^ n + 1
    else m / 2 ^ n
  if r = 0 then sgnN f s else
  let bits := (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r
  if infN f ≤ bits then sgnN f s + infN f else sgnN f s + bits

/-- The exponent of the last kept bit when `m * 2^e` is rounded to `f` (core's target exponent). -/
def qN (f : Format) (m : Nat) (e : Int) : Int :=
  max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent

/-- The significand of `m * 2^e` rounded to nearest even at exponent `q`. -/
def sigN (m : Nat) (e q : Int) : Nat :=
  if q ≤ e then m * 2 ^ (e - q).toNat else
    let n := (q - e).toNat
    if m % 2 ^ n > 2 ^ (n - 1) ∨ (m % 2 ^ n = 2 ^ (n - 1) ∧ m / 2 ^ n % 2 = 1) then m / 2 ^ n + 1
    else m / 2 ^ n

/-- The packed bits of a rounded significand `r` at exponent `q`. -/
def finN (f : Format) (s : Sign) (q : Int) (r : Nat) : Nat :=
  if r = 0 then sgnN f s else
  let bits := (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r
  if infN f ≤ bits then sgnN f s + infN f else sgnN f s + bits

theorem rneN_fin (f : Format) (s : Sign) (m : Nat) (e : Int) :
    rneN f s m e = finN f s (qN f m e) (sigN m e (qN f m e)) := rfl

/-- `roundWithAccuracy` of an exact value that already has the target exponent. -/
theorem rwa_exact_at_target (f : Format) (s : Sign) (M : Nat) (q : Int) (hM : 0 < M)
    (ht : max ((M.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent = q) :
    roundWithAccuracy f s M q .exact = .finite s M q hM := by
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, Format.targetExponent,
    totalExponent, ht, Int.sub_self, Int.toNat_zero, shr_zero,
    ExtendedMantissa.ofMantissaAndAccuracy,
    roundedMantissa_eq, Bool.false_eq_true, false_and, ite_false, Int.add_zero, Int.cast_ofNat_Int]
  simp [Nat.ne_of_gt hM]

/-- A significand `M` at exponent `q`, where `q` is the target exponent of `M * 2^q`, is in
canonical form: normal, or subnormal at the least exponent. -/
theorem canonical_of_log2 (f : Format) (M : Nat) (q : Int) (hM : 0 < M)
    (ht : max ((M.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent = q) :
    (2 ^ f.mantissaBitsWithoutImplicit ≤ M ∧ M < 2 ^ (f.mantissaBitsWithoutImplicit + 1)) ∨
      (q = f.minExponent ∧ M < 2 ^ f.mantissaBitsWithoutImplicit) := by
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hlo := Nat.log2_self_le (Nat.ne_of_gt hM)
  have hhi := @Nat.lt_log2_self M
  by_cases hL : M.log2 = f.mantissaBitsWithoutImplicit
  · left; rw [hL] at hlo hhi; exact ⟨hlo, hhi⟩
  · right
    have hlt : M.log2 + 1 ≤ f.mantissaBitsWithoutImplicit := by omega
    exact ⟨by omega, Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hlt)⟩

/-- The second step of `roundWithAccuracy`: a rounded significand `r ≤ 2^p` at exponent `q`
(normal unless `q` is the least exponent) is packed as `rneN` says; `r = 2^p` carries into the
exponent. -/
theorem second_phase (f : Format) (s : Sign) (r : Nat) (q : Int) (hq : f.minExponent ≤ q)
    (hr1 : r ≤ 2 ^ f.mantissaBits)
    (hr2 : q ≠ f.minExponent → 2 ^ f.mantissaBitsWithoutImplicit ≤ r) :
    (UnpackedFloat.pack f
        (if h : ((⟨r, false, false⟩ : ExtendedMantissa) >>>
            (max ((r.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat).mantissa = 0
          then .zero s
          else .finite s ((⟨r, false, false⟩ : ExtendedMantissa) >>>
            (max ((r.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat).mantissa
            (q + ((max ((r.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat : Int))
            (Nat.pos_of_ne_zero h))).toNat =
      if r = 0 then sgnN f s
      else if infN f ≤ (q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r
        then sgnN f s + infN f
        else sgnN f s + ((q - f.minExponent).toNat * 2 ^ f.mantissaBitsWithoutImplicit + r) := by
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hB := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have hPB : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [hP, Nat.pow_succ]; omega
  by_cases h0 : r = 0
  · subst h0
    have : (max (((0 : Nat).log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat = 0 := by
      simp [Nat.log2_zero]; omega
    simp only [this, shr_zero, ite_eq_left, dite_true]
    exact packedZero_toNat f s
  · have hlo := Nat.log2_self_le h0
    have hhi := @Nat.lt_log2_self r
    rw [ite_eq_right h0]
    by_cases hc : r = 2 ^ f.mantissaBits
    · have hl : r.log2 = f.mantissaBits := by rw [hc, Nat.log2_two_pow]
      have : (max ((r.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat = 0 + 1 := by
        rw [hl]; omega
      have hd : r / 2 ^ (0 + 1) = 2 ^ f.mantissaBitsWithoutImplicit := by
        rw [hc, hPB]; simp
      simp only [this, shr_eq, hd, Nat.ne_of_gt hB, dite_false]
      rw [pack_finite _ _ _ _ _ (by omega) (Or.inl ⟨Nat.le_refl _, by rw [Nat.pow_succ]; omega⟩)]
      have hX : (q + ((0 + 1 : Nat) : Int) - f.minExponent).toNat =
          (q - f.minExponent).toNat + 1 := by
        omega
      rw [hX, Nat.add_mul, Nat.one_mul, Nat.add_assoc, show 2 ^ f.mantissaBitsWithoutImplicit +
        2 ^ f.mantissaBitsWithoutImplicit = r by omega]
    · have hlt : r < 2 ^ f.mantissaBits := by omega
      have hl : r.log2 < f.mantissaBits := (Nat.log2_lt h0).2 hlt
      have : (max ((r.log2 : Int) + 1 + q - f.mantissaBits) f.minExponent - q).toNat = 0 := by omega
      simp only [this, shr_zero, h0, dite_false, Int.natCast_zero, Int.add_zero]
      rw [pack_finite _ _ _ _ _ hq]
      by_cases hqe : q = f.minExponent
      · by_cases hrb : 2 ^ f.mantissaBitsWithoutImplicit ≤ r
        · exact Or.inl ⟨hrb, by rw [← hP]; exact hlt⟩
        · exact Or.inr ⟨hqe, by omega⟩
      · exact Or.inl ⟨hr2 hqe, by rw [← hP]; exact hlt⟩

theorem round_pack (f : Format) (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    (UnpackedFloat.pack f (round f s m e)).toNat = rneN f s m e := by
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hlo := Nat.log2_self_le (Nat.ne_of_gt h)
  have hhi := @Nat.lt_log2_self m
  simp only [round, decreaseExponent, Format.targetExponent, totalExponent, rneN]
  generalize hq : max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent = q
  by_cases hqe : q ≤ e
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (e - q).toNat = k := ⟨_, rfl⟩
    have hek : e - (k : Int) = q := by omega
    have hM : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos h (Nat.two_pow_pos _)
    have hl := log2_shiftLeft h k
    rw [hk, hek, ite_eq_left hqe, rwa_exact_at_target f s _ _ hM (by rw [hl]; omega),
      pack_finite _ _ _ _ _ (by omega) (canonical_of_log2 f _ _ hM (by rw [hl]; omega))]
    rw [Nat.shiftLeft_eq, ite_eq_right (Nat.ne_of_gt (Nat.mul_pos h (Nat.two_pow_pos _)))]
  · obtain ⟨n, hn⟩ : ∃ n : Nat, (q - e).toNat = n + 1 := ⟨(q - e).toNat - 1, by omega⟩
    rw [show (e - q).toNat = 0 by omega, ite_eq_right hqe, hn, Nat.add_sub_cancel]
    simp only [Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero, roundWithAccuracy,
      shiftToTargetExponent, shiftToExponent, Format.targetExponent, totalExponent, hq, hn,
      ExtendedMantissa.ofMantissaAndAccuracy, shr_eq, Bool.or_false, roundedMantissa_eq,
      round_bits_iff]
    have hqn : e + ((n + 1 : Nat) : Int) = q := by omega
    simp only [hqn]
    -- the rounded significand and its bounds
    have hm : m < 2 ^ (n + 1 + f.mantissaBits) := Nat.lt_of_lt_of_le hhi
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hq0 : m / 2 ^ (n + 1) < 2 ^ f.mantissaBits := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm f.mantissaBits]
      exact hm
    refine second_phase f s _ q (by omega) (by split <;> omega) (fun hne => ?_)
    have : (m.log2 : Int) = n + 1 + f.mantissaBitsWithoutImplicit := by omega
    have h3 : 2 ^ (n + 1) * 2 ^ f.mantissaBitsWithoutImplicit ≤ m := by
      rw [← Nat.pow_add]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo
    have h4 : 2 ^ f.mantissaBitsWithoutImplicit ≤ m / 2 ^ (n + 1) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rw [Nat.mul_comm]; exact h3)
    split <;> omega
/-! ## The executable rounding -/

open AIRLean.Sem.Float (roundG roundSig)

theorem log2_toNat (m : UInt64) : m.log2.toNat = m.toNat.log2 := rfl

/-- The significand `roundSig` computes when it keeps every bit (`q ≤ e`). -/
theorem roundSig_le (m : UInt64) (e q : Int) (p : Nat) (st : Bool) (hm : m.toNat < 2 ^ 63)
    (hp : p ≤ 64) (hq : (m.toNat.log2 : Int) + 1 + e - p ≤ q) (hqe : q ≤ e) :
    (roundSig m e q st).toNat = m.toNat * 2 ^ (e - q).toNat := by
  simp only [roundSig, ite_eq_left hqe]
  generalize hk : (e - q).toNat = k
  have hk64 : k < 64 := by omega
  by_cases h0 : m.toNat = 0
  · simp [UInt64.toNat_shiftLeft, h0]
  have hlt : m.toNat * 2 ^ k < 2 ^ 64 := by
    have h1 := @Nat.lt_log2_self m.toNat
    have h2 : m.toNat.log2 + 1 + k ≤ 64 := by omega
    calc m.toNat * 2 ^ k < 2 ^ (m.toNat.log2 + 1) * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (m.toNat.log2 + 1 + k) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h2
  simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hlt]

/-- The significand `roundSig` computes when it drops bits (`e < q`); with `st` the value is
strictly between `m` and `m + 1` units, so a tie rounds up. -/
theorem roundSig_shr (m : UInt64) (e q : Int) (st : Bool) (hm : m.toNat < 2 ^ 63) (hqe : e < q) :
    (roundSig m e q st).toNat =
      (let n := (q - e).toNat
       if m.toNat % 2 ^ n > 2 ^ (n - 1) ∨
          (m.toNat % 2 ^ n = 2 ^ (n - 1) ∧ (st = true ∨ m.toNat / 2 ^ n % 2 = 1))
       then m.toNat / 2 ^ n + 1 else m.toNat / 2 ^ n) := by
  simp only [roundSig, ite_eq_right (show ¬ q ≤ e by omega)]
  generalize hn : (q - e).toNat = n
  have hn1 : 1 ≤ n := by omega
  by_cases h64 : n ≥ 64
  · have h1 : m.toNat < 2 ^ n := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 ^ 63 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [ite_eq_left h64, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1]
    simp; omega
  · simp only [ite_eq_right h64]
    have hn64 : n < 2 ^ 64 := by omega
    have hpow : ∀ j, j < 64 → ((1 : UInt64) <<< (j : Nat).toUInt64).toNat = 2 ^ j := by
      intro j hj
      simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq,
        UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]
    have hp1 : (1 : UInt64) ≤ (1 : UInt64) <<< n.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, hpow n (by omega)]; exact Nat.one_le_two_pow
    have hN : (1 : UInt64) ≤ n.toUInt64 := by
      rw [UInt64.le_iff_toNat_le]; simp [Nat.mod_eq_of_lt hn64]; omega
    have hsub : n.toUInt64 - 1 = (n - 1 : Nat).toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le _ _ hN]
      simp [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
    have hrest : (m &&& ((1 : UInt64) <<< n.toUInt64 - 1)).toNat = m.toNat % 2 ^ n := by
      rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hp1, hpow n (by omega)]
      simp
    have hr0 : (m >>> n.toUInt64).toNat = m.toNat / 2 ^ n := by
      simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (show n < 64 by omega)]
    have hodd : ((m >>> n.toUInt64) &&& 1 == 1) = decide (m.toNat / 2 ^ n % 2 = 1) := by
      have : ((m >>> n.toUInt64) &&& 1).toNat = m.toNat / 2 ^ n % 2 := by
        rw [UInt64.toNat_and, hr0, UInt64.toNat_one, Nat.and_one_is_mod]
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, this, decide_eq_true_iff]; rfl
    have hq0 : m.toNat / 2 ^ n + 1 < 2 ^ 64 := by
      have := Nat.div_le_self m.toNat (2 ^ n); omega
    simp only [hsub, hodd]
    rw [apply_ite UInt64.toNat]
    simp only [UInt64.toNat_add, hr0, UInt64.toNat_one, Nat.mod_eq_of_lt hq0, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      ← UInt64.toNat_inj, hrest, hpow (n - 1) (by omega)]

/-- Without sticky bit, `roundSig` is `sigN`. -/
theorem roundG_sig (m : UInt64) (e q : Int) (p : Nat) (hm : m.toNat < 2 ^ 63) (hp : p ≤ 64)
    (hq : (m.toNat.log2 : Int) + 1 + e - p ≤ q) :
    (roundSig m e q false).toNat = sigN m.toNat e q := by
  by_cases hqe : q ≤ e
  · rw [roundSig_le m e q p false hm hp hq hqe, sigN, ite_eq_left hqe]
  · rw [roundSig_shr m e q false hm (by omega), sigN, ite_eq_right hqe]
    simp

/-- The rounded significand is at most `2^p`. -/
theorem sig_le (m : Nat) (e q : Int) (p : Nat) (hq : (m.log2 : Int) + 1 + e - p ≤ q) :
    sigN m e q ≤ 2 ^ p := by
  have hhi := @Nat.lt_log2_self m
  unfold sigN
  split
  · calc m * 2 ^ (e - q).toNat ≤ 2 ^ (m.log2 + 1) * 2 ^ (e - q).toNat :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hhi)
      _ = 2 ^ (m.log2 + 1 + (e - q).toNat) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : m / 2 ^ (q - e).toNat < 2 ^ p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    simp only
    split <;> omega

/-- `roundG` on `m * 2^e` (with or without sticky bit) is `rneN` of a value `M * 2^E` that has
the same target exponent and the same rounded significand. -/
theorem roundG_toNat' (f : Format) (ng : Bool) (m : UInt64) (e : Int) (st : Bool) (M : Nat)
    (E : Int) (hm : m.toNat < 2 ^ 63) (hp : f.mantissaBits ≤ 53) (heb : f.exponentBits ≤ 11)
    (hz : m.toNat = 0 → M = 0) (hq : 0 < m.toNat → qN f M E = qN f m.toNat e)
    (hs : 0 < m.toNat → (roundSig m e (qN f m.toNat e) st).toNat = sigN M E (qN f m.toNat e)) :
    (roundG f.mantissaBits f.minExponent (infN f).toUInt64 (sgnN f .negative).toUInt64 ng m e
      st).toNat = rneN f (if ng then .negative else .positive) M E := by
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hB : 2 ^ f.mantissaBitsWithoutImplicit ≤ 2 ^ 52 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hE : 2 ^ f.exponentBits ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) heb
  have hS : sgnN f .negative ≤ 2 ^ 63 := by
    simp only [sgnN]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hI : infN f < 2 ^ 63 := by
    simp only [infN]
    calc (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit < 2 ^ 11 * 2 ^ 52 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) hB (Nat.two_pow_pos _)
      _ = 2 ^ 63 := by decide
  generalize hs' : (if ng then Sign.negative else Sign.positive) = s
  have hsg : (if ng then (sgnN f .negative).toUInt64 else (0 : UInt64)).toNat = sgnN f s := by
    subst hs'; cases ng <;> simp only [sgnN] at hS ⊢ <;>
      simp [Nat.mod_eq_of_lt (show _ < 2 ^ 64 from Nat.lt_of_le_of_lt hS (by decide))]
  have hsgle : sgnN f s ≤ 2 ^ 63 := by subst hs'; cases ng <;> simp [sgnN] at hS ⊢ <;> omega
  have hmz : (m == 0) = decide (m.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]; rfl
  rw [rneN_fin]
  simp only [roundG, log2_toNat]
  generalize (if ng = true then (sgnN f Sign.negative).toUInt64 else 0) = G at hsg ⊢
  by_cases h0 : m.toNat = 0
  · have hM := hz h0
    subst hM
    have : sigN 0 E (qN f 0 E) = 0 := by unfold sigN; split <;> simp
    simp [hmz, h0, this, finN, hsg]
  have hqq := hq (by omega)
  have hss := hs (by omega)
  rw [hqq]
  obtain ⟨q, hq'⟩ : ∃ q, qN f m.toNat e = q := ⟨_, rfl⟩
  rw [hq'] at hss hqq ⊢
  have hqd : max ((m.toNat.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent = q := hq'
  simp only [hmz, h0, decide_false, Bool.false_eq_true, ite_false, hqd]
  have hRle : sigN M E q ≤ 2 ^ f.mantissaBits := by
    apply sig_le; rw [← hqq, qN]; omega
  rw [← hss] at hRle ⊢
  generalize roundSig m e q st = R at hRle ⊢
  have hqm : f.minExponent ≤ q := by rw [← hq', qN]; omega
  have hRz : (R == 0) = decide (R.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]; rfl
  have hInf : (infN f).toUInt64.toNat = infN f := by
    simp [Nat.mod_eq_of_lt (show infN f < 2 ^ 64 by omega)]
  have hadd : ∀ x : UInt64, x.toNat ≤ infN f → (G + x).toNat = sgnN f s + x.toNat := by
    intro x hx; rw [UInt64.toNat_add, hsg, Nat.mod_eq_of_lt (by omega)]
  simp only [finN, hRz]
  by_cases hr0 : R.toNat = 0
  · simp [hr0, hsg]
  simp only [hr0, decide_false, Bool.false_eq_true, ite_false]
  generalize hX : (q - f.minExponent).toNat = X
  have hInfLe : infN f ≤ 2048 * 2 ^ f.mantissaBitsWithoutImplicit := by
    simp only [infN]; exact Nat.mul_le_mul_right _ (by omega)
  by_cases hX2 : X ≥ 2048
  · rw [ite_eq_left hX2, hadd _ (by rw [hInf]; exact Nat.le_refl _), hInf, ite_eq_left]
    exact Nat.le_trans hInfLe (Nat.le_trans (Nat.mul_le_mul_right _ hX2) (Nat.le_add_right _ _))
  · rw [ite_eq_right hX2]
    have hXlt : X * 2 ^ f.mantissaBitsWithoutImplicit + R.toNat < 2 ^ 64 := by
      have h1 : X * 2 ^ f.mantissaBitsWithoutImplicit ≤ 2047 * 2 ^ 52 :=
        Nat.mul_le_mul (by omega) hB
      have h2 : 2 ^ f.mantissaBits ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hp
      omega
    have hbits : (X.toUInt64 <<< (f.mantissaBits - 1).toUInt64 + R).toNat =
        X * 2 ^ f.mantissaBitsWithoutImplicit + R.toNat := by
      have hsh : (X.toUInt64 <<< (f.mantissaBits - 1).toUInt64).toNat =
          X * 2 ^ f.mantissaBitsWithoutImplicit := by
        simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (show X < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show f.mantissaBits - 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show f.mantissaBits - 1 < 64 by omega),
          show f.mantissaBits - 1 = f.mantissaBitsWithoutImplicit by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt hXlt]
    have hge : (X.toUInt64 <<< (f.mantissaBits - 1).toUInt64 + R ≥ (infN f).toUInt64) ↔
        infN f ≤ X * 2 ^ f.mantissaBitsWithoutImplicit + R.toNat := by
      rw [GE.ge, UInt64.le_iff_toNat_le, hbits, hInf]
    by_cases hc : infN f ≤ X * 2 ^ f.mantissaBitsWithoutImplicit + R.toNat
    · rw [ite_eq_left (hge.2 hc), ite_eq_left hc,
        hadd _ (by rw [hInf]; exact Nat.le_refl _), hInf]
    · rw [ite_eq_right (fun h => hc (hge.1 h)), ite_eq_right hc, hadd _ (by rw [hbits]; omega),
        hbits]

/-- `roundG`, without sticky input, is `rneN`: the executable rounding of every format with at
most 53 significand bits and 11 exponent bits is round-to-nearest-even. -/
theorem roundG_toNat (f : Format) (ng : Bool) (m : UInt64) (e : Int) (hm : m.toNat < 2 ^ 63)
    (hp : f.mantissaBits ≤ 53) (heb : f.exponentBits ≤ 11) :
    (roundG f.mantissaBits f.minExponent (infN f).toUInt64 (sgnN f .negative).toUInt64 ng m e
      false).toNat = rneN f (if ng then .negative else .positive) m.toNat e :=
  roundG_toNat' f ng m e false m.toNat e hm hp heb id (fun _ => rfl)
    (fun _ => roundG_sig m e _ f.mantissaBits hm (by omega) (by unfold qN; omega))

/-! ## Decoding bit patterns -/

open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)

theorem and_mask (x a s : Nat) : x &&& ((2 ^ a - 1) <<< s) = (x >>> s % 2 ^ a) <<< s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ i
  · have : s + (i - s) = i := by omega
    by_cases h2 : i - s < a <;> simp [h1, h2, this]
  · simp [h1]

theorem uand_mask (b c : UInt64) (a s : Nat) (hc : c.toNat = (2 ^ a - 1) <<< s) :
    (b &&& c).toNat = (b.toNat >>> s % 2 ^ a) <<< s := by
  rw [UInt64.toNat_and, hc, and_mask]

/-- The constants of an executable format agree with its `Format`. -/
structure Fits (k : FKind) : Prop where
  prec : prec k = (fmt k).mantissaBits
  emin : emin k = (fmt k).minExponent
  frac : (fracMask k).toNat = (2 ^ (fmt k).mantissaBitsWithoutImplicit - 1) <<< 0
  inf : (infBits k).toNat = (2 ^ (fmt k).exponentBits - 1) <<< (fmt k).mantissaBitsWithoutImplicit
  abs : (absMask k).toNat =
    (2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) - 1) <<< 0
  sign : (signBit k).toNat =
    (2 ^ 1 - 1) <<< ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits)
  qnan : (qnan k).toNat = (Float.Model.UnpackedFloat.packedNaN (fmt k)).toNat
  bits : k.bits = (fmt k).numBits
  small : (fmt k).mantissaBits ≤ 53 ∧ (fmt k).exponentBits ≤ 11
  infN : infBits k = (infN (fmt k)).toUInt64
  sgnN : signBit k = (sgnN (fmt k) .negative).toUInt64

theorem fits_half : Fits .half := by constructor <;> decide
theorem fits_bfloat : Fits .bfloat := by constructor <;> decide
theorem fits_float : Fits .float := by constructor <;> decide
theorem fits_double : Fits .double := by constructor <;> decide

theorem roundE_eq {k : FKind} (hk : Fits k) :
    roundE k = roundG (fmt k).mantissaBits (fmt k).minExponent (infN (fmt k)).toUInt64
      (sgnN (fmt k) .negative).toUInt64 := by
  unfold roundE; rw [hk.prec, hk.emin, hk.infN, hk.sgnN]

section decode
variable (f : Format) (x : Nat)

/-- The fields of a bit pattern. -/
abbrev fM : Nat := x % 2 ^ f.mantissaBitsWithoutImplicit
abbrev fE : Nat := x >>> f.mantissaBitsWithoutImplicit % 2 ^ f.exponentBits
abbrev fS : Sign := if x >>> (f.mantissaBitsWithoutImplicit + f.exponentBits) % 2 ^ 1 = 1
  then .negative else .positive

/-- The value of a bit pattern, from its fields. -/
def decode : UnpackedFloat :=
  if fE f x = 2 ^ f.exponentBits - 1 then (if fM f x = 0 then .infinity (fS f x) else .notANumber)
  else if hE : fE f x = 0 then
    (if hM : fM f x = 0 then .zero (fS f x) else .finite (fS f x) (fM f x) f.minExponent
      (Nat.pos_of_ne_zero hM))
  else .finite (fS f x) (2 ^ f.mantissaBitsWithoutImplicit + fM f x) (fE f x - 1 + f.minExponent)
      (by have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega)

theorem unpack_decode (hx : x < 2 ^ f.numBits) :
    UnpackedFloat.unpack f (BitVec.ofNat _ x) = decode f x := by
  have hb := minExp_bias f
  have h4 := two_le_pow_eb f
  have hE : fE f x < 2 ^ f.exponentBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hM : fM f x < 2 ^ f.mantissaBitsWithoutImplicit := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hX : x % 2 ^ f.numBits = x := Nat.mod_eq_of_lt hx
  have eqE : ∀ v : BitVec f.exponentBits, v = BitVec.ofNat _ v.toNat := fun v => by simp
  have hneg : (-1#f.exponentBits).toNat = 2 ^ f.exponentBits - 1 := by
    rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
  simp only [UnpackedFloat.unpack, unpackMantissa, unpackExponent, unpackSign, decode]
  have e1 : ∀ (v : BitVec f.exponentBits) (n : Nat), v.toNat = n → (v = BitVec.ofNat _ n ↔ True) :=
    fun v n h => by simp [← h]
  have tE : (BitVec.extractLsb' f.mantissaBitsWithoutImplicit f.exponentBits
      (BitVec.ofNat f.numBits x)).toNat = fE f x := by
    simp [BitVec.extractLsb'_toNat, hX, fE]
  have tM : (BitVec.extractLsb' 0 f.mantissaBitsWithoutImplicit (BitVec.ofNat f.numBits x)).toNat =
      fM f x := by
    simp [BitVec.extractLsb'_toNat, hX]
  have tS : (Sign.ofBitVec (BitVec.extractLsb' (f.mantissaBitsWithoutImplicit + f.exponentBits) 1
      (BitVec.ofNat f.numBits x))) = fS f x := by
    simp only [Sign.ofBitVec, fS]
    have : (BitVec.extractLsb' (f.mantissaBitsWithoutImplicit + f.exponentBits) 1
        (BitVec.ofNat f.numBits x)).toNat =
          x >>> (f.mantissaBitsWithoutImplicit + f.exponentBits) % 2 ^ 1 := by
      simp [BitVec.extractLsb'_toNat, hX]
    have h2 := Nat.mod_lt (x >>> (f.mantissaBitsWithoutImplicit + f.exponentBits))
      (show 0 < 2 ^ 1 by decide)
    by_cases h : x >>> (f.mantissaBitsWithoutImplicit + f.exponentBits) % 2 ^ 1 = 1
    · rw [ite_eq_left h, ite_eq_right]; intro h'; rw [h', h] at this; simp at this
    · rw [ite_eq_right h, ite_eq_left]; apply BitVec.eq_of_toNat_eq; rw [this]
      simp at h h2 ⊢; omega
  rw [tS]
  have iE : ∀ n, (BitVec.extractLsb' f.mantissaBitsWithoutImplicit f.exponentBits
      (BitVec.ofNat f.numBits x) = BitVec.ofNat _ n) ↔ fE f x = n % 2 ^ f.exponentBits := by
    intro n; rw [← BitVec.toNat_inj, tE]; simp
  have iM : (BitVec.extractLsb' 0 f.mantissaBitsWithoutImplicit (BitVec.ofNat f.numBits x) = 0#_) ↔
      fM f x = 0 := by
    rw [← BitVec.toNat_inj, tM]; simp
  rw [show (-1#f.exponentBits) = BitVec.ofNat _ (2 ^ f.exponentBits - 1) by
      apply BitVec.eq_of_toNat_eq; rw [hneg]; simp,
    show (0#f.exponentBits) = BitVec.ofNat _ 0 from rfl]
  simp only [iE, iM, Nat.zero_mod,
    Nat.mod_eq_of_lt (show 2 ^ f.exponentBits - 1 < 2 ^ f.exponentBits by omega)]
  by_cases h1 : fE f x = 2 ^ f.exponentBits - 1
  · simp only [h1, ite_true]
  simp only [h1, ite_false]
  by_cases h2 : fE f x = 0
  · rw [dite_eq_left h2, ite_eq_left h2]
    by_cases hm : fM f x = 0
    · have := iM.2 hm
      simp only [this, hm, dite_true]
    · have := mt iM.1 hm
      simp only [this, hm, dite_false, tM, tE, h2]
      congr 1; omega
  · rw [dite_eq_right h2, ite_eq_right h2]
    congr 1
    · rw [BitVec.toNat_append, tM, ← Nat.shiftLeft_add_eq_or_of_lt hM]
      simp [Nat.shiftLeft_eq]
    · rw [tE]; omega

end decode

/-- A finite value in canonical form: normal, or subnormal at the least exponent. -/
def Canon (f : Format) (m : Nat) (e : Int) : Prop :=
  f.minExponent ≤ e ∧ ((2 ^ f.mantissaBitsWithoutImplicit ≤ m ∧
    m < 2 ^ (f.mantissaBitsWithoutImplicit + 1)) ∨
      (e = f.minExponent ∧ m < 2 ^ f.mantissaBitsWithoutImplicit))

section classify
variable {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

omit hb in
theorem fields :
    (b &&& fracMask k).toNat = fM (fmt k) b.toNat ∧
    (b &&& infBits k).toNat = fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit ∧
    (b &&& absMask k).toNat = fE (fmt k) b.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit +
      fM (fmt k) b.toNat ∧
    ((b &&& signBit k).toNat = 0 ↔ fS (fmt k) b.toNat = .positive) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uand_mask _ _ _ _ hk.frac]; simp
  · rw [uand_mask _ _ _ _ hk.inf, Nat.shiftLeft_eq]
  · rw [uand_mask _ _ _ _ hk.abs, Nat.pow_add, Nat.mod_mul]
    simp only [Nat.shiftLeft_zero, fE, fM, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    rw [Nat.mul_comm, Nat.add_comm]
  · rw [uand_mask _ _ _ _ hk.sign]
    simp only [fS, Nat.shiftLeft_eq]
    have ht := Nat.mod_lt (b.toNat >>> ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits))
      (show 0 < 2 ^ 1 by decide)
    generalize b.toNat >>> ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) % 2 ^ 1 =
      t at ht
    have h2 := Nat.two_pow_pos ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits)
    constructor
    · intro h; rw [ite_eq_right]; intro h1; rw [h1] at h; omega
    · intro h; by_cases h1 : t = 1
      · rw [ite_eq_left h1] at h; cases h
      · simp [Nat.mul_eq_zero]; omega

omit hk hb in
theorem field_cmp (E M B T : Nat) (hE : E < T) (hM : M < B) :
    ((T - 1) * B < E * B + M ↔ E = T - 1 ∧ M ≠ 0) ∧
      (E * B + M = (T - 1) * B ↔ E = T - 1 ∧ M = 0) := by
  by_cases h : E = T - 1
  · subst h; omega
  · have h1 := Nat.mul_le_mul_right B (show E + 1 ≤ T - 1 by omega)
    rw [Nat.succ_mul] at h1
    omega

/-- Every bit pattern is NaN, an infinity, a zero or a canonical finite value, and the executable
predicates and fields say which, as `FloatSpec.unpack` does. -/
theorem classify :
    (FloatSpec.unpack k b = .notANumber ∧ isNaN k b = true ∧ isInf k b = false ∧
      isZero k b = false) ∨
    (FloatSpec.unpack k b = .infinity (fS (fmt k) b.toNat) ∧ isNaN k b = false ∧ isInf k b = true ∧
      isZero k b = false) ∨
    (FloatSpec.unpack k b = .zero (fS (fmt k) b.toNat) ∧ isNaN k b = false ∧ isInf k b = false ∧
      isZero k b = true ∧ (mant k b).toNat = 0) ∨
    (∃ m e h, FloatSpec.unpack k b = .finite (fS (fmt k) b.toNat) m e h ∧ isNaN k b = false ∧
      isInf k b = false ∧ isZero k b = false ∧ (mant k b).toNat = m ∧ expo k b = e ∧
      Canon (fmt k) m e ∧ e + 3 ≤ (fmt k).minExponent + 2 ^ (fmt k).exponentBits) := by
  obtain ⟨hF, hI, hA, -⟩ := fields hk b
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  rw [FloatSpec.unpack, unpack_decode _ _ hx]
  generalize hf : fmt k = f at *
  have hE : fE f b.toNat < 2 ^ f.exponentBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hM : fM f b.toNat < 2 ^ f.mantissaBitsWithoutImplicit := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hB := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have h4 := two_le_pow_eb f
  have ⟨c1, c2⟩ := field_cmp _ _ _ _ hE hM
  have hInf : (infBits k).toNat = (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [hk.inf, hf, Nat.shiftLeft_eq]
  have pNaN : isNaN k b = decide (fE f b.toNat = 2 ^ f.exponentBits - 1 ∧ fM f b.toNat ≠ 0) := by
    simp only [AIRLean.Sem.Float.isNaN, gt_iff_lt, UInt64.lt_iff_toNat_lt, hA, hInf, c1]
  have pInf : isInf k b = decide (fE f b.toNat = 2 ^ f.exponentBits - 1 ∧ fM f b.toNat = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← c2, AIRLean.Sem.Float.isInf, beq_iff_eq,
      ← UInt64.toNat_inj, hA, hInf]
  have pZero : isZero k b = decide (fE f b.toNat = 0 ∧ fM f b.toNat = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, AIRLean.Sem.Float.isZero, beq_iff_eq,
      ← UInt64.toNat_inj, hA]
    simp only [UInt64.toNat_zero, Nat.add_eq_zero_iff, Nat.mul_eq_zero]; omega
  have pInfz : ((b &&& infBits k) == 0) = decide (fE f b.toNat = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← UInt64.toNat_inj, hI]
    simp only [UInt64.toNat_zero, Nat.mul_eq_zero]; omega
  have hFr : (fracMask k).toNat = 2 ^ f.mantissaBitsWithoutImplicit - 1 := by
    rw [hk.frac, hf, Nat.shiftLeft_zero]
  have hsmall := hk.small
  rw [hf] at hsmall
  have hB52 : 2 ^ f.mantissaBitsWithoutImplicit ≤ 2 ^ 52 :=
    Nat.pow_le_pow_right (by decide) (by simp [Format.mantissaBits] at hsmall; omega)
  have pMant : (mant k b).toNat =
      if fE f b.toNat = 0 then fM f b.toNat
      else 2 ^ f.mantissaBitsWithoutImplicit + fM f b.toNat := by
    simp only [mant, pInfz]
    by_cases h0 : fE f b.toNat = 0
    · simp [h0, hF]
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      rw [UInt64.toNat_add, UInt64.toNat_add, hF, hFr, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have pExpo : expo k b = if fE f b.toNat = 0 then f.minExponent
      else (fE f b.toNat : Int) - 1 + f.minExponent := by
    have hp : (prec k - 1) = f.mantissaBitsWithoutImplicit := by
      rw [hk.prec, hf]; simp [Format.mantissaBits]
    have : ((b &&& infBits k) >>> (prec k - 1).toUInt64).toNat = fE f b.toNat := by
      rw [UInt64.toNat_shiftRight, hI, hp]
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (show f.mantissaBitsWithoutImplicit < 2 ^ 64 by
          have := Nat.lt_two_pow_self (n := f.mantissaBitsWithoutImplicit)
          have : f.mantissaBitsWithoutImplicit < 64 := by
            simp [Format.mantissaBits] at hsmall; omega
          omega),
        Nat.mod_eq_of_lt (show f.mantissaBitsWithoutImplicit < 64 by
          simp [Format.mantissaBits] at hsmall; omega), Nat.mul_div_cancel _ hB]
    simp only [expo, this, hk.emin, hf]
    by_cases h0 : fE f b.toNat = 0 <;> simp [h0]
  have hcast : ((2 ^ f.exponentBits : Nat) : Int) = (2 : Int) ^ f.exponentBits := by
    simp [Int.natCast_pow]
  simp only [decode]
  by_cases h1 : fE f b.toNat = 2 ^ f.exponentBits - 1
  · by_cases h2 : fM f b.toNat = 0
    · right; left; simp [h1, h2, pNaN, pInf, pZero]; omega
    · left; simp [h1, h2, pNaN, pInf, pZero]
  · have hn : isNaN k b = false := by simp [pNaN, h1]
    have hi : isInf k b = false := by simp [pInf, h1]
    simp only [h1, ite_false]
    by_cases h2 : fE f b.toNat = 0
    · by_cases h3 : fM f b.toNat = 0
      · right; right; left; simp [h2, h3, hn, hi, pZero, pMant]
      · right; right; right
        simp only [h2, h3, dite_true, dite_false]
        refine ⟨_, _, Nat.pos_of_ne_zero h3, rfl, hn, hi, by simp [pZero, h3],
          by simp [pMant, h2], by simp [pExpo, h2],
          ⟨Int.le_refl _, Or.inr ⟨rfl, hM⟩⟩, by omega⟩
    · right; right; right
      simp only [h2, dite_false]
      have hlt : fM f b.toNat + 2 ^ f.mantissaBitsWithoutImplicit <
          2 ^ (f.mantissaBitsWithoutImplicit + 1) := by
        rw [Nat.pow_succ]; omega
      refine ⟨_, _, by omega, rfl, hn, hi, by simp [pZero, h2], by simp [pMant, h2],
        by simp [pExpo, h2],
        ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩, by omega⟩

omit hb in
theorem neg_eq : neg k b = decide (fS (fmt k) b.toNat = .negative) := by
  obtain ⟨-, -, -, hS⟩ := fields hk b
  rw [Bool.eq_iff_iff, decide_eq_true_iff, AIRLean.Sem.Float.neg, bne_iff_ne, ne_eq,
    ← UInt64.toNat_inj, UInt64.toNat_zero, hS]
  cases fS (fmt k) b.toNat <;> simp

end classify

/-! ## Operations -/

theorem eq_of_toNat {v : UInt64} {N : Nat} (h : v.toNat = N) : v = N.toUInt64 := by
  subst h; simp

theorem sign_of_decide (s : Sign) :
    (if decide (s = .negative) = true then Sign.negative else Sign.positive) = s := by
  cases s <;> rfl

section ops
variable {k : FKind} (hk : Fits k)
include hk

theorem bounds : sgnN (fmt k) .negative ≤ 2 ^ 63 ∧ infN (fmt k) < 2 ^ 63 ∧
    (fmt k).mantissaBits ≤ 53 ∧ (fmt k).exponentBits ≤ 11 := by
  have ⟨hp, heb⟩ := hk.small
  have hB : 2 ^ (fmt k).mantissaBitsWithoutImplicit ≤ 2 ^ 52 :=
    Nat.pow_le_pow_right (by decide) (by simp [Format.mantissaBits] at hp; omega)
  have hE : 2 ^ (fmt k).exponentBits ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) heb
  refine ⟨?_, ?_, hp, heb⟩
  · simp only [sgnN]
    exact Nat.pow_le_pow_right (by decide) (by simp [Format.mantissaBits] at hp; omega)
  · simp only [infN]
    calc (2 ^ (fmt k).exponentBits - 1) * 2 ^ (fmt k).mantissaBitsWithoutImplicit
          < 2 ^ 11 * 2 ^ 52 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) hB (Nat.two_pow_pos _)
      _ = 2 ^ 63 := by decide

theorem sgn_toNat (s : Sign) : sgnN (fmt k) s < 2 ^ 64 := by
  have := (bounds hk).1; cases s <;> simp [sgnN] at this ⊢ <;> omega

theorem qnan_eq : qnan k = FloatSpec.pack k .notANumber := by
  simp only [FloatSpec.pack, UnpackedFloat.pack]; rw [← hk.qnan]; simp

theorem infOf_eq (s : Sign) :
    infOf k (decide (s = .negative)) = FloatSpec.pack k (.infinity s) := by
  obtain ⟨hS, hI, -, -⟩ := bounds hk
  simp only [FloatSpec.pack, UnpackedFloat.pack, packedInfinity_toNat, infOf, hk.sgnN, hk.infN]
  cases s
  · simp only [decide_true, ite_true]
    generalize sgnN (fmt k) .negative = A at hS ⊢
    generalize infN (fmt k) = I at hI ⊢
    apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp [sgnN]

/-- `roundE` is the specification's rounding, packed. -/
theorem roundE_pack (s : Sign) (m : UInt64) (e : Int) (hm : m.toNat < 2 ^ 63) :
    roundE k (decide (s = .negative)) m e false =
      FloatSpec.pack k (if m.toNat = 0 then .zero s else round (fmt k) s m.toNat e) := by
  have ⟨hS, hI, hp, heb⟩ := bounds hk
  rw [roundE_eq hk, FloatSpec.pack]
  apply eq_of_toNat
  rw [roundG_toNat _ _ _ _ hm hp heb, sign_of_decide]
  split
  · rename_i h0
    simp only [UnpackedFloat.pack]
    rw [packedZero_toNat]
    simp only [rneN, h0, Nat.zero_mod, Nat.zero_div, Nat.zero_mul]
    simp
  · rw [round_pack _ _ _ _ (by omega)]

end ops

theorem canon_lt {f : Format} {m : Nat} {e : Int} (hp : f.mantissaBits ≤ 53) (h : Canon f m e) :
    m < 2 ^ 53 := by
  have : f.mantissaBitsWithoutImplicit + 1 ≤ 53 := by simp [Format.mantissaBits] at hp; omega
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) this
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show f.mantissaBitsWithoutImplicit ≤ 53 by omega)
  rcases h.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- Conversion between formats (`fpext`, `fptrunc`) is the specification's: every bit pattern of
every source and target format with `Fits` (binary16, bfloat16, binary32, binary64). -/
theorem cvtR_eq {k ko : FKind} (hk : Fits k) (hko : Fits ko) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) : cvtR k ko (roundE ko) a = FloatSpec.cvt k ko a := by
  have hp := (bounds hk).2.2.1
  simp only [cvtR, FloatSpec.cvt, neg_eq hk a]
  rcases classify hk a ha with ⟨hu, hn, -, -⟩ | ⟨hu, hn, hi, -⟩ | ⟨hu, hn, hi, -, hm⟩ |
    ⟨m, e, h, hu, hn, hi, -, hm, he, hc, -⟩ <;> rw [hu]
  · simp only [hn, ite_true, FloatSpec.roundTo]; exact qnan_eq hko
  · simp only [hn, hi, Bool.false_eq_true, ite_false, ite_true, FloatSpec.roundTo]
    exact infOf_eq hko _
  · simp only [hn, hi, Bool.false_eq_true, ite_false, FloatSpec.roundTo]
    rw [roundE_pack hko _ _ _ (by omega), ite_eq_left hm]
  · simp only [hn, hi, Bool.false_eq_true, ite_false, FloatSpec.roundTo]
    have := canon_lt hp hc
    rw [roundE_pack hko _ _ _ (by omega), hm, he, ite_eq_right (by omega)]

theorem sign_mul (s₁ s₂ : Sign) :
    decide (s₁ * s₂ = .negative) = (decide (s₁ = .negative) != decide (s₂ = .negative)) := by
  cases s₁ <;> cases s₂ <;> rfl

/-- `roundWithAccuracy` is `round` when the value is at or below its target exponent. -/
theorem rwa_eq_round (f : Format) (s : Sign) (m : Nat) (e : Int)
    (h : e ≤ max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent) :
    roundWithAccuracy f s m e .exact = round f s m e := by
  simp only [round, decreaseExponent, Format.targetExponent, totalExponent]
  rw [show (e - max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent).toNat = 0 by omega]
  simp

/-- The product of two canonical values is at or below its target exponent. -/
theorem canon_mul {f : Format} {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (c₁ : Canon f m₁ e₁) (c₂ : Canon f m₂ e₂) :
    e₁ + e₂ ≤ max (((m₁ * m₂).log2 : Int) + 1 + (e₁ + e₂) - f.mantissaBits) f.minExponent := by
  have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hmin : f.minExponent ≤ 0 := by
    have := two_le_pow_eb f
    have h1 : 2 ≤ 2 ^ (f.exponentBits - 1) := by
      have := f.he
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (f.exponentBits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by
      simp [Int.natCast_pow]
    simp only [Format.minExponent]; omega
  have hne : m₁ * m₂ ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  by_cases hn : 2 ^ f.mantissaBitsWithoutImplicit ≤ m₁ * m₂
  · have := (Nat.le_log2 hne).2 hn; omega
  · have hs₁ : e₁ = f.minExponent := by
      rcases c₁.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (Nat.le_trans h (Nat.le_mul_of_pos_right _ h₂)) hn
      · exact h
    have hs₂ : e₂ = f.minExponent := by
      rcases c₂.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (Nat.le_trans h (Nat.le_mul_of_pos_left _ h₁)) hn
      · exact h
    omega

theorem canon_lt24 {f : Format} {m : Nat} {e : Int} (hp : f.mantissaBits ≤ 24) (h : Canon f m e) :
    m < 2 ^ 24 := by
  have : f.mantissaBitsWithoutImplicit + 1 ≤ 24 := by simp [Format.mantissaBits] at hp; omega
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) this
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show f.mantissaBitsWithoutImplicit ≤ 24 by omega)
  rcases h.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem mul_toNat (x y : UInt64) (hx : x.toNat < 2 ^ 24) (hy : y.toNat < 2 ^ 24) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by omega)) (by decide)

/-- Multiplication in binary16, bfloat16 and binary32 is the specification's, on every pair of
bit patterns. -/
theorem mulR_eq {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    mulR k (roundE k) a b = FloatSpec.mul k a b := by
  have hp := (bounds hk).2.2.1
  simp only [mulR, FloatSpec.mul, neg_eq hk a, neg_eq hk b]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, za, zb, Bool.or_true, Bool.or_false,
    ite_true, ite_false, Bool.false_eq_true, UnpackedFloat.mul, ← sign_mul] <;>
  first
  | exact qnan_eq hk
  | exact infOf_eq hk _
  | skip
  all_goals
    have hxa : (mant k a).toNat < 2 ^ 24 := by first | omega | (rw [ma]; exact canon_lt24 h24 ca)
    have hxb : (mant k b).toNat < 2 ^ 24 := by first | omega | (rw [mb]; exact canon_lt24 h24 cb)
    have hlt : (mant k a * mant k b).toNat < 2 ^ 63 := by
      rw [mul_toNat _ _ hxa hxb]
      exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hxa (Nat.le_of_lt hxb) (by omega)) (by decide)
    rw [roundE_pack hk _ _ _ hlt, mul_toNat _ _ hxa hxb]
    split
  all_goals first
    | rfl
    | (exfalso; simp_all [Nat.mul_eq_zero]; done)
    | (exfalso; simp_all [Nat.mul_eq_zero]; omega)
    | skip
  rw [ma, mb, ea, eb, rwa_eq_round _ _ _ _ (canon_mul h₁ h₂ ca cb)]

/-- Integer to float (`sitofp`, `uitofp`) is the specification's for every magnitude below
`2^63`, into every format with `Fits`. -/
theorem ofIntR_eq {k : FKind} (hk : Fits k) (ng : Bool) (mag : UInt64) (hm : mag.toNat < 2 ^ 63) :
    ofIntR (roundE k) ng mag =
      FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) := by
  have hlt : ¬ mag ≥ 0x8000000000000000 := by
    rw [GE.ge, UInt64.le_iff_toNat_le]; simp; omega
  simp only [ofIntR, ite_eq_right hlt, FloatSpec.ofInt, UnpackedFloat.ofInt, normalize]
  by_cases h0 : mag.toNat = 0
  · have : (mag != 0) = false := by simp [← UInt64.toNat_inj, h0]
    have h1 := roundE_pack hk .positive mag 0 hm
    simp only [this, Bool.and_false] at h1 ⊢
    rw [show decide (Sign.positive = Sign.negative) = false from rfl, ite_eq_left h0] at h1
    rw [h1]; cases ng <;> simp [h0]
  · have : (mag != 0) = true := by simp [← UInt64.toNat_inj, h0]
    simp only [this, Bool.and_true]
    cases ng
    · have h1 := roundE_pack hk .positive mag 0 hm
      rw [show decide (Sign.positive = Sign.negative) = false from rfl, ite_eq_right h0] at h1
      rw [h1]
      have : compare (mag.toNat : Int) 0 = .gt := by
        rw [Int.compare_eq_gt]; omega
      simp [this]
    · have h1 := roundE_pack hk .negative mag 0 hm
      rw [show decide (Sign.negative = Sign.negative) = true from rfl, ite_eq_right h0] at h1
      rw [h1]
      have : compare (-(mag.toNat : Int)) 0 = .lt := by
        rw [Int.compare_eq_lt]; omega
      simp [this]

/-- The sign a `Bool` stands for in the executable operations. -/
abbrev sOf (ng : Bool) : Sign := if ng then .negative else .positive

theorem sOf_decide (s : Sign) : sOf (decide (s = .negative)) = s := by cases s <;> rfl

theorem roundE_packB {k : FKind} (hk : Fits k) (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63) (h0 : 0 < m.toNat) :
    roundE k ng m e false = FloatSpec.pack k (round (fmt k) (sOf ng) m.toNat e) := by
  have := roundE_pack hk (sOf ng) m e hm
  rw [ite_eq_right (by omega)] at this
  cases ng <;> exact this

theorem normalize_pos (f : Format) (s : Sign) (n : Nat) (e : Int) (hn : 0 < n) :
    normalize f (s.apply (n : Int)) e .positive = round f s n e := by
  cases s
  · have : compare (-(n : Int)) 0 = .lt := by rw [Int.compare_eq_lt]; omega
    simp [normalize, Sign.apply, this]
  · have : compare (n : Int) 0 = .gt := by rw [Int.compare_eq_gt]; omega
    simp [normalize, Sign.apply, this]

theorem apply_opp (sa sb : Bool) (hne : sa ≠ sb) (x y : Nat) :
    (sOf sa).apply (x : Int) + (sOf sb).apply (y : Int) =
      if y < x then (sOf sa).apply ((x - y : Nat) : Int)
      else (sOf sb).apply ((y - x : Nat) : Int) := by
  cases sa <;> cases sb
  · exact absurd rfl hne
  · simp only [sOf, Sign.apply, Bool.false_eq_true, ite_false, ite_true]; split <;> omega
  · simp only [sOf, Sign.apply, Bool.false_eq_true, ite_false, ite_true]; split <;> omega
  · exact absurd rfl hne

/-- The exactly computed sum of `addFin` (both operands at exponent `eB`), rounded once, is
`normalize` of the signed sum, as in `UnpackedFloat.add`. -/
theorem add_exact {k : FKind} (hk : Fits k) (sA sB : Bool) (A B : UInt64) (eB : Int) (d : Nat)
    (hX : A.toNat * 2 ^ d + B.toNat < 2 ^ 62) (hd : d < 64) (hA : 0 < A.toNat) (hB : 0 < B.toNat) :
    (let X := A <<< d.toUInt64
     if sA == sB then roundE k sA (X + B) eB false
     else if X > B then roundE k sA (X - B) eB false
     else if B > X then roundE k sB (B - X) eB false
     else roundE k false 0 0 false) =
    FloatSpec.pack k (normalize (fmt k) ((sOf sA).apply ((A.toNat * 2 ^ d : Nat) : Int) +
      (sOf sB).apply (B.toNat : Int)) eB .positive) := by
  have hXn : (A <<< d.toUInt64).toNat = A.toNat * 2 ^ d := by
    simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show d < 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hXp : 0 < A.toNat * 2 ^ d := Nat.mul_pos hA (Nat.two_pow_pos _)
  simp only
  generalize A <<< d.toUInt64 = X at hXn
  rw [← hXn] at hX hXp ⊢
  generalize hx : X.toNat = x at hX hXp
  generalize hy : B.toNat = y at hX hB
  have hs : (X + B).toNat = x + y := by rw [UInt64.toNat_add, hx, hy, Nat.mod_eq_of_lt (by omega)]
  have hsub : ∀ U V : UInt64, V.toNat < U.toNat → (U - V).toNat = U.toNat - V.toNat :=
    fun U V h => UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have hz := roundE_pack hk .positive 0 0 (by decide)
  simp only [UInt64.toNat_zero, ite_true] at hz
  have hzero : FloatSpec.pack k (.zero .positive) =
      FloatSpec.pack k (normalize (fmt k) 0 eB .positive) := by
    simp [normalize]
  -- opposite signs
  have opp : ∀ sa sb : Bool, sa ≠ sb →
      (¬ y < x → (if x < y then roundE k sb (B - X) eB false else roundE k false 0 0 false) =
        FloatSpec.pack k (normalize (fmt k) ((sOf sa).apply (x : Int) + (sOf sb).apply (y : Int)) eB
          .positive)) ∧
      (y < x → roundE k sa (X - B) eB false =
        FloatSpec.pack k (normalize (fmt k) ((sOf sa).apply (x : Int) + (sOf sb).apply (y : Int)) eB
          .positive)) := by
    intro sa sb hne
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · split
      · rename_i h1
        have hl : X.toNat < B.toNat := by rw [hx, hy]; exact h1
        rw [roundE_packB hk _ _ _ (by rw [hsub _ _ hl]; omega) (by rw [hsub _ _ hl]; omega),
          hsub _ _ hl, hx, hy, apply_opp _ _ hne, ite_eq_right (by omega),
          normalize_pos _ _ _ _ (by omega)]
      · rename_i h1
        rw [show (decide (Sign.positive = Sign.negative)) = false from rfl] at hz
        rw [hz, apply_opp _ _ hne, ite_eq_right (by omega), show y - x = 0 by omega]
        cases sb <;> rfl
    · have hl : B.toNat < X.toNat := by rw [hx, hy]; exact h1
      rw [roundE_packB hk _ _ _ (by rw [hsub _ _ hl]; omega) (by rw [hsub _ _ hl]; omega),
        hsub _ _ hl, hx, hy, apply_opp _ _ hne, ite_eq_left h1, normalize_pos _ _ _ _ (by omega)]
  cases sA <;> cases sB <;> simp only [beq_self_eq_true, ite_true, Bool.true_beq, Bool.false_beq,
    Bool.not_true, Bool.false_eq_true, ite_false, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    hx, hy]
  all_goals first
    | (rw [roundE_packB hk _ _ _ (by rw [hs]; omega) (by rw [hs]; omega), hs]
       rw [show ∀ s : Bool, (sOf s).apply (x : Int) + (sOf s).apply (y : Int) =
         (sOf s).apply ((x + y : Nat) : Int) from
           fun s => by cases s <;> simp [sOf, Sign.apply] <;> omega,
         normalize_pos _ _ _ _ (by omega)])
    | (by_cases h1 : y < x
       · rw [ite_eq_left h1]; exact (opp _ _ (by decide)).2 h1
       · rw [ite_eq_right h1]; exact (opp _ _ (by decide)).1 h1)
theorem bits_decomp (f : Format) (x : Nat) (hx : x < 2 ^ f.numBits) :
    x = sgnN f (fS f x) + (fE f x * 2 ^ f.mantissaBitsWithoutImplicit + fM f x) := by
  have h1 : x % 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) =
      fE f x * 2 ^ f.mantissaBitsWithoutImplicit + fM f x := by
    rw [Nat.pow_add, Nat.mod_mul]
    simp only [fE, fM, Nat.shiftRight_eq_div_pow]; rw [Nat.mul_comm]; omega
  have hB : 2 ^ f.numBits = 2 * 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) := by
    simp only [Format.numBits]; rw [show 1 + f.exponentBits + f.mantissaBitsWithoutImplicit =
      (f.mantissaBitsWithoutImplicit + f.exponentBits) + 1 by omega, Nat.pow_succ]; omega
  have hq : x / 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have hd := Nat.div_add_mod x (2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits))
  rw [h1] at hd
  have hs : sgnN f (fS f x) = 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) *
      (x / 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits)) := by
    simp only [fS, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 1 from hq)]
    by_cases h : x / 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) = 1
    · rw [ite_eq_left h, h]; simp [sgnN, Nat.add_comm]
    · have h0 : x / 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) = 0 := by
        generalize x / 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits) = q at h hq; omega
      rw [ite_eq_right h, h0]
      simp [sgnN]
  omega

theorem inf_self {k : FKind} (hk : Fits k) (a : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hi : isInf k a = true) : a = FloatSpec.pack k (.infinity (fS (fmt k) a.toNat)) := by
  have hx : a.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact ha
  obtain ⟨-, -, hA, -⟩ := fields hk a
  have hI : (infBits k).toNat = infN (fmt k) := by rw [hk.inf, Nat.shiftLeft_eq]
  simp only [AIRLean.Sem.Float.isInf, beq_iff_eq] at hi
  have h2 := bits_decomp _ _ hx
  rw [← hA, hi, hI] at h2
  simp only [FloatSpec.pack, UnpackedFloat.pack, packedInfinity_toNat, ← h2]
  simp

/-- A canonical value is already rounded. -/
theorem round_canon (f : Format) (s : Sign) (m : Nat) (e : Int) (h : 0 < m) (hc : Canon f m e) :
    round f s m e = .finite s m e h := by
  have ht : max ((m.log2 : Int) + 1 + e - f.mantissaBits) f.minExponent = e := by
    have hP : f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by
      simp [Format.mantissaBits]; omega
    rcases hc with ⟨he, ⟨hlo, hhi⟩ | ⟨rfl, hhi⟩⟩
    · have : m.log2 = f.mantissaBitsWithoutImplicit := (Nat.log2_eq_iff (by omega)).2 ⟨hlo, hhi⟩
      omega
    · have := (Nat.log2_lt (by omega)).2 hhi
      omega
  rw [← rwa_eq_round _ _ _ _ (by omega), rwa_exact_at_target _ _ _ _ h ht]

/-- `addFin` on two canonical finite values of a format whose exponent range is small enough for
the exact path (`la + d ≤ 62`; binary16). -/
theorem addFin_fin {k : FKind} (hk : Fits k)
    (hex : (fmt k).mantissaBits + 2 ^ (fmt k).exponentBits ≤ 64)
    (sa sb : Bool) (ma mb : UInt64) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hm₁ : ma.toNat = m₁) (hm₂ : mb.toNat = m₂) (c₁ : Canon (fmt k) m₁ e₁)
    (c₂ : Canon (fmt k) m₂ e₂)
    (u₁ : e₁ + 3 ≤ (fmt k).minExponent + 2 ^ (fmt k).exponentBits)
    (u₂ : e₂ + 3 ≤ (fmt k).minExponent + 2 ^ (fmt k).exponentBits) :
    addFin (roundE k) sa ma e₁ sb mb e₂ =
      FloatSpec.pack k (UnpackedFloat.add (fmt k) (.finite (sOf sa) m₁ e₁ h₁)
        (.finite (sOf sb) m₂ e₂ h₂)) := by
  have hP : (fmt k).mantissaBits = (fmt k).mantissaBitsWithoutImplicit + 1 := by
    simp [Format.mantissaBits]; omega
  have hcast : (((2 : Nat) ^ (fmt k).exponentBits : Nat) : Int) =
      (2 : Int) ^ (fmt k).exponentBits := by
    simp [Int.natCast_pow]
  have lt₁ : m₁ < 2 ^ (fmt k).mantissaBits := by
    rw [hP]; rcases c₁.2 with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  have lt₂ : m₂ < 2 ^ (fmt k).mantissaBits := by
    rw [hP]; rcases c₂.2 with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  have l₁ := (Nat.log2_lt (show m₁ ≠ 0 by omega)).2 lt₁
  have l₂ := (Nat.log2_lt (show m₂ ≠ 0 by omega)).2 lt₂
  have hz₁ : (ma == 0) = false := by simp [← UInt64.toNat_inj, hm₁]; omega
  have hz₂ : (mb == 0) = false := by simp [← UInt64.toNat_inj, hm₂]; omega
  have hd₁ := c₁.1
  have hd₂ := c₂.1
  -- the sum fits: `m * 2^d + m' < 2^62`
  have fit : ∀ (m m' : Nat) (d : Nat), m < 2 ^ (fmt k).mantissaBits →
      m' < 2 ^ (fmt k).mantissaBits →
      (fmt k).mantissaBits + d ≤ 61 → m * 2 ^ d + m' < 2 ^ 62 := by
    intro m m' d hm hm' hd
    have : m * 2 ^ d < 2 ^ 61 := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos d))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hd)
    have : m' < 2 ^ 61 := Nat.lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  simp only [addFin, hz₁, hz₂, Bool.false_eq_true, ite_false, UnpackedFloat.add, decreaseExponent]
  by_cases sw : e₁ < e₂
  · simp only [sw, ite_true]
    have hd : (e₂ - e₁).toNat + (fmt k).mantissaBits ≤ 61 := by omega
    rw [ite_eq_left (by rw [log2_toNat, hm₂]; omega), Int.min_eq_left (Int.le_of_lt sw),
      Int.sub_self, Int.toNat_zero,
      Nat.shiftLeft_zero, Nat.shiftLeft_eq, Int.add_comm]
    have := add_exact hk sb sa mb ma e₁ (e₂ - e₁).toNat
      (by rw [hm₁, hm₂]; exact fit _ _ _ lt₂ lt₁ (by omega))
      (by omega) (by omega) (by omega)
    rw [hm₁, hm₂] at this
    exact this
  · simp only [sw, ite_false]
    rw [ite_eq_left (by rw [log2_toNat, hm₁]; omega), Int.min_eq_right (by omega),
      Int.sub_self, Int.toNat_zero,
      Nat.shiftLeft_zero, Nat.shiftLeft_eq]
    have := add_exact hk sa sb ma mb e₂ (e₁ - e₂).toNat
      (by rw [hm₁, hm₂]; exact fit _ _ _ lt₁ lt₂ (by omega))
      (by omega) (by omega) (by omega)
    rw [hm₁, hm₂] at this
    exact this

/-- Addition in binary16 is the specification's, on every pair of bit patterns. (The exponent
range of bfloat16 and binary32 takes `addFin` off its exact path: `FloatProofAdd.add_eq`.) -/
theorem addR_eq {k : FKind} (hk : Fits k)
    (hex : (fmt k).mantissaBits + 2 ^ (fmt k).exponentBits ≤ 64) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    addR k (roundE k) a b = FloatSpec.add k a b := by
  have hp := (bounds hk).2.2.1
  have hz := fun s => roundE_pack hk s 0 0 (by decide)
  simp only [UInt64.toNat_zero, ite_true] at hz
  simp only [addR, FloatSpec.add, neg_eq hk a, neg_eq hk b]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, va⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, vb⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, Bool.or_true, Bool.or_false,
    ite_true, ite_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    UnpackedFloat.add] <;>
  first
  | exact qnan_eq hk
  | exact inf_self hk a ha ia
  | exact inf_self hk b hb ib
  | skip
  · -- two infinities
    have h := inf_self hk a ha ia
    revert h
    cases fS (fmt k) a.toNat <;> cases fS (fmt k) b.toNat <;> intro h <;>
      simp only [decide_true, bne_self_eq_false, Bool.false_eq_true, ite_false,
        Bool.true_bne] <;>
      first | exact h | exact qnan_eq hk | rfl
  · -- two zeros
    have h0a : (mant k a == 0) = true := by simp [← UInt64.toNat_inj, ma]
    have h0b : (mant k b == 0) = true := by simp [← UInt64.toNat_inj, mb]
    simp only [addFin, h0a, h0b, ite_true]
    cases fS (fmt k) a.toNat <;> cases fS (fmt k) b.toNat <;>
      first | exact hz .negative | exact hz .positive
  · -- zero + finite
    have h0a : (mant k a == 0) = true := by simp [← UInt64.toNat_inj, ma]
    have h0b : (mant k b == 0) = false := by simp [← UInt64.toNat_inj, mb]; omega
    simp only [addFin, h0a, h0b, ite_true, Bool.false_eq_true, ite_false]
    rw [roundE_packB hk _ _ _ (by have := canon_lt hp cb; omega) (by omega), sOf_decide, mb, eb,
      round_canon _ _ _ _ h₂ cb]
  · -- finite + zero
    have h0a : (mant k a == 0) = false := by simp [← UInt64.toNat_inj, ma]; omega
    have h0b : (mant k b == 0) = true := by simp [← UInt64.toNat_inj, mb]
    simp only [addFin, h0a, h0b, ite_true, Bool.false_eq_true, ite_false]
    rw [roundE_packB hk _ _ _ (by have := canon_lt hp ca; omega) (by omega), sOf_decide, ma, ea,
      round_canon _ _ _ _ h₁ ca]
  · -- two finite values
    rw [ea, eb, addFin_fin hk hex _ _ _ _ m₁ m₂ e₁ e₂ h₁ h₂ ma mb ca cb va vb, sOf_decide,
      sOf_decide]
    rfl

theorem sub_eq_add_neg (f : Format) (x y : UnpackedFloat) :
    UnpackedFloat.sub f x y = UnpackedFloat.add f x (UnpackedFloat.neg y) := by
  rcases x with _ | s₁ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | s₂ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    (try cases s₁) <;> (try cases s₂) <;>
    first
    | rfl
    | (simp only [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg]
       congr 1
       show _ = _ + Sign.apply _ _
       simp only [Sign.apply]; omega)

/-- Flipping the sign bit negates the value. -/
theorem decode_flip (f : Format) (x : Nat) :
    decode f (x ^^^ 2 ^ (f.mantissaBitsWithoutImplicit + f.exponentBits)) =
      UnpackedFloat.neg (decode f x) := by
  generalize hn : f.mantissaBitsWithoutImplicit + f.exponentBits = n
  have bit : ∀ i, i ≠ n → (x ^^^ 2 ^ n).testBit i = x.testBit i := by
    intro i hi; rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm hi)]; simp
  have hM : fM f (x ^^^ 2 ^ n) = fM f x := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [fM, Nat.testBit_mod_two_pow]
    by_cases h : i < f.mantissaBitsWithoutImplicit
    · simp [h, bit i (by omega)]
    · simp [h]
  have hE : fE f (x ^^^ 2 ^ n) = fE f x := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [fE, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases h : i < f.exponentBits
    · simp [h, bit (f.mantissaBitsWithoutImplicit + i) (by omega)]
    · simp [h]
  have hS : fS f (x ^^^ 2 ^ n) = - fS f x := by
    have : (x ^^^ 2 ^ n) >>> n % 2 ^ 1 = 1 - x >>> n % 2 ^ 1 := by
      have h1 : ∀ z : Nat, z >>> n % 2 ^ 1 = if z.testBit n then 1 else 0 := by
        intro z; rw [Nat.testBit, Nat.one_and_eq_mod_two]; simp only [Nat.pow_one]
        rcases Nat.mod_two_eq_zero_or_one (z >>> n) with h | h <;> simp [h]
      rw [h1, h1, Nat.testBit_xor, Nat.testBit_two_pow_self]
      cases x.testBit n <;> rfl
    simp only [fS, hn, this]
    rcases Nat.mod_two_eq_zero_or_one (x >>> n) with h | h <;>
      simp only [Nat.pow_one, h] <;> rfl
  simp only [decode, hM, hE, hS]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

theorem unpack_flip {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    FloatSpec.unpack k (b ^^^ signBit k) = UnpackedFloat.neg (FloatSpec.unpack k b) := by
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  have hs : (signBit k).toNat =
      2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) := by
    rw [hk.sign, Nat.shiftLeft_eq]; simp
  have hn : (fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits < (fmt k).numBits := by
    simp [Format.numBits]; omega
  have hlt : b.toNat ^^^ 2 ^ ((fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits) <
      2 ^ (fmt k).numBits :=
    Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hn)
  simp only [FloatSpec.unpack, UInt64.toNat_xor, hs]
  rw [unpack_decode _ _ hlt, unpack_decode _ _ hx, decode_flip]

theorem subR_eq {k : FKind} (hk : Fits k)
    (hex : (fmt k).mantissaBits + 2 ^ (fmt k).exponentBits ≤ 64) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    addR k (roundE k) a (b ^^^ signBit k) = FloatSpec.sub k a b := by
  have hb' : (b ^^^ signBit k).toNat < 2 ^ k.bits := by
    rw [UInt64.toNat_xor]
    refine Nat.xor_lt_two_pow hb ?_
    rw [hk.sign, hk.bits, Nat.shiftLeft_eq]
    simp only [Format.numBits, Nat.pow_one, Nat.add_one_sub_one, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [addR_eq hk hex a _ ha hb', FloatSpec.add, FloatSpec.sub, unpack_flip hk b hb, sub_eq_add_neg]

/-! ## Results

The IEEE core of `Sem.Float` equals the specification (`Sem.FloatSpec`, Lean core's float model)
bit for bit, on every input bit pattern of the format (`a.toNat < 2 ^ k.bits`). -/

/-- binary16 `fadd`, `fsub`, `fmul` (what the Apple layer runs for `half`, which never flushes). -/
theorem half_bin (op : FBin) (hop : op = .add ∨ op = .sub ∨ op = .mul) (a b : UInt64)
    (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin op .half (roundE .half) a b = specBin op .half a b := by
  rcases hop with rfl | rfl | rfl
  · exact addR_eq fits_half (by decide) a b ha hb
  · exact subR_eq fits_half (by decide) a b ha hb
  · exact mulR_eq fits_half (by decide) a b ha hb

/-- `fmul` of the IEEE core in bfloat16 and binary32. -/
theorem mul_eq (k : FKind) (hk : k = .bfloat ∨ k = .float) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    ieeeBin .mul k (roundE k) a b = specBin .mul k a b := by
  rcases hk with rfl | rfl
  · exact mulR_eq fits_bfloat (by decide) a b ha hb
  · exact mulR_eq fits_float (by decide) a b ha hb

theorem fits (k : FKind) : Fits k := by
  cases k
  · exact fits_half
  · exact fits_bfloat
  · exact fits_float
  · exact fits_double

/-- `fpext` / `fptrunc` / `air.convert` between any two float formats. -/
theorem cvt_eq (k ko : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    cvtR k ko (roundE ko) a = FloatSpec.cvt k ko a :=
  cvtR_eq (fits k) (fits ko) a ha

/-- `sitofp` / `uitofp` of a magnitude below `2^63` into any float format. -/
theorem ofInt_eq (k : FKind) (ng : Bool) (mag : UInt64) (hm : mag.toNat < 2 ^ 63) :
    ofIntR (roundE k) ng mag = FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) :=
  ofIntR_eq (fits k) ng mag hm

end AIRLean.Sem.FloatProof
