import AIRLean.Sem.FloatProof2

/-!
# Remainder, truncation and bfloat16 products

The executable `remR` (`frem`), `truncI` (float to integer toward zero), and the bfloat16
`fmul` and `frem` rounded through binary32 (`roundBf`) equal the specification bit for bit.

The exact result of an operation is described once, as a `Res` (NaN, an infinity, or a value
`± N * 2^E`); the executable returns `fin k R` of it for its rounding function `R` (`rneU k` for
`roundE k`, `rneBf` for `roundBf`), and so does the specification with `rneU k`. bfloat16 through
binary32 is then `bfOf` of the binary32 and the bfloat16 specification (`bf_fin`), the binary32
operands being the bfloat16 ones shifted into the upper half (`unpack_widen`).

`fptoi` and `fsat` are stated as functions of `FloatSpec.trunc` (`fptoi_eq`, `fsat_eq`).
-/

namespace AIRLean.Sem.FloatProof.Rem
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof

/-! ## Exact results -/

/-- The exact result of an operation, before rounding. -/
inductive Res where
  | nan
  | inf (s : Sign)
  | val (s : Sign) (N : Nat) (E : Int)

/-- The bits of an exact result in format `k` with rounding `R`. -/
def fin (k : FKind) (R : Bool → Nat → Int → UInt64) : Res → UInt64
  | .nan => qnan k
  | .inf s => infOf k (decide (s = .negative))
  | .val s N E => R (decide (s = .negative)) N E

/-- The specification's rounding, packed, is `rneU`. -/
theorem spec_fin {k : FKind} (s : Sign) (N : Nat) (E : Int) :
    FloatSpec.pack k (if N = 0 then .zero s else round (fmt k) s N E) =
      rneU k (decide (s = .negative)) N E := by
  simp only [rneU, sOf_decide]
  split
  · rename_i h; subst h
    simp [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, rneN_zero]
  · rename_i h; simp [FloatSpec.pack, round_pack _ _ _ _ (Nat.pos_of_ne_zero h)]

theorem rneBf_zero (ng : Bool) (E : Int) : rneBf ng 0 E = rneBf ng 0 0 := by
  simp only [rneBf, rneU_zero]

/-- bfloat16 through binary32 (`bfOf` of the two specifications) is `roundBf`'s result. -/
theorem bf_fin (r : Res) :
    bfOf (fin .float (rneU .float) r) (fin .bfloat (rneU .bfloat) r) = fin .bfloat rneBf r := by
  cases r with
  | nan => decide
  | inf s => cases s <;> decide
  | val s N E =>
    simp only [fin, bfOf, rneBf, sign_bf]

/-! ## Remainder -/

/-- The exact `fmod` (`FloatSpec.remU` before rounding). -/
def remX : UnpackedFloat → UnpackedFloat → Res
  | .notANumber, _ => .nan
  | _, .notANumber => .nan
  | .infinity _, _ => .nan
  | _, .zero _ => .nan
  | .finite s m e _, .infinity _ => .val s m e
  | .zero s, _ => .val s 0 0
  | .finite s₁ m₁ e₁ _, .finite _ m₂ e₂ _ =>
    .val s₁ ((m₁ <<< (e₁ - min e₁ e₂).toNat) % (m₂ <<< (e₂ - min e₁ e₂).toNat)) (min e₁ e₂)

/-- A finite value of the format is in canonical form. -/
def CanonU (f : Format) (x : UnpackedFloat) : Prop :=
  ∀ s m e h, x = .finite s m e h → Canon f m e

theorem canonU_unpack {k : FKind} (hk : Fits k) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    CanonU (fmt k) (FloatSpec.unpack k a) := by
  intro s m e h hu
  rcases classify hk a ha with ⟨u, -⟩ | ⟨u, -⟩ | ⟨u, -⟩ | ⟨m', e', h', u, -, -, -, -, -, c, -⟩ <;>
    rw [u] at hu <;> cases hu
  exact c

/-- A canonical finite value, packed, is its own rounding. -/
theorem rem_spec {k : FKind} (hk : Fits k) (x y : UnpackedFloat) (hx : CanonU (fmt k) x) :
    FloatSpec.pack k (FloatSpec.remU (fmt k) x y) = fin k (rneU k) (remX x y) := by
  rcases x with _ | s₁ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | s₂ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [FloatSpec.remU, remX, fin] <;>
    first
    | exact (qnan_eq hk).symm
    | (have := spec_fin (k := k) s₁ 0 0; simpa using this)
    | exact pack_canon _ _ _ _ (hx _ _ _ _ rfl)
    | exact spec_fin _ _ _

theorem remShift_toNat (m : UInt64) (hm : m.toNat < 2 ^ 24) :
    ∀ d (r : UInt64), r.toNat < m.toNat → (remShift m d r).toNat = r.toNat * 2 ^ d % m.toNat := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro r hr
    cases d with
    | zero => rw [remShift]; simp [Nat.mod_eq_of_lt hr]
    | succ d =>
      rw [remShift]
      have hc : min (d + 1) 32 ≤ 32 := Nat.min_le_right _ _
      have hc1 : 1 ≤ min (d + 1) 32 := by omega
      have hc2 : min (d + 1) 32 ≤ d + 1 := Nat.min_le_left _ _
      generalize min (d + 1) 32 = c at hc hc1 hc2
      have hsh : (r <<< c.toUInt64).toNat = r.toNat * 2 ^ c := by
        simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 64 by omega)]
        apply Nat.mod_eq_of_lt
        calc r.toNat * 2 ^ c < 2 ^ 24 * 2 ^ 32 :=
              Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hc)
                (Nat.two_pow_pos _)
          _ ≤ 2 ^ 64 := by decide
      have hpos : 0 < m.toNat := by omega
      rw [ih (d + 1 - c) (by omega) _ (by rw [UInt64.toNat_mod, hsh]; exact Nat.mod_lt _ hpos),
        UInt64.toNat_mod, hsh, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
      congr 3; omega

/-- The executable remainder returns the rounding `R` of the exact remainder. -/
theorem remR_gen {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hr : Rounds rnd R) (hz : ∀ ng E, R ng 0 E = R ng 0 0)
    (a b : UInt64) (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    remR k rnd a b = fin k R (remX (FloatSpec.unpack k a) (FloatSpec.unpack k b)) := by
  simp only [remR, neg_eq hk a]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, za, zb, Bool.or_true, Bool.or_false, ite_true, ite_false,
    Bool.false_eq_true, remX, fin]
  · rw [hr.exact _ _ _ (by omega), ma, hz]
  · rw [hr.exact _ _ _ (by omega), ma, hz]
  · rw [hr.exact _ _ _ (by have := canon_lt24 h24 ca; omega), ma, ea]
  · have h1 := canon_lt24 h24 ca
    have h2 := canon_lt24 h24 cb
    rw [ea, eb]
    by_cases hle : e₂ ≤ e₁
    · rw [ite_eq_left hle, Int.min_eq_right hle, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero,
        Nat.shiftLeft_eq]
      have hlt : (mant k a % mant k b).toNat < (mant k b).toNat := by
        rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by omega)
      have hb0 : 0 < (mant k b).toNat := by omega
      rw [hr.exact _ _ _ (by
          rw [remShift_toNat _ (by omega) _ _ hlt]
          have := Nat.mod_lt ((mant k a % mant k b).toNat * 2 ^ (e₁ - e₂).toNat) hb0
          omega),
        remShift_toNat _ (by omega) _ _ hlt, UInt64.toNat_mod, ma, mb, Nat.mod_mul_mod]
    · rw [ite_eq_right hle, Int.min_eq_left (by omega), Int.sub_self, Int.toNat_zero,
        Nat.shiftLeft_zero, Nat.shiftLeft_eq]
      generalize hd : (e₂ - e₁).toNat = d
      by_cases h40 : d ≥ 40
      · rw [ite_eq_left h40, hr.exact _ _ _ (by omega), ma, Nat.mod_eq_of_lt]
        calc m₁ < 2 ^ 24 * 1 := by omega
          _ ≤ 2 ^ 40 * m₂ := Nat.mul_le_mul (by decide) (by omega)
          _ ≤ 2 ^ d * m₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h40)
          _ = m₂ * 2 ^ d := Nat.mul_comm _ _
      · rw [ite_eq_right h40]
        have hsh : (mant k b <<< d.toUInt64).toNat = m₂ * 2 ^ d := by
          simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
            Nat.shiftLeft_eq, mb]
          rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show d < 64 by omega)]
          apply Nat.mod_eq_of_lt
          calc m₂ * 2 ^ d < 2 ^ 24 * 2 ^ 40 :=
                Nat.mul_lt_mul_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
                  (Nat.two_pow_pos _)
            _ ≤ 2 ^ 64 := by decide
        have hm : (mant k a % mant k b <<< d.toUInt64).toNat = m₁ % (m₂ * 2 ^ d) := by
          rw [UInt64.toNat_mod, hsh, ma]
        rw [hr.exact _ _ _ (by rw [hm]; have := Nat.mod_le m₁ (m₂ * 2 ^ d); omega), hm]

theorem remR_eq {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    remR k (roundE k) a b = FloatSpec.rem k a b := by
  rw [remR_gen hk h24 (rounds_roundE hk h24) (rneU_zero k) a b ha hb, FloatSpec.rem,
    rem_spec hk _ _ (canonU_unpack hk a ha)]

theorem min_sub (x y : Int) (j : Nat) : min (x - j) (y - j) = min x y - j := by
  by_cases h : x ≤ y
  · rw [Int.min_eq_left h, Int.min_eq_left (by omega)]
  · rw [Int.min_eq_right (by omega), Int.min_eq_right (by omega)]

/-- The exact remainder of values given with `j` more bits, rounded, is unchanged. -/
theorem fin_remX_widen (k : FKind) {R : Bool → Nat → Int → UInt64}
    (hs : ∀ ng N E (j : Nat), R ng (N * 2 ^ j) (E - j) = R ng N E) (j : Nat)
    (x y : UnpackedFloat) :
    fin k R (remX (widenU j x) (widenU j y)) = fin k R (remX x y) := by
  rcases x with _ | s₁ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | s₂ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [widenU, remX, fin, hs]
  rw [min_sub, show e₁ - j - (min e₁ e₂ - j) = e₁ - min e₁ e₂ by omega,
    show e₂ - j - (min e₁ e₂ - j) = e₂ - min e₁ e₂ by omega]
  rw [show (m₁ * 2 ^ j) <<< (e₁ - min e₁ e₂).toNat % ((m₂ * 2 ^ j) <<< (e₂ - min e₁ e₂).toNat) =
      (m₁ <<< (e₁ - min e₁ e₂).toNat % (m₂ <<< (e₂ - min e₁ e₂).toNat)) * 2 ^ j by
    simp only [Nat.shiftLeft_eq]
    rw [Nat.mul_right_comm m₁, Nat.mul_right_comm m₂, Nat.mul_mod_mul_right], hs]

theorem widen_lt (a : UInt64) (ha : a.toNat < 2 ^ 16) : (a <<< 16).toNat < 2 ^ 32 := by
  simp only [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, show (UInt64.toNat 16 % 64) = 16 from rfl]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## Multiplication -/

/-- The exact product (`UnpackedFloat.mul` before rounding). -/
def mulX : UnpackedFloat → UnpackedFloat → Res
  | .notANumber, _ => .nan
  | _, .notANumber => .nan
  | .infinity _, .zero _ => .nan
  | .zero _, .infinity _ => .nan
  | .infinity s₁, .infinity s₂ => .inf (s₁ * s₂)
  | .infinity s₁, .finite s₂ .. => .inf (s₁ * s₂)
  | .finite s₁ .., .infinity s₂ => .inf (s₁ * s₂)
  | .zero s₁, .zero s₂ => .val (s₁ * s₂) 0 0
  | .zero s₁, .finite s₂ .. => .val (s₁ * s₂) 0 0
  | .finite s₁ .., .zero s₂ => .val (s₁ * s₂) 0 0
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ => .val (s₁ * s₂) (m₁ * m₂) (e₁ + e₂)

theorem mul_spec {k : FKind} (hk : Fits k) (x y : UnpackedFloat) (hx : CanonU (fmt k) x)
    (hy : CanonU (fmt k) y) :
    FloatSpec.pack k (UnpackedFloat.mul (fmt k) x y) = fin k (rneU k) (mulX x y) := by
  rcases x with _ | s₁ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | s₂ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [UnpackedFloat.mul, mulX, fin] <;>
    first
    | with_reducible exact (qnan_eq hk).symm
    | with_reducible exact (infOf_eq hk _).symm
    | with_reducible exact pack_zero _
    | skip
  rw [rwa_eq_round _ _ _ _ (canon_mul h₁ h₂ (hx _ _ _ _ rfl) (hy _ _ _ _ rfl)), ← spec_fin,
    ite_eq_right (Nat.ne_of_gt (Nat.mul_pos h₁ h₂))]

/-- The executable product returns the rounding `R` of the exact product. -/
theorem mulR_gen {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hr : Rounds rnd R) (hz : ∀ ng E, R ng 0 E = R ng 0 0)
    (a b : UInt64) (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    mulR k rnd a b = fin k R (mulX (FloatSpec.unpack k a) (FloatSpec.unpack k b)) := by
  simp only [mulR, neg_eq hk a, neg_eq hk b]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, za, zb, Bool.or_true, Bool.or_false, ite_true, ite_false,
    Bool.false_eq_true, mulX, fin, ← sign_mul] <;>
  first
  | rfl
  | skip
  all_goals
    have hxa : (mant k a).toNat < 2 ^ 24 := by first | omega | (rw [ma]; exact canon_lt24 h24 ca)
    have hxb : (mant k b).toNat < 2 ^ 24 := by first | omega | (rw [mb]; exact canon_lt24 h24 cb)
    rw [hr.exact _ _ _ (by
      rw [mul_toNat _ _ hxa hxb]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hxa (Nat.le_of_lt hxb) (by omega))
        (by decide)), mul_toNat _ _ hxa hxb]
  all_goals first
    | (rw [ma, Nat.zero_mul, hz])
    | (rw [mb, Nat.mul_zero, hz])
    | (rw [ma, mb, ea, eb])

theorem mulR_eq_spec {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    mulR k (roundE k) a b = FloatSpec.mul k a b := by
  rw [mulR_gen hk h24 (rounds_roundE hk h24) (rneU_zero k) a b ha hb, FloatSpec.mul,
    mul_spec hk _ _ (canonU_unpack hk a ha) (canonU_unpack hk b hb)]

/-- The exact product of values given with `j` more bits, rounded, is unchanged. -/
theorem fin_mulX_widen (k : FKind) {R : Bool → Nat → Int → UInt64}
    (hs : ∀ ng N E (j : Nat), R ng (N * 2 ^ j) (E - j) = R ng N E) (j : Nat)
    (x y : UnpackedFloat) :
    fin k R (mulX (widenU j x) (widenU j y)) = fin k R (mulX x y) := by
  rcases x with _ | s₁ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | s₂ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [widenU, mulX, fin]
  rw [show m₁ * 2 ^ j * (m₂ * 2 ^ j) = m₁ * m₂ * 2 ^ (j + j) by
      rw [Nat.pow_add]; ac_rfl,
    show e₁ - j + (e₂ - j) = e₁ + e₂ - ((j + j : Nat) : Int) by omega, hs]

/-! ## Results -/

/-- `frem` in binary16, bfloat16 and binary32 is the specification's. -/
theorem rem_eq (k : FKind) (hk : k ≠ .double) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) : ieeeBin .rem k (roundE k) a b = specBin .rem k a b := by
  cases k
  · exact remR_eq fits_half (by decide) a b ha hb
  · exact remR_eq fits_bfloat (by decide) a b ha hb
  · exact remR_eq fits_float (by decide) a b ha hb
  · exact absurd rfl hk

/-- bfloat16 `frem` as Apple GPUs compute it (`roundBf`): the bfloat16 remainder, or a zero when
the binary32 remainder is a denormal or zero. -/
theorem bf_rem (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin .rem .bfloat roundBf a b =
      bfOf (specBin .rem .float (a <<< 16) (b <<< 16)) (specBin .rem .bfloat a b) := by
  simp only [ieeeBin, specBin, FloatSpec.rem]
  rw [rem_spec fits_float _ _ (canonU_unpack fits_float _ (widen_lt a ha)),
    rem_spec fits_bfloat _ _ (canonU_unpack fits_bfloat a ha), unpack_widen a ha,
    unpack_widen b hb, fin_remX_widen _ (rounds_roundE fits_float (by decide)).scale, bf_fin,
    remR_gen fits_bfloat (by decide) rounds_roundBf rneBf_zero a b ha hb]

/-- bfloat16 `fmul` as Apple GPUs compute it (`roundBf`). -/
theorem bf_mul (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin .mul .bfloat roundBf a b =
      bfOf (specBin .mul .float (a <<< 16) (b <<< 16)) (specBin .mul .bfloat a b) := by
  simp only [ieeeBin, specBin, FloatSpec.mul]
  rw [mul_spec fits_float _ _ (canonU_unpack fits_float _ (widen_lt a ha))
      (canonU_unpack fits_float _ (widen_lt b hb)),
    mul_spec fits_bfloat _ _ (canonU_unpack fits_bfloat a ha) (canonU_unpack fits_bfloat b hb),
    unpack_widen a ha, unpack_widen b hb,
    fin_mulX_widen _ (rounds_roundE fits_float (by decide)).scale, bf_fin,
    mulR_gen fits_bfloat (by decide) rounds_roundBf rneBf_zero a b ha hb]

/-! ## Truncation to an integer -/

theorem shr_mantissa (m n : Nat) :
    ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).mantissa = m / 2 ^ n := by
  cases n with
  | zero => simp [shr_zero]
  | succ n => rw [shr_eq]

theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e =
      s.apply (if e ≥ 0 then (m <<< e.toNat : Nat) else (m >>> (-e).toNat : Nat)) := by
  simp only [roundToInt, decreaseExponent, shiftToExponent,
    ExtendedMantissa.ofMantissaAndAccuracy, shr_mantissa]
  by_cases he : e ≥ 0
  · rw [ite_eq_left he, show (0 - (e - ((e - 0).toNat : Int))).toNat = 0 by omega,
      show (e - 0).toNat = e.toNat by omega]
    simp
  · rw [ite_eq_right he, show (e - 0).toNat = 0 by omega,
      show (0 - (e - ((0 : Nat) : Int))).toNat = (-e).toNat by omega]
    simp [Nat.shiftRight_eq_div_pow]

/-- Truncation toward zero (`fptosi`, `fptoui`, `air.convert` to integers) is the
specification's in every format, binary64 included. -/
theorem trunc_eq (k : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    truncI k a = FloatSpec.trunc k a := by
  have hk := FloatProof.fits k
  simp only [truncI, FloatSpec.trunc, neg_eq hk a]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  simp only [ua, na, ia, Bool.or_true, Bool.or_false, ite_true, ite_false, Bool.false_eq_true,
    FloatSpec.truncU, roundToInt_eq]
  · rw [ma]; split <;> simp
  · rw [ma, ea]
    cases fS (fmt k) a.toNat <;> by_cases he : e₁ ≥ 0 <;> simp [he, Sign.apply]

/-- `fptosi` / `fptoui` to `w` bits (LangRef): the truncated value in two's complement if it is in
range; poison (`none`) for NaN, infinities and values out of range. -/
def fptoiSpec (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) : Option UInt64 :=
  (FloatSpec.trunc k a).bind fun v =>
    let lo : Int := if signed then -2 ^ (w - 1) else 0
    let hi : Int := if signed then 2 ^ (w - 1) else 2 ^ w
    if lo ≤ v ∧ v < hi then some (intBits w v) else none

theorem fptoi_eq (signed : Bool) (w : Nat) (k : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fptoi signed w k a = fptoiSpec signed w k a := by
  rw [fptoi, fptoiSpec, ← trunc_eq k a ha]
  cases truncI k a with
  | none => rfl
  | some v => cases signed <;> simp

/-- `air.convert` from float to a `w`-bit integer (fp.air_float_to_int): the input, flushed as
`fz32` says, truncated and clamped to the destination range; NaN gives 0 and an infinity the
bound of its sign; to `bool` (`w = 1`), whether the input is not zero. -/
def fsatSpec (signed : Bool) (w : Nat) (k : FKind) (ftz : Bool) (a : UInt64) : UInt64 :=
  let x := FloatSpec.unpack k (fz32 k ftz a)
  let lo : Int := if signed then -2 ^ (w - 1) else 0
  let hi : Int := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  if w = 1 then (match x with | .zero _ => 0 | _ => 1) else
  intBits w (match x, FloatSpec.truncU x with
    | _, some v => max lo (min hi v)
    | .infinity .negative, none => lo
    | .infinity .positive, none => hi
    | _, none => 0)

theorem fsat_eq (signed : Bool) (w : Nat) (k : FKind) (ftz : Bool) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) : fsat signed w k ftz a = fsatSpec signed w k ftz a := by
  have hk := FloatProof.fits k
  have hb := fz32_lt ftz a ha
  simp only [fsat, fsatSpec]
  generalize fz32 k ftz a = b at hb ⊢
  rw [trunc_eq k b hb, FloatSpec.trunc, neg_eq hk b]
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, -⟩ |
    ⟨m, e, h, ub, nb, ib, zb, -⟩ <;>
  simp only [ub, nb, zb, FloatSpec.truncU, beq_iff_eq, ite_true, ite_false, Bool.false_eq_true]
  cases fS (fmt k) b.toNat <;> simp

end AIRLean.Sem.FloatProof.Rem
