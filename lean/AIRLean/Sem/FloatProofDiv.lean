import AIRLean.Sem.FloatProof2

/-!
# Division and square root

`divR` and `sqrtR` (`Sem/Float.lean`) are equal, bit for bit, to the specification's
`FloatSpec.div` and `FloatSpec.sqrt` in binary16, bfloat16 and binary32 (`div_eq`, `sqrt_eq`),
and, with Apple's bfloat16 rounding through binary32 (`roundBf`), to `bfOf` of the binary32 and
bfloat16 results (`bf_div`, `bf_sqrt`).

The executable computes a 38-bit-or-wider quotient or a 31-bit root with a sticky bit and rounds
it once. Both sides are brought to `rneN` of the same sticky form (`Xdiv`, `Xsq`): the
specification through `rwa_pack` and `rneN_class` (its accuracy class is the class of the
dropped bits, `div_class`, `sqrt_class`), the executable through `Rounds` (`div_leaf`,
`sqrt_leaf`). `isqrt_eq` shows the checked Newton root is `Nat.sqrt`.
-/

namespace AIRLean.Sem.FloatProof.Div
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof

/-! ## Integer square root -/

/-- `⌊√n⌋` is the `r` with `r² ≤ n < (r+1)²`. -/
theorem sqrt_unique {r n : Nat} (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) :
    n.sqrt = r := by
  have s1 := Nat.sqrt_le n
  have s2 := Nat.lt_succ_sqrt n
  rcases Nat.lt_trichotomy n.sqrt r with h | h | h
  · have := Nat.mul_le_mul (show n.sqrt + 1 ≤ r by omega) (show n.sqrt + 1 ≤ r by omega)
    simp only [Nat.succ_eq_add_one] at s2; omega
  · exact h
  · have := Nat.mul_le_mul (show r + 1 ≤ n.sqrt by omega) (show r + 1 ≤ n.sqrt by omega)
    omega

/-- `r < x` exactly when `n < x * x`, for `r = ⌊√n⌋`. -/
theorem sqrt_lt_iff (n x : Nat) : n.sqrt < x ↔ n < x * x := by
  have s1 := Nat.sqrt_le n
  have s2 := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at s2
  constructor
  · intro h
    have := Nat.mul_le_mul (show n.sqrt + 1 ≤ x by omega) (show n.sqrt + 1 ≤ x by omega)
    omega
  · intro h
    by_cases hx : x ≤ n.sqrt
    · have := Nat.mul_le_mul hx hx; omega
    · omega

/-- The executable's integer square root (Newton, checked, `Nat.sqrt` fallback) is `⌊√n⌋`. -/
theorem isqrt_eq (n : UInt64) : isqrt n = n.toNat.sqrt.toUInt64 := by
  unfold isqrt
  generalize (if n < 2 then n else isqrt.go n 64 ((1 : UInt64) <<< ((n.log2 >>> 1) + 1))) = r
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [UInt64.lt_iff_toNat_lt] at h1
    have h1' : r.toNat < 2 ^ 31 := by simpa using h1
    have hrr : (r * r).toNat = r.toNat * r.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt h1') (Nat.le_of_lt h1'))
        (by decide)
    have hr1 : (r + 1).toNat = r.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have hss : ((r + 1) * (r + 1)).toNat = (r.toNat + 1) * (r.toNat + 1) := by
      rw [UInt64.toNat_mul, hr1, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show r.toNat + 1 ≤ 2 ^ 31 by omega)
        (show r.toNat + 1 ≤ 2 ^ 31 by omega)) (by decide)
    rw [UInt64.le_iff_toNat_le, hrr] at h2
    rw [UInt64.lt_iff_toNat_lt, hss] at h3
    rw [sqrt_unique h2 h3]; simp
  · rfl


/-! ## Shared pieces -/

/-- The executable sign of a product or quotient. -/
abbrev sx (s₁ s₂ : Sign) : Bool := decide (s₁ = .negative) != decide (s₂ = .negative)

/-- `sx` is the sign of the specification's quotient. -/
theorem sOf_sx (s₁ s₂ : Sign) : sOf (sx s₁ s₂) = s₁ / s₂ := by cases s₁ <;> cases s₂ <;> rfl

/-- A finite value whose significand fits the executable's 24-bit paths. -/
def Small : UnpackedFloat → Prop
  | .finite _ m _ _ => m < 2 ^ 24
  | _ => True

/-- A decoded binary16, bfloat16 or binary32 operand is `Small`. -/
theorem small_unpack {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) : Small (FloatSpec.unpack k a) := by
  rcases classify hk a ha with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨m, e, h, hu, -, -, -, -, -, hc, -⟩ <;>
    rw [hu] <;> simp only [Small]
  exact canon_lt24 h24 hc

/-- `pack_zero` with the sign of a quotient. -/
theorem rneU_zero' (k : FKind) (s₁ s₂ : Sign) :
    rneU k (sx s₁ s₂) 0 0 = FloatSpec.pack k (.zero (s₁ / s₂)) := by
  simp only [rneU, rneN_zero, FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, sOf_sx]

/-- The executable's infinity with the sign of a quotient. -/
theorem infOf_sx {k : FKind} (hk : Fits k) (s₁ s₂ : Sign) :
    infOf k (sx s₁ s₂) = FloatSpec.pack k (.infinity (s₁ / s₂)) := by
  rw [← infOf_eq hk]; cases s₁ <;> cases s₂ <;> rfl

/-- `bfOf` keeps the bfloat16 NaN. -/
theorem bfOf_nan : bfOf (FloatSpec.pack .float .notANumber) (FloatSpec.pack .bfloat .notANumber) =
    FloatSpec.pack .bfloat .notANumber := by decide

/-- `bfOf` keeps a bfloat16 infinity. -/
theorem bfOf_inf (s : Sign) : bfOf (FloatSpec.pack .float (.infinity s))
    (FloatSpec.pack .bfloat (.infinity s)) = FloatSpec.pack .bfloat (.infinity s) := by
  cases s <;> decide

/-- Read `rwa_pack`-style results as `rneU`. -/
theorem pack_eq_rneU {k : FKind} (u : UnpackedFloat) (ng : Bool) (N : Nat) (E : Int)
    (h : (UnpackedFloat.pack (fmt k) u).toNat = rneN (fmt k) (sOf ng) N E) :
    FloatSpec.pack k u = rneU k ng N E := by
  simp only [FloatSpec.pack, rneU, h]

/-! ## Division -/

/-- The sticky form of `m1 * 2^K / m2`: twice the quotient, plus one when inexact. -/
def Xdiv (m1 m2 K : Nat) : Nat :=
  2 * (m1 * 2 ^ K / m2) + (if m1 * 2 ^ K % m2 = 0 then 0 else 1)

/-- `j ≥ 1` more quotient bits of `N / D` with a sticky bit are `Q * 2^(j+1) + y`, and `y`
compares with one half as the remainder `N % D` does with `D`. -/
theorem div_class (N D j : Nat) (hD : 0 < D) (hj : 1 ≤ j) :
    ∃ y, y < 2 ^ (j + 1) ∧ cOf y (2 ^ (j + 1)) = cOf (N % D) D ∧
      Xdiv N D j = N / D * 2 ^ (j + 1) + y := by
  have hN := Nat.div_add_mod N D
  generalize N / D = Q at hN
  generalize hRd : N % D = R at hN
  have hRD : R < D := by rw [← hRd]; exact Nat.mod_lt _ hD
  have hP := Nat.two_pow_pos j
  have hR := Nat.div_add_mod (R * 2 ^ j) D
  generalize R * 2 ^ j / D = t at hR
  generalize hR'd : R * 2 ^ j % D = R' at hR
  have hR'D : R' < D := by rw [← hR'd]; exact Nat.mod_lt _ hD
  have hNP : N * 2 ^ j = D * (Q * 2 ^ j + t) + R' :=
    calc N * 2 ^ j = (D * Q + R) * 2 ^ j := by rw [hN]
      _ = D * (Q * 2 ^ j) + R * 2 ^ j := by rw [Nat.add_mul, Nat.mul_assoc]
      _ = D * (Q * 2 ^ j) + (D * t + R') := by rw [hR]
      _ = D * (Q * 2 ^ j + t) + R' := by rw [Nat.mul_add, Nat.add_assoc]
  have hdiv : N * 2 ^ j / D = Q * 2 ^ j + t := by
    rw [hNP, Nat.mul_add_div hD, Nat.div_eq_of_lt hR'D, Nat.add_zero]
  have hmod : N * 2 ^ j % D = R' := by
    rw [hNP, Nat.mul_add_mod, Nat.mod_eq_of_lt hR'D]
  have ht : t < 2 ^ j := by
    have : R * 2 ^ j < D * 2 ^ j := Nat.mul_lt_mul_of_pos_right hRD hP
    have h2 : D * t ≤ R * 2 ^ j := by omega
    apply Nat.lt_of_not_le; intro hc
    have := Nat.mul_le_mul_left D hc
    omega
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ j = 2 * H := ⟨2 ^ (j - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hJ1 : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
  refine ⟨2 * t + (if R' = 0 then 0 else 1), ?_, ?_, ?_⟩
  · split <;> omega
  · -- the class of `y` is the class of `R / D`
    by_cases hR0 : R = 0
    · subst hR0
      have h0 : D * t = 0 ∧ R' = 0 := by simp at hR; omega
      have : t = 0 := by
        rcases Nat.mul_eq_zero.1 h0.1 with h | h
        · omega
        · exact h
      simp [cOf, this, h0.2]
    have hRP : R * 2 ^ j = D * t + R' := by omega
    have f1 : 2 * R < D ↔ 2 * (R * 2 ^ j) < D * 2 ^ j := by
      rw [← Nat.mul_assoc]; exact (Nat.mul_lt_mul_right hP).symm
    have f2 : 2 * R = D ↔ 2 * (R * 2 ^ j) = D * 2 ^ j := by
      rw [← Nat.mul_assoc]; exact (Nat.mul_right_cancel_iff hP).symm
    have f3 : 0 < R * 2 ^ j := Nat.mul_pos (by omega) hP
    have g0 : t = 0 → D * t = 0 := fun h => by rw [h, Nat.mul_zero]
    have g1 : t + 1 ≤ H → D * t + D ≤ D * H := fun h => by
      have := Nat.mul_le_mul_left D h; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have g2 : H + 1 ≤ t → D * H + D ≤ D * t := fun h => by
      have := Nat.mul_le_mul_left D h; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have g3 : t = H → D * t = D * H := fun h => by rw [h]
    have g4 : D * 2 ^ j = 2 * (D * H) := by rw [hH, Nat.mul_left_comm]
    rw [hJ1, hH]
    unfold cOf
    simp only [f1, f2, hR0, ite_false]
    generalize hb : (if R' = 0 then 0 else 1) = b
    have hb1 : b = 0 ↔ R' = 0 := by
      by_cases hr : R' = 0 <;> simp only [hr, ite_true, ite_false] at hb <;> omega
    have hb2 : b ≤ 1 := by
      by_cases hr : R' = 0 <;> simp only [hr, ite_true, ite_false] at hb <;> omega
    generalize R * 2 ^ j = RP at *
    generalize D * 2 ^ j = DP at *
    generalize D * t = Dt at *
    generalize D * H = DH at *
    by_cases h1 : t + 1 ≤ H
    · have := g1 h1
      have hy0 : ¬ (2 * t + b = 0) := by
        intro h; have := g0 (by omega); have := hb1.1 (by omega); omega
      simp only [hy0, show 2 * (2 * t + b) < 2 * (2 * H) by omega, show 2 * RP < DP by omega,
        ite_true, ite_false]
    · by_cases h2 : H + 1 ≤ t
      · have := g2 h2
        simp only [show ¬ (2 * t + b = 0) by omega, show ¬ 2 * (2 * t + b) < 2 * (2 * H) by omega,
          show ¬ 2 * (2 * t + b) = 2 * (2 * H) by omega, show ¬ 2 * RP < DP by omega,
          show ¬ 2 * RP = DP by omega, ite_false]
      · have := g3 (by omega)
        have hH1 : 1 ≤ H := by omega
        by_cases hR' : R' = 0
        · have := hb1.2 hR'
          simp only [show ¬ (2 * t + b = 0) by omega, show 2 * (2 * t + b) = 2 * (2 * H) by omega,
            show 2 * RP = DP by omega, Nat.lt_irrefl, ite_false, ite_true]
        · have : b = 1 := by have := mt hb1.1 hR'; omega
          simp only [show ¬ (2 * t + b = 0) by omega, show ¬ 2 * (2 * t + b) < 2 * (2 * H) by omega,
            show ¬ 2 * (2 * t + b) = 2 * (2 * H) by omega, show ¬ 2 * RP < DP by omega,
            show ¬ 2 * RP = DP by omega, ite_false]
  · unfold Xdiv; rw [hdiv, hmod, hJ1, Nat.mul_add]
    have : Q * (2 * 2 ^ j) = 2 * (Q * 2 ^ j) := by rw [Nat.mul_left_comm]
    rw [this]; split <;> omega

/-- The specification's quotient of two positive values (any representation), packed, is `rneN`
of the sticky form with `K` quotient bits, for `K` large enough. -/
theorem spec_div (f : Format) (s₁ s₂ : Sign) (m₁ m₂ : Nat) (e₁ e₂ : Int) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (K : Nat) (hK1 : 1 ≤ K)
    (hK : (f.mantissaBits : Int) + 1 + m₂.log2 - m₁.log2 ≤ K) :
    (UnpackedFloat.pack f (UnpackedFloat.div f (.finite s₁ m₁ e₁ h₁)
      (.finite s₂ m₂ e₂ h₂))).toNat = rneN f (s₁ / s₂) (Xdiv m₁ m₂ K) (e₁ - e₂ - K - 1) := by
  have hp := mantissaBits_ge f
  simp only [UnpackedFloat.div, divCore, Format.targetExponent, totalExponent]
  generalize hT : min (e₁ - e₂) (max ((m₁.log2 : Int) + 1 + e₁ - ((m₂.log2 : Int) + 1 + e₂) -
    f.mantissaBits) f.minExponent) = T
  generalize hsa : (e₁ - e₂ - T).toNat = sa
  rw [Nat.shiftLeft_eq]
  have hQ : T ≤ qN f (m₁ * 2 ^ sa / m₂) T := by
    unfold qN
    by_cases hm : T ≤ f.minExponent
    · omega
    · have hsa' : (f.mantissaBits : Int) + m₂.log2 ≤ m₁.log2 + sa := by omega
      have hlo := Nat.log2_self_le (Nat.ne_of_gt h₁)
      have hhi := @Nat.lt_log2_self m₂
      have h1 : 2 ^ (f.mantissaBits - 1) * m₂ ≤ m₁ * 2 ^ sa := by
        have a1 : 2 ^ (f.mantissaBits - 1) * m₂ ≤ 2 ^ (f.mantissaBits - 1) * 2 ^ (m₂.log2 + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hhi)
        have a2 : 2 ^ (m₁.log2 + sa) ≤ m₁ * 2 ^ sa := by
          rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hlo
        have a3 : 2 ^ (f.mantissaBits - 1 + (m₂.log2 + 1)) ≤ 2 ^ (m₁.log2 + sa) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [← Nat.pow_add] at a1
        omega
      have h2 : 2 ^ (f.mantissaBits - 1) ≤ m₁ * 2 ^ sa / m₂ := (Nat.le_div_iff_mul_le h₂).2 h1
      have h3 := (Nat.le_log2 (show m₁ * 2 ^ sa / m₂ ≠ 0 by
        have := Nat.two_pow_pos (f.mantissaBits - 1); omega)).2 h2
      omega
  rw [rwa_pack f _ _ _ _ hQ, accuracyOfFraction_c]
  have hsaK : sa + 1 ≤ K := by omega
  obtain ⟨y, hy, hc, hX⟩ := div_class (m₁ * 2 ^ sa) m₂ (K - sa) h₂ (by omega)
  have hXK : Xdiv m₁ m₂ K = Xdiv (m₁ * 2 ^ sa) m₂ (K - sa) := by
    unfold Xdiv; rw [Nat.mul_assoc, ← Nat.pow_add, show sa + (K - sa) = K by omega]
  rw [hXK, hX, ← hc, show e₁ - e₂ - K - 1 = T - ((K - sa + 1 : Nat) : Int) by omega,
    rneN_class f _ hQ (by omega) hy]

/-- What `divR` computes, on decoded operands: the special values, and `R` of the sticky form
of the quotient of two finite operands. -/
def divU (k : FKind) (R : Bool → Nat → Int → UInt64) : UnpackedFloat → UnpackedFloat → UInt64
  | .notANumber, _ => qnan k
  | _, .notANumber => qnan k
  | .infinity _, .infinity _ => qnan k
  | .infinity s₁, .zero s₂ => infOf k (sx s₁ s₂)
  | .infinity s₁, .finite s₂ .. => infOf k (sx s₁ s₂)
  | .zero s₁, .infinity s₂ => R (sx s₁ s₂) 0 0
  | .finite s₁ .., .infinity s₂ => R (sx s₁ s₂) 0 0
  | .zero _, .zero _ => qnan k
  | .finite s₁ .., .zero s₂ => infOf k (sx s₁ s₂)
  | .zero s₁, .finite s₂ .. => R (sx s₁ s₂) 0 0
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    R (sx s₁ s₂) (Xdiv m₁ m₂ (61 - m₁.log2)) (e₁ - e₂ - ((61 - m₁.log2 : Nat) : Int) - 1)

/-- The quotient of two significands below `2^24`, with its sticky bit. -/
theorem div_leaf {rnd : Rnd} {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (s : Bool)
    (ma mb : UInt64) (ea eb : Int) (ha0 : 0 < ma.toNat) (ha : ma.toNat < 2 ^ 24)
    (hb0 : 0 < mb.toNat) (hb : mb.toNat < 2 ^ 24) :
    rnd s ((ma <<< (62 - (ma.log2.toNat + 1)).toUInt64) / mb)
      (ea - ((62 - (ma.log2.toNat + 1) : Nat) : Int) - eb)
      ((ma <<< (62 - (ma.log2.toNat + 1)).toUInt64) % mb != 0) =
    R s (Xdiv ma.toNat mb.toNat (61 - ma.toNat.log2))
      (ea - eb - ((61 - ma.toNat.log2 : Nat) : Int) - 1) := by
  rw [log2_toNat]
  have hL := (Nat.log2_lt (show ma.toNat ≠ 0 by omega)).2 ha
  have hlo := Nat.log2_self_le (show ma.toNat ≠ 0 by omega)
  have hhi := @Nat.lt_log2_self ma.toNat
  rw [show 62 - (ma.toNat.log2 + 1) = 61 - ma.toNat.log2 by omega]
  generalize hK : 61 - ma.toNat.log2 = K
  have hA62 : ma.toNat * 2 ^ K < 2 ^ 62 := by
    have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos K)
    rw [← Nat.pow_add, show ma.toNat.log2 + 1 + K = 62 by omega] at this; exact this
  have hA : (ma <<< K.toUInt64).toNat = ma.toNat * 2 ^ K := by
    simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show K < 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hA61 : 2 ^ 61 ≤ ma.toNat * 2 ^ K := by
    have := Nat.mul_le_mul_right (2 ^ K) hlo
    rw [← Nat.pow_add, show ma.toNat.log2 + K = 61 by omega] at this; exact this
  have hq : ((ma <<< K.toUInt64) / mb).toNat = ma.toNat * 2 ^ K / mb.toNat := by
    rw [UInt64.toNat_div, hA]
  have hq29 : 2 ^ 29 ≤ ma.toNat * 2 ^ K / mb.toNat := by
    apply (Nat.le_div_iff_mul_le hb0).2
    have := Nat.mul_le_mul_left (2 ^ 29) (Nat.le_of_lt hb)
    have : 2 ^ 29 * 2 ^ 24 ≤ 2 ^ 61 := by decide
    omega
  have hq63 : ma.toNat * 2 ^ K / mb.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hr : ((ma <<< K.toUInt64) % mb).toNat = ma.toNat * 2 ^ K % mb.toNat := by
    rw [UInt64.toNat_mod, hA]
  unfold Xdiv
  by_cases h0 : ma.toNat * 2 ^ K % mb.toNat = 0
  · have : ((ma <<< K.toUInt64) % mb != 0) = false := by
      simp [← UInt64.toNat_inj, hr, h0]
    rw [this, hR.exact _ _ _ (by rw [hq]; exact hq63), hq, h0]
    simp only [ite_true, Nat.add_zero]
    rw [← hR.scale _ _ _ 1, Nat.pow_one]
    congr 1 <;> omega
  · have : ((ma <<< K.toUInt64) % mb != 0) = true := by
      simp [← UInt64.toNat_inj, hr, h0]
    rw [this, hR.sticky _ _ _ (by rw [hq]; exact hq29) (by rw [hq]; exact hq63), hq,
      ite_eq_right h0]
    congr 1; omega

/-- `divR` on bit patterns is `divU` of the decoded operands, for any rounding with `Rounds`. -/
theorem div_exec {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    divR k rnd a b = divU k R (FloatSpec.unpack k a) (FloatSpec.unpack k b) := by
  have hz : ∀ s, rnd s 0 0 false = R s 0 0 := fun s => hR.exact s 0 0 (by decide)
  simp only [divR, neg_eq hk a, neg_eq hk b]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, za, zb, Bool.or_true, Bool.or_false, ite_true, ite_false,
    Bool.false_eq_true, divU, hz]
  have := canon_lt24 h24 ca
  have := canon_lt24 h24 cb
  rw [div_leaf hR _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), ma, mb, ea, eb]

/-- With round-to-nearest-even into `k`, `divU` is the specification's division. -/
theorem div_specE {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24)
    (x y : UnpackedFloat) (hx : Small x) (hy : Small y) :
    divU k (rneU k) x y = FloatSpec.pack k (UnpackedFloat.div (fmt k) x y) := by
  rcases x with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (simp only [divU, UnpackedFloat.div]
       first | exact qnan_eq hk | exact infOf_sx hk _ _ | exact rneU_zero' k _ _)
    | skip
  simp only [divU]
  simp only [Small] at hx hy
  have := (Nat.log2_lt (show m₁ ≠ 0 by omega)).2 hx
  have := (Nat.log2_lt (show m₂ ≠ 0 by omega)).2 hy
  symm; apply pack_eq_rneU; rw [sOf_sx]
  exact spec_div _ _ _ _ _ _ _ h₁ h₂ _ (by omega) (by omega)

/-- Scaling both operands by `2^i` leaves the sticky quotient unchanged. -/
theorem Xdiv_scale (m₁ m₂ K i : Nat) :
    Xdiv (m₁ * 2 ^ i) (m₂ * 2 ^ i) K = Xdiv m₁ m₂ K := by
  unfold Xdiv
  have hP := Nat.two_pow_pos i
  rw [show m₁ * 2 ^ i * 2 ^ K = m₁ * 2 ^ K * 2 ^ i by rw [Nat.mul_right_comm],
    Nat.mul_div_mul_right _ _ hP, Nat.mul_mod_mul_right]
  simp [Nat.mul_eq_zero]

/-- With `roundBf`'s value function, `divU` is `bfOf` of the binary32 division of the same
values and of the bfloat16 division. -/
theorem div_specBf (x y : UnpackedFloat) (hx : Small x) (hy : Small y) :
    divU .bfloat rneBf x y = bfOf (FloatSpec.pack .float
      (UnpackedFloat.div (fmt .float) (widenU 16 x) (widenU 16 y)))
      (FloatSpec.pack .bfloat (UnpackedFloat.div (fmt .bfloat) x y)) := by
  rcases x with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    first
    | (simp only [divU, UnpackedFloat.div, widenU, rneBf_bfOf]
       first
       | (rw [bfOf_nan]; exact qnan_eq fits_bfloat)
       | (rw [bfOf_inf]; exact infOf_sx fits_bfloat _ _)
       | (rw [rneU_zero', rneU_zero']))
    | skip
  simp only [divU, widenU, rneBf_bfOf]
  simp only [Small] at hx hy
  have := (Nat.log2_lt (show m₁ ≠ 0 by omega)).2 hx
  have := (Nat.log2_lt (show m₂ ≠ 0 by omega)).2 hy
  have l₁ := log2_shiftLeft h₁ 16
  have l₂ := log2_shiftLeft h₂ 16
  rw [Nat.shiftLeft_eq] at l₁ l₂
  rw [pack_eq_rneU _ (sx s₁ s₂) _ _ (by
      rw [sOf_sx]
      exact spec_div _ _ _ _ _ _ _ _ _ (61 - m₁.log2) (by omega) (by
        rw [l₁, l₂]; simp [fmt, Format.mantissaBits]; omega)),
    pack_eq_rneU _ (sx s₁ s₂) _ _ (by
      rw [sOf_sx]
      exact spec_div _ _ _ _ _ _ _ _ _ (61 - m₁.log2) (by omega) (by
        simp [fmt, Format.mantissaBits]; omega)),
    Xdiv_scale]
  congr 2; omega

/-! ## Square root -/

/-- The sticky form of `√N`: twice the integer root, plus one when inexact. -/
def Xsq (N : Nat) : Nat := 2 * N.sqrt + (if N.sqrt * N.sqrt = N then 0 else 1)

/-- The accuracy core's `sqrtCore` gives the root of `n`. -/
def sqAcc (n : Nat) : Accuracy :=
  if n - n.sqrt * n.sqrt = 0 then .exact
  else .inexact (if n - n.sqrt * n.sqrt ≤ n.sqrt then .lt else .gt)

/-- `j ≥ 1` more bits of `√n` with a sticky bit are `⌊√n⌋ * 2^(j+1) + y`, and `y` compares with
one half as `sqrtCore`'s accuracy says (`√n` is never a half-integer). -/
theorem sqrt_class (n j : Nat) (hj : 1 ≤ j) :
    ∃ y, y < 2 ^ (j + 1) ∧ cOf y (2 ^ (j + 1)) = cAcc (sqAcc n) ∧
      Xsq (n * 2 ^ j * 2 ^ j) = n.sqrt * 2 ^ (j + 1) + y := by
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ j = 2 * H := ⟨2 ^ (j - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hH1 : 1 ≤ H := by have := Nat.two_pow_pos j; omega
  rw [show 2 ^ (j + 1) = 2 * 2 ^ j from Nat.pow_succ', hH]
  have s1 := Nat.sqrt_le n
  have s2 := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at s2
  unfold sqAcc Xsq
  generalize n.sqrt = a at *
  rw [show n * (2 * H) * (2 * H) = 4 * n * (H * H) by grind]
  generalize hN : 4 * n * (H * H) = N
  have L := sqrt_lt_iff N
  have B1 := Nat.sqrt_le N
  generalize N.sqrt = r at *
  have hHH : 0 < H * H := Nat.mul_pos (by omega) (by omega)
  have e0 : 2 * (a * H) * (2 * (a * H)) = 4 * (a * a) * (H * H) := by grind
  have e1 : (2 * (a * H) + H) * (2 * (a * H) + H) = (4 * (a * a) + 4 * a + 1) * (H * H) := by
    grind
  have e2 : (2 * (a * H) + 2 * H) * (2 * (a * H) + 2 * H) = 4 * ((a + 1) * (a + 1)) * (H * H) := by
    grind
  have rL : 2 * (a * H) ≤ r := by
    apply Nat.not_lt.1; rw [L, e0, ← hN]
    exact Nat.not_lt.2 (Nat.mul_le_mul_right _ (by omega))
  have rU : r < 2 * (a * H) + 2 * H := by
    rw [L, e2, ← hN]; exact Nat.mul_lt_mul_of_pos_right (by omega) hHH
  have K1 : r < 2 * (a * H) + H ↔ 4 * n < 4 * (a * a) + 4 * a + 1 := by
    rw [L, e1, ← hN, Nat.mul_lt_mul_right hHH]
  have K2 : (2 * (a * H) + H) * (2 * (a * H) + H) ≠ N := by
    rw [e1, ← hN]; intro h; have := Nat.eq_of_mul_eq_mul_right hHH h; omega
  have K3 : n ≠ a * a → 2 * (a * H) * (2 * (a * H)) ≠ N := by
    intro hn h; rw [e0, ← hN] at h; have := Nat.eq_of_mul_eq_mul_right hHH h; omega
  have K0 : n = a * a → r = 2 * (a * H) := by
    intro hn
    apply Nat.le_antisymm _ rL
    apply Nat.not_lt.1; intro h
    have h2 := Nat.mul_le_mul h h
    simp only [Nat.succ_eq_add_one] at h2
    have hNsq : N = 2 * (a * H) * (2 * (a * H)) := by rw [e0, ← hN, hn]
    have : 2 * (a * H) * (2 * (a * H)) < (2 * (a * H) + 1) * (2 * (a * H) + 1) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    omega
  have hEq : r = 2 * (a * H) → (r * r = N ↔ n = a * a) := by
    intro hr; rw [hr]; constructor
    · intro h; rw [e0, ← hN] at h; have := Nat.eq_of_mul_eq_mul_right hHH h; omega
    · intro h; rw [e0, ← hN, h]
  generalize hb : (if r * r = N then 0 else 1) = b
  have hb1 : b = 0 ↔ r * r = N := by
    by_cases h : r * r = N <;> simp only [h, ite_true, ite_false] at hb <;> simp [h] <;> omega
  have hb2 : b ≤ 1 := by
    by_cases h : r * r = N <;> simp only [h, ite_true, ite_false] at hb <;> omega
  refine ⟨2 * (r - 2 * (a * H)) + b, by omega, ?_, by
    rw [show a * (2 * (2 * H)) = 4 * (a * H) by grind]; omega⟩
  unfold cOf
  by_cases hex : n = a * a
  · have := K0 hex
    have : b = 0 := hb1.2 ((hEq this).2 hex)
    simp [hex, this, cAcc]; omega
  have hn0 : ¬ n - a * a = 0 := by omega
  by_cases hlt : n - a * a ≤ a
  · have hr := K1.2 (by omega)
    have hy0 : ¬ (2 * (r - 2 * (a * H)) + b = 0) := by
      intro h
      have hr0 : r = 2 * (a * H) := by omega
      exact K3 hex (by rw [← hr0]; exact hb1.1 (by omega))
    simp only [hy0, hn0, hlt, ite_false, ite_true, cAcc,
      show 2 * (2 * (r - 2 * (a * H)) + b) < 2 * (2 * H) by omega]
  · have hr := mt K1.1 (by omega)
    have hne : ¬ 2 * (2 * (r - 2 * (a * H)) + b) = 2 * (2 * H) := by
      intro h
      have hr0 : r = 2 * (a * H) + H := by omega
      exact K2 (by rw [← hr0]; exact hb1.1 (by omega))
    simp only [show ¬ (2 * (r - 2 * (a * H)) + b = 0) by omega, hn0, hlt, ite_false, cAcc, hne,
      show ¬ 2 * (2 * (r - 2 * (a * H)) + b) < 2 * (2 * H) by omega]

/-- The specification's square root of a positive value (any representation), packed, is `rneN`
of the sticky form of `√(m * 2^s)` for an even `e - s` and `s` large enough. -/
theorem spec_sqrt (f : Format) (m : Nat) (e : Int) (h : 0 < m) (s : Nat)
    (hpar : (e - s) % 2 = 0) (hs1 : 3 ≤ s) (hs2 : 2 * (f.mantissaBits : Int) + 1 ≤ m.log2 + s) :
    (UnpackedFloat.pack f (UnpackedFloat.sqrt f (.finite .positive m e h))).toNat =
      rneN f .positive (Xsq (m * 2 ^ s)) ((e - s) / 2 - 1) := by
  have hp := mantissaBits_ge f
  have hed : ∀ x : Int, x.ediv 2 = x / 2 := fun _ => rfl
  simp only [UnpackedFloat.sqrt, sqrtCore, Format.targetExponent, totalExponent, hed]
  generalize hT : min (e / 2) (max (((m.log2 : Int) + 1 + e + 1) / 2 - f.mantissaBits)
    f.minExponent) = T
  generalize hsh : (e - 2 * T).toNat = sh
  rw [Nat.shiftLeft_eq]
  have hQ : T ≤ qN f (m * 2 ^ sh).sqrt T := by
    unfold qN
    by_cases hm : T ≤ f.minExponent
    · omega
    · have hlo := Nat.log2_self_le (Nat.ne_of_gt h)
      have h1 : 2 ^ (f.mantissaBits - 1) * 2 ^ (f.mantissaBits - 1) ≤ m * 2 ^ sh := by
        rw [← Nat.pow_add]
        have a2 : 2 ^ (m.log2 + sh) ≤ m * 2 ^ sh := by
          rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hlo
        have a3 : 2 ^ (f.mantissaBits - 1 + (f.mantissaBits - 1)) ≤ 2 ^ (m.log2 + sh) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : 2 ^ (f.mantissaBits - 1) ≤ (m * 2 ^ sh).sqrt :=
        Nat.not_lt.1 (fun hc => Nat.not_lt.2 h1 ((sqrt_lt_iff _ _).1 hc))
      have h3 := (Nat.le_log2 (show (m * 2 ^ sh).sqrt ≠ 0 by
        have := Nat.two_pow_pos (f.mantissaBits - 1); omega)).2 h2
      omega
  have hw := rwa_pack f .positive _ T (sqAcc (m * 2 ^ sh)) hQ
  unfold sqAcc at hw
  rw [hw]
  obtain ⟨j, hj, hj1⟩ : ∃ j : Nat, s = sh + 2 * j ∧ 1 ≤ j := ⟨(s - sh) / 2, by omega, by omega⟩
  obtain ⟨y, hy, hc, hX⟩ := sqrt_class (m * 2 ^ sh) j hj1
  unfold sqAcc at hc
  rw [show m * 2 ^ s = m * 2 ^ sh * 2 ^ j * 2 ^ j by
      rw [hj, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega,
    hX, ← hc, show (e - s) / 2 - 1 = T - ((j + 1 : Nat) : Int) by omega,
    rneN_class f _ hQ (by omega) hy]

/-- The executable's shift of the significand before the integer root: `e - s` even, and
`√(m * 2^s)` with 30 or 31 bits. -/
def sqS (m : Nat) (e : Int) : Nat :=
  if (e - ((61 - m.log2 : Nat) : Int)) % 2 = 0 then 61 - m.log2 else 60 - m.log2

/-- `sqS` makes the exponent even, as `UnpackedFloat.sqrt` needs. -/
theorem sqS_par (m : Nat) (e : Int) (hm : m.log2 < 61) : (e - sqS m e) % 2 = 0 := by
  unfold sqS; split <;> omega

/-- What `sqrtR` computes, on the decoded operand. -/
def sqrtU (k : FKind) (R : Bool → Nat → Int → UInt64) : UnpackedFloat → UInt64
  | .notANumber => qnan k
  | .infinity .positive => infOf k false
  | .infinity .negative => qnan k
  | .zero s => R (decide (s = .negative)) 0 0
  | .finite .negative .. => qnan k
  | .finite .positive m e _ => R false (Xsq (m * 2 ^ sqS m e)) ((e - sqS m e) / 2 - 1)

/-- The integer root of a significand shifted to 61 or 62 bits, with its sticky bit. -/
theorem sqrt_leaf {rnd : Rnd} {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (m : UInt64)
    (e : Int) (s : Nat) (h0 : 0 < m.toNat) (hs1 : 60 ≤ m.toNat.log2 + s)
    (hs2 : m.toNat.log2 + s ≤ 61) :
    rnd false (isqrt (m <<< s.toUInt64)) ((e - s) / 2)
      (isqrt (m <<< s.toUInt64) * isqrt (m <<< s.toUInt64) != m <<< s.toUInt64) =
    R false (Xsq (m.toNat * 2 ^ s)) ((e - s) / 2 - 1) := by
  have hlo := Nat.log2_self_le (show m.toNat ≠ 0 by omega)
  have hhi := @Nat.lt_log2_self m.toNat
  have hM62 : m.toNat * 2 ^ s < 2 ^ 62 := by
    have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos s)
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hM60 : 2 ^ 60 ≤ m.toNat * 2 ^ s := by
    have := Nat.mul_le_mul_right (2 ^ s) hlo
    rw [← Nat.pow_add] at this
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) this
  have hM : (m <<< s.toUInt64).toNat = m.toNat * 2 ^ s := by
    simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s < 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [isqrt_eq, hM]
  generalize m <<< s.toUInt64 = M at hM
  generalize m.toNat * 2 ^ s = n at hM hM60 hM62
  have r31 : n.sqrt < 2 ^ 31 := (sqrt_lt_iff _ _).2 (by omega)
  have r30 : 2 ^ 30 ≤ n.sqrt := Nat.not_lt.1 (fun h => by have := (sqrt_lt_iff _ _).1 h; omega)
  have hr : n.sqrt.toUInt64.toNat = n.sqrt := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hrr : (n.sqrt.toUInt64 * n.sqrt.toUInt64).toNat = n.sqrt * n.sqrt := by
    rw [UInt64.toNat_mul, hr, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt r31) (Nat.le_of_lt r31)) (by decide)
  unfold Xsq
  by_cases hex : n.sqrt * n.sqrt = n
  · have : (n.sqrt.toUInt64 * n.sqrt.toUInt64 != M) = false := by
      simp [← UInt64.toNat_inj, hrr, hM, hex]
    rw [this, hR.exact _ _ _ (by omega), hr]
    simp only [hex, ite_true, Nat.add_zero]
    rw [← hR.scale _ _ _ 1, Nat.pow_one]
    congr 1 <;> omega
  · have : (n.sqrt.toUInt64 * n.sqrt.toUInt64 != M) = true := by
      simp [← UInt64.toNat_inj, hrr, hM, hex]
    rw [this, hR.sticky _ _ _ (by omega) (by omega), hr, ite_eq_right hex]

/-- `sqrtR` on bit patterns is `sqrtU` of the decoded operand, for any rounding with `Rounds`. -/
theorem sqrt_exec {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) : sqrtR k rnd a = sqrtU k R (FloatSpec.unpack k a) := by
  have hz : ∀ s, rnd s 0 0 false = R s 0 0 := fun s => hR.exact s 0 0 (by decide)
  simp only [sqrtR, neg_eq hk a]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m, e, h, ua, na, ia, za, ma, ea, ca, -⟩ <;> rw [ua] <;>
    simp only [na, ia, za, ite_true, ite_false, Bool.false_eq_true, sqrtU, hz]
  · have hi := inf_self hk a ha ia
    revert hi
    cases fS (fmt k) a.toNat <;> intro hi
    · simp only [decide_true, ite_true]
    · simp only
      rw [hi, ← infOf_eq hk]; rfl
  · have hm := canon_lt24 h24 ca
    have hL := (Nat.log2_lt (show m ≠ 0 by omega)).2 hm
    cases fS (fmt k) a.toNat
    · simp only [decide_true, ite_true]
    simp only
    rw [log2_toNat, ma, ea]
    have hs : (if ((e - (62 - ((m.log2 : Int) + 1))) % 2 == 0) = true then
        62 - ((m.log2 : Int) + 1) else 62 - ((m.log2 : Int) + 1) - 1) = (sqS m e : Int) := by
      unfold sqS
      by_cases hp : (e - (62 - ((m.log2 : Int) + 1))) % 2 = 0
      · rw [ite_eq_left (by simpa using hp), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (by simpa using hp), ite_eq_right (by omega)]; omega
    rw [hs, Int.toNat_natCast, ← ma]
    have := sqS_par m e (by omega)
    exact sqrt_leaf hR _ e _ (by omega) (by rw [ma]; unfold sqS; split <;> omega)
      (by rw [ma]; unfold sqS; split <;> omega)

/-- With round-to-nearest-even into `k`, `sqrtU` is the specification's square root. -/
theorem sqrt_specE {k : FKind} (hk : Fits k) (h24 : (fmt k).mantissaBits ≤ 24)
    (x : UnpackedFloat) (hx : Small x) :
    sqrtU k (rneU k) x = FloatSpec.pack k (UnpackedFloat.sqrt (fmt k) x) := by
  rcases x with (_ | _) | _ | s | ⟨(_ | _), m, e, h⟩ <;>
    first | exact infOf_eq hk .positive | exact qnan_eq hk | exact (pack_zero s).symm | skip
  simp only [Small] at hx
  have := (Nat.log2_lt (show m ≠ 0 by omega)).2 hx
  symm; apply pack_eq_rneU
  exact spec_sqrt _ _ _ h _ (sqS_par m e (by omega)) (by unfold sqS; split <;> omega)
    (by unfold sqS; split <;> omega)

/-- With `roundBf`'s value function, `sqrtU` is `bfOf` of the binary32 root of the same value
and of the bfloat16 root. -/
theorem sqrt_specBf (x : UnpackedFloat) (hx : Small x) :
    sqrtU .bfloat rneBf x = bfOf (FloatSpec.pack .float (UnpackedFloat.sqrt (fmt .float)
      (widenU 16 x))) (FloatSpec.pack .bfloat (UnpackedFloat.sqrt (fmt .bfloat) x)) := by
  rcases x with (_ | _) | _ | s | ⟨(_ | _), m, e, h⟩ <;>
    first
    | exact (bfOf_inf .positive).symm
    | exact (bfOf_nan).symm
    | (simp only [sqrtU, rneBf_bfOf, widenU, UnpackedFloat.sqrt]; rw [← pack_zero, ← pack_zero])
    | skip
  simp only [Small] at hx
  have := (Nat.log2_lt (show m ≠ 0 by omega)).2 hx
  have l := log2_shiftLeft h 16
  rw [Nat.shiftLeft_eq] at l
  have hsq : 60 ≤ m.log2 + sqS m e ∧ m.log2 + sqS m e ≤ 61 := by
    unfold sqS; split <;> omega
  have hpar := sqS_par m e (by omega)
  simp only [sqrtU, rneBf_bfOf, widenU]
  rw [pack_eq_rneU (k := .float) _ false (Xsq (m * 2 ^ sqS m e)) ((e - sqS m e) / 2 - 1),
    pack_eq_rneU (k := .bfloat) _ false (Xsq (m * 2 ^ sqS m e)) ((e - sqS m e) / 2 - 1)]
  · exact spec_sqrt (fmt .bfloat) _ _ h _ hpar (by omega)
      (by simp only [fmt, Format.mantissaBits]; omega)
  · have := spec_sqrt (fmt .float) (m * 2 ^ 16) (e - ((16 : Nat) : Int))
      (Nat.mul_pos h (Nat.two_pow_pos 16)) (sqS m e - 16)
      (by omega) (by omega) (by rw [l]; simp only [fmt, Format.mantissaBits]; omega)
    rw [Nat.mul_assoc, ← Nat.pow_add, show 16 + (sqS m e - 16) = sqS m e by omega,
      show e - ((16 : Nat) : Int) - ((sqS m e - 16 : Nat) : Int) = e - sqS m e by omega] at this
    exact this

/-! ## Division: results -/

/-- `fdiv` of the IEEE core in binary16, bfloat16 and binary32 is the specification's. -/
theorem div_eq (k : FKind) (hk : k ≠ .double) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) : ieeeBin .div k (roundE k) a b = specBin .div k a b := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> first | decide | exact absurd rfl hk
  simp only [ieeeBin, specBin, FloatSpec.div]
  rw [div_exec (fits k) h24 (rounds_roundE (fits k) h24) a b ha hb,
    div_specE (fits k) h24 _ _ (small_unpack (fits k) h24 a ha) (small_unpack (fits k) h24 b hb)]

/-- bfloat16 `fdiv` as Apple GPUs compute it (through binary32, `roundBf`): the binary32
quotient of the widened operands decides a flush to zero, otherwise the bfloat16 quotient. -/
theorem bf_div (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin .div .bfloat roundBf a b =
      bfOf (specBin .div .float (a <<< 16) (b <<< 16)) (specBin .div .bfloat a b) := by
  simp only [ieeeBin, specBin, FloatSpec.div]
  rw [div_exec fits_bfloat (by decide) rounds_roundBf a b ha hb, unpack_widen a ha,
    unpack_widen b hb, div_specBf _ _ (small_unpack fits_bfloat (by decide) a ha)
      (small_unpack fits_bfloat (by decide) b hb)]

/-! ## Square root: results -/

/-- `fsqrt` of the IEEE core in binary16, bfloat16 and binary32 is the specification's. -/
theorem sqrt_eq (k : FKind) (hk : k ≠ .double) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    sqrtR k (roundE k) a = FloatSpec.sqrt k a := by
  have h24 : (fmt k).mantissaBits ≤ 24 := by cases k <;> first | decide | exact absurd rfl hk
  rw [sqrt_exec (fits k) h24 (rounds_roundE (fits k) h24) a ha,
    sqrt_specE (fits k) h24 _ (small_unpack (fits k) h24 a ha)]
  rfl

/-- bfloat16 `fsqrt` as Apple GPUs compute it (through binary32, `roundBf`): the binary32 root
of the widened operand decides a flush to zero, otherwise the bfloat16 root. -/
theorem bf_sqrt (a : UInt64) (ha : a.toNat < 2 ^ 16) :
    sqrtR .bfloat roundBf a =
      bfOf (FloatSpec.sqrt .float (a <<< 16)) (FloatSpec.sqrt .bfloat a) := by
  rw [sqrt_exec fits_bfloat (by decide) rounds_roundBf a ha,
    sqrt_specBf _ (small_unpack fits_bfloat (by decide) a ha)]
  simp only [FloatSpec.sqrt, unpack_widen a ha]

end AIRLean.Sem.FloatProof.Div
