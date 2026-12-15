import AIRLean.Sem.FloatProof2

/-!
# Addition and fused multiply-add equal the specification

`addFin` adds two finite operands exactly when the aligned sum fits 63 bits and otherwise keeps
63 bits and a sticky bit. `addFin_eq` shows that either way it rounds the exact signed sum, for any
rounding `rnd` that rounds as `R` (`Rounds`) and where `R` cannot tell dropped bits from a sticky
bit (`StickyInv`). `addR_sem` and `fmaR_sem` lift this to the special values (`addSemU`,
`fmaSemU`); `add_spec` and `fma_spec` show that the specification's `UnpackedFloat.add` and
`FloatSpec.fmaU` are the same functions with round-to-nearest-even. Hence `add_eq`, `sub_eq` and
`fma_eq` for binary16, bfloat16 and binary32.

For Apple's bfloat16 arithmetic, rounded through binary32, `addSemU` and `fmaSemU` are invariant
under widening the operands' significands and commute with the map from a binary32 result to the
bfloat16 one: `bf_add`, `bf_sub` (rounding `roundBf`) and `fma_bf` (the `Float.fma` rounding
`viaF32`, with the operands flushed when the module flushes denormals).
-/

namespace AIRLean.Sem.FloatProof.Add
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof

/-! ## `UInt64` shifts and masks -/

theorem shl_toNat (A : UInt64) (s : Nat) (hs : s < 64) (h : A.toNat * 2 ^ s < 2 ^ 64) :
    (A <<< s.toUInt64).toNat = A.toNat * 2 ^ s := by
  simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h]

theorem shr_toNat (B : UInt64) (d : Nat) (hd : d < 64) :
    (B >>> d.toUInt64).toNat = B.toNat / 2 ^ d := by
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt hd]

theorem mask_toNat (B : UInt64) (d : Nat) (hd : d < 64) :
    (B &&& ((1 : UInt64) <<< d.toUInt64 - 1)).toNat = B.toNat % 2 ^ d := by
  have hp : ((1 : UInt64) <<< d.toUInt64).toNat = 2 ^ d := by
    rw [shl_toNat 1 d hd (by simp; exact Nat.pow_lt_pow_right (by decide) hd), UInt64.toNat_one,
      Nat.one_mul]
  have h1 : (1 : UInt64) ≤ (1 : UInt64) <<< d.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hp]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ h1, hp]
  simp

/-! ## The exact sum, rounded by a function of the value -/

/-- `R` applied to the signed integer `S` at exponent `E`; a zero sum is `+0` (`R false 0 0`), as
in `UnpackedFloat.add` (`normalize`) and in `addFin`. -/
def ofSum (R : Bool → Nat → Int → UInt64) (S E : Int) : UInt64 :=
  if S = 0 then R false 0 0 else if 0 < S then R false S.toNat E else R true (-S).toNat E

/-- A value strictly between `N` and `N + 1` units, with `N` of at least 30 bits, rounds like its
sticky form `N + 1/2`. -/
def StickyInv (R : Bool → Nat → Int → UInt64) : Prop :=
  ∀ (ng : Bool) (N J y : Nat) (E : Int), 2 ^ 29 ≤ N → 0 < y → y < 2 ^ J →
    R ng (N * 2 ^ J + y) (E - J) = R ng (2 * N + 1) (E - 1)

theorem sticky_rneU {k : FKind} (hp : (fmt k).mantissaBits ≤ 24) : StickyInv (rneU k) := by
  intro ng N J y E h29 hy0 hy
  simp only [rneU]
  rw [rneN_sticky _ _ _ hy0 hy]
  have : 29 ≤ N.log2 := (Nat.le_log2 (by omega)).2 h29
  unfold qN; omega

theorem ofSum_same (R : Bool → Nat → Int → UInt64) (s : Bool) (n m : Nat) (E : Int)
    (h : 0 < n + m) :
    ofSum R ((sOf s).apply (n : Int) + (sOf s).apply (m : Int)) E = R s (n + m) E := by
  cases s <;> simp only [ofSum, sOf, Sign.apply, Bool.false_eq_true, ite_true, ite_false] <;>
    repeat' split
  all_goals first | (exfalso; omega) | (congr 1 <;> omega)

theorem ofSum_opp (R : Bool → Nat → Int → UInt64) (s t : Bool) (hst : s ≠ t) (n m : Nat)
    (E : Int) (h : m < n) :
    ofSum R ((sOf s).apply (n : Int) + (sOf t).apply (m : Int)) E = R s (n - m) E := by
  cases s <;> cases t <;> simp only [ne_eq, not_true_eq_false] at hst <;>
    simp only [ofSum, sOf, Sign.apply, Bool.false_eq_true, ite_true, ite_false] <;>
    repeat' split
  all_goals first | (exfalso; omega) | (congr 1 <;> omega)

theorem ofSum_zero (R : Bool → Nat → Int → UInt64) (s t : Bool) (hst : s ≠ t) (n : Nat)
    (E : Int) : ofSum R ((sOf s).apply (n : Int) + (sOf t).apply (n : Int)) E = R false 0 0 := by
  cases s <;> cases t <;> simp only [ne_eq, not_true_eq_false] at hst <;>
    simp only [ofSum, sOf, Sign.apply, Bool.false_eq_true, ite_true, ite_false] <;>
    repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem ofSum_scale (R : Bool → Nat → Int → UInt64) (hR : ∀ ng N E (j : Nat),
      R ng (N * 2 ^ j) (E - j) = R ng N E) (S E : Int) (t : Nat) :
    ofSum R (S * 2 ^ t) (E - t) = ofSum R S E := by
  have hp : (0 : Int) < 2 ^ t := Int.pow_pos (by decide)
  unfold ofSum
  by_cases h0 : S = 0
  · simp [h0]
  have h1 : ¬ S * 2 ^ t = 0 := Int.mul_ne_zero h0 (by omega)
  simp only [h0, h1, ite_false]
  have hc : ((2 ^ t : Int)).toNat = 2 ^ t := by
    rw [show (2 : Int) ^ t = ((2 ^ t : Nat) : Int) by simp, Int.toNat_natCast]
  by_cases h2 : 0 < S
  · have h3 : 0 < S * 2 ^ t := Int.mul_pos h2 hp
    simp only [h2, h3, ite_true]
    rw [← hR false S.toNat E t, Int.toNat_mul (by omega) (by omega), hc]
  · have h3 : ¬ 0 < S * 2 ^ t := fun h => h2 (Int.pos_of_mul_pos_left h (by omega))
    simp only [h2, h3, ite_false]
    rw [← hR true (-S).toNat E t, ← Int.neg_mul, Int.toNat_mul (by omega) (by omega), hc]

/-! ## `addFin` -/

section addFin
variable {rnd : Rnd} {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (hS : StickyInv R)
include hR hS

omit hR hS in
theorem toNat_sub {U V : UInt64} (h : V.toNat ≤ U.toNat) : (U - V).toNat = U.toNat - V.toNat :=
  UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h)

omit hR hS in
theorem toNat_add_lt {U V : UInt64} (h : U.toNat + V.toNat < 2 ^ 64) :
    (U + V).toNat = U.toNat + V.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- `addFin` when `a` has the larger exponent: the exact sum (at `b`'s exponent) rounded by `R`. -/
theorem addFin_core (sa sb : Bool) (ma mb : UInt64) (ea eb : Int) (h1 : 0 < ma.toNat)
    (h1' : ma.toNat < 2 ^ 50) (h2 : 0 < mb.toNat) (h2' : mb.toNat < 2 ^ 50) (he : eb ≤ ea) :
    addFin rnd sa ma ea sb mb eb =
      ofSum R ((sOf sa).apply ((ma.toNat * 2 ^ (ea - eb).toNat : Nat) : Int) +
        (sOf sb).apply (mb.toNat : Int)) eb := by
  have hz1 : (ma == 0) = false := by simp [← UInt64.toNat_inj]; omega
  have hz2 : (mb == 0) = false := by simp [← UInt64.toNat_inj]; omega
  simp only [addFin, hz1, hz2, Bool.false_eq_true, ite_false, show ¬ ea < eb by omega,
    log2_toNat]
  have hlo := Nat.log2_self_le (show ma.toNat ≠ 0 by omega)
  have hhi := @Nat.lt_log2_self ma.toNat
  generalize hd : (ea - eb).toNat = d
  generalize hL : ma.toNat.log2 = L at hlo hhi
  have hL50 : L < 50 := by
    have := Nat.lt_of_le_of_lt hlo h1'
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
  by_cases hex : L + 1 + d ≤ 62
  · rw [ite_eq_left hex]
    have hlt : ma.toNat * 2 ^ d < 2 ^ 62 := by
      calc ma.toNat * 2 ^ d < 2 ^ (L + 1) * 2 ^ d :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
        _ = 2 ^ (L + 1 + d) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hex
    have hX := shl_toNat ma d (by omega) (by omega)
    generalize ma <<< d.toUInt64 = X at hX ⊢
    rw [← hX]
    by_cases hs : sa = sb
    · subst hs
      simp only [beq_self_eq_true, ite_true]
      rw [hR.exact _ _ _ (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega),
        ofSum_same _ _ _ _ _ (by omega)]
    · have hb : (sa == sb) = false := by simpa using hs
      simp only [hb, Bool.false_eq_true, ite_false, gt_iff_lt, UInt64.lt_iff_toNat_lt]
      rcases Nat.lt_trichotomy mb.toNat X.toNat with h | h | h
      · rw [ite_eq_left h, hR.exact _ _ _ (by rw [toNat_sub (by omega)]; omega),
          toNat_sub (by omega), ofSum_opp _ _ _ hs _ _ _ h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hR.exact _ _ _ (by simp), h,
          ofSum_zero _ _ _ hs]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_left h,
          hR.exact _ _ _ (by rw [toNat_sub (by omega)]; omega),
          toNat_sub (by omega), Int.add_comm, ofSum_opp _ _ _ (Ne.symm hs) _ _ _ h]
  · rw [ite_eq_right hex]
    generalize hs : 62 - (L + 1) = s
    have hsd : s < d := by omega
    have hXlo : 2 ^ 61 ≤ ma.toNat * 2 ^ s := by
      calc 2 ^ 61 = 2 ^ L * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hlo
    have hXhi : ma.toNat * 2 ^ s < 2 ^ 62 := by
      calc ma.toNat * 2 ^ s < 2 ^ (L + 1) * 2 ^ s :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
        _ = 2 ^ 62 := by rw [← Nat.pow_add]; congr 1; omega
    have hX := shl_toNat ma s (by omega) (by omega)
    generalize ma <<< s.toUInt64 = X at hX ⊢
    generalize hd' : d - s = d'
    have hYn :
        (if d' ≥ 64 then (0 : UInt64) else mb >>> d'.toUInt64).toNat = mb.toNat / 2 ^ d' := by
      split
      · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h2' (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      · rw [shr_toNat _ _ (by omega)]
    have hst : (if d' ≥ 64 then true else mb &&& ((1 : UInt64) <<< d'.toUInt64 - 1) != 0) =
        decide (mb.toNat % 2 ^ d' ≠ 0) := by
      split
      · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2' (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp; omega
      · rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, mask_toNat _ _ (by omega)]
        simp
    generalize (if d' ≥ 64 then (0 : UInt64) else mb >>> d'.toUInt64) = Y at hYn ⊢
    generalize (if d' ≥ 64 then true else mb &&& ((1 : UInt64) <<< d'.toUInt64 - 1) != 0) = st
      at hst ⊢
    have hdm := Nat.div_add_mod mb.toNat (2 ^ d')
    have hyl := Nat.mod_lt mb.toNat (Nat.two_pow_pos d')
    have hYle : mb.toNat / 2 ^ d' ≤ mb.toNat := Nat.div_le_self _ _
    generalize mb.toNat / 2 ^ d' = Yn at hYn hdm hYle
    generalize mb.toNat % 2 ^ d' = y at hst hdm hyl
    -- the value: `ma * 2^d = X * 2^d'`, at `eb = (ea - s) - d'`
    have hn : ma.toNat * 2 ^ d = X.toNat * 2 ^ d' := by
      rw [hX, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hE : eb = ea - (s : Int) - (d' : Int) := by omega
    rw [hn, hE]
    have hP := Nat.two_pow_pos d'
    rw [Nat.mul_comm (2 ^ d') Yn] at hdm
    by_cases hs : sa = sb
    · subst hs
      simp only [beq_self_eq_true, ite_true]
      have hsum : (X + Y).toNat = X.toNat + Yn := by rw [toNat_add_lt (by omega), hYn]
      rw [ofSum_same _ _ _ _ _ (by omega)]
      by_cases hy0 : y = 0
      · subst hy0
        simp only [ne_eq, not_true_eq_false, decide_false] at hst
        subst hst
        rw [hR.exact _ _ _ (by omega), hsum, ← hR.scale sa _ _ d',
          show X.toNat * 2 ^ d' + mb.toNat = (X.toNat + Yn) * 2 ^ d' by rw [Nat.add_mul]; omega]
      · simp only [ne_eq, hy0, not_false_eq_true, decide_true] at hst
        subst hst
        rw [hR.sticky _ _ _ (by omega) (by omega), hsum, ← hS sa _ d' y _ (by omega) (by omega) hyl,
          show X.toNat * 2 ^ d' + mb.toNat = (X.toNat + Yn) * 2 ^ d' + y by rw [Nat.add_mul]; omega]
    · have hb : (sa == sb) = false := by simpa using hs
      simp only [hb, Bool.false_eq_true, ite_false]
      have hlt : mb.toNat < X.toNat * 2 ^ d' := by
        have := Nat.mul_le_mul_left X.toNat (show 2 ≤ 2 ^ d' from
          Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ d' by omega)))
        omega
      rw [ofSum_opp _ _ _ hs _ _ _ hlt]
      obtain ⟨c, hc⟩ : ∃ c, X.toNat = Yn + 1 + c := ⟨X.toNat - Yn - 1, by omega⟩
      have hm : X.toNat * 2 ^ d' = Yn * 2 ^ d' + 2 ^ d' + c * 2 ^ d' := by
        rw [hc, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      by_cases hy0 : y = 0
      · subst hy0
        simp only [ne_eq, not_true_eq_false, decide_false] at hst
        subst hst
        simp only [Bool.false_eq_true, ite_false]
        have hd1 : (X - Y - 0).toNat = X.toNat - Yn := by
          rw [UInt64.sub_zero, toNat_sub (by omega), hYn]
        rw [hR.exact _ _ _ (by omega), hd1, ← hR.scale sa _ _ d',
          show X.toNat * 2 ^ d' - mb.toNat = (X.toNat - Yn) * 2 ^ d' by
            rw [show X.toNat - Yn = 1 + c by omega, Nat.add_mul, Nat.one_mul]; omega]
      · simp only [ne_eq, hy0, not_false_eq_true, decide_true] at hst
        subst hst
        simp only [ite_true]
        have hd1 : (X - Y - 1).toNat = c := by
          rw [toNat_sub (by rw [toNat_sub (by omega)]; simp; omega), toNat_sub (by omega), hYn]
          simp; omega
        rw [hR.sticky _ _ _ (by omega) (by omega), hd1,
          ← hS sa _ d' (2 ^ d' - y) _ (by omega) (by omega) (by omega),
          show X.toNat * 2 ^ d' - mb.toNat = c * 2 ^ d' + (2 ^ d' - y) by omega]

omit hR hS in
theorem addFin_swap (sa sb : Bool) (ma mb : UInt64) (ea eb : Int) (h1 : 0 < ma.toNat)
    (h2 : 0 < mb.toNat) (h : ea < eb) :
    addFin rnd sa ma ea sb mb eb = addFin rnd sb mb eb sa ma ea := by
  have hz1 : (ma == 0) = false := by simp [← UInt64.toNat_inj]; omega
  have hz2 : (mb == 0) = false := by simp [← UInt64.toNat_inj]; omega
  simp only [addFin, hz1, hz2, h, show ¬ eb < ea by omega, Bool.false_eq_true, ite_false,
    ite_true]

/-- `addFin` on two non-zero significands below `2^50` is the exact sum at the smaller exponent,
rounded by `R` (`+0` for a zero sum). -/
theorem addFin_eq (sa sb : Bool) (ma mb : UInt64) (ea eb : Int) (h1 : 0 < ma.toNat)
    (h1' : ma.toNat < 2 ^ 50) (h2 : 0 < mb.toNat) (h2' : mb.toNat < 2 ^ 50) :
    addFin rnd sa ma ea sb mb eb =
      ofSum R ((sOf sa).apply ((ma.toNat * 2 ^ (ea - min ea eb).toNat : Nat) : Int) +
        (sOf sb).apply ((mb.toNat * 2 ^ (eb - min ea eb).toNat : Nat) : Int)) (min ea eb) := by
  by_cases h : ea < eb
  · rw [addFin_swap sa sb ma mb ea eb h1 h2 h, addFin_core hR hS sb sa mb ma eb ea h2 h2' h1 h1'
      (by omega), Int.min_eq_left (by omega), Int.sub_self, Int.toNat_zero, Nat.pow_zero,
      Nat.mul_one, Int.add_comm]
  · rw [addFin_core hR hS sa sb ma mb ea eb h1 h1' h2 h2' (by omega), Int.min_eq_right (by omega),
      Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]

end addFin

/-! ## Addition as a function of the operands' values -/

/-- `UnpackedFloat.add` with the final rounding left to `R`: NaN and infinities as IEEE, a zero
sum `+0` unless both operands are `-0`, a non-zero operand plus a zero rounded on its own, and
two finite operands summed exactly at the smaller exponent. -/
def addSemU (k : FKind) (R : Bool → Nat → Int → UInt64) : UnpackedFloat → UnpackedFloat → UInt64
  | .notANumber, _ => qnan k
  | _, .notANumber => qnan k
  | .infinity s₁, .infinity s₂ =>
    if s₁ = s₂ then infOf k (decide (s₁ = .negative)) else qnan k
  | .infinity s, _ => infOf k (decide (s = .negative))
  | _, .infinity s => infOf k (decide (s = .negative))
  | .zero s₁, .zero s₂ => R (decide (s₁ = .negative) && decide (s₂ = .negative)) 0 0
  | .zero _, .finite s m e _ => R (decide (s = .negative)) m e
  | .finite s m e _, .zero _ => R (decide (s = .negative)) m e
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    ofSum R (s₁.apply ((m₁ * 2 ^ (e₁ - min e₁ e₂).toNat : Nat) : Int) +
      s₂.apply ((m₂ * 2 ^ (e₂ - min e₁ e₂).toNat : Nat) : Int)) (min e₁ e₂)

theorem inf_eq {k : FKind} (hk : Fits k) (a : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hi : isInf k a = true) : a = infOf k (decide (fS (fmt k) a.toNat = .negative)) := by
  rw [infOf_eq hk]; exact inf_self hk a ha hi

/-- `addR` with a rounding `rnd` that rounds as `R` does (binary16, bfloat16, binary32). -/
theorem addR_sem {k : FKind} (hk : Fits k) (hp : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (hS : StickyInv R) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    addR k rnd a b = addSemU k R (FloatSpec.unpack k a) (FloatSpec.unpack k b) := by
  have hz : ∀ ng, rnd ng 0 0 false = R ng 0 0 := fun ng => hR.exact ng 0 0 (by decide)
  simp only [addR, neg_eq hk a, neg_eq hk b]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  simp only [ua, ub, na, nb, ia, ib, Bool.or_true, Bool.or_false, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_and, Bool.false_and, addSemU] <;>
  first
  | rfl
  | exact inf_eq hk a ha ia
  | exact inf_eq hk b hb ib
  | skip
  · -- two infinities
    have h := inf_eq hk a ha ia
    revert h
    cases fS (fmt k) a.toNat <;> cases fS (fmt k) b.toNat <;> intro h <;>
      simp only [decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true, ite_false,
        Bool.true_bne, Bool.false_bne, Bool.not_false, ite_true,
        reduceCtorEq] <;>
      first | exact h | rfl
  · -- two zeros
    have h0a : (mant k a == 0) = true := by simp [← UInt64.toNat_inj, ma]
    have h0b : (mant k b == 0) = true := by simp [← UInt64.toNat_inj, mb]
    simp only [addFin, h0a, h0b, ite_true, hz]
  · -- zero + finite
    have h0a : (mant k a == 0) = true := by simp [← UInt64.toNat_inj, ma]
    have h0b : (mant k b == 0) = false := by simp [← UInt64.toNat_inj, mb]; omega
    have := canon_lt24 hp cb
    simp only [addFin, h0a, h0b, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), mb, eb]
  · -- finite + zero
    have h0a : (mant k a == 0) = false := by simp [← UInt64.toNat_inj, ma]; omega
    have h0b : (mant k b == 0) = true := by simp [← UInt64.toNat_inj, mb]
    have := canon_lt24 hp ca
    simp only [addFin, h0a, h0b, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), ma, ea]
  · -- two finite values
    have := canon_lt24 hp ca
    have := canon_lt24 hp cb
    rw [addFin_eq hR hS _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), ma, mb, ea, eb,
      sOf_decide, sOf_decide]

/-! ## The specification's addition -/

section spec
variable {k : FKind} (hk : Fits k)
include hk

omit hk in
theorem pack_round (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    FloatSpec.pack k (round (fmt k) s m e) = rneU k (decide (s = .negative)) m e := by
  rw [rneU, sOf_decide, ← round_pack _ _ _ _ h]; rfl

omit hk in
/-- Rounding an exact signed sum (`normalize`) is `ofSum` with `rneU`. -/
theorem pack_normalize (S E : Int) :
    FloatSpec.pack k (normalize (fmt k) S E .positive) = ofSum (rneU k) S E := by
  unfold normalize ofSum
  rcases Int.lt_trichotomy S 0 with h | h | h
  · rw [(Int.compare_eq_lt).2 h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact pack_round _ _ _ (by omega)
  · subst h
    simp only [Int.compare_eq_eq.2 rfl, ite_true]
    exact pack_zero _
  · rw [(Int.compare_eq_gt).2 h, ite_eq_right (by omega), ite_eq_left h]
    exact pack_round _ _ _ (by omega)

/-- `UnpackedFloat.add` packed is `addSemU` with round-to-nearest-even, when an operand added to a
zero is canonical. -/
theorem add_spec (x y : UnpackedFloat)
    (hx : ∀ s m e h s', x = .finite s m e h → y = .zero s' → Canon (fmt k) m e)
    (hy : ∀ s m e h s', y = .finite s m e h → x = .zero s' → Canon (fmt k) m e) :
    FloatSpec.pack k (UnpackedFloat.add (fmt k) x y) = addSemU k (rneU k) x y := by
  rcases x with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [UnpackedFloat.add, addSemU] <;>
    first
    | exact (qnan_eq hk).symm
    | exact (infOf_eq hk _).symm
    | skip
  · cases s₁ <;> cases s₂ <;> first | exact (qnan_eq hk).symm | exact (infOf_eq hk _).symm
  · cases s₁ <;> cases s₂ <;>
      simp only [show (Sign.negative == Sign.positive) = false from rfl,
        show (Sign.positive == Sign.negative) = false from rfl, beq_self_eq_true, ite_true,
        Bool.false_eq_true, ite_false] <;>
      rw [pack_zero] <;> rfl
  · exact pack_canon _ _ _ _ (hy _ _ _ _ _ rfl rfl)
  · exact pack_canon _ _ _ _ (hx _ _ _ _ _ rfl rfl)
  · simp only [decreaseExponent, Nat.shiftLeft_eq]
    exact pack_normalize _ _

theorem unpack_canon (a : UInt64) (ha : a.toNat < 2 ^ k.bits) (s : Sign) (m : Nat) (e : Int)
    (h : 0 < m) (hu : FloatSpec.unpack k a = .finite s m e h) : Canon (fmt k) m e := by
  rcases classify hk a ha with
    ⟨ua, -⟩ | ⟨ua, -⟩ | ⟨ua, -⟩ | ⟨m', e', h', ua, -, -, -, -, -, hc, -⟩ <;>
    rw [ua] at hu <;> cases hu
  exact hc

theorem add_spec_bits (a b : UInt64) (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    FloatSpec.add k a b = addSemU k (rneU k) (FloatSpec.unpack k a) (FloatSpec.unpack k b) :=
  add_spec hk _ _ (fun _ _ _ _ _ h _ => unpack_canon hk a ha _ _ _ _ h)
    (fun _ _ _ _ _ h _ => unpack_canon hk b hb _ _ _ _ h)

end spec

theorem small (k : FKind) (hk : k ≠ .double) : (fmt k).mantissaBits ≤ 24 := by
  cases k <;> first | decide | exact absurd rfl hk

theorem flip_lt {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    (b ^^^ signBit k).toNat < 2 ^ k.bits := by
  rw [UInt64.toNat_xor]
  refine Nat.xor_lt_two_pow hb ?_
  rw [hk.sign, hk.bits, Nat.shiftLeft_eq]
  simp only [Format.numBits, Nat.pow_one, Nat.add_one_sub_one, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem spec_sub {k : FKind} (hk : Fits k) (a b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    FloatSpec.sub k a b = FloatSpec.add k a (b ^^^ signBit k) := by
  rw [FloatSpec.add, FloatSpec.sub, unpack_flip hk b hb, sub_eq_add_neg]

/-- `fadd` of the IEEE core in binary16, bfloat16 and binary32, sticky path included. -/
theorem add_eq (k : FKind) (hk : k ≠ .double) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) : ieeeBin .add k (roundE k) a b = specBin .add k a b := by
  have hp := small k hk
  simp only [ieeeBin, specBin]
  rw [addR_sem (fits k) hp (rounds_roundE (fits k) hp) (sticky_rneU hp) a b ha hb,
    add_spec_bits (fits k) a b ha hb]

/-- `fsub` of the IEEE core in binary16, bfloat16 and binary32. -/
theorem sub_eq (k : FKind) (hk : k ≠ .double) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) : ieeeBin .sub k (roundE k) a b = specBin .sub k a b := by
  have := add_eq k hk a _ ha (flip_lt (fits k) b hb)
  simp only [ieeeBin, specBin] at this ⊢
  rw [this, spec_sub (fits k) a b hb]

/-! ## Fused multiply-add -/

/-- `FloatSpec.fmaU` with the final rounding left to `R`. -/
def fmaSemU (k : FKind) (R : Bool → Nat → Int → UInt64) (x y z : UnpackedFloat) : UInt64 :=
  match FloatSpec.exactMul x y, z with
  | .finite s m e _, .zero _ => R (decide (s = .negative)) m e
  | p, c => addSemU k R p c

theorem fma_spec {k : FKind} (hk : Fits k) (x y z : UnpackedFloat)
    (hz : ∀ s m e h, z = .finite s m e h → Canon (fmt k) m e) :
    FloatSpec.pack k (FloatSpec.fmaU (fmt k) x y z) = fmaSemU k (rneU k) x y z := by
  unfold FloatSpec.fmaU fmaSemU
  generalize FloatSpec.exactMul x y = p
  have hy : ∀ s m e h s', z = .finite s m e h → p = .zero s' → Canon (fmt k) m e :=
    fun s m e h _ h1 _ => hz s m e h h1
  rcases p with s | _ | s | ⟨s, m, e, h⟩
  · rcases z with _ | _ | _ | _ <;> simp only <;>
      exact add_spec hk _ _ (fun _ _ _ _ _ h1 _ => by simp at h1) hy
  · rcases z with _ | _ | _ | _ <;> simp only <;>
      exact add_spec hk _ _ (fun _ _ _ _ _ h1 _ => by simp at h1) hy
  · rcases z with _ | _ | _ | _ <;> simp only <;>
      exact add_spec hk _ _ (fun _ _ _ _ _ h1 _ => by simp at h1) hy
  · rcases z with _ | _ | _ | _
    · simp only; exact add_spec hk _ _ (fun _ _ _ _ _ _ h2 => by simp at h2) hy
    · simp only; exact add_spec hk _ _ (fun _ _ _ _ _ _ h2 => by simp at h2) hy
    · simp only; exact pack_round _ _ _ h
    · simp only; exact add_spec hk _ _ (fun _ _ _ _ _ _ h2 => by simp at h2) hy

/-- `fmaR` with a rounding `rnd` that rounds as `R` does (binary16, bfloat16, binary32). -/
theorem fmaR_sem {k : FKind} (hk : Fits k) (hp : (fmt k).mantissaBits ≤ 24) {rnd : Rnd}
    {R : Bool → Nat → Int → UInt64} (hR : Rounds rnd R) (hS : StickyInv R) (a b c : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) (hc : c.toNat < 2 ^ k.bits) :
    fmaR k rnd a b c =
      fmaSemU k R (FloatSpec.unpack k a) (FloatSpec.unpack k b) (FloatSpec.unpack k c) := by
  have hz : ∀ ng, rnd ng 0 0 false = R ng 0 0 := fun ng => hR.exact ng 0 0 (by decide)
  simp only [fmaR, neg_eq hk a, neg_eq hk b, neg_eq hk c]
  rcases classify hk a ha with ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za⟩ | ⟨ua, na, ia, za, ma⟩ |
    ⟨m₁, e₁, h₁, ua, na, ia, za, ma, ea, ca, -⟩ <;>
  rcases classify hk b hb with ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb⟩ | ⟨ub, nb, ib, zb, mb⟩ |
    ⟨m₂, e₂, h₂, ub, nb, ib, zb, mb, eb, cb, -⟩ <;>
  rcases classify hk c hc with ⟨uc, nc, ic, zc⟩ | ⟨uc, nc, ic, zc⟩ | ⟨uc, nc, ic, zc, mc⟩ |
    ⟨m₃, e₃, h₃, uc, nc, ic, zc, mc, ec, cc, -⟩ <;>
  simp only [ua, ub, uc, na, nb, nc, ia, ib, ic, za, zb, Bool.or_true, Bool.or_false, ite_true,
    ite_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, fmaSemU, FloatSpec.exactMul,
    addSemU, ← sign_mul] <;>
  first
  | rfl
  | exact inf_eq hk c hc ic
  | skip
  any_goals
    generalize fS (fmt k) a.toNat * fS (fmt k) b.toNat = sp
    cases sp <;> cases fS (fmt k) c.toNat <;> rfl
  all_goals
    have hxa : (mant k a).toNat < 2 ^ 24 := by first | omega | (rw [ma]; exact canon_lt24 hp ca)
    have hxb : (mant k b).toNat < 2 ^ 24 := by first | omega | (rw [mb]; exact canon_lt24 hp cb)
    have hxc : (mant k c).toNat < 2 ^ 24 := by first | omega | (rw [mc]; exact canon_lt24 hp cc)
    have hm := mul_toNat _ _ hxa hxb
    have hml : (mant k a * mant k b).toNat < 2 ^ 48 := by
      rw [hm]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hxa (Nat.le_of_lt hxb)
        (by omega)) (by decide)
  -- a zero product (a, b or both zero), then c zero or finite
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = true := by simp [← UInt64.toNat_inj, mc]
    simp only [addFin, h0, h0c, ite_true, hz]
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = false := by simp [← UInt64.toNat_inj, mc]; omega
    simp only [addFin, h0, h0c, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), mc, ec]
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = true := by simp [← UInt64.toNat_inj, mc]
    simp only [addFin, h0, h0c, ite_true, hz]
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = false := by simp [← UInt64.toNat_inj, mc]; omega
    simp only [addFin, h0, h0c, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), mc, ec]
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = true := by simp [← UInt64.toNat_inj, mc]
    simp only [addFin, h0, h0c, ite_true, hz]
  · have h0 : (mant k a * mant k b == 0) = true := by simp [← UInt64.toNat_inj, hm, ma, mb]
    have h0c : (mant k c == 0) = false := by simp [← UInt64.toNat_inj, mc]; omega
    simp only [addFin, h0, h0c, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), mc, ec]
  -- a finite product
  · have h0 : (mant k a * mant k b == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, hm, ma, mb, UInt64.toNat_zero]
      exact Nat.mul_ne_zero (by omega) (by omega)
    have h0c : (mant k c == 0) = true := by simp [← UInt64.toNat_inj, mc]
    simp only [addFin, h0, h0c, ite_true, Bool.false_eq_true, ite_false]
    rw [hR.exact _ _ _ (by omega), hm, ma, mb, ea, eb]
  · rw [addFin_eq hR hS _ _ _ _ _ _ (by rw [hm, ma, mb]; exact Nat.mul_pos h₁ h₂) (by omega)
      (by omega) (by omega), hm, ma, mb, mc, ea, eb, ec, sOf_decide, sOf_decide]

/-- `fma` of the IEEE core in binary16, bfloat16 and binary32: one rounding of `a * b + c`. -/
theorem fma_eq (k : FKind) (hk : k ≠ .double) (a b c : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (hc : c.toNat < 2 ^ k.bits) :
    fmaR k (roundE k) a b c = FloatSpec.fma k a b c := by
  have hp := small k hk
  rw [fmaR_sem (fits k) hp (rounds_roundE (fits k) hp) (sticky_rneU hp) a b c ha hb hc,
    FloatSpec.fma,
    fma_spec (fits k) _ _ _ (fun s m e h hu => unpack_canon (fits k) c hc s m e h hu)]

/-! ## bfloat16 rounded through binary32 -/

theorem apply_mul (s : Sign) (n c : Int) : s.apply (n * c) = s.apply n * c := by
  cases s <;> simp [Sign.apply, Int.neg_mul]

/-- `addSemU` only sees values: operands with more significand bits give the same result. -/
theorem addSemU_widen (k : FKind) (R : Bool → Nat → Int → UInt64)
    (hR : ∀ ng N E (j : Nat), R ng (N * 2 ^ j) (E - j) = R ng N E) (i j : Nat)
    (x y : UnpackedFloat) : addSemU k R (widenU i x) (widenU j y) = addSemU k R x y := by
  rcases x with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [widenU, addSemU, hR]
  generalize hE : min e₁ e₂ = E
  generalize hE' : min (e₁ - (i : Int)) (e₂ - (j : Int)) = E'
  have hle : E' ≤ E := by omega
  generalize ht : (E - E').toNat = t
  have h1 : m₁ * 2 ^ i * 2 ^ (e₁ - i - E').toNat = m₁ * 2 ^ (e₁ - E).toNat * 2 ^ t := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have h2 : m₂ * 2 ^ j * 2 ^ (e₂ - j - E').toNat = m₂ * 2 ^ (e₂ - E).toNat * 2 ^ t := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  rw [h1, h2, Int.natCast_mul, Int.natCast_mul (m₂ * _), Int.natCast_pow,
    show ((2 : Nat) : Int) = 2 from rfl, apply_mul, apply_mul, ← Int.add_mul,
    show E' = E - (t : Int) by omega, ofSum_scale R hR]

theorem ofSum_bfOf (R₁ R₂ : Bool → Nat → Int → UInt64) (S E : Int) :
    ofSum (fun ng N E => bfOf (R₁ ng N E) (R₂ ng N E)) S E =
      bfOf (ofSum R₁ S E) (ofSum R₂ S E) := by
  unfold ofSum; split <;> (try split) <;> rfl

/-- `addSemU` commutes with `bfOf`: rounding each value as `bfOf` of a binary32 and a bfloat16
rounding is `bfOf` of the two sums. -/
theorem addSemU_bfOf (R₁ R₂ : Bool → Nat → Int → UInt64) (x y : UnpackedFloat) :
    addSemU .bfloat (fun ng N E => bfOf (R₁ ng N E) (R₂ ng N E)) x y =
      bfOf (addSemU .float R₁ x y) (addSemU .bfloat R₂ x y) := by
  rcases x with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [addSemU] <;> (try cases s₁) <;> (try cases s₂) <;>
    first | rfl | exact ofSum_bfOf _ _ _ _

theorem sticky_rneBf : StickyInv rneBf := by
  intro ng N J y E h29 hy0 hy
  simp only [rneBf]
  rw [sticky_rneU (k := .float) (by decide) ng N J y E h29 hy0 hy,
    sticky_rneU (k := .bfloat) (by decide) ng N J y E h29 hy0 hy]

theorem shl16_lt (a : UInt64) (ha : a.toNat < 2 ^ 16) :
    (a <<< 16).toNat < 2 ^ FKind.float.bits := by
  have h : (a <<< 16).toNat = a.toNat * 2 ^ 16 := shl_toNat a 16 (by decide) (by omega)
  rw [h]; show _ < 2 ^ 32; omega

/-- bfloat16 `fadd` as Apple GPUs compute it (`roundBf`): the bfloat16 sum, or a signed zero
when the binary32 sum is a denormal or zero. -/
theorem bf_add (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin .add .bfloat roundBf a b =
      bfOf (specBin .add .float (a <<< 16) (b <<< 16)) (specBin .add .bfloat a b) := by
  simp only [ieeeBin, specBin]
  rw [addR_sem fits_bfloat (by decide) rounds_roundBf sticky_rneBf a b ha hb,
    add_spec_bits fits_float _ _ (shl16_lt a ha) (shl16_lt b hb),
    add_spec_bits fits_bfloat a b ha hb, unpack_widen a ha, unpack_widen b hb,
    addSemU_widen _ _ (fun ng N E j => by simp only [rneU, rneN_scale]), ← addSemU_bfOf]
  congr 1
  funext ng N E
  exact rneBf_bfOf ng N E

/-- bfloat16 `fsub` as Apple GPUs compute it. -/
theorem bf_sub (a b : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16) :
    ieeeBin .sub .bfloat roundBf a b =
      bfOf (specBin .sub .float (a <<< 16) (b <<< 16)) (specBin .sub .bfloat a b) := by
  have h := bf_add a _ ha (flip_lt fits_bfloat b hb)
  simp only [ieeeBin, specBin] at h ⊢
  rw [h, spec_sub fits_bfloat a b hb, spec_sub fits_float _ _ (shl16_lt b hb)]
  congr 2
  rw [UInt64.shiftLeft_xor]; rfl

/-! ## bfloat16 fused multiply-add on Apple GPUs -/

theorem exactMul_widen (i j : Nat) (x y : UnpackedFloat) :
    FloatSpec.exactMul (widenU i x) (widenU j y) = widenU (i + j) (FloatSpec.exactMul x y) := by
  rcases x with _ | _ | _ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases y with _ | _ | _ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [widenU, FloatSpec.exactMul]
  simp only [UnpackedFloat.finite.injEq, true_and]
  constructor
  · rw [Nat.pow_add]; ac_rfl
  · push_cast; omega

/-- `fmaSemU` only sees values, as `addSemU_widen`. -/
theorem fmaSemU_widen (k : FKind) (R : Bool → Nat → Int → UInt64)
    (hR : ∀ ng N E (j : Nat), R ng (N * 2 ^ j) (E - j) = R ng N E) (i j l : Nat)
    (x y z : UnpackedFloat) :
    fmaSemU k R (widenU i x) (widenU j y) (widenU l z) = fmaSemU k R x y z := by
  unfold fmaSemU
  rw [exactMul_widen]
  generalize FloatSpec.exactMul x y = p
  rcases p with _ | _ | _ | ⟨s, m, e, h⟩ <;> rcases z with _ | _ | _ | ⟨s', m', e', h'⟩ <;>
    simp only [widenU] <;>
    first
    | exact hR _ _ _ _
    | exact addSemU_widen k R hR (i + j) l (.zero _) (.zero _)
    | exact addSemU_widen k R hR (i + j) l (.zero _) .notANumber
    | exact addSemU_widen k R hR (i + j) l (.zero _) (.infinity _)
    | exact addSemU_widen k R hR (i + j) l (.zero _) (.finite _ _ _ _)
    | exact addSemU_widen k R hR (i + j) l .notANumber (.zero _)
    | exact addSemU_widen k R hR (i + j) l .notANumber .notANumber
    | exact addSemU_widen k R hR (i + j) l .notANumber (.infinity _)
    | exact addSemU_widen k R hR (i + j) l .notANumber (.finite _ _ _ _)
    | exact addSemU_widen k R hR (i + j) l (.infinity _) (.zero _)
    | exact addSemU_widen k R hR (i + j) l (.infinity _) .notANumber
    | exact addSemU_widen k R hR (i + j) l (.infinity _) (.infinity _)
    | exact addSemU_widen k R hR (i + j) l (.infinity _) (.finite _ _ _ _)
    | exact addSemU_widen k R hR (i + j) l (.finite _ _ _ _) (.zero _)
    | exact addSemU_widen k R hR (i + j) l (.finite _ _ _ _) .notANumber
    | exact addSemU_widen k R hR (i + j) l (.finite _ _ _ _) (.infinity _)
    | exact addSemU_widen k R hR (i + j) l (.finite _ _ _ _) (.finite _ _ _ _)

/-- `fmaSemU` commutes with a map `G` from binary32 to bfloat16 patterns that keeps NaN and
the infinities. -/
theorem fmaSemU_map (G : UInt64 → UInt64) (hn : G (qnan .float) = qnan .bfloat)
    (hi : ∀ ng, G (infOf .float ng) = infOf .bfloat ng) (R : Bool → Nat → Int → UInt64)
    (x y z : UnpackedFloat) :
    fmaSemU .bfloat (fun ng N E => G (R ng N E)) x y z = G (fmaSemU .float R x y z) := by
  unfold fmaSemU
  generalize FloatSpec.exactMul x y = p
  have hS : ∀ S E, ofSum (fun ng N E => G (R ng N E)) S E = G (ofSum R S E) := by
    intro S E; unfold ofSum; split <;> (try split) <;> rfl
  rcases p with s₁ | _ | s₁ | ⟨s₁, m₁, e₁, h₁⟩ <;> rcases z with s₂ | _ | s₂ | ⟨s₂, m₂, e₂, h₂⟩ <;>
    simp only [addSemU, hn, hi, hS] <;> (try split) <;> simp only [hn, hi]

/-- The map from a binary32 result to the bfloat16 result of Apple's `viaF32` rounding. -/
def toBf (r : UInt64) : UInt64 := bfOf r (FloatSpec.cvt .float .bfloat r)

/-- The rounding Apple GPUs use for a bfloat16 `fma` (`Float.fma`): binary32 rounding, a zero for a
binary32 denormal, then bfloat16 rounding of the binary32. -/
def viaF32 : Rnd := fun ng m e st =>
  let r := roundE .float ng m e st
  if r &&& 0x7F800000 == 0 then zeroOf .bfloat ng else cvtR .float .bfloat (roundE .bfloat) r

theorem rneU_float_lt (ng : Bool) (N : Nat) (E : Int) :
    (rneU .float ng N E).toNat < 2 ^ FKind.float.bits := by
  obtain ⟨v, hv, h⟩ := rneN_split (fmt .float) (sOf ng) N E
  have hI : infN (fmt .float) < 2 ^ 31 := by decide
  have hs : sgnN (fmt .float) (sOf ng) ≤ 2 ^ 31 := by cases ng <;> decide
  simp only [rneU, h, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  show _ < 2 ^ 32
  omega

theorem via_rneU (ng : Bool) (N : Nat) (E : Int) :
    (let r := rneU .float ng N E
     if r &&& 0x7F800000 == 0 then zeroOf .bfloat ng else cvtR .float .bfloat (roundE .bfloat) r) =
      toBf (rneU .float ng N E) := by
  simp only [toBf, bfOf, sign_bf, cvt_eq .float .bfloat _ (rneU_float_lt ng N E)]

theorem rounds_viaF32 : Rounds viaF32 (fun ng N E => toBf (rneU .float ng N E)) where
  exact ng m e hm := by
    simp only [viaF32, (rounds_roundE fits_float (by decide)).exact ng m e hm]
    exact via_rneU ng _ _
  sticky ng m e h29 hm := by
    simp only [viaF32, (rounds_roundE fits_float (by decide)).sticky ng m e h29 hm]
    exact via_rneU ng _ _
  scale ng N E j := by simp only [rneU, rneN_scale]

theorem sticky_viaF32 : StickyInv (fun ng N E => toBf (rneU .float ng N E)) := by
  intro ng N J y E h29 hy0 hy
  simp only [sticky_rneU (k := .float) (by decide) ng N J y E h29 hy0 hy]

theorem toBf_qnan : toBf (qnan .float) = qnan .bfloat := by
  rw [toBf, ← cvt_eq .float .bfloat _ (by decide)]; decide

theorem toBf_inf (ng : Bool) : toBf (infOf .float ng) = infOf .bfloat ng := by
  cases ng <;> (rw [toBf, ← cvt_eq .float .bfloat _ (by decide)]; decide)

/-- `fmaR` with the `viaF32` rounding is `toBf` of the binary32 `fma` of the widened operands. -/
theorem fmaR_viaF32 (a b c : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16)
    (hc : c.toNat < 2 ^ 16) :
    fmaR .bfloat viaF32 a b c = toBf (FloatSpec.fma .float (a <<< 16) (b <<< 16) (c <<< 16)) := by
  rw [fmaR_sem fits_bfloat (by decide) rounds_viaF32 sticky_viaF32 a b c ha hb hc,
    FloatSpec.fma, fma_spec fits_float _ _ _
      (fun s m e h hu => unpack_canon fits_float _ (shl16_lt c hc) s m e h hu),
    unpack_widen a ha, unpack_widen b hb, unpack_widen c hc,
    fmaSemU_widen _ _ (fun ng N E j => by simp only [rneU, rneN_scale]),
    fmaSemU_map toBf toBf_qnan toBf_inf]

/-- The bfloat16 `fma` of Apple GPUs (`Float.fma`): the operands, flushed when `ftz`, are
widened to binary32, the binary32 `fma` is rounded once, and the result is the bfloat16 rounding
of that binary32 value, or a signed zero when it is a binary32 denormal or zero, or when the
exact value is below `2^-126` (`tinyFix`). -/
theorem fma_bf (ftz : Bool) (a b c : UInt64) (ha : a.toNat < 2 ^ 16) (hb : b.toNat < 2 ^ 16)
    (hc : c.toNat < 2 ^ 16) :
    let fl := fun x => if ftz then flush .bfloat x else x
    let r32 := FloatSpec.fma .float (fl a <<< 16) (fl b <<< 16) (fl c <<< 16)
    fma .bfloat ftz a b c = ⟨tinyFix .bfloat (bfOf r32 (FloatSpec.cvt .float .bfloat r32))
      fun _ => tinyFma .bfloat (fl a) (fl b) (fl c), false⟩ := by
  intro fl r32
  have hfl : ∀ x : UInt64, x.toNat < 2 ^ 16 → (fl x).toNat < 2 ^ 16 := by
    intro x hx; simp only [fl]; split
    · exact flush_lt x hx
    · exact hx
  have h := fmaR_viaF32 (fl a) (fl b) (fl c) (hfl a ha) (hfl b hb) (hfl c hc)
  simp only [fma, show (FKind.bfloat == FKind.float) = false from rfl,
    show (FKind.bfloat == FKind.bfloat) = true from rfl, Bool.false_or, Bool.and_true]
  exact congrArg (fun r => FRes.mk (tinyFix .bfloat r fun _ => tinyFma .bfloat (fl a) (fl b) (fl c))
    false) h

end AIRLean.Sem.FloatProof.Add
