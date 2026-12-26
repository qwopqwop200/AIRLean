import AIRLean.Sem.FloatProof

/-!
# Sticky bits
-/

namespace AIRLean.Sem.FloatProof
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)

theorem mantissaBits_ge (f : Format) : 2 ≤ f.mantissaBits := by
  have := f.hm; simp [Format.mantissaBits]; omega

theorem log2_mul_add {Q J y : Nat} (hQ : 0 < Q) (hy : y < 2 ^ J) : (Q * 2 ^ J + y).log2 = Q.log2 + J := by
  have h1 : 2 ^ Q.log2 * 2 ^ J ≤ Q * 2 ^ J := Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hQ))
  have h2 : (Q + 1) * 2 ^ J ≤ 2 ^ (Q.log2 + 1) * 2 ^ J := Nat.mul_le_mul_right _ (@Nat.lt_log2_self Q)
  rw [Nat.add_mul, Nat.one_mul] at h2
  rw [Nat.log2_eq_iff (by have := Nat.mul_pos hQ (Nat.two_pow_pos J); omega), Nat.pow_add,
    Nat.add_right_comm, Nat.pow_add 2 (Q.log2 + 1)]; constructor <;> omega

theorem log2_le_of_lt {y J : Nat} (hy : y < 2 ^ J) : y.log2 ≤ J := by
  by_cases h : y = 0
  · subst h; simp [Nat.log2_zero]
  · exact Nat.le_of_lt ((Nat.log2_lt h).2 hy)

theorem qN_split (f : Format) {Q J y : Nat} {T : Int} (hy : y < 2 ^ J) (hT : Q = 0 → T ≤ qN f Q T) :
    qN f (Q * 2 ^ J + y) (T - J) = qN f Q T := by
  have hp := mantissaBits_ge f
  by_cases hQ : Q = 0
  · subst hQ; have hTq := hT rfl; have hly := log2_le_of_lt hy
    unfold qN at hTq ⊢; simp only [Nat.zero_mul, Nat.zero_add, Nat.log2_zero] at hTq ⊢; omega
  · simp only [qN, log2_mul_add (Nat.pos_of_ne_zero hQ) hy]; omega

theorem sig_split {Q J y : Nat} {T q : Int} (hJ : 1 ≤ J) (hy : y < 2 ^ J) (hq : T ≤ q) :
    sigN (Q * 2 ^ J + y) (T - J) q =
      (if (if (q - T).toNat = 0 then y > 2 ^ (J - 1) ∨ (y = 2 ^ (J - 1) ∧ Q % 2 = 1)
          else Q % 2 ^ (q - T).toNat > 2 ^ ((q - T).toNat - 1) ∨
            (Q % 2 ^ (q - T).toNat = 2 ^ ((q - T).toNat - 1) ∧
              (0 < y ∨ Q / 2 ^ (q - T).toNat % 2 = 1)))
       then Q / 2 ^ (q - T).toNat + 1 else Q / 2 ^ (q - T).toNat) := by
  unfold sigN; rw [ite_eq_right (by omega)]
  generalize ha : (q - T).toNat = a; simp only [show (q - (T - J)).toNat = J + a by omega]
  have hPJ := Nat.two_pow_pos J
  have hdivJ : (Q * 2 ^ J + y) / 2 ^ J = Q := by rw [Nat.mul_comm, Nat.mul_add_div hPJ, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmodJ : (Q * 2 ^ J + y) % 2 ^ J = y := by rw [Nat.mul_comm Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivJ, Nat.mod_mul, hmodJ, hdivJ]
  by_cases ha0 : a = 0
  · subst ha0; simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one, ite_true]
  · simp only [ha0, ite_false, show 2 ^ (J + a - 1) = 2 ^ J * 2 ^ (a - 1) by rw [← Nat.pow_add]; congr 1; omega]
    have hu := Nat.mod_lt Q (Nat.two_pow_pos a)
    generalize Q % 2 ^ a = u at hu ⊢; generalize 2 ^ (a - 1) = H
    have c1 : H + 1 ≤ u → 2 ^ J * H + 2 ^ J ≤ 2 ^ J * u := fun h => by
      have := Nat.mul_le_mul_left (2 ^ J) h; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have c2 : u + 1 ≤ H → 2 ^ J * u + 2 ^ J ≤ 2 ^ J * H := fun h => by
      have := Nat.mul_le_mul_left (2 ^ J) h; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have c3 : u = H → 2 ^ J * u = 2 ^ J * H := fun h => by rw [h]
    generalize 2 ^ J * u = PU at c1 c2 c3; generalize 2 ^ J * H = PH at c1 c2 c3
    by_cases h1 : H + 1 ≤ u
    · have := c1 h1; simp only [show y + PU > PH by omega, true_or, ite_true, show u > H by omega]
    · by_cases h2 : u + 1 ≤ H
      · have := c2 h2; simp only [show ¬ y + PU > PH by omega, show ¬ y + PU = PH by omega, false_and, or_self,
          ite_false, show ¬ u > H by omega, show ¬ u = H by omega]
      · have := c3 (by omega); have huH : u = H := by omega
        subst huH
        by_cases hy0 : y = 0
        · subst hy0; simp [this]
        · simp [show y + PU > PH by omega, show 0 < y by omega]

theorem rneN_zero (f : Format) (s : Sign) (e : Int) : rneN f s 0 e = sgnN f s := by
  have : sigN 0 e (qN f 0 e) = 0 := by unfold sigN; split <;> simp
  rw [rneN_fin, this]; simp [finN]

theorem rneN_congr (f : Format) (s : Sign) {M M' : Nat} {E E' : Int}
    (hq : qN f M E = qN f M' E') (hs : sigN M E (qN f M E) = sigN M' E' (qN f M E)) :
    rneN f s M E = rneN f s M' E' := by rw [rneN_fin, rneN_fin, ← hq, hs]

theorem rneN_scale (f : Format) (s : Sign) (M : Nat) (E : Int) (j : Nat) :
    rneN f s (M * 2 ^ j) (E - j) = rneN f s M E := by
  by_cases hM : M = 0; · subst hM; simp [rneN_zero]
  by_cases hj : j = 0; · subst hj; simp
  have hq : qN f (M * 2 ^ j) (E - j) = qN f M E := by
    simpa using qN_split f (Q := M) (J := j) (y := 0) (T := E) (Nat.two_pow_pos j) (by omega)
  apply rneN_congr f s hq; rw [hq]; generalize qN f M E = q
  by_cases hqE : E ≤ q
  · have := Nat.two_pow_pos (j - 1)
    have h := sig_split (Q := M) (J := j) (y := 0) (T := E) (q := q) (by omega) (Nat.two_pow_pos j) hqE
    simp only [Nat.add_zero, show ¬ (0 > 2 ^ (j - 1)) by omega, show ¬ (0 = 2 ^ (j - 1)) by omega,
      false_and, or_self, Nat.lt_irrefl, false_or] at h
    rw [h]; unfold sigN
    by_cases ha : (q - E).toNat = 0
    · have : q = E := by omega
      subst this; simp
    · simp only [show ¬ q ≤ E by omega, ha, ite_false]
  · unfold sigN; rw [ite_eq_left (show q ≤ E by omega)]
    by_cases hq2 : q ≤ E - j
    · rw [ite_eq_left hq2, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    · rw [ite_eq_right hq2]; generalize hn : (q - (E - j)).toNat = n
      have h2 := Nat.two_pow_pos (n - 1)
      simp only [show M * 2 ^ j = (M * 2 ^ (j - n)) * 2 ^ n by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega,
        Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.two_pow_pos n), gt_iff_lt, Nat.not_lt_zero, false_or,
        show ¬ 0 = 2 ^ (n - 1) by omega, false_and, ite_false]
      congr 2; omega

theorem rneN_sticky (f : Format) (s : Sign) {M J y : Nat} {E : Int} (hq : E + 1 ≤ qN f M E)
    (hy0 : 0 < y) (hy : y < 2 ^ J) : rneN f s (M * 2 ^ J + y) (E - J) = rneN f s (2 * M + 1) (E - 1) := by
  have hJ : 1 ≤ J := by
    by_cases h : J = 0
    · subst h; simp at hy; omega
    · omega
  have h1 := qN_split f (Q := M) (T := E) hy (fun _ => by omega)
  have h2 := qN_split f (Q := M) (J := 1) (y := 1) (T := E) (by decide) (fun _ => by omega)
  rw [show M * 2 ^ 1 + 1 = 2 * M + 1 by omega, show E - ((1 : Nat) : Int) = E - 1 by omega] at h2
  apply rneN_congr f s (h1.trans h2.symm)
  rw [h1, sig_split hJ hy (by omega), show 2 * M + 1 = M * 2 ^ 1 + 1 by omega,
    show E - 1 = E - ((1 : Nat) : Int) by omega, sig_split (by decide) (by decide) (by omega)]
  simp only [show (qN f M E - E).toNat ≠ 0 by omega, ite_false, hy0, Nat.zero_lt_one, true_or]

def cOf (r d : Nat) : Nat := if r = 0 then 0 else if 2 * r < d then 1 else if 2 * r = d then 2 else 3
theorem cOf_lt (r d : Nat) : cOf r d < 4 := by unfold cOf; repeat' (first | omega | split)

theorem rneN_class (f : Format) (s : Sign) {Q J y : Nat} {T : Int} (hT : T ≤ qN f Q T)
    (hJ : 1 ≤ J) (hy : y < 2 ^ J) :
    rneN f s (Q * 2 ^ J + y) (T - J) = rneN f s (Q * 4 + cOf y (2 ^ J)) (T - 2) := by
  have hc := cOf_lt y (2 ^ J)
  have h1 := qN_split f (Q := Q) (T := T) hy (fun _ => hT)
  have h2 := qN_split f (Q := Q) (J := 2) (y := cOf y (2 ^ J)) (T := T) (by simpa using hc) (fun _ => hT)
  rw [show Q * 2 ^ 2 = Q * 4 from rfl, show T - ((2 : Nat) : Int) = T - 2 by omega] at h2
  apply rneN_congr f s (h1.trans h2.symm)
  rw [h1, sig_split hJ hy hT, show Q * 4 = Q * 2 ^ 2 from rfl,
    show T - 2 = T - ((2 : Nat) : Int) by omega, sig_split (by decide) (by simpa using hc) hT]
  have hJ2 : 2 ^ J = 2 * 2 ^ (J - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e1 : y > 2 ^ (J - 1) ↔ cOf y (2 ^ J) > 2 ^ (2 - 1) := by unfold cOf; repeat' (first | (simp; omega) | split)
  have e2 : y = 2 ^ (J - 1) ↔ cOf y (2 ^ J) = 2 ^ (2 - 1) := by unfold cOf; repeat' (first | (simp; omega) | split)
  have e3 : 0 < y ↔ 0 < cOf y (2 ^ J) := by unfold cOf; repeat' (first | (simp; omega) | split)
  simp only [e1, e2, e3]

theorem roundE_sticky {k : FKind} (hk : Fits k) (ng : Bool) (m : UInt64) (e : Int)
    (hm : m.toNat < 2 ^ 63) (h0 : 0 < m.toNat) (hq : e + 1 ≤ qN (fmt k) m.toNat e) :
    (roundE k ng m e true).toNat = rneN (fmt k) (sOf ng) (2 * m.toNat + 1) (e - 1) := by
  obtain ⟨-, -, hp, heb⟩ := bounds hk; rw [roundE_eq hk]
  have h2 := qN_split (fmt k) (Q := m.toNat) (J := 1) (y := 1) (T := e) (by decide) (fun _ => by omega)
  rw [show m.toNat * 2 ^ 1 + 1 = 2 * m.toNat + 1 by omega, show e - ((1 : Nat) : Int) = e - 1 by omega] at h2
  refine roundG_toNat' _ ng m e true _ _ hm hp heb (by omega) (fun _ => h2) fun _ => ?_
  rw [roundSig_shr m e _ true hm (by omega), show 2 * m.toNat + 1 = m.toNat * 2 ^ 1 + 1 by omega,
    show e - 1 = e - ((1 : Nat) : Int) by omega, sig_split (by decide) (by decide) (by omega)]
  simp only [show (qN (fmt k) m.toNat e - e).toNat ≠ 0 by omega, ite_false, Nat.zero_lt_one, true_or]

structure Rounds (rnd : Rnd) (R : Bool → Nat → Int → UInt64) : Prop where
  exact : ∀ ng m e, m.toNat < 2 ^ 63 → rnd ng m e false = R ng m.toNat e
  sticky : ∀ ng m e, 2 ^ 29 ≤ m.toNat → m.toNat < 2 ^ 63 → rnd ng m e true = R ng (2 * m.toNat + 1) (e - 1)
  scale : ∀ (ng : Bool) (N : Nat) (E : Int) (j : Nat), R ng (N * 2 ^ j) (E - j) = R ng N E

def rneU (k : FKind) (ng : Bool) (N : Nat) (E : Int) : UInt64 := (rneN (fmt k) (sOf ng) N E).toUInt64

theorem rounds_roundE {k : FKind} (hk : Fits k) (hp : (fmt k).mantissaBits ≤ 24) :
    Rounds (roundE k) (rneU k) where
  exact ng m e hm := by obtain ⟨-, -, hp, heb⟩ := bounds hk; apply eq_of_toNat; rw [roundE_eq hk, roundG_toNat _ _ _ _ hm hp heb]
  sticky ng m e h29 hm := by
    apply eq_of_toNat; refine roundE_sticky hk ng m e hm (by omega) ?_
    have : 29 ≤ m.toNat.log2 := (Nat.le_log2 (by omega)).2 h29; unfold qN; omega
  scale _ _ _ _ := by simp only [rneU, rneN_scale]

def rneBf (ng : Bool) (N : Nat) (E : Int) : UInt64 :=
  if rneU .float ng N E &&& 0x7F800000 == 0 then zeroOf .bfloat ng else rneU .bfloat ng N E

theorem rounds_roundBf : Rounds roundBf rneBf where
  exact ng m e hm := by
    simp only [roundBf, rneBf, (rounds_roundE fits_float (by decide)).exact ng m e hm,
      (rounds_roundE fits_bfloat (by decide)).exact ng m e hm]
  sticky ng m e h29 hm := by
    simp only [roundBf, rneBf, (rounds_roundE fits_float (by decide)).sticky ng m e h29 hm,
      (rounds_roundE fits_bfloat (by decide)).sticky ng m e h29 hm]
  scale _ _ _ _ := by unfold rneBf rneU; rw [rneN_scale, rneN_scale]

def cAcc : Accuracy → Nat | .exact => 0 | .inexact .lt => 1 | .inexact .eq => 2 | .inexact .gt => 3
theorem cAcc_lt (acc : Accuracy) : cAcc acc < 4 := by rcases acc with _ | (_ | _ | _) <;> decide

theorem shr_add (em : ExtendedMantissa) (a b : Nat) : em >>> (a + b) = (em >>> b) >>> a := by
  induction a with | zero => simp only [Nat.zero_add]; rfl | succ a ih => rw [Nat.succ_add, shr_succ, ih]; rfl

theorem ofMA_eq (Q : Nat) (acc : Accuracy) :
    ExtendedMantissa.ofMantissaAndAccuracy Q acc = (⟨Q * 4 + cAcc acc, false, false⟩ : ExtendedMantissa) >>> (1 + 1) := by
  rw [shr_eq]; rcases acc with _ | (_ | _ | _) <;>
    simp only [ExtendedMantissa.ofMantissaAndAccuracy, cAcc, ExtendedMantissa.mk.injEq] <;>
    refine ⟨by omega, ?_, ?_⟩ <;> simp <;> omega

theorem accuracyOfFraction_c (r d : Nat) : cAcc (accuracyOfFraction r d) = cOf r d := by
  unfold accuracyOfFraction cOf
  by_cases h0 : r = 0; · simp [h0, cAcc]
  · simp only [h0, ite_false]
    rcases Nat.lt_trichotomy (2 * r) d with h1 | h1 | h1
    · simp [Nat.compare_eq_lt.2 h1, h1, cAcc]
    · simp [h1, cAcc]
    · simp [Nat.compare_eq_gt.2 h1, show ¬ 2 * r < d by omega, show ¬ 2 * r = d by omega, cAcc]

theorem rwa_acc (f : Format) (s : Sign) (Q : Nat) (T : Int) (acc : Accuracy) (hT : T ≤ qN f Q T) :
    roundWithAccuracy f s Q T acc = roundWithAccuracy f s (Q * 4 + cAcc acc) (T - 2) .exact := by
  have h2 := qN_split f (Q := Q) (J := 2) (y := cAcc acc) (T := T) (by simpa using cAcc_lt acc) (fun _ => hT)
  rw [show Q * 2 ^ 2 = Q * 4 from rfl, show T - ((2 : Nat) : Int) = T - 2 by omega] at h2
  have hs : shiftToTargetExponent f Q T acc = shiftToTargetExponent f (Q * 4 + cAcc acc) (T - 2) .exact := by
    simp only [shiftToTargetExponent, shiftToExponent, Format.targetExponent, totalExponent]
    rw [show max (((Q * 4 + cAcc acc).log2 : Int) + 1 + (T - 2) - f.mantissaBits) f.minExponent = qN f Q T from h2,
      show max ((Q.log2 : Int) + 1 + T - f.mantissaBits) f.minExponent = qN f Q T from rfl, ofMA_eq, ← shr_add]
    simp only [ExtendedMantissa.ofMantissaAndAccuracy, Prod.mk.injEq]
    exact ⟨by congr 1; omega, by omega⟩
  simp only [roundWithAccuracy, hs]

theorem rwa_pack (f : Format) (s : Sign) (Q : Nat) (T : Int) (acc : Accuracy) (hT : T ≤ qN f Q T) :
    (UnpackedFloat.pack f (roundWithAccuracy f s Q T acc)).toNat = rneN f s (Q * 4 + cAcc acc) (T - 2) := by
  have h2 := qN_split f (Q := Q) (J := 2) (y := cAcc acc) (T := T) (by simpa using cAcc_lt acc) (fun _ => hT)
  rw [show Q * 2 ^ 2 = Q * 4 from rfl, show T - ((2 : Nat) : Int) = T - 2 by omega] at h2
  rw [rwa_acc f s Q T acc hT]
  by_cases h0 : Q * 4 + cAcc acc = 0
  · rw [h0, rneN_zero]
    have : ∀ n : Nat, ((⟨0, false, false⟩ : ExtendedMantissa) >>> n) = ⟨0, false, false⟩ := fun n => by
      induction n with | zero => rfl | succ _ ih => rw [shr_succ, ih]; rfl
    simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, ExtendedMantissa.ofMantissaAndAccuracy,
      this, roundedMantissa_eq, Bool.false_eq_true, false_and, ite_false, dite_true]
    exact packedZero_toNat f s
  · have h3 : T ≤ qN f (Q * 4 + cAcc acc) (T - 2) := by rw [h2]; exact hT
    unfold qN at h3; rw [rwa_eq_round f s _ _ (by omega), round_pack f s _ _ (by omega)]

def widenU (j : Nat) : UnpackedFloat → UnpackedFloat
  | .finite s m e h => .finite s (m * 2 ^ j) (e - j) (Nat.mul_pos h (Nat.two_pow_pos j)) | u => u

theorem unpack_widen (a : UInt64) (ha : a.toNat < 2 ^ 16) :
    FloatSpec.unpack .float (a <<< 16) = widenU 16 (FloatSpec.unpack .bfloat a) := by
  have hx : (a <<< 16).toNat = a.toNat * 2 ^ 16 :=
    ProofUtil.u64_shl_toNat a 16 (by decide) (by omega)
  simp only [FloatSpec.unpack, hx]
  rw [unpack_decode _ _ (by simp [fmt, Format.numBits]; omega), unpack_decode _ _ (by simp [fmt, Format.numBits]; omega)]
  generalize a.toNat = x at ha
  have hM : fM (fmt .float) (x * 2 ^ 16) = fM (fmt .bfloat) x * 2 ^ 16 := by
    simp only [fM, fmt]; rw [show 2 ^ 23 = 2 ^ 7 * 2 ^ 16 from rfl, Nat.mul_mod_mul_right]
  have hE : fE (fmt .float) (x * 2 ^ 16) = fE (fmt .bfloat) x := by
    simp only [fE, fmt, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ 23 = 2 ^ 16 * 2 ^ 7 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
  have hS : fS (fmt .float) (x * 2 ^ 16) = fS (fmt .bfloat) x := by
    simp only [fS, fmt, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (23 + 8) = 2 ^ 16 * 2 ^ (7 + 8) from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
  have h32 : (fmt .float).minExponent = -149 := by decide
  have h16 : (fmt .bfloat).minExponent = -133 := by decide
  simp only [decode, hM, hE, hS, show (fM (fmt .bfloat) x * 2 ^ 16 = 0) ↔ fM (fmt .bfloat) x = 0 by omega,
    show (fmt .float).exponentBits = (fmt .bfloat).exponentBits from rfl]
  by_cases h1 : fE (fmt .bfloat) x = 2 ^ (fmt .bfloat).exponentBits - 1
  · by_cases h2 : fM (fmt .bfloat) x = 0 <;> simp [h1, h2, widenU]
  · simp only [h1, ite_false]
    by_cases h2 : fE (fmt .bfloat) x = 0
    · by_cases h3 : fM (fmt .bfloat) x = 0
      · simp [h2, h3, widenU]
      · simp only [h2, h3, dite_true, dite_false, widenU, UnpackedFloat.finite.injEq, true_and]; omega
    · simp only [h2, dite_false, widenU, UnpackedFloat.finite.injEq, true_and]
      exact ⟨by simp only [fmt]; omega, by omega⟩

def bfOf (r32 rbf : UInt64) : UInt64 := if r32 &&& 0x7F800000 == 0 then (r32 >>> 16) &&& 0x8000 else rbf

theorem rneN_split (f : Format) (s : Sign) (N : Nat) (E : Int) :
    ∃ y, y ≤ infN f ∧ rneN f s N E = sgnN f s + y := by
  rw [rneN_fin]; unfold finN; split
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · simp only; split
    · exact ⟨_, Nat.le_refl _, rfl⟩
    · exact ⟨_, by omega, rfl⟩

theorem sign_bf (ng : Bool) (N : Nat) (E : Int) :
    (rneU .float ng N E >>> 16) &&& 0x8000 = zeroOf .bfloat ng := by
  obtain ⟨v, hv, h⟩ := rneN_split (fmt .float) (sOf ng) N E
  have hI : infN (fmt .float) < 2 ^ 31 := by decide
  apply UInt64.toNat_inj.1
  rw [uand_mask _ _ 1 15 (by decide), UInt64.toNat_shiftRight]
  simp only [rneU, h, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.shiftLeft_eq]
  have h31 : (fmt .float).exponentBits + (fmt .float).mantissaBitsWithoutImplicit = 31 := rfl
  cases ng
  · simp only [sOf, Bool.false_eq_true, ite_false, sgnN, Nat.zero_add, zeroOf]
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  · simp only [sOf, ite_true, sgnN, zeroOf, h31]
    rw [show (2 ^ 31 + v) % 2 ^ 64 / (2 ^ 16 * 2 ^ 15) = 1 by
      rw [Nat.mod_eq_of_lt (by omega), show 2 ^ 16 * 2 ^ 15 = 2 ^ 31 from rfl]; omega]; rfl

theorem rneBf_bfOf (ng : Bool) (N : Nat) (E : Int) :
    rneBf ng N E = bfOf (rneU .float ng N E) (rneU .bfloat ng N E) := by
  unfold rneBf bfOf; split
  · rw [sign_bf]
  · rfl

theorem rneU_zero (k : FKind) (ng : Bool) (E : Int) : rneU k ng 0 E = rneU k ng 0 0 := by simp [rneU, rneN_zero]

theorem pack_zero {k : FKind} (s : Sign) : FloatSpec.pack k (.zero s) = rneU k (decide (s = .negative)) 0 0 := by
  simp only [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, rneU, rneN_zero, sOf_decide]

theorem pack_canon {k : FKind} (s : Sign) (m : Nat) (e : Int) (h : 0 < m) (hc : Canon (fmt k) m e) :
    FloatSpec.pack k (.finite s m e h) = rneU k (decide (s = .negative)) m e := by
  rw [rneU, sOf_decide, ← round_pack _ _ _ _ h, round_canon _ _ _ _ h hc]; rfl

theorem flush_lt {k : FKind} (b : UInt64) (hb : b.toNat < 2 ^ k.bits) : (flush k b).toNat < 2 ^ k.bits := by
  unfold flush; split
  · rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hb
  · exact hb

theorem fz32_lt {k : FKind} (ftz : Bool) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) : (fz32 k ftz b).toNat < 2 ^ k.bits := by
  unfold fz32; split
  · exact flush_lt b hb
  · exact hb

end AIRLean.Sem.FloatProof
