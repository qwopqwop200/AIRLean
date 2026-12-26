import AIRLean.Prove.RoundoffDefs
import AIRLean.Prove.ProofUtil

namespace AIRLean.Prove
open AIRLean.IR
open AIRLean.Prove.ProofUtil

theorem two_nat_pow_cast {k : Int} (hk : 0 ≤ k) : (((2 : Nat) ^ k.toNat : Int) : Rat) = (2 : Rat) ^ k := by
  have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  rw [← hk_eq]; change (((2 : Nat) ^ k.toNat : Nat) : Rat) = (2 : Rat) ^ k.toNat; rw [Rat.natCast_pow]; rfl

private theorem rat_intCast_natAbs (m : Int) : ((m.natAbs : Int) : Rat) = (m : Rat).abs := by
  unfold Rat.abs; by_cases hm : 0 ≤ m
  · have hcast : (0 : Rat) ≤ (m : Rat) := by simpa using (Rat.intCast_le_intCast (a := 0) (b := m)).mpr hm
    simp only [hcast, ↓reduceIte, Int.natAbs_of_nonneg hm]
  · have hcast : ¬ ((0 : Rat) ≤ (m : Rat)) := fun hc => by
      have := (Rat.intCast_le_intCast (a := 0) (b := m)).mp (by simpa using hc); omega
    simp only [hcast, ↓reduceIte, show (m.natAbs : Int) = -m by omega, Rat.intCast_neg]

namespace Dy

@[simp] theorem zero_toRat : zero.toRat = 0 := by simp [toRat, zero]
@[simp] theorem one_toRat : one.toRat = 1 := by simp [toRat, one]
@[simp] theorem pow2_toRat (k : Int) : (pow2 k).toRat = (2 : Rat) ^ k := by simp [toRat, pow2]
@[simp] theorem ofInt_toRat (n : Int) : (ofInt n).toRat = (n : Rat) := by simp [toRat, ofInt]
@[simp] theorem neg_toRat (d : Dy) : d.neg.toRat = -d.toRat := by simp only [toRat, neg, Rat.intCast_neg]; grind

theorem abs_toRat (d : Dy) : d.abs.toRat = d.toRat.abs := by
  simp only [toRat, abs]; rw [rat_abs_mul, rat_abs_of_nonneg (two_zpow_nonneg d.e), rat_intCast_natAbs]

theorem nonnegB_sound {a : Dy} (h : a.nonnegB = true) : (0 : Rat) ≤ a.toRat := by
  simp only [nonnegB, decide_eq_true_eq] at h
  exact Rat.mul_nonneg (by simpa using (Rat.intCast_le_intCast (a := 0) (b := a.m)).mpr h) (two_zpow_nonneg a.e)

theorem unitRoundoff_nonneg (fk : FKind) : (0 : Rat) ≤ (unitRoundoff fk).toRat := by
  cases fk <;> (unfold unitRoundoff; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem subnormalEta_nonneg (fk : FKind) : (0 : Rat) ≤ (subnormalEta fk).toRat := by
  cases fk <;> (unfold subnormalEta; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem ftzTau_nonneg (fk : FKind) : (0 : Rat) ≤ (ftzTau fk).toRat := by
  cases fk <;> (unfold ftzTau; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem roundEta_nonneg (fk : FKind) (ftz : Bool) : (0 : Rat) ≤ (roundEta fk ftz).toRat := by
  unfold roundEta; split
  · exact ftzTau_nonneg fk
  · exact subnormalEta_nonneg fk

theorem appleRoundEta_bfloat_eq_ftzTau (ftz : Bool) : appleRoundEta .bfloat ftz = ftzTau .bfloat := rfl

theorem appleRoundEta_nonneg (fk : FKind) (ftz : Bool) : (0 : Rat) ≤ (appleRoundEta fk ftz).toRat := by
  cases fk
  · exact subnormalEta_nonneg .half
  · exact ftzTau_nonneg .bfloat
  · exact roundEta_nonneg .float ftz
  · exact roundEta_nonneg .double ftz

theorem mul_toRat (a b : Dy) : (a.mul b).toRat = a.toRat * b.toRat := by
  unfold mul; split
  · rename_i h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ha | hb
    · simp [toRat, zero, ha]
    · simp [toRat, zero, hb]
  · simp only [toRat, Rat.intCast_mul, Rat.zpow_add two_rat_ne_zero]; grind

private theorem dy_shift_toRat (m : Int) {e1 e2 : Int} (h : e1 ≤ e2) :
    ((m * ((2 : Nat) ^ (e2 - e1).toNat : Int) : Int) : Rat) * (2 : Rat) ^ e1 = (m : Rat) * (2 : Rat) ^ e2 := by
  rw [Rat.intCast_mul, two_nat_pow_cast (by omega), Rat.mul_assoc, ← Rat.zpow_add two_rat_ne_zero, show e2 - e1 + e1 = e2 by omega]

private theorem rat_mul_le_mul_iff_of_pos_right {x y z : Rat} (hz : 0 < z) : x * z ≤ y * z ↔ x ≤ y :=
  ⟨fun h => by
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hz))
      rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel z (by grind), Rat.mul_one, Rat.mul_one] at this,
   fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hz)⟩

theorem add_toRat (a b : Dy) : (a.add b).toRat = a.toRat + b.toRat := by
  unfold add; split
  · rename_i ha; simp only [toRat, beq_iff_eq.mp ha, Rat.intCast_zero, Rat.zero_mul]; grind
  · split
    · rename_i hb; simp only [toRat, beq_iff_eq.mp hb, Rat.intCast_zero, Rat.zero_mul]; grind
    · split
      · rename_i hab; simp only [toRat, Rat.intCast_add, Rat.add_mul, dy_shift_toRat b.m hab]
      · rename_i hnot; simp only [toRat, Rat.intCast_add, Rat.add_mul, dy_shift_toRat a.m (by omega : b.e ≤ a.e)]

theorem sub_toRat (a b : Dy) : (a.sub b).toRat = a.toRat - b.toRat := by simp only [sub, add_toRat, neg_toRat]; grind

private theorem leB_iff (a b : Dy) : a.leB b = true ↔ a.toRat ≤ b.toRat := by
  unfold leB; split
  · rename_i ha; simp only [decide_eq_true_eq, toRat, beq_iff_eq.mp ha, Rat.intCast_zero, Rat.zero_mul]
    rw [← Rat.zero_mul ((2 : Rat) ^ b.e), rat_mul_le_mul_iff_of_pos_right (two_zpow_pos b.e)]
    simpa using (Rat.intCast_le_intCast (a := 0) (b := b.m)).symm
  · split
    · rename_i hb; simp only [decide_eq_true_eq, toRat, beq_iff_eq.mp hb, Rat.intCast_zero, Rat.zero_mul]
      rw [← Rat.zero_mul ((2 : Rat) ^ a.e), rat_mul_le_mul_iff_of_pos_right (two_zpow_pos a.e)]
      simpa using (Rat.intCast_le_intCast (a := a.m) (b := 0)).symm
    · split
      · rename_i hab; simp only [decide_eq_true_eq, toRat]
        rw [← dy_shift_toRat b.m hab, rat_mul_le_mul_iff_of_pos_right (two_zpow_pos a.e)]; exact Rat.intCast_le_intCast.symm
      · rename_i hnot; simp only [decide_eq_true_eq, toRat]
        rw [← dy_shift_toRat a.m (by omega : b.e ≤ a.e), rat_mul_le_mul_iff_of_pos_right (two_zpow_pos b.e)]; exact Rat.intCast_le_intCast.symm

theorem leB_sound {a b : Dy} (h : a.leB b = true) : a.toRat ≤ b.toRat := (leB_iff a b).mp h

theorem leB_false_sound {a b : Dy} (h : a.leB b = false) : b.toRat ≤ a.toRat := by
  have : ¬ a.toRat ≤ b.toRat := fun hle => by rw [(leB_iff a b).mpr hle] at h; cases h
  grind

theorem ltB_sound {a b : Dy} (h : a.ltB b = true) : a.toRat < b.toRat := by
  have : ¬ b.toRat ≤ a.toRat := fun hle => by unfold ltB at h; rw [(leB_iff b a).mpr hle] at h; cases h
  grind

theorem maxFinite_lt_rneOverflow (fk : FKind) : (maxFinite fk).toRat < (rneOverflow fk).toRat :=
  ltB_sound (by cases fk <;> decide)

theorem max_ge_left (a b : Dy) : a.toRat ≤ (a.max b).toRat := by unfold max; cases h : a.leB b <;> simp [leB_sound, h]
theorem max_ge_right (a b : Dy) : b.toRat ≤ (a.max b).toRat := by unfold max; cases h : a.leB b <;> simp [leB_false_sound, h]
theorem min_le_left (a b : Dy) : (a.min b).toRat ≤ a.toRat := by unfold min; cases h : a.leB b <;> simp [leB_false_sound, h]
theorem min_le_right (a b : Dy) : (a.min b).toRat ≤ b.toRat := by unfold min; cases h : a.leB b <;> simp [leB_sound, h]

theorem shiftRightRoundUp_sound (d : Dy) (k : Nat) : d.toRat ≤ (d.shiftRightRoundUp k).toRat := by
  unfold shiftRightRoundUp; split
  · exact Rat.le_refl
  · dsimp only
    let s : Int := ((2 : Nat) ^ k : Int)
    have hs_pos : 0 < s := by have := Nat.two_pow_pos k; omega
    have hdiv : s * d.m.ediv s + d.m.emod s = d.m := Int.mul_ediv_add_emod d.m s
    have hrem_lt : d.m.emod s < s := Int.emod_lt_of_pos d.m hs_pos
    have hceil : d.m ≤ (if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1) * s := by
      split
      · rename_i hr0; rw [beq_iff_eq.mp hr0, Int.add_zero, Int.mul_comm] at hdiv; omega
      · have : (d.m.ediv s + 1) * s = s * d.m.ediv s + s := by grind
        omega
    simp only [toRat]; rw [← dy_shift_toRat _ (by omega : d.e ≤ d.e + k), show (d.e + (k : Int) - d.e).toNat = k by omega]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hceil) (two_zpow_nonneg d.e)

theorem le_min {x : Rat} {a b : Dy} (ha : x ≤ a.toRat) (hb : x ≤ b.toRat) : x ≤ (a.min b).toRat := by unfold min; split <;> assumption
theorem min_nonneg {a b : Dy} (ha : 0 ≤ a.toRat) (hb : 0 ≤ b.toRat) : 0 ≤ (a.min b).toRat := le_min ha hb

theorem pos_of_nonneg_of_m_ne {d : Dy} (hnn : 0 ≤ d.toRat) (hne : d.m ≠ 0) : 0 < d.toRat := by
  have hm_nn : 0 ≤ d.m := by
    by_cases h : 0 ≤ d.m
    · exact h
    · have hmR : (d.m : Rat) < 0 := by simpa using (Rat.intCast_lt_intCast (a := d.m) (b := 0)).mpr (by omega)
      have := Rat.mul_pos (show 0 < -(d.m : Rat) by grind) (two_zpow_pos d.e); simp only [toRat] at hnn; grind
  exact Rat.mul_pos (by simpa using (Rat.intCast_lt_intCast (a := 0) (b := d.m)).mpr (by omega)) (two_zpow_pos d.e)

end Dy

namespace DyEst

def Holds (e : DyEst) (impl exact : Rat) : Prop :=
  e.lo.toRat ≤ exact ∧ exact ≤ e.hi.toRat ∧ 0 ≤ e.absErr.toRat ∧ 0 ≤ e.relErr.toRat ∧
  (impl - exact).abs ≤ e.absErr.toRat + e.relErr.toRat * exact.abs

theorem abs_le_maxAbs {e : DyEst} {exact : Rat} (hlo : e.lo.toRat ≤ exact) (hhi : exact ≤ e.hi.toRat) :
    exact.abs ≤ e.maxAbs.toRat := by
  unfold maxAbs
  have hL : e.lo.toRat.abs ≤ (e.lo.abs.max e.hi.abs).toRat := by rw [← Dy.abs_toRat]; exact Dy.max_ge_left _ _
  have hR : e.hi.toRat.abs ≤ (e.lo.abs.max e.hi.abs).toRat := by rw [← Dy.abs_toRat]; exact Dy.max_ge_right _ _
  have := rat_le_abs e.hi.toRat; have := rat_neg_le_abs e.lo.toRat; unfold Rat.abs; split <;> grind

theorem maxAbs_nonneg (e : DyEst) : (0 : Rat) ≤ e.maxAbs.toRat :=
  Rat.le_trans (by rw [Dy.abs_toRat]; exact Rat.abs_nonneg) (Dy.max_ge_left e.lo.abs e.hi.abs)

theorem const_sound (c : Dy) : (const c).Holds c.toRat c.toRat :=
  ⟨Rat.le_refl, Rat.le_refl, by simp [const], by simp [const], by simp only [const, Dy.zero_toRat, Rat.abs]; grind⟩

theorem var_sound {lo hi : Dy} {x : Rat} (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) : (var lo hi).Holds x x :=
  ⟨hlo, hhi, by simp [var], by simp [var], by simp only [var, Dy.zero_toRat, Rat.abs]; grind⟩

theorem neg_sound {a : DyEst} {impl exact : Rat} (ha : a.Holds impl exact) : a.neg.Holds (-impl) (-exact) := by
  rcases ha with ⟨hlo, hhi, habs, hrel, herr⟩
  refine ⟨by simp only [neg, Dy.neg_toRat]; grind, by simp only [neg, Dy.neg_toRat]; grind, habs, hrel, ?_⟩
  rw [show (-impl - -exact).abs = (impl - exact).abs by rw [show -impl - -exact = -(impl - exact) by grind, rat_abs_neg], rat_abs_neg]
  exact herr

theorem add_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat} (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.add b).Holds (impl1 + impl2) (exact1 + exact2) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩; rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  have hlo : (a.lo.add b.lo).toRat ≤ exact1 + exact2 := by rw [Dy.add_toRat]; grind
  have hhi : exact1 + exact2 ≤ (a.hi.add b.hi).toRat := by rw [Dy.add_toRat]; grind
  have htri : ((impl1 + impl2) - (exact1 + exact2)).abs ≤ (impl1 - exact1).abs + (impl2 - exact2).abs := by
    rw [show (impl1 + impl2) - (exact1 + exact2) = (impl1 - exact1) + (impl2 - exact2) by grind]; exact rat_abs_add_le _ _
  unfold add; dsimp only; split
  · rename_i hss
    have hsumAbs : (exact1 + exact2).abs = exact1.abs + exact2.abs := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hss
      rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 := Rat.le_trans (Dy.nonnegB_sound h1) haLo; have he2 := Rat.le_trans (Dy.nonnegB_sound h2) hbLo
        simp [Rat.abs, he1, he2, (by grind : 0 ≤ exact1 + exact2)]
      · have he1 := Rat.le_trans haHi (by simpa using Dy.leB_sound h1); have he2 := Rat.le_trans hbHi (by simpa using Dy.leB_sound h2)
        unfold Rat.abs; split <;> split <;> split <;> grind
    refine ⟨hlo, hhi, by rw [Dy.add_toRat]; grind, Rat.le_trans haRel (Dy.max_ge_left _ _), ?_⟩
    have := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_left a.relErr b.relErr) (Rat.abs_nonneg (x := exact1))
    have := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_right a.relErr b.relErr) (Rat.abs_nonneg (x := exact2))
    rw [Dy.add_toRat, hsumAbs]; grind
  · have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs haLo haHi) haRel
    have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs hbLo hbHi) hbRel
    have := Rat.mul_nonneg haRel (maxAbs_nonneg a); have := Rat.mul_nonneg hbRel (maxAbs_nonneg b)
    refine ⟨hlo, hhi, by simp only [Dy.add_toRat, Dy.mul_toRat]; grind, by simp, ?_⟩
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.zero_toRat]; grind

theorem sub_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat} (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.sub b).Holds (impl1 - impl2) (exact1 - exact2) := by
  simpa [sub, (by grind : impl1 + -impl2 = impl1 - impl2), (by grind : exact1 + -exact2 = exact1 - exact2)] using add_sound ha (neg_sound hb)

private theorem mul_mem_interval {u v1 v2 v lo hi : Rat} (hv1 : v1 ≤ v) (hv2 : v ≤ v2)
    (hl1 : lo ≤ u * v1) (hl2 : lo ≤ u * v2) (hh1 : u * v1 ≤ hi) (hh2 : u * v2 ≤ hi) : lo ≤ u * v ∧ u * v ≤ hi := by
  by_cases hu : 0 ≤ u
  · exact ⟨Rat.le_trans hl1 (Rat.mul_le_mul_of_nonneg_left hv1 hu), Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hv2 hu) hh2⟩
  · have hnu : 0 ≤ -u := by grind
    have := Rat.mul_le_mul_of_nonneg_left hv1 hnu; have := Rat.mul_le_mul_of_nonneg_left hv2 hnu
    exact ⟨Rat.le_trans hl2 (by grind), Rat.le_trans (by grind) hh1⟩

private theorem interval_mul_bounds {a1 a2 b1 b2 x y lo hi : Rat} (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2)
    (hlo1 : lo ≤ a1 * b1) (hlo2 : lo ≤ a1 * b2) (hlo3 : lo ≤ a2 * b1) (hlo4 : lo ≤ a2 * b2)
    (hhi1 : a1 * b1 ≤ hi) (hhi2 : a1 * b2 ≤ hi) (hhi3 : a2 * b1 ≤ hi) (hhi4 : a2 * b2 ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  have ha1 := mul_mem_interval hy1 hy2 hlo1 hlo2 hhi1 hhi2; have ha2 := mul_mem_interval hy1 hy2 hlo3 hlo4 hhi3 hhi4
  simpa [Rat.mul_comm] using mul_mem_interval hx1 hx2
    (by rw [Rat.mul_comm]; exact ha1.1) (by rw [Rat.mul_comm]; exact ha2.1)
    (by rw [Rat.mul_comm]; exact ha1.2) (by rw [Rat.mul_comm]; exact ha2.2)

theorem mul_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat} (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.mul b).Holds (impl1 * impl2) (exact1 * exact2) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩; rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  let p1 := a.lo.mul b.lo; let p2 := a.lo.mul b.hi; let p3 := a.hi.mul b.lo; let p4 := a.hi.mul b.hi
  let lo := (p1.min p2).min (p3.min p4); let hi := (p1.max p2).max (p3.max p4)
  have hbounds := interval_mul_bounds haLo haHi hbLo hbHi (lo := lo.toRat) (hi := hi.toRat)
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.min_le_left _ _) (Dy.min_le_left _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.min_le_left _ _) (Dy.min_le_right _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.min_le_right _ _) (Dy.min_le_left _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.min_le_right _ _) (Dy.min_le_right _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.max_ge_left _ _) (Dy.max_ge_left _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.max_ge_right _ _) (Dy.max_ge_left _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.max_ge_left _ _) (Dy.max_ge_right _ _))
    (by rw [← Dy.mul_toRat]; exact Rat.le_trans (Dy.max_ge_right _ _) (Dy.max_ge_right _ _))
  let d1 := impl1 - exact1; let d2 := impl2 - exact2
  have hdecomp : impl1 * impl2 - exact1 * exact2 = d1 * exact2 + exact1 * d2 + d1 * d2 := by simp only [d1, d2]; grind
  have htri1 : (d1 * exact2 + exact1 * d2 + d1 * d2).abs ≤ (d1 * exact2).abs + (exact1 * d2).abs + (d1 * d2).abs := by
    have := rat_abs_add_le (d1 * exact2 + exact1 * d2) (d1 * d2); have := rat_abs_add_le (d1 * exact2) (exact1 * d2); grind
  rw [rat_abs_mul, rat_abs_mul, rat_abs_mul] at htri1
  have := Rat.mul_le_mul_of_nonneg_right haErr (Rat.abs_nonneg (x := exact2))
  have := Rat.mul_le_mul_of_nonneg_left hbErr (Rat.abs_nonneg (x := exact1))
  have hbd2_nn : 0 ≤ b.absErr.toRat + b.relErr.toRat * exact2.abs := by have := Rat.mul_nonneg hbRel (Rat.abs_nonneg (x := exact2)); grind
  have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbErr (Rat.abs_nonneg (x := d1))) (Rat.mul_le_mul_of_nonneg_right haErr hbd2_nn)
  have hA1 := Rat.mul_nonneg haAbs (by grind : 0 ≤ 1 + b.relErr.toRat)
  have hB1 := Rat.mul_nonneg hbAbs (by grind : 0 ≤ 1 + a.relErr.toRat)
  have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs hbLo hbHi) hA1
  have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs haLo haHi) hB1
  refine ⟨hbounds.1, hbounds.2,
    by simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
       have := Rat.mul_nonneg hA1 (maxAbs_nonneg b); have := Rat.mul_nonneg hB1 (maxAbs_nonneg a); have := Rat.mul_nonneg haAbs hbAbs; grind,
    by simp only [mul, Dy.add_toRat, Dy.mul_toRat]; have := Rat.mul_nonneg haRel hbRel; grind, ?_⟩
  simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat, rat_abs_mul]; rw [hdecomp]; grind

theorem fma_sound {a b c : DyEst} {implA exactA implB exactB implC exactC : Rat}
    (ha : a.Holds implA exactA) (hb : b.Holds implB exactB) (hc : c.Holds implC exactC) :
    (fma a b c).Holds (implA * implB + implC) (exactA * exactB + exactC) := add_sound (mul_sound ha hb) hc

theorem round_sound {e : DyEst} {u eta : Dy} {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hu : 0 ≤ u.toRat) (heta : 0 ≤ eta.toRat) (hrnd : (impl' - impl).abs ≤ u.toRat * impl.abs + eta.toRat) :
    (e.round u eta).Holds impl' exact := by
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  refine ⟨hlo, hhi,
    by simp only [round, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]; have := Rat.mul_nonneg (by grind : 0 ≤ 1 + u.toRat) habs; grind,
    by simp only [round, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]; have := Rat.mul_nonneg (by grind : 0 ≤ 1 + u.toRat) hrel; grind, ?_⟩
  have := rat_abs_sub_le impl' impl exact
  have himpl : impl.abs ≤ (impl - exact).abs + exact.abs := by
    have h1 := rat_abs_add_le (impl - exact) exact; rwa [show (impl - exact) + exact = impl by grind] at h1
  have := Rat.mul_le_mul_of_nonneg_left himpl hu
  have := Rat.mul_le_mul_of_nonneg_left herr (by grind : 0 ≤ 1 + u.toRat)
  simp only [round, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]; grind

theorem compressErr_sound {e : DyEst} {impl exact : Rat} (k : Nat) (he : e.Holds impl exact) :
    (e.compressErr k).Holds impl exact := by
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  have hA := Dy.shiftRightRoundUp_sound e.absErr k; have hR := Dy.shiftRightRoundUp_sound e.relErr k
  refine ⟨hlo, hhi, Rat.le_trans habs hA, Rat.le_trans hrel hR, ?_⟩
  have := Rat.mul_le_mul_of_nonneg_right hR (Rat.abs_nonneg (x := exact)); simp only [compressErr]; grind

theorem withinTolB_sound {e : DyEst} {atol rtol : Dy} {impl exact : Rat} (he : e.Holds impl exact)
    (htol : e.withinTolB atol rtol = true) : (impl - exact).abs ≤ atol.toRat + rtol.toRat * exact.abs := by
  rcases he with ⟨hlo, hhi, _, hrel, herr⟩
  unfold withinTolB at htol; simp only [Bool.or_eq_true, Bool.and_eq_true] at htol
  rcases htol with (⟨hA, hR⟩ | ⟨hR, hA⟩) | ⟨hRnn, hA⟩
  · have := Dy.leB_sound hA; have := Rat.mul_le_mul_of_nonneg_right (Dy.leB_sound hR) (Rat.abs_nonneg (x := exact)); grind
  · have := Dy.leB_sound hR; have hAle := Dy.leB_sound hA; simp only [Dy.add_toRat, Dy.mul_toRat, Dy.sub_toRat] at hAle
    have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs hlo hhi) (by grind : 0 ≤ e.relErr.toRat - rtol.toRat); grind
  · have hAle := Dy.leB_sound hA; simp only [Dy.add_toRat, Dy.mul_toRat] at hAle
    have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs hlo hhi) hrel
    have := Rat.mul_nonneg (Dy.nonnegB_sound hRnn) (Rat.abs_nonneg (x := exact)); grind

theorem err_le_totalErr {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) : (impl - exact).abs ≤ e.totalErr.toRat := by
  rcases he with ⟨hlo, hhi, _, hrel, herr⟩
  have := Rat.mul_le_mul_of_nonneg_left (abs_le_maxAbs hlo hhi) hrel; simp only [totalErr, Dy.add_toRat, Dy.mul_toRat]; grind

theorem totalErr_nonneg {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) : (0 : Rat) ≤ e.totalErr.toRat :=
  Rat.le_trans Rat.abs_nonneg (err_le_totalErr he)

theorem impl_bounds {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) : e.implLo.toRat ≤ impl ∧ impl ≤ e.implHi.toRat := by
  have := (rat_abs_le_iff (impl - exact) e.totalErr.toRat).mp (err_le_totalErr he)
  rcases he with ⟨hlo, hhi, _, _, _⟩; simp only [implLo, implHi, Dy.sub_toRat, Dy.add_toRat]; grind

theorem implMaxAbs_sound {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) : impl.abs ≤ e.implMaxAbs.toRat := by
  have herr := err_le_totalErr he; rcases he with ⟨hlo, hhi, _, _, _⟩; have := abs_le_maxAbs hlo hhi
  have htri : impl.abs ≤ (impl - exact).abs + exact.abs := by
    have h1 := rat_abs_add_le (impl - exact) exact; rwa [show (impl - exact) + exact = impl by grind] at h1
  simp only [implMaxAbs, Dy.add_toRat, Dy.mul_toRat]; simp only [totalErr, Dy.add_toRat, Dy.mul_toRat] at herr; grind

theorem roundFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool} {impl exact : Rat} (he : e.Holds impl exact)
    (hchk : e.roundFmtChecked? fk ftz = some e') :
    impl.abs < (Dy.rneOverflow fk).toRat ∧
    ∀ impl', (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs + (Dy.appleRoundEta fk ftz).toRat → e'.Holds impl' exact := by
  unfold roundFmtChecked? at hchk; split at hchk
  · rename_i hlt; simp only [Option.some.injEq] at hchk; subst hchk
    have := Dy.ltB_sound hlt; have := implMaxAbs_sound he
    exact ⟨by grind, fun _ hrnd => round_sound he (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hrnd⟩
  · cases hchk

def AppleFmaRoundStep (fk : FKind) (ftz : Bool) (impl impl' : Rat) : Prop :=
  match fk with
  | .bfloat => ∃ impl32 : Rat,
      (impl32 - impl).abs ≤ (Dy.unitRoundoff .float).toRat * impl.abs + (Dy.ftzTau .float).toRat ∧
      (impl' - impl32).abs ≤ (Dy.unitRoundoff .bfloat).toRat * impl32.abs + (Dy.ftzTau .bfloat).toRat
  | _ => (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs + (Dy.appleRoundEta fk ftz).toRat

theorem fmaRoundFmt_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hstep : AppleFmaRoundStep fk ftz impl impl') : (e.fmaRoundFmt fk ftz).Holds impl' exact := by
  cases fk with
  | bfloat =>
    rcases hstep with ⟨impl32, h32, hbf⟩
    exact round_sound (round_sound he (Dy.unitRoundoff_nonneg .float) (Dy.roundEta_nonneg .float true) (by simpa [Dy.roundEta] using h32))
      (Dy.unitRoundoff_nonneg .bfloat) (Dy.roundEta_nonneg .bfloat true) (by simpa [Dy.roundEta] using hbf)
  | half | float | double => exact round_sound he (Dy.unitRoundoff_nonneg _) (Dy.appleRoundEta_nonneg _ ftz) hstep

theorem fmaRoundFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hchk : e.fmaRoundFmtChecked? fk ftz = some e') (hstep : AppleFmaRoundStep fk ftz impl impl') :
    e'.Holds impl' exact ∧ (fk = .bfloat → impl.abs < (Dy.rneOverflow .float).toRat) ∧ (fk ≠ .bfloat → impl.abs < (Dy.rneOverflow fk).toRat) := by
  cases fk with
  | bfloat =>
    unfold fmaRoundFmtChecked? at hchk; dsimp only at hchk; split at hchk
    · rename_i hlt32; split at hchk
      · simp only [Option.some.injEq] at hchk; subst hchk; have := Dy.ltB_sound hlt32; have := implMaxAbs_sound he
        exact ⟨fmaRoundFmt_sound (fk := .bfloat) (ftz := ftz) he hstep, fun _ => by grind, fun hne => absurd rfl hne⟩
      · cases hchk
    · cases hchk
  | half | float | double =>
    have ⟨hovf, hholds⟩ := roundFmtChecked?_sound he hchk
    exact ⟨hholds impl' hstep, (fun h => by cases h), (fun _ => hovf)⟩

theorem flushInput_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hflush : if ftz && (fk == .float || fk == .bfloat) then
        (impl.abs < (Dy.ftzTau fk).toRat → impl' = 0) ∧ (¬ (impl.abs < (Dy.ftzTau fk).toRat) → impl' = impl)
      else impl' = impl) : (e.flushInput fk ftz).Holds impl' exact := by
  have hcases : (ftz && (fk == .float || fk == .bfloat)) = false ∨ (ftz = true ∧ (fk = .float ∨ fk = .bfloat)) := by
    cases ftz <;> cases fk <;> decide
  rcases hcases with hno | ⟨rfl, hfk⟩
  · have heq : impl' = impl := by simpa [hno] using hflush
    subst heq
    have hcond : (!ftz || fk == .half || fk == .double || e.subnormalFreeB fk) = true := by
      cases ftz <;> cases fk <;> (try (exfalso; revert hno; decide)) <;>
        simp [show (FKind.half == FKind.half) = true by decide, show (FKind.double == FKind.double) = true by decide]
    simpa [flushInput, hcond] using he
  · have hfl : (impl.abs < (Dy.ftzTau fk).toRat → impl' = 0) ∧ (¬ (impl.abs < (Dy.ftzTau fk).toRat) → impl' = impl) := by
      simpa [(by rcases hfk with rfl | rfl <;> decide : (true && (fk == .float || fk == .bfloat)) = true)] using hflush
    unfold flushInput; cases hsf : e.subnormalFreeB fk
    · have hcond : (!true || fk == .half || fk == .double || false) = false := by rcases hfk with rfl | rfl <;> decide
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
      have := Dy.ftzTau_nonneg fk; refine ⟨hlo, hhi, by rw [Dy.add_toRat]; grind, hrel, ?_⟩
      have hdiff : (impl' - impl).abs ≤ (Dy.ftzTau fk).toRat := by
        by_cases hlt : impl.abs < (Dy.ftzTau fk).toRat
        · rw [hfl.1 hlt, show (0 : Rat) - impl = -impl by grind, rat_abs_neg]; exact Rat.le_of_lt hlt
        · rw [hfl.2 hlt]; simp only [Rat.abs]; grind
      have := rat_abs_sub_le impl' impl exact; rw [Dy.add_toRat]; grind
    · simp only [Bool.or_true, ↓reduceIte]; have ⟨hilo, hihi⟩ := impl_bounds he
      unfold subnormalFreeB at hsf; simp only [Bool.or_eq_true, Bool.and_eq_true] at hsf
      have heq : impl' = impl := by
        rcases hsf with (hpos | hneg) | ⟨hge0, hle0⟩
        · have := Dy.leB_sound hpos; have := rat_le_abs impl; exact hfl.2 (by grind)
        · have := Dy.leB_sound hneg; rw [Dy.neg_toRat] at this; have := rat_neg_le_abs impl; exact hfl.2 (by grind)
        · have := Rat.le_trans (Dy.nonnegB_sound hge0) hilo; have := Rat.le_trans hihi (by simpa using Dy.leB_sound hle0)
          by_cases hlt : impl.abs < (Dy.ftzTau fk).toRat
          · rw [hfl.1 hlt]; grind
          · exact hfl.2 hlt
      simpa [heq] using he

theorem roundAddFmt_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hrnd : (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs +
      (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat) :
    (e.roundAddFmt fk ftz).Holds impl' exact :=
  round_sound he (Dy.unitRoundoff_nonneg fk) (by split; simp; exact Dy.appleRoundEta_nonneg fk ftz) hrnd

theorem select_stable_sound {a b : DyEst} {implA exactA implB exactB : Rat} (ha : a.Holds implA exactA)
    (hb : b.Holds implB exactB) (c : Bool) : (select a b true).Holds (if c then implA else implB) (if c then exactA else exactB) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩; rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  have hAbsNN := Rat.le_trans haAbs (Dy.max_ge_left a.absErr b.absErr); have hRelNN := Rat.le_trans haRel (Dy.max_ge_left a.relErr b.relErr)
  cases c <;> simp only [select, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨Rat.le_trans (Dy.min_le_right _ _) hbLo, Rat.le_trans hbHi (Dy.max_ge_right _ _), hAbsNN, hRelNN, ?_⟩
    have := Dy.max_ge_right a.absErr b.absErr; have := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_right a.relErr b.relErr) (Rat.abs_nonneg (x := exactB)); grind
  · refine ⟨Rat.le_trans (Dy.min_le_left _ _) haLo, Rat.le_trans haHi (Dy.max_ge_left _ _), hAbsNN, hRelNN, ?_⟩
    have := Dy.max_ge_left a.absErr b.absErr; have := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_left a.relErr b.relErr) (Rat.abs_nonneg (x := exactA)); grind

private theorem min_le_ite {a b : Dy} {x y : Rat} (hx : a.toRat ≤ x) (hy : b.toRat ≤ y) (c : Bool) : (a.min b).toRat ≤ if c then x else y := by
  cases c
  · exact Rat.le_trans (Dy.min_le_right _ _) hy
  · exact Rat.le_trans (Dy.min_le_left _ _) hx

private theorem ite_le_max {a b : Dy} {x y : Rat} (hx : x ≤ a.toRat) (hy : y ≤ b.toRat) (c : Bool) : (if c then x else y) ≤ (a.max b).toRat := by
  cases c
  · exact Rat.le_trans hy (Dy.max_ge_right _ _)
  · exact Rat.le_trans hx (Dy.max_ge_left _ _)

theorem select_unstable_sound {a b : DyEst} {implA exactA implB exactB : Rat} (ha : a.Holds implA exactA)
    (hb : b.Holds implB exactB) (cImpl cExact : Bool) :
    (select a b false).Holds (if cImpl then implA else implB) (if cExact then exactA else exactB) := by
  have ⟨hiALo, hiAHi⟩ := impl_bounds ha; have ⟨hiBLo, hiBHi⟩ := impl_bounds hb
  rcases ha with ⟨haLo, haHi, _, _, _⟩; rcases hb with ⟨hbLo, hbHi, _, _, _⟩
  have heLo := min_le_ite haLo hbLo cExact; have heHi := ite_le_max haHi hbHi cExact
  have := min_le_ite hiALo hiBLo cImpl; have := ite_le_max hiAHi hiBHi cImpl
  have h1 := Dy.max_ge_left ((a.implHi.max b.implHi).sub (a.lo.min b.lo)) ((a.hi.max b.hi).sub (a.implLo.min b.implLo))
  have h2 := Dy.max_ge_right ((a.implHi.max b.implHi).sub (a.lo.min b.lo)) ((a.hi.max b.hi).sub (a.implLo.min b.implLo))
  rw [Dy.sub_toRat] at h1 h2
  have hdiff : ((if cImpl then implA else implB) - (if cExact then exactA else exactB)).abs ≤
      (((a.implHi.max b.implHi).sub (a.lo.min b.lo)).max ((a.hi.max b.hi).sub (a.implLo.min b.implLo))).toRat := by
    rw [rat_abs_le_iff]; grind
  refine ⟨heLo, heHi, Rat.le_trans Rat.abs_nonneg hdiff, by simp [select], ?_⟩
  simp only [select, Bool.false_eq_true, ↓reduceIte, Dy.zero_toRat]; grind

theorem sterbenzExactB_sound {a b : DyEst} {fk : FKind} {ftz : Bool} {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) (hs : sterbenzExactB a b fk ftz = true) :
    (fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat)) ∧
    ((0 ≤ impl1 ∧ 0 ≤ impl2 ∧ impl2 ≤ 2 * impl1 ∧ impl1 ≤ 2 * impl2) ∨
     (impl1 ≤ 0 ∧ impl2 ≤ 0 ∧ 2 * impl1 ≤ impl2 ∧ 2 * impl2 ≤ impl1)) := by
  have ⟨haLo, haHi⟩ := impl_bounds ha; have ⟨hbLo, hbHi⟩ := impl_bounds hb
  unfold sterbenzExactB at hs; simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  rcases hs with ⟨hnoFtz, hbranch⟩
  refine ⟨by revert hnoFtz; cases fk <;> cases ftz <;> decide, ?_⟩
  rcases hbranch with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · have := Dy.leB_sound h3; have := Dy.leB_sound h4; simp only [Dy.mul_toRat, Dy.ofInt_toRat] at *
    exact .inl ⟨Rat.le_trans (Dy.nonnegB_sound h1) haLo, Rat.le_trans (Dy.nonnegB_sound h2) hbLo, by grind, by grind⟩
  · have := Dy.leB_sound h3; have := Dy.leB_sound h4; simp only [Dy.mul_toRat, Dy.ofInt_toRat] at *
    exact .inr ⟨Rat.le_trans haHi (by simpa using Dy.leB_sound h1), Rat.le_trans hbHi (by simpa using Dy.leB_sound h2), by grind, by grind⟩

theorem subRoundFmt_sound {a b : DyEst} {fk : FKind} {ftz : Bool} {impl1 exact1 impl2 exact2 implOut : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2)
    (hstep : if sterbenzExactB a b fk ftz then implOut = impl1 - impl2
      else (implOut - (impl1 - impl2)).abs ≤ (Dy.unitRoundoff fk).toRat * (impl1 - impl2).abs +
        (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat) :
    (subRoundFmt a b fk ftz).Holds implOut (exact1 - exact2) := by
  unfold subRoundFmt; split
  · rename_i hs; have heq : implOut = impl1 - impl2 := by simpa [hs] using hstep
    subst heq; exact sub_sound ha hb
  · rename_i hs; exact roundAddFmt_sound (sub_sound ha hb) (by simpa [hs] using hstep)

end DyEst

theorem boundedError_ne_bitExact (atol rtol : Rat) : BoundedEquivTier.boundedError atol rtol ≠ BoundedEquivTier.bitExact := fun h => by cases h
theorem boundedError_ne_idealReal (atol rtol : Rat) : BoundedEquivTier.boundedError atol rtol ≠ BoundedEquivTier.idealReal := fun h => by cases h
theorem boundedError_label_ne_bitExact (atol rtol : Rat) : (BoundedEquivTier.boundedError atol rtol).label ≠ BoundedEquivTier.bitExact.label := by simp [BoundedEquivTier.label]
theorem boundedError_label_ne_idealReal (atol rtol : Rat) : (BoundedEquivTier.boundedError atol rtol).label ≠ BoundedEquivTier.idealReal.label := by simp [BoundedEquivTier.label]

end AIRLean.Prove
