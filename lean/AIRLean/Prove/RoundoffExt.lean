import AIRLean.Prove.Roundoff
import AIRLean.Prove.RoundoffExtDefs
import AIRLean.Prove.ProofUtil

/-!
# Extended GCD-free dyadic round-off envelopes (`Prove/RoundoffExt.lean`)

Extensions to `AIRLean.Prove.Roundoff` covering:
1. **`DyAffine`** (Daisy `AffineForm` style correlated affine arithmetic):
   - Noise-symbol linear forms `x0 + Σ c_i * ε_i ± rem` (`|ε_i| ≤ 1`) with exact linear
     cancellation (`x - x = 0`, `DyAffine.sub_self_zero`) and Daisy's O(1) diagonal quadratic
     midpoint shift (`ε_i^2 ∈ [0, 1]` shifted by `Dy.half`, halving diagonal error growth).
2. **Extended `DyEst` combinators**:
   - `DyEst.inv?` / `DyEst.div?`: outward-rounded GCD-free dyadic reciprocal guarded by
     `0 ∉ [implLo, implHi]` and verified by outward-bound multiplication (`DyEst.inv?_sound`,
     `DyEst.div?_sound`).
   - `DyEst.sqrt?`: guarded by `implLo ≥ 0` with a verified dyadic square-root enclosure witness
     (`DyEst.sqrt?_sound`).
   - `DyEst.approxUlp` / `DyEst.approxUlpFmt`: `k`-ULP approximate operation bound
     (`u_k = k * u`, `eta_k = k * eta`, TensorLean `Approximate.lean`).
   - `DyEst.permInvariantSum`: `m`-way unordered reduction envelope syntactically invariant under
     `List.Perm` (`permInvariantSum_perm`) and sound over all permutations and binary reduction
     trees (`permInvariantSum_sound`, TensorLean §4.4).
   - `DyEst.tighten` / `DyEst.tightenDual`: Frama-C Numerors bidirectional `absErr ↔ relErr`
     narrowing when `minAbs > 0`.
   - `RoundDir` (`rne | rtz | rtp | rtn`) + `Dy.dirUnitRoundoff` (`u` for `rne`, `2*u` for directed
     modes) + `DyEst.roundDir` / `DyEst.roundDir_sound`.
3. **Gappa certified interval dichotomy cover checker (`checkDichotomyB`)**:
   - Verifies non-empty contiguous/overlapping sub-box covers of `[lo, hi]` where every sub-box
     satisfies a boolean certificate predicate (`checkDichotomyB_sound`).
-/

namespace AIRLean.Prove
open AIRLean.IR
open AIRLean.Prove.ProofUtil

/-! ## Local rational and dyadic helpers -/

private theorem rat_mul_cancel_right {x y : Rat} (hx : x ≠ 0) : (y * x) * x⁻¹ = y := by
  rw [Rat.mul_assoc, Rat.mul_inv_cancel x hx, Rat.mul_one]

private theorem rat_inv_le_of_one_le_mul {x y : Rat} (hx : 0 < x) (h : 1 ≤ y * x) :
    x⁻¹ ≤ y := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hx))
  rwa [Rat.one_mul, rat_mul_cancel_right (by grind)] at h1

private theorem rat_le_inv_of_mul_le_one {x y : Rat} (hx : 0 < x) (h : y * x ≤ 1) :
    y ≤ x⁻¹ := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hx))
  rwa [Rat.one_mul, rat_mul_cancel_right (by grind)] at h1

private theorem rat_inv_antitone {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  rw [Rat.inv_mul_cancel b (by grind)] at h1
  exact rat_le_inv_of_mul_le_one ha h1

private theorem rat_inv_neg {x : Rat} (hx : x ≠ 0) : (-x)⁻¹ = -(x⁻¹) := by
  have h1 : (-x) * (-(x⁻¹)) = 1 := by
    rw [show (-x) * (-(x⁻¹)) = x * x⁻¹ by grind, Rat.mul_inv_cancel x hx]
  have h2 := congrArg (fun t => (-x)⁻¹ * t) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (-x) (by grind), Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_abs_inv {x : Rat} (hx : x ≠ 0) : x⁻¹.abs = (x.abs)⁻¹ := by
  by_cases hpos : 0 < x
  · rw [rat_abs_of_nonneg (Rat.le_of_lt hpos), rat_abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos))]
  · have hnx : 0 < -x := by grind
    have hinv_pos : 0 < (-x)⁻¹ := Rat.inv_pos.mpr hnx
    rw [rat_abs_of_nonpos (by grind : x ≤ 0), rat_abs_of_nonpos (by rw [rat_inv_neg hx] at hinv_pos; grind),
      rat_inv_neg hx]

private theorem rat_abs_mul_le {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) (ha : 0 ≤ a) :
    (x * y).abs ≤ a * b := by
  rw [rat_abs_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left hy ha)

private theorem rat_sq_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hgt : b < a
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) hb
    have := Rat.mul_pos (show 0 < a - b by grind) (show 0 < a by grind)
    grind
  · grind

private theorem rat_div_eq_mul_inv (a b : Rat) : a / b = a * b⁻¹ := rfl

namespace Dy

@[simp] theorem half_toRat (d : Dy) : d.half.toRat = d.toRat * ((2 : Rat) ^ (-1 : Int)) := by
  unfold half
  split
  · rename_i h; simp [toRat, zero, beq_iff_eq.mp h]
  · simp only [toRat]
    rw [show (2 : Rat) ^ (d.e - 1) = (2 : Rat) ^ d.e * (2 : Rat) ^ (-1 : Int) by
      rw [← Rat.zpow_add two_rat_ne_zero]; congr 1]
    grind

theorem half_toRat_mul_two (d : Dy) : d.half.toRat * 2 = d.toRat := by
  rw [half_toRat, Rat.mul_assoc]
  have h : ((2 : Rat) ^ (-1 : Int)) * 2 = 1 := by
    change ((2 : Rat) ^ (1 : Nat))⁻¹ * 2 = 1
    rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact Rat.inv_mul_cancel 2 two_rat_ne_zero
  rw [h, Rat.mul_one]

theorem zero_m_toRat {d : Dy} (h : d.m = 0) : d.toRat = 0 := by
  simp [toRat, h]

theorem add_neg_self_m (d : Dy) : (d.add d.neg).m = 0 := by
  unfold add neg
  split
  · rename_i h
    have hm : d.m = 0 := beq_iff_eq.mp h
    simp [hm]
  · split
    · rename_i h1 h2
      have hm : -d.m = 0 := beq_iff_eq.mp h2
      omega
    · simp only [Int.le_refl, ↓reduceIte, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
      omega

end Dy

/-! ## 1. Correlated affine arithmetic (`DyAffine`, Daisy `AffineForm`) -/

namespace DyAffine

/-- Predicate that a noise assignment `ε` lies in `[-1, 1]^ℕ`. -/
def ValidEps (ε : Nat → Rat) : Prop :=
  ∀ i : Nat, (ε i).abs ≤ 1

/-- Correlated invariant: `v` is represented by `a` under the shared noise assignment `ε`. -/
def HoldsWith (a : DyAffine) (ε : Nat → Rat) (v : Rat) : Prop :=
  ValidEps ε ∧
  0 ≤ a.rem.toRat ∧
  (v - (a.x0.toRat + evalNoise a.noise ε)).abs ≤ a.rem.toRat

/-- Existential invariant: there exists a valid noise assignment `ε ∈ [-1, 1]^ℕ` witnessing `v`. -/
def Holds (a : DyAffine) (v : Rat) : Prop :=
  ∃ ε : Nat → Rat, a.HoldsWith ε v

/-! ### Soundness proofs for `DyAffine` -/

theorem evalNoise_abs_le (xs : List (Nat × Dy)) {ε : Nat → Rat} (hε : ValidEps ε) :
    (evalNoise xs ε).abs ≤ (noiseRad xs).toRat := by
  induction xs with
  | nil => simp [evalNoise, noiseRad]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [evalNoise, noiseRad, Dy.add_toRat, Dy.abs_toRat]
    have htri := rat_abs_add_le (c.toRat * ε i) (evalNoise rest ε)
    have h1 := rat_abs_mul_le (Rat.le_refl (a := c.toRat.abs)) (hε i) Rat.abs_nonneg
    grind

theorem evalNoise_addTerm (i : Nat) (c : Dy) (xs : List (Nat × Dy)) (ε : Nat → Rat) :
    evalNoise (addTerm i c xs) ε = evalNoise xs ε + c.toRat * ε i := by
  induction xs with
  | nil =>
    unfold addTerm
    split
    · rename_i h
      have hm : c.m = 0 := beq_iff_eq.mp h
      simp [evalNoise, Dy.zero_m_toRat hm]; grind
    · simp [evalNoise]; grind
  | cons p rest ih =>
    rcases p with ⟨j, d⟩
    unfold addTerm
    split
    · rename_i hij
      have heq : i = j := beq_iff_eq.mp hij
      subst heq
      dsimp only
      split
      · rename_i hs
        have hsm : (d.add c).m = 0 := beq_iff_eq.mp hs
        have hsr : d.toRat + c.toRat = 0 := by
          rw [← Dy.add_toRat]; exact Dy.zero_m_toRat hsm
        simp only [evalNoise]
        grind
      · simp only [evalNoise, Dy.add_toRat]
        grind
    · simp only [evalNoise, ih]
      grind

theorem evalNoise_addNoise (xs ys : List (Nat × Dy)) (ε : Nat → Rat) :
    evalNoise (addNoise xs ys) ε = evalNoise xs ε + evalNoise ys ε := by
  induction ys generalizing xs with
  | nil => simp [addNoise, evalNoise]; grind
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    change evalNoise (addNoise (addTerm i c xs) rest) ε =
      evalNoise xs ε + (c.toRat * ε i + evalNoise rest ε)
    rw [ih (addTerm i c xs), evalNoise_addTerm]
    grind

theorem evalNoise_negNoise (xs : List (Nat × Dy)) (ε : Nat → Rat) :
    evalNoise (negNoise xs) ε = -evalNoise xs ε := by
  induction xs with
  | nil => simp [negNoise, evalNoise]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    change (c.neg).toRat * ε i + evalNoise (negNoise rest) ε =
      -(c.toRat * ε i + evalNoise rest ε)
    rw [Dy.neg_toRat, ih]
    grind

theorem evalNoise_scaleNoise (k : Dy) (xs : List (Nat × Dy)) (ε : Nat → Rat) :
    evalNoise (scaleNoise k xs) ε = k.toRat * evalNoise xs ε := by
  unfold scaleNoise
  split
  · rename_i h
    have hm : k.m = 0 := beq_iff_eq.mp h
    simp [evalNoise, Dy.zero_m_toRat hm]
  · induction xs with
    | nil => simp [evalNoise]
    | cons p rest ih =>
      rcases p with ⟨i, c⟩
      simp only [List.foldr_cons, evalNoise_addTerm, ih, evalNoise, Dy.mul_toRat]
      grind

theorem addNoise_negNoise_self (xs : List (Nat × Dy)) :
    addNoise xs (negNoise xs) = [] := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [addNoise, negNoise, List.map_cons, List.foldl_cons]
    have hstep : addTerm i c.neg ((i, c) :: rest) = rest := by
      simp [addTerm, Dy.add_neg_self_m c]
    rw [hstep]
    exact ih

theorem const_sound_with (c : Dy) {ε : Nat → Rat} (hε : ValidEps ε) :
    (const c).HoldsWith ε c.toRat := by
  refine ⟨hε, by simp [const], ?_⟩
  simp only [const, evalNoise, Dy.zero_toRat, Rat.abs]; grind

/-- Soundness of `DyAffine.const`. -/
theorem const_sound (c : Dy) : (const c).Holds c.toRat :=
  ⟨fun _ => 0, const_sound_with c (fun _ => by change (0 : Rat).abs ≤ 1; decide)⟩

/-- Soundness of `DyAffine.var`: every `x ∈ [lo, hi]` is exactly represented by `var idx lo hi`. -/
theorem var_sound (idx : Nat) {lo hi : Dy} {x : Rat}
    (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    (var idx lo hi).Holds x := by
  let mid := (lo.add hi).half
  let rad := (hi.sub lo).half
  have hmid : mid.toRat * 2 = lo.toRat + hi.toRat := by rw [Dy.half_toRat_mul_two, Dy.add_toRat]
  have hrad : rad.toRat * 2 = hi.toRat - lo.toRat := by rw [Dy.half_toRat_mul_two, Dy.sub_toRat]
  by_cases hrm : rad.m == 0
  · have hrad0 : rad.toRat = 0 := Dy.zero_m_toRat (beq_iff_eq.mp hrm)
    refine ⟨fun _ => 0, fun _ => by change (0 : Rat).abs ≤ 1; decide, by simp [var], ?_⟩
    simp only [var, mid, rad, hrm, ↓reduceIte, evalNoise, Dy.zero_toRat, show x = mid.toRat by grind, Rat.abs]; grind
  · have hrad_pos : 0 < rad.toRat := Dy.pos_of_nonneg_of_m_ne (by grind) (fun h => hrm (beq_iff_eq.mpr h))
    let t : Rat := (x - mid.toRat) * rad.toRat⁻¹
    let ε : Nat → Rat := fun j => if j = idx then t else 0
    have hinv_pos : 0 < rad.toRat⁻¹ := Rat.inv_pos.mpr hrad_pos
    have ht_abs : t.abs ≤ 1 := by
      have hdiff : (x - mid.toRat).abs ≤ rad.toRat := by rw [rat_abs_le_iff]; grind
      have h2 := Rat.mul_le_mul_of_nonneg_right hdiff (Rat.le_of_lt hinv_pos)
      rw [Rat.mul_inv_cancel rad.toRat (by grind)] at h2
      simpa [t, rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt hinv_pos)] using h2
    have hε : ValidEps ε := fun j => by
      simp only [ε]; split
      · exact ht_abs
      · change (0 : Rat).abs ≤ 1; decide
    have hval : mid.toRat + rad.toRat * t = x := by
      simp only [t]; rw [show rad.toRat * ((x - mid.toRat) * rad.toRat⁻¹) = (x - mid.toRat) * (rad.toRat * rad.toRat⁻¹) by grind,
        Rat.mul_inv_cancel rad.toRat (by grind)]; grind
    refine ⟨ε, hε, by simp [var], ?_⟩
    simp only [var, mid, rad, hrm, Bool.false_eq_true, ↓reduceIte, evalNoise, Dy.zero_toRat, ε, ↓reduceIte]
    rw [show x - (mid.toRat + (rad.toRat * t + 0)) = 0 by grind]; decide

/-- Soundness of `DyAffine.neg` (correlated). -/
theorem neg_sound_with {a : DyAffine} {ε : Nat → Rat} {v : Rat}
    (ha : a.HoldsWith ε v) :
    a.neg.HoldsWith ε (-v) := by
  rcases ha with ⟨hε, hrem, herr⟩
  refine ⟨hε, hrem, ?_⟩
  simp only [neg, Dy.neg_toRat, evalNoise_negNoise]
  rw [show -v - (-a.x0.toRat + -evalNoise a.noise ε) = -(v - (a.x0.toRat + evalNoise a.noise ε)) by grind, rat_abs_neg]
  exact herr

/-- Soundness of `DyAffine.neg` (existential). -/
theorem neg_sound {a : DyAffine} {v : Rat} (ha : a.Holds v) : a.neg.Holds (-v) :=
  let ⟨ε, h⟩ := ha; ⟨ε, neg_sound_with h⟩

/-- Soundness of `DyAffine.add` (correlated under shared noise assignment `ε`). -/
theorem add_sound {a b : DyAffine} {ε : Nat → Rat} {v1 v2 : Rat}
    (ha : a.HoldsWith ε v1) (hb : b.HoldsWith ε v2) :
    (a.add b).HoldsWith ε (v1 + v2) := by
  rcases ha with ⟨hε, hrem1, herr1⟩; rcases hb with ⟨_, hrem2, herr2⟩
  refine ⟨hε, by simp only [add, Dy.add_toRat]; grind, ?_⟩
  simp only [add, Dy.add_toRat, evalNoise_addNoise]
  rw [show (v1 + v2) - ((a.x0.toRat + b.x0.toRat) + (evalNoise a.noise ε + evalNoise b.noise ε)) =
    (v1 - (a.x0.toRat + evalNoise a.noise ε)) + (v2 - (b.x0.toRat + evalNoise b.noise ε)) by grind]
  have := rat_abs_add_le (v1 - (a.x0.toRat + evalNoise a.noise ε)) (v2 - (b.x0.toRat + evalNoise b.noise ε))
  grind

/-- Soundness of `DyAffine.sub` (correlated under shared noise assignment `ε`). -/
theorem sub_sound {a b : DyAffine} {ε : Nat → Rat} {v1 v2 : Rat}
    (ha : a.HoldsWith ε v1) (hb : b.HoldsWith ε v2) :
    (a.sub b).HoldsWith ε (v1 - v2) := by
  have h := add_sound ha (neg_sound_with hb)
  have hv : v1 + -v2 = v1 - v2 := by grind
  simpa [sub, hv] using h

/-- **Exact linear cancellation (`x - x = 0`)**: subtracting an affine form from itself cancels the
center and EVERY correlated noise symbol identically! When `a.rem = 0`, the resulting interval is
exact `[0, 0]`. -/
theorem sub_self_zero (a : DyAffine) :
    (a.sub a).x0.toRat = 0 ∧
    (a.sub a).noise = [] ∧
    (a.rem = Dy.zero →
      (a.sub a).rem = Dy.zero ∧
      (a.sub a).toInterval.1.toRat = 0 ∧
      (a.sub a).toInterval.2.toRat = 0) := by
  have hx0 : (a.sub a).x0.toRat = 0 := by
    simp only [sub, add, neg, Dy.add_toRat, Dy.neg_toRat]
    grind
  have hnoise : (a.sub a).noise = [] := addNoise_negNoise_self a.noise
  refine ⟨hx0, hnoise, fun hrem => ?_⟩
  have hrem0 : (a.sub a).rem = Dy.zero := by
    simp [sub, add, neg, hrem, Dy.add, Dy.zero]
  refine ⟨hrem0, ?_, ?_⟩
  · simp only [toInterval, hnoise, hrem0, noiseRad, Dy.sub_toRat, Dy.add_toRat, Dy.zero_toRat, hx0]
    grind
  · simp only [toInterval, hnoise, hrem0, noiseRad, Dy.add_toRat, Dy.zero_toRat, hx0]
    grind

private theorem quadPairAux_sound (i : Nat) (ca : Dy) (ys : List (Nat × Dy))
    {ε : Nat → Rat} (hε : ValidEps ε) :
    let (sh, rm) := quadPairAux i ca ys
    0 ≤ rm.toRat ∧
    (ca.toRat * ε i * evalNoise ys ε - sh.toRat).abs ≤ rm.toRat := by
  induction ys with
  | nil =>
    simp only [quadPairAux, evalNoise, Dy.zero_toRat]
    exact ⟨Rat.le_refl, by rw [show ca.toRat * ε i * 0 - 0 = 0 by grind]; decide⟩
  | cons p rest ih =>
    rcases p with ⟨j, cb⟩; rcases ih with ⟨hrm_nn, hrest⟩
    have hstep : ∀ (d sh1 : Dy), (ca.toRat * ε i * (cb.toRat * ε j) - sh1.toRat).abs ≤ d.abs.toRat →
        0 ≤ (d.abs.add (quadPairAux i ca rest).2).toRat ∧
        (ca.toRat * ε i * (cb.toRat * ε j + evalNoise rest ε) - (sh1.add (quadPairAux i ca rest).1).toRat).abs ≤
          (d.abs.add (quadPairAux i ca rest).2).toRat := fun d sh1 ht => by
      have h1 : (0 : Rat) ≤ d.abs.toRat := by rw [Dy.abs_toRat]; exact Rat.abs_nonneg
      refine ⟨by rw [Dy.add_toRat]; grind, ?_⟩
      rw [show ca.toRat * ε i * (cb.toRat * ε j + evalNoise rest ε) - (sh1.add (quadPairAux i ca rest).1).toRat =
        (ca.toRat * ε i * (cb.toRat * ε j) - sh1.toRat) + (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat) by
        rw [Dy.add_toRat]; grind, Dy.add_toRat]
      have := rat_abs_add_le (ca.toRat * ε i * (cb.toRat * ε j) - sh1.toRat)
        (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat)
      grind
    simp only [quadPairAux, evalNoise]
    split
    · rename_i hij; obtain rfl : i = j := beq_iff_eq.mp hij
      apply hstep (ca.mul cb).half (ca.mul cb).half
      have hsq_nn : 0 ≤ ε i * ε i := by
        by_cases hs : 0 ≤ ε i
        · exact Rat.mul_nonneg hs hs
        · have := Rat.mul_nonneg (show 0 ≤ -ε i by grind) (show 0 ≤ -ε i by grind); grind
      have hsq_le : ε i * ε i ≤ 1 := by
        have := rat_abs_mul_le (hε i) (hε i) (by decide); rw [rat_abs_of_nonneg hsq_nn] at this; grind
      have h2 := Dy.half_toRat_mul_two (ca.mul cb); rw [Dy.mul_toRat] at h2
      rw [show ca.toRat * ε i * (cb.toRat * ε i) - (ca.mul cb).half.toRat =
        (ca.mul cb).half.toRat * (2 * (ε i * ε i) - 1) by grind, Dy.abs_toRat]
      simpa [Rat.mul_one] using rat_abs_mul_le (Rat.le_refl (a := (ca.mul cb).half.toRat.abs))
        (by rw [rat_abs_le_iff]; grind : (2 * (ε i * ε i) - 1).abs ≤ 1) Rat.abs_nonneg
    · have h := hstep (ca.mul cb) Dy.zero (by
        have hεij : (ε i * ε j).abs ≤ 1 := by simpa using rat_abs_mul_le (hε i) (hε j) (by decide)
        rw [Dy.zero_toRat, show ca.toRat * ε i * (cb.toRat * ε j) - 0 = (ca.mul cb).toRat * (ε i * ε j) by
          rw [Dy.mul_toRat]; grind, Dy.abs_toRat]
        simpa [Rat.mul_one] using rat_abs_mul_le (Rat.le_refl (a := (ca.mul cb).toRat.abs)) hεij Rat.abs_nonneg)
      have h0 : (0 : Rat) + (quadPairAux i ca rest).1.toRat = (quadPairAux i ca rest).1.toRat := by grind
      simpa [Dy.add_toRat, Dy.zero_toRat, h0] using h

private theorem quadAccum_sound (xs ys : List (Nat × Dy))
    {ε : Nat → Rat} (hε : ValidEps ε) :
    let (sh, rm) := quadAccum xs ys
    0 ≤ rm.toRat ∧
    (evalNoise xs ε * evalNoise ys ε - sh.toRat).abs ≤ rm.toRat := by
  induction xs with
  | nil =>
    simp only [quadAccum, evalNoise, Dy.zero_toRat]
    exact ⟨Rat.le_refl, by rw [show 0 * evalNoise ys ε - 0 = 0 by grind]; decide⟩
  | cons p rest ih =>
    rcases p with ⟨i, ca⟩; rcases ih with ⟨hrm2_nn, hrest⟩
    obtain ⟨hrm1_nn, hp1⟩ := quadPairAux_sound i ca ys hε
    simp only [quadAccum, evalNoise]
    refine ⟨by rw [Dy.add_toRat]; grind, ?_⟩
    rw [show (ca.toRat * ε i + evalNoise rest ε) * evalNoise ys ε -
      ((quadPairAux i ca ys).1.add (quadAccum rest ys).1).toRat =
      (ca.toRat * ε i * evalNoise ys ε - (quadPairAux i ca ys).1.toRat) +
      (evalNoise rest ε * evalNoise ys ε - (quadAccum rest ys).1.toRat) by rw [Dy.add_toRat]; grind, Dy.add_toRat]
    have := rat_abs_add_le (ca.toRat * ε i * evalNoise ys ε - (quadPairAux i ca ys).1.toRat)
      (evalNoise rest ε * evalNoise ys ε - (quadAccum rest ys).1.toRat)
    grind

/-- **Soundness of `DyAffine.mul`** (including Daisy's O(1) diagonal quadratic midpoint shift). -/
theorem mul_sound {a b : DyAffine} {ε : Nat → Rat} {v1 v2 : Rat}
    (ha : a.HoldsWith ε v1) (hb : b.HoldsWith ε v2) :
    (a.mul b).HoldsWith ε (v1 * v2) := by
  rcases ha with ⟨hε, hremA, herrA⟩; rcases hb with ⟨_, hremB, herrB⟩
  obtain ⟨hq_nn, hq_le⟩ := quadAccum_sound a.noise b.noise hε
  let LA := evalNoise a.noise ε; let LB := evalNoise b.noise ε
  let rA := v1 - (a.x0.toRat + LA); let rB := v2 - (b.x0.toRat + LB)
  have hmag : ∀ (c : DyAffine), (c.x0.toRat + evalNoise c.noise ε).abs ≤ (c.x0.abs.add (noiseRad c.noise)).toRat :=
    fun c => by rw [Dy.add_toRat, Dy.abs_toRat]; have := rat_abs_add_le c.x0.toRat (evalNoise c.noise ε); have := evalNoise_abs_le c.noise hε; grind
  have hmagA_le := hmag a; have hmagB_le := hmag b
  have hmagA_nn : 0 ≤ (a.x0.abs.add (noiseRad a.noise)).toRat := Rat.le_trans Rat.abs_nonneg hmagA_le
  have hmagB_nn : 0 ≤ (b.x0.abs.add (noiseRad b.noise)).toRat := Rat.le_trans Rat.abs_nonneg hmagB_le
  have hrem_nn : 0 ≤ (a.mul b).rem.toRat := by
    simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.abs_toRat]
    have := Rat.mul_nonneg hremA hmagB_nn; have := Rat.mul_nonneg hremB hmagA_nn
    have := Rat.mul_nonneg hremA hremB; rw [Dy.add_toRat, Dy.abs_toRat] at *; grind
  refine ⟨hε, hrem_nn, ?_⟩
  have h1 := rat_abs_mul_le herrA hmagB_le hremA
  have h2 := rat_abs_mul_le herrB hmagA_le hremB
  have h3 := rat_abs_mul_le herrA herrB hremA
  have hdecomp : v1 * v2 - ((a.mul b).x0.toRat + evalNoise (a.mul b).noise ε) =
      (LA * LB - (quadAccum a.noise b.noise).1.toRat) +
      (rA * (b.x0.toRat + LB) + (rB * (a.x0.toRat + LA) + rA * rB)) := by
    simp only [mul, Dy.add_toRat, Dy.mul_toRat, evalNoise_addNoise, evalNoise_scaleNoise]
    rw [show v1 = a.x0.toRat + LA + rA by simp only [rA]; grind,
        show v2 = b.x0.toRat + LB + rB by simp only [rB]; grind]; grind
  rw [hdecomp]
  have := rat_abs_add_le (LA * LB - (quadAccum a.noise b.noise).1.toRat) (rA * (b.x0.toRat + LB) + (rB * (a.x0.toRat + LA) + rA * rB))
  have := rat_abs_add_le (rA * (b.x0.toRat + LB)) (rB * (a.x0.toRat + LA) + rA * rB)
  have := rat_abs_add_le (rB * (a.x0.toRat + LA)) (rA * rB)
  simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.abs_toRat] at h1 h2 ⊢; grind

/-- Soundness of `DyAffine.toInterval`. -/
theorem toInterval_sound {a : DyAffine} {v : Rat} (ha : a.Holds v) :
    a.toInterval.1.toRat ≤ v ∧ v ≤ a.toInterval.2.toRat := by
  rcases ha with ⟨ε, hε, hrem, herr⟩
  have hL := evalNoise_abs_le a.noise hε
  have hdiff : (v - a.x0.toRat).abs ≤ (noiseRad a.noise).toRat + a.rem.toRat := by
    rw [show v - a.x0.toRat = (v - (a.x0.toRat + evalNoise a.noise ε)) + evalNoise a.noise ε by grind]
    have := rat_abs_add_le (v - (a.x0.toRat + evalNoise a.noise ε)) (evalNoise a.noise ε); grind
  have := (rat_abs_le_iff (v - a.x0.toRat) ((noiseRad a.noise).toRat + a.rem.toRat)).mp hdiff
  simp only [toInterval, Dy.sub_toRat, Dy.add_toRat]; grind

end DyAffine

/-! ## 2. Extended `DyEst` combinators (`inv?`, `div?`, `sqrt?`, `approxUlp`,
`permInvariantSum`, `tighten`, `RoundDir`) -/

namespace Dy

theorem dirUnitRoundoff_nonneg (mode : RoundDir) (fk : FKind) :
    (0 : Rat) ≤ (dirUnitRoundoff mode fk).toRat := by
  cases mode
  · exact unitRoundoff_nonneg fk
  all_goals simp only [dirUnitRoundoff, mul_toRat, ofInt_toRat]; exact Rat.mul_nonneg (by decide) (unitRoundoff_nonneg fk)

theorem dirRoundEta_nonneg (mode : RoundDir) (fk : FKind) (ftz : Bool) :
    (0 : Rat) ≤ (dirRoundEta mode fk ftz).toRat := by
  cases mode
  · exact appleRoundEta_nonneg fk ftz
  all_goals
    simp only [dirRoundEta]; split
    · exact appleRoundEta_nonneg fk ftz
    · rw [mul_toRat, ofInt_toRat]; exact Rat.mul_nonneg (by decide) (appleRoundEta_nonneg fk ftz)

end Dy

namespace DyEst

/-! ### 2a. Outward-rounded GCD-free reciprocal (`inv?`) and division (`div?`) -/

private theorem invPos_core {lo hi implMin absErr relErr : Dy} {prec : Nat} {impl exact : Rat}
    (hlo : lo.toRat ≤ exact) (hhi : exact ≤ hi.toRat) (hiLo : implMin.toRat ≤ impl)
    (haAbs : 0 ≤ absErr.toRat) (haRel : 0 ≤ relErr.toRat)
    (haErr : (impl - exact).abs ≤ absErr.toRat + relErr.toRat * exact.abs)
    (hiLo_gt : 0 < implMin.toRat) (haLo_gt : 0 < lo.toRat)
    (hchk : ((((((Dy.invLo hi prec).nonnegB && (Dy.invHi lo prec).nonnegB) &&
        (Dy.invHi implMin prec).nonnegB) && ((Dy.invLo hi prec).mul hi).leB Dy.one) &&
        Dy.one.leB ((Dy.invHi lo prec).mul lo)) &&
        Dy.one.leB ((Dy.invHi implMin prec).mul implMin)) = true) :
    (Dy.invLo hi prec).toRat ≤ exact⁻¹ ∧ exact⁻¹ ≤ (Dy.invHi lo prec).toRat ∧
    0 ≤ (relErr.mul (Dy.invHi implMin prec)).toRat ∧
    0 ≤ (absErr.mul (Dy.invHi implMin prec)).toRat ∧
    (impl⁻¹ - exact⁻¹).abs ≤ (relErr.mul (Dy.invHi implMin prec)).toRat +
      (absErr.mul (Dy.invHi implMin prec)).toRat * exact⁻¹.abs := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, hInvMinNN⟩, hMulLo⟩, hMulHi⟩, hMulImpl⟩
  have hInvMinNN' := Dy.nonnegB_sound hInvMinNN
  have h1 := Dy.leB_sound hMulLo; have h2 := Dy.leB_sound hMulHi; have h3 := Dy.leB_sound hMulImpl
  simp only [Dy.mul_toRat, Dy.one_toRat] at h1 h2 h3
  have himpl_gt : 0 < impl := by grind
  have hexact_gt : 0 < exact := by grind
  have hlo_le : (Dy.invLo hi prec).toRat ≤ exact⁻¹ :=
    Rat.le_trans (rat_le_inv_of_mul_le_one (by grind) h1) (rat_inv_antitone hexact_gt hhi)
  have hhi_le : exact⁻¹ ≤ (Dy.invHi lo prec).toRat :=
    Rat.le_trans (rat_inv_antitone haLo_gt hlo) (rat_inv_le_of_one_le_mul haLo_gt h2)
  have himpl_inv : impl⁻¹ ≤ (Dy.invHi implMin prec).toRat :=
    Rat.le_trans (rat_inv_antitone hiLo_gt hiLo) (rat_inv_le_of_one_le_mul hiLo_gt h3)
  refine ⟨hlo_le, hhi_le, by rw [Dy.mul_toRat]; exact Rat.mul_nonneg haRel hInvMinNN',
    by rw [Dy.mul_toRat]; exact Rat.mul_nonneg haAbs hInvMinNN', ?_⟩
  have himpl_ne : impl ≠ 0 := by grind
  have hexact_ne : exact ≠ 0 := by grind
  have hprod_nn : 0 ≤ impl⁻¹ * exact⁻¹ :=
    Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr himpl_gt)) (Rat.le_of_lt (Rat.inv_pos.mpr hexact_gt))
  have hdiff_eq : impl⁻¹ - exact⁻¹ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by
    have hmul1 := Rat.mul_inv_cancel impl himpl_ne; have hmul2 := Rat.mul_inv_cancel exact hexact_ne
    calc impl⁻¹ - exact⁻¹ = impl⁻¹ * (exact * exact⁻¹) - (impl * impl⁻¹) * exact⁻¹ := by rw [hmul1, hmul2]; grind
      _ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by grind
  rw [hdiff_eq, rat_abs_mul, rat_abs_neg, rat_abs_of_nonneg hprod_nn]
  have hstep1 := Rat.mul_le_mul_of_nonneg_right haErr hprod_nn
  have hexact_abs : exact.abs = exact := rat_abs_of_nonneg (Rat.le_of_lt hexact_gt)
  have hexact_inv_abs : exact⁻¹.abs = exact⁻¹ := rat_abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hexact_gt))
  have hexact_cancel : exact * (impl⁻¹ * exact⁻¹) = impl⁻¹ := by
    rw [show exact * (impl⁻¹ * exact⁻¹) = impl⁻¹ * (exact * exact⁻¹) by grind, Rat.mul_inv_cancel exact hexact_ne]; grind
  have ht1 := Rat.mul_le_mul_of_nonneg_left himpl_inv haRel
  have ht2 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left himpl_inv haAbs) (Rat.abs_nonneg (x := exact⁻¹))
  rw [hexact_abs, Rat.add_mul, Rat.mul_assoc, hexact_cancel] at hstep1
  simp only [Dy.mul_toRat, hexact_inv_abs] at ht2 ⊢; grind

/-- **Soundness of `DyEst.inv?`**: when `inv?` returns `some e'`, both `impl` and `exact` are
strictly nonzero and `e'.Holds impl⁻¹ exact⁻¹`. -/
theorem inv?_sound {a e' : DyEst} {prec : Nat} {impl exact : Rat}
    (ha : a.Holds impl exact) (hinv : a.inv? prec = some e') :
    impl ≠ 0 ∧ exact ≠ 0 ∧ e'.Holds impl⁻¹ exact⁻¹ := by
  have ⟨hiLo, hiHi⟩ := impl_bounds ha
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  unfold inv? at hinv
  split at hinv
  · rename_i hpos; simp only [Bool.and_eq_true] at hpos; dsimp only at hinv
    split at hinv
    · rename_i hchk; simp only [Option.some.injEq] at hinv; subst hinv
      have hiLo_gt : 0 < a.implLo.toRat := by simpa using Dy.ltB_sound hpos.1.1
      have haLo_gt : 0 < a.lo.toRat := by simpa using Dy.ltB_sound hpos.1.2
      exact ⟨by grind, by grind, invPos_core haLo haHi hiLo haAbs haRel haErr hiLo_gt haLo_gt hchk⟩
    · cases hinv
  · split at hinv
    · rename_i hneg; simp only [Bool.and_eq_true] at hneg; dsimp only at hinv
      split at hinv
      · rename_i hchk; simp only [Option.some.injEq] at hinv; subst hinv
        have hiHi_lt : a.implHi.toRat < 0 := by simpa using Dy.ltB_sound hneg.1.1
        have haHi_lt : a.hi.toRat < 0 := by simpa using Dy.ltB_sound hneg.1.2
        have himpl_ne : impl ≠ 0 := by grind
        have hexact_ne : exact ≠ 0 := by grind
        have hErr' : (-impl - -exact).abs ≤ a.absErr.toRat + a.relErr.toRat * (-exact).abs := by
          rwa [show -impl - -exact = -(impl - exact) by grind, rat_abs_neg, rat_abs_neg]
        obtain ⟨hlo', hhi', hAnn, hRnn, herr'⟩ := invPos_core
          (lo := a.hi.neg) (hi := a.lo.neg) (implMin := a.implHi.neg)
          (by rw [Dy.neg_toRat]; grind) (by rw [Dy.neg_toRat]; grind) (by rw [Dy.neg_toRat]; grind)
          haAbs haRel hErr' (by rw [Dy.neg_toRat]; grind) (by rw [Dy.neg_toRat]; grind) hchk
        rw [rat_inv_neg himpl_ne, rat_inv_neg hexact_ne, show -(impl⁻¹) - -(exact⁻¹) = -(impl⁻¹ - exact⁻¹) by grind,
          rat_abs_neg, rat_abs_neg] at herr'
        rw [rat_inv_neg hexact_ne] at hlo' hhi'
        exact ⟨himpl_ne, hexact_ne, by rw [Dy.neg_toRat]; grind, by rw [Dy.neg_toRat]; grind, hAnn, hRnn, herr'⟩
      · cases hinv
    · cases hinv

/-- **Soundness of `DyEst.div?`**: when `div?` returns `some e'`, both denominators are nonzero
and `e'.Holds (impl1 / impl2) (exact1 / exact2)`. -/
theorem div?_sound {a b e' : DyEst} {prec : Nat} {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2)
    (hdiv : a.div? b prec = some e') :
    impl2 ≠ 0 ∧ exact2 ≠ 0 ∧ e'.Holds (impl1 / impl2) (exact1 / exact2) := by
  unfold div? at hdiv
  cases hinv : b.inv? prec with
  | none => simp [hinv] at hdiv
  | some bi =>
    simp only [hinv, Option.some.injEq] at hdiv
    subst hdiv
    obtain ⟨hi, he, hbi⟩ := inv?_sound hb hinv
    exact ⟨hi, he, by simpa [rat_div_eq_mul_inv] using mul_sound ha hbi⟩

/-! ### 2b. Guarded verified square root (`sqrt?`) -/

/-- **Soundness of `DyEst.sqrt?`**: for any non-negative exact/implemented square roots
(`implSqrt^2 = impl`, `exactSqrt^2 = exact`), `sqrt?` preserves `Holds`. -/
theorem sqrt?_sound {a e' : DyEst} {prec : Nat} {impl exact implSqrt exactSqrt : Rat}
    (ha : a.Holds impl exact)
    (hsqrt : a.sqrt? prec = some e')
    (hImplNN : 0 ≤ implSqrt) (hImplSq : implSqrt * implSqrt = impl)
    (hExactNN : 0 ≤ exactSqrt) (hExactSq : exactSqrt * exactSqrt = exact) :
    e'.Holds implSqrt exactSqrt := by
  have ⟨hiLo, _⟩ := impl_bounds ha; have htot := err_le_totalErr ha
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  have hHolder : ∀ errHi : Dy, errHi.nonnegB = true → a.totalErr.leB (errHi.mul errHi) = true →
      (implSqrt - exactSqrt).abs ≤ errHi.toRat := fun errHi hnn hsq => by
    have hsqR := Dy.leB_sound hsq; rw [Dy.mul_toRat] at hsqR
    have hdiff_sq : (implSqrt - exactSqrt).abs * (implSqrt - exactSqrt).abs ≤ (impl - exact).abs := by
      have h2 := Rat.mul_le_mul_of_nonneg_left (by rw [rat_abs_le_iff]; grind : (implSqrt - exactSqrt).abs ≤ implSqrt + exactSqrt)
        (Rat.abs_nonneg (x := implSqrt - exactSqrt))
      rwa [show (implSqrt - exactSqrt).abs * (implSqrt + exactSqrt) = (impl - exact).abs by
        rw [← rat_abs_of_nonneg (by grind : 0 ≤ implSqrt + exactSqrt), ← rat_abs_mul,
          show (implSqrt - exactSqrt) * (implSqrt + exactSqrt) = impl - exact by rw [← hImplSq, ← hExactSq]; grind]] at h2
    exact rat_sq_le_iff Rat.abs_nonneg (Dy.nonnegB_sound hnn) (Rat.le_trans hdiff_sq (Rat.le_trans htot hsqR))
  unfold sqrt? at hsqrt
  split at hsqrt
  · dsimp only at hsqrt
    split at hsqrt
    · rename_i hbox; simp only [Bool.and_eq_true] at hbox
      rcases hbox with ⟨⟨⟨hsLoNN, hsHiNN⟩, hsLoSq⟩, hsHiSq⟩
      have hsLoNN' := Dy.nonnegB_sound hsLoNN; have hsHiNN' := Dy.nonnegB_sound hsHiNN
      have hsLoSq' := Dy.leB_sound hsLoSq; have hsHiSq' := Dy.leB_sound hsHiSq
      rw [Dy.mul_toRat] at hsLoSq' hsHiSq'
      have hlo_le : (Dy.sqrtLo a.lo prec).toRat ≤ exactSqrt :=
        rat_sq_le_iff hsLoNN' hExactNN (by rw [hExactSq]; exact Rat.le_trans hsLoSq' haLo)
      have hhi_le : exactSqrt ≤ (Dy.sqrtHi a.hi prec).toRat :=
        rat_sq_le_iff hExactNN hsHiNN' (by rw [hExactSq]; exact Rat.le_trans haHi hsHiSq')
      have hfb_ok : ∀ {errHi : Dy},
          (if (errHi.nonnegB && a.totalErr.leB (errHi.mul errHi)) = true then
            some { lo := Dy.sqrtLo a.lo prec, hi := Dy.sqrtHi a.hi prec, absErr := errHi, relErr := Dy.zero }
           else none) = some e' → e'.Holds implSqrt exactSqrt := fun {errHi} h => by
        split at h
        · rename_i hfb; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hfb
          have := hHolder errHi hfb.1 hfb.2
          exact ⟨hlo_le, hhi_le, Dy.nonnegB_sound hfb.1, by simp, by simp only [Dy.zero_toRat]; grind⟩
        · cases h
      split at hsqrt
      · split at hsqrt
        · rename_i hlip; simp only [Bool.and_eq_true] at hlip
          rcases hlip with ⟨⟨hiLoPos, hiLoSq⟩, hDenPos⟩
          split at hsqrt
          · rename_i hinv; simp only [Option.some.injEq] at hsqrt; subst hsqrt
            simp only [Bool.and_eq_true] at hinv; rcases hinv with ⟨hInvNN, hInvMul⟩
            have hiLoPos' : 0 < (Dy.sqrtLo a.implLo prec).toRat := by simpa using Dy.ltB_sound hiLoPos
            have hiLoSq' := Dy.leB_sound hiLoSq; rw [Dy.mul_toRat] at hiLoSq'
            have hiLo_le : (Dy.sqrtLo a.implLo prec).toRat ≤ implSqrt :=
              rat_sq_le_iff (Rat.le_of_lt hiLoPos') hImplNN (by rw [hImplSq]; exact Rat.le_trans hiLoSq' hiLo)
            have hDenPos' : 0 < ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)).toRat := by
              simpa using Dy.ltB_sound hDenPos
            have hInvNN' := Dy.nonnegB_sound hInvNN; have hInvMul' := Dy.leB_sound hInvMul
            simp only [Dy.mul_toRat, Dy.one_toRat] at hInvMul'
            have hsum_pos : 0 < implSqrt + exactSqrt := by grind
            have hinv_le := Rat.le_trans
              (rat_inv_antitone hDenPos' (by rw [Dy.add_toRat]; grind : ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)).toRat ≤ implSqrt + exactSqrt))
              (rat_inv_le_of_one_le_mul hDenPos' hInvMul')
            have hrScale_nn : 0 ≤ (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec))).toRat :=
              Dy.min_nonneg (by simp; decide) (by rw [Dy.mul_toRat]; exact Rat.mul_nonneg hsHiNN' hInvNN')
            refine ⟨hlo_le, hhi_le, by rw [Dy.mul_toRat]; exact Rat.mul_nonneg haAbs hInvNN',
              by rw [Dy.mul_toRat]; exact Rat.mul_nonneg haRel hrScale_nn, ?_⟩
            have hsum_ne : implSqrt + exactSqrt ≠ 0 := by grind
            have hconj : implSqrt - exactSqrt = (impl - exact) * (implSqrt + exactSqrt)⁻¹ := by
              rw [show impl - exact = (implSqrt - exactSqrt) * (implSqrt + exactSqrt) by rw [← hImplSq, ← hExactSq]; grind,
                rat_mul_cancel_right hsum_ne]
            rw [hconj, rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))]
            have hstep1 := Rat.mul_le_mul_of_nonneg_right haErr (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))
            have hratio_le_one : exactSqrt * (implSqrt + exactSqrt)⁻¹ ≤ 1 := by
              have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : exactSqrt ≤ implSqrt + exactSqrt)
                (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))
              rwa [Rat.mul_inv_cancel (implSqrt + exactSqrt) hsum_ne] at h1
            have hratio_le_min : exactSqrt * (implSqrt + exactSqrt)⁻¹ ≤
                (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                  (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec))).toRat :=
              Dy.le_min (by simpa using hratio_le_one) (by
                rw [Dy.mul_toRat]
                exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hhi_le (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos)))
                  (Rat.mul_le_mul_of_nonneg_left hinv_le hsHiNN'))
            have := Rat.mul_le_mul_of_nonneg_left hinv_le haAbs
            have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hratio_le_min haRel) hExactNN
            rw [show exact.abs = exactSqrt * exactSqrt by rw [← hExactSq, rat_abs_of_nonneg (Rat.mul_nonneg hExactNN hExactNN)]] at hstep1
            simp only [Dy.mul_toRat, rat_abs_of_nonneg hExactNN]; grind
          · cases hsqrt
        · exact hfb_ok hsqrt
      · exact hfb_ok hsqrt
    · cases hsqrt
  · cases hsqrt

/-! ### 2c. `k`-ULP approximate operation bound (`approxUlp`, TensorLean `Approximate.lean`) -/

/-- **Soundness of `DyEst.approxUlp`**. -/
theorem approxUlp_sound {e : DyEst} {k : Nat} {u eta : Dy} {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hu : 0 ≤ u.toRat) (heta : 0 ≤ eta.toRat)
    (hrnd : (impl' - impl).abs ≤ ((k : Rat) * u.toRat) * impl.abs + (k : Rat) * eta.toRat) :
    (e.approxUlp k u eta).Holds impl' exact := by
  have hk_nn : (0 : Rat) ≤ ((k : Int) : Rat) := by
    have : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    simpa using (Rat.intCast_le_intCast (a := 0) (b := (k : Int))).mpr this
  have huk_nn : 0 ≤ ((Dy.ofInt k).mul u).toRat := by
    rw [Dy.mul_toRat, Dy.ofInt_toRat]; exact Rat.mul_nonneg hk_nn hu
  have hetak_nn : 0 ≤ ((Dy.ofInt k).mul eta).toRat := by
    rw [Dy.mul_toRat, Dy.ofInt_toRat]; exact Rat.mul_nonneg hk_nn heta
  refine round_sound he huk_nn hetak_nn ?_
  simpa [Dy.mul_toRat, Dy.ofInt_toRat, Rat.intCast_natCast] using hrnd

/-! ### 2d. Permutation-invariant unordered sum (`permInvariantSum`, TensorLean §4.4) -/

namespace SumTree

theorem leaves_length_pos (t : SumTree) : 0 < t.leaves.length := by
  induction t with
  | leaf _ _ => simp [leaves]
  | node l r _ ihl ihr => simp [leaves]; omega

end SumTree

private theorem minExpList_perm {xs ys : List Dy} (h : xs.Perm ys) :
    minExpList xs = minExpList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [minExpList, ih]
  | swap x y l => simp [minExpList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldr_int_add_perm {α : Type} (f : α → Int) {xs ys : List α} (h : xs.Perm ys) :
    xs.foldr (fun x acc => f x + acc) 0 = ys.foldr (fun x acc => f x + acc) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumDyCanonical_perm {xs ys : List Dy} (h : xs.Perm ys) :
    sumDyCanonical xs = sumDyCanonical ys := by
  unfold sumDyCanonical
  dsimp only
  rw [minExpList_perm h]
  congr 1
  exact foldr_int_add_perm _ h

private theorem minExpList_le_mem {xs : List Dy} {d : Dy} (hd : d ∈ xs) :
    minExpList xs ≤ d.e := by
  induction xs with
  | nil => cases hd
  | cons x rest ih =>
    simp only [minExpList]
    rcases List.mem_cons.mp hd with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem sumDyCanonical_toRat_aux (e0 : Int) (xs : List Dy) (hle : ∀ d ∈ xs, e0 ≤ d.e) :
    ((xs.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0 : Int) : Rat) *
      (2 : Rat) ^ e0 = (xs.map Dy.toRat).foldr (· + ·) 0 := by
  induction xs with
  | nil => simp
  | cons d rest ih =>
    have hd := hle d (List.mem_cons_self ..)
    simp only [List.foldr_cons, List.map_cons, Rat.intCast_add, Rat.intCast_mul, two_nat_pow_cast (by omega : 0 ≤ d.e - e0)]
    have hpow : (2 : Rat) ^ (d.e - e0) * (2 : Rat) ^ e0 = (2 : Rat) ^ d.e := by
      rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    have hih := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [Dy.toRat, Rat.add_mul, Rat.mul_assoc, hpow, hih]

private theorem sumDyCanonical_toRat (xs : List Dy) :
    (sumDyCanonical xs).toRat = (xs.map Dy.toRat).foldr (· + ·) 0 := by
  unfold sumDyCanonical
  simp only [Dy.toRat]
  exact sumDyCanonical_toRat_aux (minExpList xs) xs (fun _ hd => minExpList_le_mem hd)

/-- **Permutation invariance of `DyEst.permInvariantSum`**: any permutation `es₁.Perm es₂`
produces the EXACT same `DyEst` envelope! -/
theorem permInvariantSum_perm {es₁ es₂ : List DyEst} (u eta : Dy) (h : es₁.Perm es₂) :
    permInvariantSum es₁ u eta = permInvariantSum es₂ u eta := by
  unfold permInvariantSum
  rw [h.length_eq,
    sumDyCanonical_perm (h.map (·.lo)),
    sumDyCanonical_perm (h.map (·.hi)),
    sumDyCanonical_perm (h.map (·.totalErr)),
    sumDyCanonical_perm (h.map (·.implMaxAbs))]

private theorem scalePow_ge_one {u : Dy} (hu : 0 ≤ u.toRat) (n : Nat) :
    (1 : Rat) ≤ (scalePow u n).toRat := by
  induction n with
  | zero => simp [scalePow]
  | succ m ih =>
    simp only [scalePow, Dy.mul_toRat, Dy.add_toRat, Dy.one_toRat]
    have h1 : (1 : Rat) ≤ 1 + u.toRat := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_left ih (by grind : 0 ≤ 1 + u.toRat)
    grind

private theorem scalePow_mono {u : Dy} (hu : 0 ≤ u.toRat) {a b : Nat} (hab : a ≤ b) :
    (scalePow u a).toRat ≤ (scalePow u b).toRat := by
  induction hab with
  | refl => exact Rat.le_refl
  | step _ ih =>
    rename_i m _
    simp only [scalePow, Dy.mul_toRat, Dy.add_toRat, Dy.one_toRat]
    have h1 := scalePow_ge_one hu m
    have h2 : (scalePow u m).toRat ≤ (1 + u.toRat) * (scalePow u m).toRat := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 1 ≤ 1 + u.toRat) (by grind : 0 ≤ (scalePow u m).toRat)
      grind
    exact Rat.le_trans ih h2

private theorem etaFactor_nonneg {u : Dy} (hu : 0 ≤ u.toRat) (n : Nat) :
    (0 : Rat) ≤ (etaFactor u n).toRat := by
  induction n with
  | zero => simp [etaFactor]
  | succ m ih =>
    simp only [etaFactor, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u.toRat) ih
    grind

private theorem etaFactor_add_le {u : Dy} (hu : 0 ≤ u.toRat) (a b : Nat) :
    (etaFactor u a).toRat + (etaFactor u b).toRat ≤ (etaFactor u (a + b)).toRat := by
  induction a with
  | zero => simp [etaFactor]; grind
  | succ k ih =>
    have hsucc : k + 1 + b = (k + b) + 1 := by omega
    rw [hsucc]
    simp only [etaFactor, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have h1 : (etaFactor u k).toRat + (etaFactor u b).toRat ≤ (etaFactor u (k + b)).toRat := ih
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 1 + u.toRat)
    have h3 : (etaFactor u b).toRat ≤ (1 + u.toRat) * (etaFactor u b).toRat := by
      have hnn := etaFactor_nonneg hu b
      have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 1 ≤ 1 + u.toRat) hnn
      grind
    grind

private theorem SumTree.implAbsSum_nonneg : ∀ t : SumTree, 0 ≤ t.implAbsSum
  | .leaf _ _ => Rat.abs_nonneg
  | .node l r _ => by have := implAbsSum_nonneg l; have := implAbsSum_nonneg r; simp only [SumTree.implAbsSum]; grind

private theorem sumTree_round_bounds {u eta : Dy} (hu : 0 ≤ u.toRat) (heta : 0 ≤ eta.toRat)
    (t : SumTree) (hr : t.Rounded u.toRat eta.toRat) :
    t.val.abs ≤ (scalePow u (t.leaves.length - 1)).toRat * t.implAbsSum +
        eta.toRat * (etaFactor u (t.leaves.length - 1)).toRat ∧
    (t.val - t.implSum).abs ≤
        (gammaDy u (t.leaves.length - 1)).toRat * t.implAbsSum +
        eta.toRat * (etaFactor u (t.leaves.length - 1)).toRat := by
  induction t with
  | leaf impl exact =>
    simp only [SumTree.leaves, List.length_singleton, Nat.sub_self, SumTree.val, SumTree.implSum,
      SumTree.implAbsSum, scalePow, gammaDy, etaFactor, Dy.one_toRat, Dy.zero_toRat, Dy.sub_toRat]
    exact ⟨by grind, by rw [show (impl - impl).abs = 0 by unfold Rat.abs; grind]; grind⟩
  | node l r out ihl ihr =>
    rcases hr with ⟨hrl, hrr, hnode⟩
    obtain ⟨hlVal, hlErr⟩ := ihl hrl; obtain ⟨hrVal, hrErr⟩ := ihr hrr
    have hlPos := l.leaves_length_pos; have hrPos := r.leaves_length_pos
    let a := l.leaves.length - 1; let b := r.leaves.length - 1
    rw [show (SumTree.node l r out).leaves.length - 1 = a + b + 1 by simp only [SumTree.leaves, List.length_append, a, b]; omega]
    have hEtaStep : 1 + (1 + u.toRat) * ((etaFactor u a).toRat + (etaFactor u b).toRat) ≤
        (etaFactor u (a + b + 1)).toRat := by
      simp only [etaFactor, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
      have := Rat.mul_le_mul_of_nonneg_left (etaFactor_add_le hu a b) (by grind : 0 ≤ 1 + u.toRat); grind
    have hEtaMul := Rat.mul_le_mul_of_nonneg_left hEtaStep heta
    have hLR := rat_abs_add_le l.val r.val
    have hScaleStep : ∀ {k : Nat} {s : Rat}, k ≤ a + b → 0 ≤ s →
        (1 + u.toRat) * ((scalePow u k).toRat * s) ≤ (scalePow u (a + b + 1)).toRat * s := fun {k} {s} hk hs => by
      have h := Rat.mul_le_mul_of_nonneg_right (scalePow_mono hu (by omega : k + 1 ≤ a + b + 1)) hs
      simp only [scalePow, Dy.mul_toRat, Dy.add_toRat, Dy.one_toRat] at h ⊢; grind
    have hLA_le := hScaleStep (by omega : a ≤ a + b) l.implAbsSum_nonneg
    have hRB_le := hScaleStep (by omega : b ≤ a + b) r.implAbsSum_nonneg
    have hValSum : (l.val + r.val).abs ≤
        (scalePow u a).toRat * l.implAbsSum + eta.toRat * (etaFactor u a).toRat +
        ((scalePow u b).toRat * r.implAbsSum + eta.toRat * (etaFactor u b).toRat) := by grind
    constructor
    · have := rat_abs_add_le (out - (l.val + r.val)) (l.val + r.val)
      rw [show (out - (l.val + r.val)) + (l.val + r.val) = out by grind] at this
      have hmul := Rat.mul_le_mul_of_nonneg_left hValSum (by grind : 0 ≤ 1 + u.toRat)
      have hdist : (1 + u.toRat) * ((scalePow u a).toRat * l.implAbsSum + eta.toRat * (etaFactor u a).toRat +
          ((scalePow u b).toRat * r.implAbsSum + eta.toRat * (etaFactor u b).toRat)) =
          (1 + u.toRat) * ((scalePow u a).toRat * l.implAbsSum) +
          (1 + u.toRat) * ((scalePow u b).toRat * r.implAbsSum) +
          eta.toRat * ((1 + u.toRat) * ((etaFactor u a).toRat + (etaFactor u b).toRat)) := by grind
      have hdist2 : (scalePow u (a + b + 1)).toRat * (l.implAbsSum + r.implAbsSum) =
          (scalePow u (a + b + 1)).toRat * l.implAbsSum + (scalePow u (a + b + 1)).toRat * r.implAbsSum := by grind
      simp only [SumTree.val, SumTree.implAbsSum]; grind
    · have := rat_abs_add_le (out - (l.val + r.val)) ((l.val - l.implSum) + (r.val - r.implSum))
      rw [show (out - (l.val + r.val)) + ((l.val - l.implSum) + (r.val - r.implSum)) = out - (l.implSum + r.implSum) by grind] at this
      have := rat_abs_add_le (l.val - l.implSum) (r.val - r.implSum)
      have hmulU := Rat.mul_le_mul_of_nonneg_left hValSum hu
      have hdistU : u.toRat * ((scalePow u a).toRat * l.implAbsSum + eta.toRat * (etaFactor u a).toRat +
          ((scalePow u b).toRat * r.implAbsSum + eta.toRat * (etaFactor u b).toRat)) +
          (((scalePow u a).toRat - 1) * l.implAbsSum + eta.toRat * (etaFactor u a).toRat) +
          (((scalePow u b).toRat - 1) * r.implAbsSum + eta.toRat * (etaFactor u b).toRat) =
          ((1 + u.toRat) * ((scalePow u a).toRat * l.implAbsSum) - l.implAbsSum) +
          ((1 + u.toRat) * ((scalePow u b).toRat * r.implAbsSum) - r.implAbsSum) +
          eta.toRat * ((1 + u.toRat) * ((etaFactor u a).toRat + (etaFactor u b).toRat)) := by grind
      have hdistG : ((scalePow u (a + b + 1)).toRat - 1) * (l.implAbsSum + r.implAbsSum) =
          ((scalePow u (a + b + 1)).toRat * l.implAbsSum - l.implAbsSum) +
          ((scalePow u (a + b + 1)).toRat * r.implAbsSum - r.implAbsSum) := by grind
      change (out - (l.implSum + r.implSum)).abs ≤
        (gammaDy u (a + b + 1)).toRat * (l.implAbsSum + r.implAbsSum) +
        eta.toRat * (etaFactor u (a + b + 1)).toRat
      simp only [gammaDy, Dy.sub_toRat, Dy.one_toRat] at hlErr hrErr ⊢; grind

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem list_sum_leaves_rel (es : List DyEst) (ps : List (Rat × Rat))
    (h : ListRel (fun e p => e.Holds p.1 p.2) es ps) :
    ((es.map (·.lo)).map Dy.toRat).foldr (· + ·) 0 ≤ (ps.map Prod.snd).foldr (· + ·) 0 ∧
    (ps.map Prod.snd).foldr (· + ·) 0 ≤ ((es.map (·.hi)).map Dy.toRat).foldr (· + ·) 0 ∧
    ((ps.map Prod.fst).foldr (· + ·) 0 - (ps.map Prod.snd).foldr (· + ·) 0).abs ≤
      ((es.map (·.totalErr)).map Dy.toRat).foldr (· + ·) 0 ∧
    (ps.map (fun p => p.1.abs)).foldr (· + ·) 0 ≤
      ((es.map (·.implMaxAbs)).map Dy.toRat).foldr (· + ·) 0 ∧
    0 ≤ ((es.map (·.totalErr)).map Dy.toRat).foldr (· + ·) 0 ∧
    0 ≤ ((es.map (·.implMaxAbs)).map Dy.toRat).foldr (· + ·) 0 := by
  induction h with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    refine ⟨Rat.le_refl, Rat.le_refl, ?_, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    unfold Rat.abs; grind
  | cons he hrest ih =>
    rename_i e p es' ps'
    rcases ih with ⟨hLo, hHi, hErr, hMax, hErrNN, hMaxNN⟩
    have hte := err_le_totalErr he
    have htenn := totalErr_nonneg he
    have him := implMaxAbs_sound he
    have himnn : (0 : Rat) ≤ e.implMaxAbs.toRat := Rat.le_trans Rat.abs_nonneg him
    rcases he with ⟨heLo, heHi, _, _, _⟩
    simp only [List.map_cons, List.foldr_cons]
    have htri : ((p.1 + (ps'.map Prod.fst).foldr (· + ·) 0) -
        (p.2 + (ps'.map Prod.snd).foldr (· + ·) 0)).abs ≤
        (p.1 - p.2).abs +
        ((ps'.map Prod.fst).foldr (· + ·) 0 - (ps'.map Prod.snd).foldr (· + ·) 0).abs := by
      have heq : (p.1 + (ps'.map Prod.fst).foldr (· + ·) 0) -
          (p.2 + (ps'.map Prod.snd).foldr (· + ·) 0) =
          (p.1 - p.2) + ((ps'.map Prod.fst).foldr (· + ·) 0 - (ps'.map Prod.snd).foldr (· + ·) 0) := by
        grind
      rw [heq]; exact rat_abs_add_le _ _
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem foldr_rat_add_append (xs ys : List Rat) :
    (xs ++ ys).foldr (· + ·) 0 = xs.foldr (· + ·) 0 + ys.foldr (· + ·) 0 := by
  induction xs with | nil => simp; grind | cons x xs ih => simp [ih]; grind

private theorem sumTree_fold_eq (f : Rat × Rat → Rat) (g : SumTree → Rat)
    (hleaf : ∀ i e, g (.leaf i e) = f (i, e))
    (hnode : ∀ l r o, g (.node l r o) = g l + g r) :
    ∀ t : SumTree, g t = (t.leaves.map f).foldr (· + ·) 0
  | .leaf i e => by simp [SumTree.leaves, hleaf]; grind
  | .node l r o => by
    rw [hnode, sumTree_fold_eq f g hleaf hnode l, sumTree_fold_eq f g hleaf hnode r]
    simp only [SumTree.leaves, List.map_append, foldr_rat_add_append]

private theorem sumTree_exactSum_eq (t : SumTree) :
    t.exactSum = (t.leaves.map Prod.snd).foldr (· + ·) 0 :=
  sumTree_fold_eq Prod.snd SumTree.exactSum (fun _ _ => rfl) (fun _ _ _ => rfl) t

private theorem sumTree_implSum_eq (t : SumTree) :
    t.implSum = (t.leaves.map Prod.fst).foldr (· + ·) 0 :=
  sumTree_fold_eq Prod.fst SumTree.implSum (fun _ _ => rfl) (fun _ _ _ => rfl) t

private theorem sumTree_implAbsSum_eq (t : SumTree) :
    t.implAbsSum = (t.leaves.map (fun p => p.1.abs)).foldr (· + ·) 0 :=
  sumTree_fold_eq (fun p => p.1.abs) SumTree.implAbsSum (fun _ _ => rfl) (fun _ _ _ => rfl) t

/-- **Soundness of `DyEst.permInvariantSum`**: for EVERY permutation `es'.Perm es` and EVERY
binary reduction tree `t` whose leaves match `es'` via `Holds` and whose internal additions satisfy
the `(u, eta)` rounding model, the unordered envelope `permInvariantSum es u eta` holds for
`(t.val, t.exactSum)`. -/
theorem permInvariantSum_sound {es es' : List DyEst} {u eta : Dy} {t : SumTree}
    (hu : 0 ≤ u.toRat) (heta : 0 ≤ eta.toRat)
    (hperm : es'.Perm es)
    (hleaves : ListRel (fun e p => e.Holds p.1 p.2) es' t.leaves)
    (hrnd : t.Rounded u.toRat eta.toRat) :
    (permInvariantSum es u eta).Holds t.val t.exactSum := by
  rw [← permInvariantSum_perm u eta hperm]
  obtain ⟨hLo, hHi, hLeafErr, hLeafMax, hErrNN, hMaxNN⟩ := list_sum_leaves_rel es' t.leaves hleaves
  obtain ⟨_, hTreeErr⟩ := sumTree_round_bounds hu heta t hrnd
  have hlen : es'.length = t.leaves.length := hleaves.length_eq
  rw [← sumTree_exactSum_eq t] at hLo hHi hLeafErr
  rw [← sumTree_implSum_eq t] at hLeafErr
  rw [← sumTree_implAbsSum_eq t] at hLeafMax
  have hgamma_nn : 0 ≤ (gammaDy u (es'.length - 1)).toRat := by
    simp only [gammaDy, Dy.sub_toRat, Dy.one_toRat]
    have := scalePow_ge_one hu (es'.length - 1); grind
  have hetaF_nn : 0 ≤ (etaFactor u (es'.length - 1)).toRat := etaFactor_nonneg hu _
  have hTreeErr' : (t.val - t.implSum).abs ≤
      (gammaDy u (es'.length - 1)).toRat * t.implAbsSum +
      eta.toRat * (etaFactor u (es'.length - 1)).toRat := by
    simpa [hlen] using hTreeErr
  have hgamma_mul : (gammaDy u (es'.length - 1)).toRat * t.implAbsSum ≤
      (gammaDy u (es'.length - 1)).toRat * (sumDyCanonical (es'.map (·.implMaxAbs))).toRat := by
    rw [sumDyCanonical_toRat]
    exact Rat.mul_le_mul_of_nonneg_left hLeafMax hgamma_nn
  have hAbsNN : 0 ≤ (permInvariantSum es' u eta).absErr.toRat := by
    simp only [permInvariantSum, Dy.add_toRat, Dy.mul_toRat, sumDyCanonical_toRat]
    have h1 := Rat.mul_nonneg hgamma_nn hMaxNN
    have h2 := Rat.mul_nonneg heta hetaF_nn
    grind
  refine ⟨?_, ?_, hAbsNN, by simp [permInvariantSum], ?_⟩
  · simp only [permInvariantSum, sumDyCanonical_toRat]; exact hLo
  · simp only [permInvariantSum, sumDyCanonical_toRat]; exact hHi
  · have htri := rat_abs_sub_le t.val t.implSum t.exactSum
    simp only [permInvariantSum, Dy.add_toRat, Dy.mul_toRat, Dy.zero_toRat, sumDyCanonical_toRat]
    rw [sumDyCanonical_toRat] at hgamma_mul
    grind

/-! ### 2e. Frama-C Numerors bidirectional `absErr ↔ relErr` tightening (`tighten`) -/

theorem minAbs_le_abs {e : DyEst} {exact : Rat}
    (hlo : e.lo.toRat ≤ exact) (hhi : exact ≤ e.hi.toRat) :
    e.minAbs.toRat ≤ exact.abs := by
  unfold minAbs
  split
  · rename_i h; rw [rat_abs_of_nonneg (Rat.le_trans (Dy.nonnegB_sound h) hlo)]; exact hlo
  · split
    · rename_i h; have h0 : exact ≤ 0 := Rat.le_trans hhi (by simpa using Dy.leB_sound h)
      rw [Dy.neg_toRat, rat_abs_of_nonpos h0]; grind
    · simp

private theorem checkedInvHi_abs_to_rel {m b : Dy} {prec : Nat} {x : Rat}
    (hmLe : m.toRat ≤ x.abs) (hb : 0 ≤ b.toRat)
    (hinv : ((Dy.invHi m prec).nonnegB && Dy.one.leB ((Dy.invHi m prec).mul m)) = true) :
    0 ≤ (Dy.invHi m prec).toRat ∧ b.toRat ≤ (b.mul (Dy.invHi m prec)).toRat * x.abs := by
  simp only [Bool.and_eq_true] at hinv
  have hInvNN := Dy.nonnegB_sound hinv.1
  have hInvMul := Dy.leB_sound hinv.2; simp only [Dy.mul_toRat, Dy.one_toRat] at hInvMul
  have h1_le := Rat.le_trans hInvMul (Rat.mul_le_mul_of_nonneg_left hmLe hInvNN)
  have h := Rat.mul_le_mul_of_nonneg_left h1_le hb
  exact ⟨hInvNN, by rw [Dy.mul_toRat]; grind⟩

/-- **Soundness of `DyEst.tighten`** in both directions (`absErr → relErr` when `minAbs > 0`
and `relErr → absErr`). -/
theorem tighten_sound {e : DyEst} {impl exact : Rat} (preferRel : Bool) (prec : Nat)
    (he : e.Holds impl exact) :
    (e.tighten preferRel prec).Holds impl exact := by
  have htot := err_le_totalErr he; have htotNN := totalErr_nonneg he
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  cases preferRel with
  | false =>
    simp only [tighten, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hlo, hhi, htotNN, by simp, by simp only [Dy.zero_toRat]; grind⟩
  | true =>
    unfold tighten; simp only [↓reduceIte]
    split
    · split
      · rename_i _ hinv
        obtain ⟨hInvNN, habs_le⟩ := checkedInvHi_abs_to_rel (minAbs_le_abs hlo hhi) habs hinv
        refine ⟨hlo, hhi, by simp, by simp only [Dy.add_toRat, Dy.mul_toRat]; have := Rat.mul_nonneg habs hInvNN; grind, ?_⟩
        simp only [Dy.zero_toRat, Dy.add_toRat, Dy.mul_toRat] at habs_le ⊢; grind
      · exact ⟨hlo, hhi, habs, hrel, herr⟩
    · exact ⟨hlo, hhi, habs, hrel, herr⟩

/-! ### 2f. Directed rounding combinator (`roundDir`) -/

/-- **Soundness of `DyEst.roundDir`**: propagates directed-rounding error (`u` for `rne`,
`2*u` for `rtz`/`rtp`/`rtn`) while preserving `Holds`. -/
theorem roundDir_sound {e : DyEst} {mode : RoundDir} {fk : FKind} {ftz : Bool}
    {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hrnd : (impl' - impl).abs ≤
      (Dy.dirUnitRoundoff mode fk).toRat * impl.abs + (Dy.dirRoundEta mode fk ftz).toRat) :
    (e.roundDir mode fk ftz).Holds impl' exact :=
  round_sound he (Dy.dirUnitRoundoff_nonneg mode fk) (Dy.dirRoundEta_nonneg mode fk ftz) hrnd

end DyEst

/-! ## 3. Gappa certified interval dichotomy cover checker (`checkDichotomyB`) -/

private theorem checkDichotomyChain_sound {prevHi hi : Dy} {pred : Dy → Dy → Bool}
    {rest : List (Dy × Dy)} {x : Rat}
    (hchk : checkDichotomyChain prevHi hi pred rest = true)
    (hlo : prevHi.toRat < x ∨ (prevHi.toRat ≤ x ∧ rest ≠ [])) (hhi : x ≤ hi.toRat) :
    ∃ p ∈ rest, p.1.toRat ≤ x ∧ x ≤ p.2.toRat ∧ pred p.1 p.2 = true := by
  induction rest generalizing prevHi with
  | nil =>
    simp only [checkDichotomyChain] at hchk
    have := Dy.leB_sound hchk
    rcases hlo with hgt | ⟨_, hne⟩
    · exfalso; grind
    · exact absurd rfl hne
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [checkDichotomyChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hap, _⟩, hpred⟩, htl⟩
    have ha_le : a.toRat ≤ prevHi.toRat := Dy.leB_sound hap
    by_cases hxb : x ≤ b.toRat
    · exact ⟨(a, b), List.mem_cons_self .., by grind, hxb, hpred⟩
    · obtain ⟨q, hqmem, hqlo, hqhi, hqpred⟩ := ih htl (Or.inl (by grind))
      exact ⟨q, List.mem_cons_of_mem _ hqmem, hqlo, hqhi, hqpred⟩

/-- **Soundness of `checkDichotomyB`**: for every `x ∈ [lo, hi]`, there exists a sub-box
`(a, b) ∈ splits` covering `x` (`a ≤ x ≤ b`) with `pred a b = true`. -/
theorem checkDichotomyB_sound {lo hi : Dy} {splits : List (Dy × Dy)} {pred : Dy → Dy → Bool}
    {x : Rat}
    (hchk : checkDichotomyB lo hi splits pred = true)
    (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    ∃ p ∈ splits, p.1.toRat ≤ x ∧ x ≤ p.2.toRat ∧ pred p.1 p.2 = true := by
  cases splits with
  | nil => simp [checkDichotomyB] at hchk
  | cons p rest =>
    exact checkDichotomyChain_sound hchk (Or.inr ⟨hlo, List.cons_ne_nil p rest⟩) hhi

end AIRLean.Prove
