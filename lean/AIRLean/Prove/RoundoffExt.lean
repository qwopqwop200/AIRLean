import AIRLean.Prove.Roundoff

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

/-! ## Local rational and dyadic helpers -/

private theorem two_rat_ne_zero' : (2 : Rat) ≠ 0 := by decide

private theorem two_zpow_pos' (k : Int) : (0 : Rat) < (2 : Rat) ^ k := by
  cases k with
  | ofNat n =>
    change (0 : Rat) < (2 : Rat) ^ n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [Rat.pow_succ]
      exact Rat.mul_pos ih (by decide : (0 : Rat) < 2)
  | negSucc n =>
    change (0 : Rat) < ((2 : Rat) ^ (n + 1))⁻¹
    have hpow : (0 : Rat) < (2 : Rat) ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ m ih =>
        rw [Rat.pow_succ]
        exact Rat.mul_pos ih (by decide : (0 : Rat) < 2)
    exact Rat.inv_pos.mpr hpow

private theorem two_zpow_nonneg' (k : Int) : (0 : Rat) ≤ (2 : Rat) ^ k :=
  Rat.le_of_lt (two_zpow_pos' k)

private theorem rat_abs_neg' (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs
  by_cases h : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; decide
    · have hneg : ¬ (0 ≤ -x) := by grind
      simp [h, hneg]
  · have hneg : 0 ≤ -x := by grind
    simp [h, hneg]

private theorem rat_abs_le_iff' (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs
  split <;> grind

private theorem rat_le_abs' (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_neg_le_abs' (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_abs_add_le' (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff']
  have hx1 := rat_le_abs' x
  have hx2 := rat_neg_le_abs' x
  have hy1 := rat_le_abs' y
  have hy2 := rat_neg_le_abs' y
  grind

private theorem rat_abs_sub_le' (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]
  exact rat_abs_add_le' (x - y) (y - z)

private theorem rat_abs_mul' (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      simp [hx, hy, hxy]
    · have hny : 0 ≤ -y := by grind
      have hxy_le : x * y ≤ 0 := by
        have h := Rat.mul_nonneg hx hny
        have heq : x * (-y) = -(x * y) := by grind
        grind
      by_cases hxy0 : x * y = 0
      · have : x * (-y) = 0 := by grind
        simp [hx, hy, hxy0, this]
      · have hnot : ¬ (0 ≤ x * y) := by grind
        simp only [hx, hy, hnot, ↓reduceIte]
        grind
  · have hnx : 0 ≤ -x := by grind
    by_cases hy : 0 ≤ y
    · have hxy_le : x * y ≤ 0 := by
        have h := Rat.mul_nonneg hnx hy
        have heq : (-x) * y = -(x * y) := by grind
        grind
      by_cases hxy0 : x * y = 0
      · have : (-x) * y = 0 := by grind
        simp [hx, hy, hxy0, this]
      · have hnot : ¬ (0 ≤ x * y) := by grind
        simp only [hx, hy, hnot, ↓reduceIte]
        grind
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by
        have h := Rat.mul_nonneg hnx hny
        have heq : (-x) * (-y) = x * y := by grind
        grind
      simp only [hx, hy, hxy, ↓reduceIte]
      grind

private theorem rat_abs_of_nonneg' {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  simp [Rat.abs, h]

private theorem rat_abs_of_nonpos' {x : Rat} (h : x ≤ 0) : x.abs = -x := by
  unfold Rat.abs
  by_cases h0 : 0 ≤ x
  · have : x = 0 := by grind
    subst this; decide
  · simp [h0]

private theorem rat_inv_le_of_one_le_mul {x y : Rat} (hx : 0 < x) (h : 1 ≤ y * x) :
    x⁻¹ ≤ y := by
  have hxinv : 0 < x⁻¹ := Rat.inv_pos.mpr hx
  have hxne : x ≠ 0 := by grind
  have h1 : 1 * x⁻¹ ≤ (y * x) * x⁻¹ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hxinv)
  have h2 : (y * x) * x⁻¹ = y := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel x hxne, Rat.mul_one]
  rw [Rat.one_mul, h2] at h1
  exact h1

private theorem rat_le_inv_of_mul_le_one {x y : Rat} (hx : 0 < x) (h : y * x ≤ 1) :
    y ≤ x⁻¹ := by
  have hxinv : 0 < x⁻¹ := Rat.inv_pos.mpr hx
  have hxne : x ≠ 0 := by grind
  have h1 : (y * x) * x⁻¹ ≤ 1 * x⁻¹ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hxinv)
  have h2 : (y * x) * x⁻¹ = y := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel x hxne, Rat.mul_one]
  rw [Rat.one_mul, h2] at h1
  exact h1

private theorem rat_inv_antitone {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have hbne : b ≠ 0 := by grind
  have h1 : b⁻¹ * a ≤ b⁻¹ * b := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  rw [Rat.inv_mul_cancel b hbne] at h1
  exact rat_le_inv_of_mul_le_one ha h1

private theorem rat_abs_inv {x : Rat} (hx : x ≠ 0) : x⁻¹.abs = (x.abs)⁻¹ := by
  by_cases hpos : 0 < x
  · have hinv : 0 < x⁻¹ := Rat.inv_pos.mpr hpos
    rw [rat_abs_of_nonneg' (Rat.le_of_lt hpos), rat_abs_of_nonneg' (Rat.le_of_lt hinv)]
  · have hneg : x < 0 := by grind
    have hnx : 0 < -x := by grind
    have hinv_neg : (-x)⁻¹ = -(x⁻¹) := by
      have hne : -x ≠ 0 := by grind
      have h1 : (-x) * (-(x⁻¹)) = 1 := by
        have : (-x) * (-(x⁻¹)) = x * x⁻¹ := by grind
        rw [this, Rat.mul_inv_cancel x hx]
      have h2 := congrArg (fun t => (-x)⁻¹ * t) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel (-x) hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    have hinv_pos : 0 < (-x)⁻¹ := Rat.inv_pos.mpr hnx
    rw [rat_abs_of_nonpos' (Rat.le_of_lt hneg), rat_abs_of_nonpos' (by grind : x⁻¹ ≤ 0), hinv_neg]

private theorem rat_sq_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hgt : b < a
  · have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) hb
    have h2 : 0 < a - b := by grind
    have h3 : 0 < a := by grind
    have h4 : 0 < (a - b) * a := Rat.mul_pos h2 h3
    have h5 : b * a < a * a := by grind
    grind
  · grind

private theorem rat_div_eq_mul_inv (a b : Rat) : a / b = a * b⁻¹ := rfl

namespace Dy

/-- Exact division by 2 (`m * 2^(e - 1)`), O(1), zero GCD. -/
def half (d : Dy) : Dy :=
  if d.m == 0 then zero else ⟨d.m, d.e - 1⟩

@[simp] theorem half_toRat (d : Dy) : d.half.toRat = d.toRat * ((2 : Rat) ^ (-1 : Int)) := by
  unfold half
  split
  · rename_i h
    have hm : d.m = 0 := beq_iff_eq.mp h
    simp [toRat, zero, hm]
  · simp only [toRat]
    have hpow : (2 : Rat) ^ (d.e - 1) = (2 : Rat) ^ d.e * (2 : Rat) ^ (-1 : Int) := by
      rw [← Rat.zpow_add two_rat_ne_zero']
      have : d.e - 1 = d.e + (-1 : Int) := by omega
      rw [this]
    rw [hpow]
    grind

theorem half_toRat_mul_two (d : Dy) : d.half.toRat * 2 = d.toRat := by
  rw [half_toRat]
  have h : ((2 : Rat) ^ (-1 : Int)) * 2 = 1 := by
    change ((2 : Rat) ^ (1 : Nat))⁻¹ * 2 = 1
    rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    exact Rat.inv_mul_cancel 2 two_rat_ne_zero'
  calc d.toRat * (2 : Rat) ^ (-1 : Int) * 2
      = d.toRat * (((2 : Rat) ^ (-1 : Int)) * 2) := by grind
    _ = d.toRat * 1 := by rw [h]
    _ = d.toRat := by grind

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

/-- GCD-free outward lower-bound reciprocal `invLo d prec ≤ 1 / d` for `d > 0` (`d.m > 0`). -/
def invLo (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    let num : Int := ((2 : Nat) ^ k : Int)
    ⟨num.ediv d.m, -d.e - (k : Int)⟩

/-- GCD-free outward upper-bound reciprocal `1 / d ≤ invHi d prec` for `d > 0` (`d.m > 0`). -/
def invHi (d : Dy) (prec : Nat := 64) : Dy :=
  if d.m ≤ 0 then zero
  else
    let k : Nat := d.m.natAbs.log2 + prec
    let num : Int := ((2 : Nat) ^ k : Int)
    let q := num.ediv d.m
    let r := num.emod d.m
    ⟨if r == 0 then q else q + 1, -d.e - (k : Int)⟩

/-- GCD-free outward lower-bound square root `sqrtLo d prec ≤ √d` for `d ≥ 0`. -/
def sqrtLo (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let odd := d.e % 2 != 0
    let shift : Nat := if odd then 2 * prec + 1 else 2 * prec
    let f : Int := (d.e - (shift : Int)) / 2
    let M : Nat := d.m.natAbs * (2 : Nat) ^ shift
    ⟨(Nat.sqrt M : Int), f⟩

/-- GCD-free outward upper-bound square root `√d ≤ sqrtHi d prec` for `d ≥ 0`. -/
def sqrtHi (d : Dy) (prec : Nat := 32) : Dy :=
  if d.m ≤ 0 then zero
  else
    let odd := d.e % 2 != 0
    let shift : Nat := if odd then 2 * prec + 1 else 2 * prec
    let f : Int := (d.e - (shift : Int)) / 2
    let M : Nat := d.m.natAbs * (2 : Nat) ^ shift
    let s : Nat := Nat.sqrt M
    ⟨(if s * s == M then s else s + 1 : Int), f⟩

end Dy

/-! ## 1. Correlated affine arithmetic (`DyAffine`, Daisy `AffineForm`) -/

/-- Correlated noise-symbol affine form representing
`∃ ε : Nat → Rat, (∀ i, |ε i| ≤ 1) ∧ |v - (x0 + Σ_{(i, c) ∈ noise} c * ε i)| ≤ rem`
with `0 ≤ rem`. -/
structure DyAffine where
  x0 : Dy
  noise : List (Nat × Dy)
  rem : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyAffine

/-- Predicate that a noise assignment `ε` lies in `[-1, 1]^ℕ`. -/
def ValidEps (ε : Nat → Rat) : Prop :=
  ∀ i : Nat, (ε i).abs ≤ 1

/-- Linear evaluation of the noise terms `Σ_{(i, c) ∈ noise} c * ε i`. -/
def evalNoise : List (Nat × Dy) → (Nat → Rat) → Rat
  | [], _ => 0
  | (i, c) :: rest, ε => c.toRat * ε i + evalNoise rest ε

/-- Sum of absolute values of noise coefficients `Σ |c_i|`. -/
def noiseRad : List (Nat × Dy) → Dy
  | [] => Dy.zero
  | (_, c) :: rest => c.abs.add (noiseRad rest)

/-- Correlated invariant: `v` is represented by `a` under the shared noise assignment `ε`. -/
def HoldsWith (a : DyAffine) (ε : Nat → Rat) (v : Rat) : Prop :=
  ValidEps ε ∧
  0 ≤ a.rem.toRat ∧
  (v - (a.x0.toRat + evalNoise a.noise ε)).abs ≤ a.rem.toRat

/-- Existential invariant: there exists a valid noise assignment `ε ∈ [-1, 1]^ℕ` witnessing `v`. -/
def Holds (a : DyAffine) (v : Rat) : Prop :=
  ∃ ε : Nat → Rat, a.HoldsWith ε v

/-- Add one noise term `(i, c)` into an association list, coalescing and cancelling matching
indices (`c + (-c) = 0` drops the term completely). -/
def addTerm (i : Nat) (c : Dy) : List (Nat × Dy) → List (Nat × Dy)
  | [] => if c.m == 0 then [] else [(i, c)]
  | (j, d) :: rest =>
    if i == j then
      let s := d.add c
      if s.m == 0 then rest else (j, s) :: rest
    else
      (j, d) :: addTerm i c rest

/-- Combine two noise lists by coalescing matching indices. -/
def addNoise (xs ys : List (Nat × Dy)) : List (Nat × Dy) :=
  ys.foldl (fun acc p => addTerm p.1 p.2 acc) xs

/-- Negate all noise coefficients. -/
def negNoise (xs : List (Nat × Dy)) : List (Nat × Dy) :=
  xs.map fun (i, c) => (i, c.neg)

/-- Scale all noise coefficients by a constant `k`. -/
def scaleNoise (k : Dy) (xs : List (Nat × Dy)) : List (Nat × Dy) :=
  if k.m == 0 then []
  else xs.foldr (fun (i, c) acc => addTerm i (k.mul c) acc) []

/-- Exact dyadic constant affine form. -/
def const (c : Dy) : DyAffine :=
  { x0 := c, noise := [], rem := Dy.zero }

/-- Input variable on `[lo, hi]` with fresh noise symbol `idx`:
midpoint `x0 = (lo + hi)/2`, linear radius `r = (hi - lo)/2`, zero remainder. -/
def var (idx : Nat) (lo hi : Dy) : DyAffine :=
  let mid := (lo.add hi).half
  let rad := (hi.sub lo).half
  { x0 := mid
    noise := if rad.m == 0 then [] else [(idx, rad)]
    rem := Dy.zero }

/-- Exact negation of an affine form (preserves correlation across noise symbols). -/
def neg (a : DyAffine) : DyAffine :=
  { x0 := a.x0.neg, noise := negNoise a.noise, rem := a.rem }

/-- Exact correlated addition of two affine forms. -/
def add (a b : DyAffine) : DyAffine :=
  { x0 := a.x0.add b.x0
    noise := addNoise a.noise b.noise
    rem := a.rem.add b.rem }

/-- Exact correlated subtraction (`a + (-b)`): matching noise indices cancel identically! -/
def sub (a b : DyAffine) : DyAffine :=
  a.add b.neg

/-- Inner quadratic accumulator for one term `(i, ca)` against `ys`:
returns `(diagShift, quadRem)` where diagonal pairs (`i == j`) apply Daisy's O(1) midpoint shift
`(ca * cb).half` (since `ε_i^2 ∈ [0, 1] ⇒ |ε_i^2 - 1/2| ≤ 1/2`) and off-diagonal pairs (`i ≠ j`)
contribute `|(ca * cb)|` to `quadRem`. -/
def quadPairAux (i : Nat) (ca : Dy) : List (Nat × Dy) → Dy × Dy
  | [] => (Dy.zero, Dy.zero)
  | (j, cb) :: rest =>
    let (sh, rm) := quadPairAux i ca rest
    let p := ca.mul cb
    if i == j then
      let h := p.half
      (h.add sh, h.abs.add rm)
    else
      (sh, p.abs.add rm)

/-- Quadratic accumulator for `xs × ys` returning `(diagShift, quadRem)`. -/
def quadAccum : List (Nat × Dy) → List (Nat × Dy) → Dy × Dy
  | [], _ => (Dy.zero, Dy.zero)
  | (i, ca) :: rest, ys =>
    let (sh1, rm1) := quadPairAux i ca ys
    let (sh2, rm2) := quadAccum rest ys
    (sh1.add sh2, rm1.add rm2)

/-- Correlated affine multiplication with Daisy's O(1) diagonal quadratic midpoint shift
(`ε_i^2 ∈ [0, 1]` shifted by `⟨m, e - 1⟩`). -/
def mul (a b : DyAffine) : DyAffine :=
  let (diagShift, quadRem) := quadAccum a.noise b.noise
  let x0' := (a.x0.mul b.x0).add diagShift
  let linA := scaleNoise b.x0 a.noise
  let linB := scaleNoise a.x0 b.noise
  let noise' := addNoise linA linB
  let magA := a.x0.abs.add (noiseRad a.noise)
  let magB := b.x0.abs.add (noiseRad b.noise)
  let rem' := quadRem.add ((a.rem.mul magB).add ((b.rem.mul magA).add (a.rem.mul b.rem)))
  { x0 := x0', noise := noise', rem := rem' }

/-- Convert an affine form to a sound interval enclosure `(lo, hi)`. -/
def toInterval (a : DyAffine) : Dy × Dy :=
  let r := (noiseRad a.noise).add a.rem
  (a.x0.sub r, a.x0.add r)

/-! ### Soundness proofs for `DyAffine` -/

theorem noiseRad_nonneg (xs : List (Nat × Dy)) : (0 : Rat) ≤ (noiseRad xs).toRat := by
  induction xs with
  | nil => simp [noiseRad]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [noiseRad, Dy.add_toRat, Dy.abs_toRat]
    have h1 : (0 : Rat) ≤ c.toRat.abs := Rat.abs_nonneg
    grind

theorem evalNoise_abs_le (xs : List (Nat × Dy)) {ε : Nat → Rat} (hε : ValidEps ε) :
    (evalNoise xs ε).abs ≤ (noiseRad xs).toRat := by
  induction xs with
  | nil => simp [evalNoise, noiseRad]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [evalNoise, noiseRad, Dy.add_toRat, Dy.abs_toRat]
    have htri := rat_abs_add_le' (c.toRat * ε i) (evalNoise rest ε)
    rw [rat_abs_mul'] at htri
    have h1 : c.toRat.abs * (ε i).abs ≤ c.toRat.abs * 1 :=
      Rat.mul_le_mul_of_nonneg_left (hε i) Rat.abs_nonneg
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

/-- Soundness of `DyAffine.const`. -/
theorem const_sound (c : Dy) : (const c).Holds c.toRat := by
  refine ⟨fun _ => 0, fun _ => by change (0 : Rat).abs ≤ 1; decide, by simp [const], ?_⟩
  simp only [const, evalNoise, Dy.zero_toRat, Rat.abs]
  grind

theorem const_sound_with (c : Dy) {ε : Nat → Rat} (hε : ValidEps ε) :
    (const c).HoldsWith ε c.toRat := by
  refine ⟨hε, by simp [const], ?_⟩
  simp only [const, evalNoise, Dy.zero_toRat, Rat.abs]
  grind

/-- Soundness of `DyAffine.var`: every `x ∈ [lo, hi]` is exactly represented by `var idx lo hi`. -/
theorem var_sound (idx : Nat) {lo hi : Dy} {x : Rat}
    (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    (var idx lo hi).Holds x := by
  let mid := (lo.add hi).half
  let rad := (hi.sub lo).half
  have hmid : mid.toRat * 2 = lo.toRat + hi.toRat := by
    have h := Dy.half_toRat_mul_two (lo.add hi)
    rw [Dy.add_toRat] at h
    exact h
  have hrad : rad.toRat * 2 = hi.toRat - lo.toRat := by
    have h := Dy.half_toRat_mul_two (hi.sub lo)
    rw [Dy.sub_toRat] at h
    exact h
  by_cases hrm : rad.m == 0
  · have hrad0 : rad.toRat = 0 := Dy.zero_m_toRat (beq_iff_eq.mp hrm)
    have hxeq : x = mid.toRat := by grind
    refine ⟨fun _ => 0, fun _ => by change (0 : Rat).abs ≤ 1; decide, by simp [var], ?_⟩
    simp only [var, mid, rad, hrm, ↓reduceIte, evalNoise, Dy.zero_toRat, hxeq, Rat.abs]
    grind
  · have hrad_pos : 0 < rad.toRat := by
      have hnn : 0 ≤ rad.toRat := by grind
      have hm_ne : rad.m ≠ 0 := fun h => hrm (beq_iff_eq.mpr h)
      have h2pos := two_zpow_pos' rad.e
      by_cases hm_pos : 0 < rad.m
      · have hmR : (0 : Rat) < (rad.m : Rat) := by
          simpa using (Rat.intCast_lt_intCast (a := 0) (b := rad.m)).mpr hm_pos
        exact Rat.mul_pos hmR h2pos
      · have hm_lt : rad.m < 0 := by omega
        have hmR : (rad.m : Rat) < 0 := by
          simpa using (Rat.intCast_lt_intCast (a := rad.m) (b := 0)).mpr hm_lt
        have hnegR : (0 : Rat) < -(rad.m : Rat) := by grind
        have hprod : (0 : Rat) < (-(rad.m : Rat)) * (2 : Rat) ^ rad.e := Rat.mul_pos hnegR h2pos
        simp only [Dy.toRat] at hnn
        grind
    let t : Rat := (x - mid.toRat) * rad.toRat⁻¹
    let ε : Nat → Rat := fun j => if j = idx then t else 0
    have ht_abs : t.abs ≤ 1 := by
      have hdiff : (x - mid.toRat).abs ≤ rad.toRat := by
        rw [rat_abs_le_iff']; grind
      have hne : rad.toRat ≠ 0 := by grind
      have hinv_pos : 0 < rad.toRat⁻¹ := Rat.inv_pos.mpr hrad_pos
      have h1 : t.abs = (x - mid.toRat).abs * rad.toRat⁻¹ := by
        simp only [t, rat_abs_mul', rat_abs_of_nonneg' (Rat.le_of_lt hinv_pos)]
      rw [h1]
      have h2 := Rat.mul_le_mul_of_nonneg_right hdiff (Rat.le_of_lt hinv_pos)
      rw [Rat.mul_inv_cancel rad.toRat hne] at h2
      exact h2
    have hε : ValidEps ε := by
      intro j
      simp only [ε]
      split
      · exact ht_abs
      · decide
    have hval : mid.toRat + rad.toRat * t = x := by
      have hne : rad.toRat ≠ 0 := by grind
      simp only [t]
      calc mid.toRat + rad.toRat * ((x - mid.toRat) * rad.toRat⁻¹)
          = mid.toRat + (x - mid.toRat) * (rad.toRat * rad.toRat⁻¹) := by grind
        _ = mid.toRat + (x - mid.toRat) * 1 := by rw [Rat.mul_inv_cancel rad.toRat hne]
        _ = x := by grind
    refine ⟨ε, hε, by simp [var], ?_⟩
    simp only [var, mid, rad, hrm, Bool.false_eq_true, ↓reduceIte, evalNoise, Dy.zero_toRat, ε,
      ↓reduceIte]
    have : x - (mid.toRat + (rad.toRat * t + 0)) = 0 := by grind
    rw [this]; decide

/-- Soundness of `DyAffine.neg` (correlated). -/
theorem neg_sound_with {a : DyAffine} {ε : Nat → Rat} {v : Rat}
    (ha : a.HoldsWith ε v) :
    a.neg.HoldsWith ε (-v) := by
  rcases ha with ⟨hε, hrem, herr⟩
  refine ⟨hε, hrem, ?_⟩
  simp only [neg, Dy.neg_toRat, evalNoise_negNoise]
  have h1 : -v - (-a.x0.toRat + -evalNoise a.noise ε) = -(v - (a.x0.toRat + evalNoise a.noise ε)) := by
    grind
  rw [h1, rat_abs_neg']
  exact herr

/-- Soundness of `DyAffine.neg` (existential). -/
theorem neg_sound {a : DyAffine} {v : Rat} (ha : a.Holds v) : a.neg.Holds (-v) := by
  rcases ha with ⟨ε, h⟩
  exact ⟨ε, neg_sound_with h⟩

/-- Soundness of `DyAffine.add` (correlated under shared noise assignment `ε`). -/
theorem add_sound {a b : DyAffine} {ε : Nat → Rat} {v1 v2 : Rat}
    (ha : a.HoldsWith ε v1) (hb : b.HoldsWith ε v2) :
    (a.add b).HoldsWith ε (v1 + v2) := by
  rcases ha with ⟨hε, hrem1, herr1⟩
  rcases hb with ⟨_, hrem2, herr2⟩
  refine ⟨hε, ?_, ?_⟩
  · simp only [add, Dy.add_toRat]; grind
  · simp only [add, Dy.add_toRat, evalNoise_addNoise]
    have hsplit : (v1 + v2) - ((a.x0.toRat + b.x0.toRat) + (evalNoise a.noise ε + evalNoise b.noise ε)) =
        (v1 - (a.x0.toRat + evalNoise a.noise ε)) + (v2 - (b.x0.toRat + evalNoise b.noise ε)) := by
      grind
    rw [hsplit]
    have htri := rat_abs_add_le' (v1 - (a.x0.toRat + evalNoise a.noise ε))
      (v2 - (b.x0.toRat + evalNoise b.noise ε))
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
    refine ⟨Rat.le_refl, ?_⟩
    have : ca.toRat * ε i * 0 - 0 = 0 := by grind
    rw [this]; decide
  | cons p rest ih =>
    rcases p with ⟨j, cb⟩
    dsimp only at ih
    rcases ih with ⟨hrm_nn, hrest⟩
    simp only [quadPairAux, evalNoise]
    split
    · rename_i hij
      have heq : i = j := beq_iff_eq.mp hij
      subst heq
      have h1 : (0 : Rat) ≤ (ca.mul cb).half.abs.toRat := by
        rw [Dy.abs_toRat]; exact Rat.abs_nonneg
      have hnn : (0 : Rat) ≤ ((ca.mul cb).half.abs.add (quadPairAux i ca rest).2).toRat := by
        rw [Dy.add_toRat]; grind
      refine ⟨hnn, ?_⟩
      -- Diagonal quadratic midpoint shift: |p * ε_i^2 - p/2| = |p/2| * |2*ε_i^2 - 1| ≤ |p/2|
      have hεi : (ε i).abs ≤ 1 := hε i
      have hsq_nn : 0 ≤ ε i * ε i := by
        by_cases hs : 0 ≤ ε i
        · exact Rat.mul_nonneg hs hs
        · have hns : 0 ≤ -ε i := by grind
          have h := Rat.mul_nonneg hns hns
          grind
      have hsq_le : ε i * ε i ≤ 1 := by
        have h1' : (ε i * ε i).abs = (ε i).abs * (ε i).abs := rat_abs_mul' (ε i) (ε i)
        have h2' : (ε i).abs * (ε i).abs ≤ 1 * 1 := by
          have ha := Rat.mul_le_mul_of_nonneg_left hεi (Rat.abs_nonneg (x := ε i))
          have hb := Rat.mul_le_mul_of_nonneg_right hεi (by decide : (0 : Rat) ≤ 1)
          exact Rat.le_trans ha hb
        rw [rat_abs_of_nonneg' hsq_nn] at h1'
        grind
      have h2sq : (2 * (ε i * ε i) - 1).abs ≤ 1 := by
        rw [rat_abs_le_iff']; grind
      have hterm_eq : ca.toRat * ε i * (cb.toRat * ε i) - (ca.mul cb).half.toRat =
          (ca.mul cb).half.toRat * (2 * (ε i * ε i) - 1) := by
        have h2 := Dy.half_toRat_mul_two (ca.mul cb)
        rw [Dy.mul_toRat] at h2
        grind
      have hterm_le : (ca.toRat * ε i * (cb.toRat * ε i) - (ca.mul cb).half.toRat).abs ≤
          (ca.mul cb).half.abs.toRat := by
        rw [hterm_eq, rat_abs_mul', Dy.abs_toRat]
        have hm := Rat.mul_le_mul_of_nonneg_left h2sq (Rat.abs_nonneg (x := (ca.mul cb).half.toRat))
        grind
      have hdecomp : ca.toRat * ε i * (cb.toRat * ε i + evalNoise rest ε) -
          ((ca.mul cb).half.add (quadPairAux i ca rest).1).toRat =
          (ca.toRat * ε i * (cb.toRat * ε i) - (ca.mul cb).half.toRat) +
          (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat) := by
        rw [Dy.add_toRat]; grind
      rw [hdecomp, Dy.add_toRat]
      have htri := rat_abs_add_le'
        (ca.toRat * ε i * (cb.toRat * ε i) - (ca.mul cb).half.toRat)
        (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat)
      grind
    · have h1 : (0 : Rat) ≤ (ca.mul cb).abs.toRat := by
        rw [Dy.abs_toRat]; exact Rat.abs_nonneg
      have hnn : (0 : Rat) ≤ ((ca.mul cb).abs.add (quadPairAux i ca rest).2).toRat := by
        rw [Dy.add_toRat]; grind
      refine ⟨hnn, ?_⟩
      have hεi : (ε i).abs ≤ 1 := hε i
      have hεj : (ε j).abs ≤ 1 := hε j
      have hεij : (ε i * ε j).abs ≤ 1 := by
        rw [rat_abs_mul']
        have ha := Rat.mul_le_mul_of_nonneg_left hεj (Rat.abs_nonneg (x := ε i))
        have hb := Rat.mul_le_mul_of_nonneg_right hεi (by decide : (0 : Rat) ≤ 1)
        exact Rat.le_trans ha (by grind)
      have hterm_le : (ca.toRat * ε i * (cb.toRat * ε j)).abs ≤ (ca.mul cb).abs.toRat := by
        have heq : ca.toRat * ε i * (cb.toRat * ε j) = (ca.mul cb).toRat * (ε i * ε j) := by
          rw [Dy.mul_toRat]; grind
        rw [heq, rat_abs_mul', Dy.abs_toRat]
        have hm := Rat.mul_le_mul_of_nonneg_left hεij (Rat.abs_nonneg (x := (ca.mul cb).toRat))
        grind
      have hdecomp : ca.toRat * ε i * (cb.toRat * ε j + evalNoise rest ε) -
          (quadPairAux i ca rest).1.toRat =
          ca.toRat * ε i * (cb.toRat * ε j) +
          (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat) := by
        grind
      rw [hdecomp, Dy.add_toRat]
      have htri := rat_abs_add_le'
        (ca.toRat * ε i * (cb.toRat * ε j))
        (ca.toRat * ε i * evalNoise rest ε - (quadPairAux i ca rest).1.toRat)
      grind

private theorem quadAccum_sound (xs ys : List (Nat × Dy))
    {ε : Nat → Rat} (hε : ValidEps ε) :
    let (sh, rm) := quadAccum xs ys
    0 ≤ rm.toRat ∧
    (evalNoise xs ε * evalNoise ys ε - sh.toRat).abs ≤ rm.toRat := by
  induction xs with
  | nil =>
    simp only [quadAccum, evalNoise, Dy.zero_toRat]
    refine ⟨Rat.le_refl, ?_⟩
    have : 0 * evalNoise ys ε - 0 = 0 := by grind
    rw [this]; decide
  | cons p rest ih =>
    rcases p with ⟨i, ca⟩
    dsimp only at ih
    rcases ih with ⟨hrm2_nn, hrest⟩
    have h1 := quadPairAux_sound i ca ys hε
    dsimp only at h1
    rcases h1 with ⟨hrm1_nn, hp1⟩
    simp only [quadAccum, evalNoise]
    have hnn : (0 : Rat) ≤ ((quadPairAux i ca ys).2.add (quadAccum rest ys).2).toRat := by
      rw [Dy.add_toRat]; grind
    refine ⟨hnn, ?_⟩
    have hdecomp : (ca.toRat * ε i + evalNoise rest ε) * evalNoise ys ε -
        ((quadPairAux i ca ys).1.add (quadAccum rest ys).1).toRat =
        (ca.toRat * ε i * evalNoise ys ε - (quadPairAux i ca ys).1.toRat) +
        (evalNoise rest ε * evalNoise ys ε - (quadAccum rest ys).1.toRat) := by
      rw [Dy.add_toRat]; grind
    rw [hdecomp, Dy.add_toRat]
    have htri := rat_abs_add_le'
      (ca.toRat * ε i * evalNoise ys ε - (quadPairAux i ca ys).1.toRat)
      (evalNoise rest ε * evalNoise ys ε - (quadAccum rest ys).1.toRat)
    grind

/-- **Soundness of `DyAffine.mul`** (including Daisy's O(1) diagonal quadratic midpoint shift). -/
theorem mul_sound {a b : DyAffine} {ε : Nat → Rat} {v1 v2 : Rat}
    (ha : a.HoldsWith ε v1) (hb : b.HoldsWith ε v2) :
    (a.mul b).HoldsWith ε (v1 * v2) := by
  rcases ha with ⟨hε, hremA, herrA⟩
  rcases hb with ⟨_, hremB, herrB⟩
  have hq := quadAccum_sound a.noise b.noise hε
  dsimp only at hq
  rcases hq with ⟨hq_nn, hq_le⟩
  let LA := evalNoise a.noise ε
  let LB := evalNoise b.noise ε
  let rA := v1 - (a.x0.toRat + LA)
  let rB := v2 - (b.x0.toRat + LB)
  have hLA : LA.abs ≤ (noiseRad a.noise).toRat := evalNoise_abs_le a.noise hε
  have hLB : LB.abs ≤ (noiseRad b.noise).toRat := evalNoise_abs_le b.noise hε
  have hmagA_le : (a.x0.toRat + LA).abs ≤ (a.x0.abs.add (noiseRad a.noise)).toRat := by
    rw [Dy.add_toRat, Dy.abs_toRat]
    have htri := rat_abs_add_le' a.x0.toRat LA
    grind
  have hmagB_le : (b.x0.toRat + LB).abs ≤ (b.x0.abs.add (noiseRad b.noise)).toRat := by
    rw [Dy.add_toRat, Dy.abs_toRat]
    have htri := rat_abs_add_le' b.x0.toRat LB
    grind
  have hmagA_nn : (0 : Rat) ≤ (a.x0.abs.add (noiseRad a.noise)).toRat :=
    Rat.le_trans Rat.abs_nonneg hmagA_le
  have hmagB_nn : (0 : Rat) ≤ (b.x0.abs.add (noiseRad b.noise)).toRat :=
    Rat.le_trans Rat.abs_nonneg hmagB_le
  have hrem_nn : (0 : Rat) ≤ (a.mul b).rem.toRat := by
    simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.abs_toRat]
    have t1 := Rat.mul_nonneg hremA hmagB_nn
    have t2 := Rat.mul_nonneg hremB hmagA_nn
    have t3 := Rat.mul_nonneg hremA hremB
    rw [Dy.add_toRat, Dy.abs_toRat] at hmagA_nn hmagB_nn t1 t2
    grind
  refine ⟨hε, hrem_nn, ?_⟩
  have h1 : (rA * (b.x0.toRat + LB)).abs ≤ a.rem.toRat * (b.x0.abs.add (noiseRad b.noise)).toRat := by
    rw [rat_abs_mul']
    have ha' := Rat.mul_le_mul_of_nonneg_right herrA (Rat.abs_nonneg (x := b.x0.toRat + LB))
    have hb' := Rat.mul_le_mul_of_nonneg_left hmagB_le hremA
    exact Rat.le_trans ha' hb'
  have h2 : (rB * (a.x0.toRat + LA)).abs ≤ b.rem.toRat * (a.x0.abs.add (noiseRad a.noise)).toRat := by
    rw [rat_abs_mul']
    have ha' := Rat.mul_le_mul_of_nonneg_right herrB (Rat.abs_nonneg (x := a.x0.toRat + LA))
    have hb' := Rat.mul_le_mul_of_nonneg_left hmagA_le hremB
    exact Rat.le_trans ha' hb'
  have h3 : (rA * rB).abs ≤ a.rem.toRat * b.rem.toRat := by
    rw [rat_abs_mul']
    have ha' := Rat.mul_le_mul_of_nonneg_right herrA (Rat.abs_nonneg (x := rB))
    have hb' := Rat.mul_le_mul_of_nonneg_left herrB hremA
    exact Rat.le_trans ha' hb'
  have hdecomp : v1 * v2 - ((a.mul b).x0.toRat + evalNoise (a.mul b).noise ε) =
      (LA * LB - (quadAccum a.noise b.noise).1.toRat) +
      (rA * (b.x0.toRat + LB) + (rB * (a.x0.toRat + LA) + rA * rB)) := by
    simp only [mul, Dy.add_toRat, Dy.mul_toRat, evalNoise_addNoise, evalNoise_scaleNoise]
    have hv1 : v1 = a.x0.toRat + LA + rA := by simp only [rA]; grind
    have hv2 : v2 = b.x0.toRat + LB + rB := by simp only [rB]; grind
    rw [hv1, hv2]
    grind
  rw [hdecomp]
  have tA := rat_abs_add_le'
    (LA * LB - (quadAccum a.noise b.noise).1.toRat)
    (rA * (b.x0.toRat + LB) + (rB * (a.x0.toRat + LA) + rA * rB))
  have tB := rat_abs_add_le'
    (rA * (b.x0.toRat + LB))
    (rB * (a.x0.toRat + LA) + rA * rB)
  have tC := rat_abs_add_le' (rB * (a.x0.toRat + LA)) (rA * rB)
  simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.abs_toRat]
  rw [Dy.add_toRat, Dy.abs_toRat] at h1 h2
  grind

/-- Soundness of `DyAffine.toInterval`. -/
theorem toInterval_sound {a : DyAffine} {v : Rat} (ha : a.Holds v) :
    a.toInterval.1.toRat ≤ v ∧ v ≤ a.toInterval.2.toRat := by
  rcases ha with ⟨ε, hε, hrem, herr⟩
  have hL := evalNoise_abs_le a.noise hε
  have hdiff : (v - a.x0.toRat).abs ≤ (noiseRad a.noise).toRat + a.rem.toRat := by
    have heq : v - a.x0.toRat = (v - (a.x0.toRat + evalNoise a.noise ε)) + evalNoise a.noise ε := by
      grind
    rw [heq]
    have htri := rat_abs_add_le' (v - (a.x0.toRat + evalNoise a.noise ε)) (evalNoise a.noise ε)
    grind
  have hiff := (rat_abs_le_iff' (v - a.x0.toRat) ((noiseRad a.noise).toRat + a.rem.toRat)).mp hdiff
  simp only [toInterval, Dy.sub_toRat, Dy.add_toRat]
  grind

end DyAffine

/-! ## 2. Extended `DyEst` combinators (`inv?`, `div?`, `sqrt?`, `approxUlp`,
`permInvariantSum`, `tighten`, `RoundDir`) -/

/-- IEEE-754 rounding direction modes. -/
inductive RoundDir where
  | rne
  | rtz
  | rtp
  | rtn
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

/-- Unit roundoff for directed rounding modes (`u` for `rne`, `2 * u` for `rtz`/`rtp`/`rtn`). -/
def dirUnitRoundoff (mode : RoundDir) (fk : FKind) : Dy :=
  match mode with
  | .rne => unitRoundoff fk
  | .rtz | .rtp | .rtn => (ofInt 2).mul (unitRoundoff fk)

/-- Additive underflow/FTZ margin for directed rounding modes:
* `rne`: `appleRoundEta fk ftz`
* directed (`rtz`/`rtp`/`rtn`): `appleRoundEta fk ftz` under FTZ / `.bfloat`, `2 * appleRoundEta`
  under IEEE subnormals (where 1 full subnormal ULP is `2 * subnormalEta`). -/
def dirRoundEta (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : Dy :=
  match mode with
  | .rne => appleRoundEta fk ftz
  | .rtz | .rtp | .rtn =>
    if (ftz && fk != .half) || fk == .bfloat then appleRoundEta fk ftz
    else (ofInt 2).mul (appleRoundEta fk ftz)

theorem dirUnitRoundoff_rne (fk : FKind) : dirUnitRoundoff .rne fk = unitRoundoff fk := rfl

theorem dirUnitRoundoff_directed {mode : RoundDir} (hne : mode ≠ .rne) (fk : FKind) :
    (dirUnitRoundoff mode fk).toRat = 2 * (unitRoundoff fk).toRat := by
  cases mode
  · exact absurd rfl hne
  · simp [dirUnitRoundoff, mul_toRat, ofInt_toRat]
  · simp [dirUnitRoundoff, mul_toRat, ofInt_toRat]
  · simp [dirUnitRoundoff, mul_toRat, ofInt_toRat]

theorem dirUnitRoundoff_nonneg (mode : RoundDir) (fk : FKind) :
    (0 : Rat) ≤ (dirUnitRoundoff mode fk).toRat := by
  cases mode
  · exact unitRoundoff_nonneg fk
  · simp only [dirUnitRoundoff, mul_toRat, ofInt_toRat]
    exact Rat.mul_nonneg (by decide) (unitRoundoff_nonneg fk)
  · simp only [dirUnitRoundoff, mul_toRat, ofInt_toRat]
    exact Rat.mul_nonneg (by decide) (unitRoundoff_nonneg fk)
  · simp only [dirUnitRoundoff, mul_toRat, ofInt_toRat]
    exact Rat.mul_nonneg (by decide) (unitRoundoff_nonneg fk)

theorem dirRoundEta_nonneg (mode : RoundDir) (fk : FKind) (ftz : Bool) :
    (0 : Rat) ≤ (dirRoundEta mode fk ftz).toRat := by
  cases mode
  · exact appleRoundEta_nonneg fk ftz
  all_goals
    simp only [dirRoundEta]
    split
    · exact appleRoundEta_nonneg fk ftz
    · rw [mul_toRat, ofInt_toRat]
      exact Rat.mul_nonneg (by decide) (appleRoundEta_nonneg fk ftz)

end Dy

namespace DyEst

/-! ### 2a. Outward-rounded GCD-free reciprocal (`inv?`) and division (`div?`) -/

/-- Outward-rounded GCD-free dyadic reciprocal `1 / a`: returns `none` unless `0 ∉ [implLo, implHi]`
and every outward-rounded dyadic reciprocal bound is verified by dyadic multiplication. -/
def inv? (a : DyEst) (prec : Nat := 64) : Option DyEst :=
  if Dy.zero.ltB a.implLo && Dy.zero.ltB a.lo && a.lo.leB a.hi then
    let invLo := Dy.invLo a.hi prec
    let invHi := Dy.invHi a.lo prec
    let invMinImpl := Dy.invHi a.implLo prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul a.hi).leB Dy.one &&
       Dy.one.leB (invHi.mul a.lo) &&
       Dy.one.leB (invMinImpl.mul a.implLo) then
      some { lo := invLo
             hi := invHi
             absErr := a.relErr.mul invMinImpl
             relErr := a.absErr.mul invMinImpl }
    else none
  else if a.implHi.ltB Dy.zero && a.hi.ltB Dy.zero && a.lo.leB a.hi then
    let posLo := a.hi.neg
    let posHi := a.lo.neg
    let posImplMin := a.implHi.neg
    let invLo := Dy.invLo posHi prec
    let invHi := Dy.invHi posLo prec
    let invMinImpl := Dy.invHi posImplMin prec
    if invLo.nonnegB && invHi.nonnegB && invMinImpl.nonnegB &&
       (invLo.mul posHi).leB Dy.one &&
       Dy.one.leB (invHi.mul posLo) &&
       Dy.one.leB (invMinImpl.mul posImplMin) then
      some { lo := invHi.neg
             hi := invLo.neg
             absErr := a.relErr.mul invMinImpl
             relErr := a.absErr.mul invMinImpl }
    else none
  else none

/-- Outward-rounded GCD-free division `a / b = a * inv?(b)`. -/
def div? (a b : DyEst) (prec : Nat := 64) : Option DyEst :=
  match b.inv? prec with
  | some bi => some (a.mul bi)
  | none => none

/-- **Soundness of `DyEst.inv?`**: when `inv?` returns `some e'`, both `impl` and `exact` are
strictly nonzero and `e'.Holds impl⁻¹ exact⁻¹`. -/
theorem inv?_sound {a e' : DyEst} {prec : Nat} {impl exact : Rat}
    (ha : a.Holds impl exact) (hinv : a.inv? prec = some e') :
    impl ≠ 0 ∧ exact ≠ 0 ∧ e'.Holds impl⁻¹ exact⁻¹ := by
  have ⟨hiLo, hiHi⟩ := impl_bounds ha
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  unfold inv? at hinv
  split at hinv
  · rename_i hpos
    simp only [Bool.and_eq_true] at hpos
    rcases hpos with ⟨⟨hiLoPos, haLoPos⟩, _⟩
    have hiLo_gt : (0 : Rat) < a.implLo.toRat := by simpa using Dy.ltB_sound hiLoPos
    have haLo_gt : (0 : Rat) < a.lo.toRat := by simpa using Dy.ltB_sound haLoPos
    have himpl_gt : (0 : Rat) < impl := by grind
    have hexact_gt : (0 : Rat) < exact := by grind
    have haHi_gt : (0 : Rat) < a.hi.toRat := by grind
    have himpl_ne : impl ≠ 0 := by grind
    have hexact_ne : exact ≠ 0 := by grind
    dsimp only at hinv
    split at hinv
    · rename_i hchk
      simp only [Option.some.injEq] at hinv
      subst hinv
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, hInvMinNN⟩, hMulLo⟩, hMulHi⟩, hMulImpl⟩
      have hInvMinNN' := Dy.nonnegB_sound hInvMinNN
      have h1 := Dy.leB_sound hMulLo
      have h2 := Dy.leB_sound hMulHi
      have h3 := Dy.leB_sound hMulImpl
      simp only [Dy.mul_toRat, Dy.one_toRat] at h1 h2 h3
      have hlo_le : (Dy.invLo a.hi prec).toRat ≤ exact⁻¹ :=
        Rat.le_trans (rat_le_inv_of_mul_le_one haHi_gt h1) (rat_inv_antitone hexact_gt haHi)
      have hhi_le : exact⁻¹ ≤ (Dy.invHi a.lo prec).toRat :=
        Rat.le_trans (rat_inv_antitone haLo_gt haLo) (rat_inv_le_of_one_le_mul haLo_gt h2)
      have himpl_inv : impl⁻¹ ≤ (Dy.invHi a.implLo prec).toRat :=
        Rat.le_trans (rat_inv_antitone hiLo_gt hiLo) (rat_inv_le_of_one_le_mul hiLo_gt h3)
      have hAbsNN : 0 ≤ (a.relErr.mul (Dy.invHi a.implLo prec)).toRat := by
        rw [Dy.mul_toRat]; exact Rat.mul_nonneg haRel hInvMinNN'
      have hRelNN : 0 ≤ (a.absErr.mul (Dy.invHi a.implLo prec)).toRat := by
        rw [Dy.mul_toRat]; exact Rat.mul_nonneg haAbs hInvMinNN'
      refine ⟨himpl_ne, hexact_ne, hlo_le, hhi_le, hAbsNN, hRelNN, ?_⟩
      have hdiff_eq : impl⁻¹ - exact⁻¹ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by
        have hmul1 : impl * impl⁻¹ = 1 := Rat.mul_inv_cancel impl himpl_ne
        have hmul2 : exact * exact⁻¹ = 1 := Rat.mul_inv_cancel exact hexact_ne
        calc impl⁻¹ - exact⁻¹
            = impl⁻¹ * (exact * exact⁻¹) - (impl * impl⁻¹) * exact⁻¹ := by rw [hmul1, hmul2]; grind
          _ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by grind
      have hdiff_abs : (impl⁻¹ - exact⁻¹).abs = (impl - exact).abs * (impl⁻¹ * exact⁻¹) := by
        rw [hdiff_eq, rat_abs_mul', rat_abs_neg', rat_abs_of_nonneg'
          (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr himpl_gt))
            (Rat.le_of_lt (Rat.inv_pos.mpr hexact_gt)))]
      rw [hdiff_abs]
      have hprod_nn : 0 ≤ impl⁻¹ * exact⁻¹ :=
        Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr himpl_gt))
          (Rat.le_of_lt (Rat.inv_pos.mpr hexact_gt))
      have hstep1 : (impl - exact).abs * (impl⁻¹ * exact⁻¹) ≤
          (a.absErr.toRat + a.relErr.toRat * exact.abs) * (impl⁻¹ * exact⁻¹) :=
        Rat.mul_le_mul_of_nonneg_right haErr hprod_nn
      have hexact_abs : exact.abs = exact := rat_abs_of_nonneg' (Rat.le_of_lt hexact_gt)
      have hexact_inv_abs : exact⁻¹.abs = exact⁻¹ :=
        rat_abs_of_nonneg' (Rat.le_of_lt (Rat.inv_pos.mpr hexact_gt))
      have hexact_cancel : exact * (impl⁻¹ * exact⁻¹) = impl⁻¹ := by
        calc exact * (impl⁻¹ * exact⁻¹) = impl⁻¹ * (exact * exact⁻¹) := by grind
          _ = impl⁻¹ * 1 := by rw [Rat.mul_inv_cancel exact hexact_ne]
          _ = impl⁻¹ := by grind
      have hstep2 : (a.absErr.toRat + a.relErr.toRat * exact.abs) * (impl⁻¹ * exact⁻¹) =
          a.relErr.toRat * impl⁻¹ + a.absErr.toRat * impl⁻¹ * exact⁻¹.abs := by
        rw [hexact_abs, hexact_inv_abs]
        calc (a.absErr.toRat + a.relErr.toRat * exact) * (impl⁻¹ * exact⁻¹)
            = a.absErr.toRat * impl⁻¹ * exact⁻¹ + a.relErr.toRat * (exact * (impl⁻¹ * exact⁻¹)) := by
              grind
          _ = a.relErr.toRat * impl⁻¹ + a.absErr.toRat * impl⁻¹ * exact⁻¹ := by
              rw [hexact_cancel]; grind
      have ht1 : a.relErr.toRat * impl⁻¹ ≤ a.relErr.toRat * (Dy.invHi a.implLo prec).toRat :=
        Rat.mul_le_mul_of_nonneg_left himpl_inv haRel
      have ht2 : a.absErr.toRat * impl⁻¹ * exact⁻¹.abs ≤
          a.absErr.toRat * (Dy.invHi a.implLo prec).toRat * exact⁻¹.abs := by
        have h := Rat.mul_le_mul_of_nonneg_left himpl_inv haAbs
        exact Rat.mul_le_mul_of_nonneg_right h Rat.abs_nonneg
      simp only [Dy.mul_toRat]
      grind
    · cases hinv
  · split at hinv
    · rename_i hneg
      simp only [Bool.and_eq_true] at hneg
      rcases hneg with ⟨⟨hiHiNeg, haHiNeg⟩, _⟩
      have hiHi_lt : a.implHi.toRat < 0 := by simpa using Dy.ltB_sound hiHiNeg
      have haHi_lt : a.hi.toRat < 0 := by simpa using Dy.ltB_sound haHiNeg
      have himpl_lt : impl < 0 := by grind
      have hexact_lt : exact < 0 := by grind
      have haLo_lt : a.lo.toRat < 0 := by grind
      have himpl_ne : impl ≠ 0 := by grind
      have hexact_ne : exact ≠ 0 := by grind
      dsimp only at hinv
      split at hinv
      · rename_i hchk
        simp only [Option.some.injEq] at hinv
        subst hinv
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, hInvMinNN⟩, hMulLo⟩, hMulHi⟩, hMulImpl⟩
        have hInvMinNN' := Dy.nonnegB_sound hInvMinNN
        have h1 := Dy.leB_sound hMulLo
        have h2 := Dy.leB_sound hMulHi
        have h3 := Dy.leB_sound hMulImpl
        simp only [Dy.mul_toRat, Dy.neg_toRat, Dy.one_toRat] at h1 h2 h3
        have hposLo_gt : 0 < -a.hi.toRat := by grind
        have hposHi_gt : 0 < -a.lo.toRat := by grind
        have hposImpl_gt : 0 < -a.implHi.toRat := by grind
        have hne_pos : 0 < -exact := by grind
        have hni_pos : 0 < -impl := by grind
        have hinv_neg_eq : ∀ z : Rat, z ≠ 0 → (-z)⁻¹ = -(z⁻¹) := by
          intro z hz
          have hnz : -z ≠ 0 := by grind
          have hl : (-z) * (-(z⁻¹)) = 1 := by
            have : (-z) * (-(z⁻¹)) = z * z⁻¹ := by grind
            rw [this, Rat.mul_inv_cancel z hz]
          have h2' := congrArg (fun t => (-z)⁻¹ * t) hl
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel (-z) hnz, Rat.one_mul, Rat.mul_one] at h2'
          exact h2'.symm
        have hlo_pos : (Dy.invLo a.lo.neg prec).toRat ≤ (-exact)⁻¹ :=
          Rat.le_trans (rat_le_inv_of_mul_le_one hposHi_gt h1) (rat_inv_antitone hne_pos (by grind))
        have hhi_pos : (-exact)⁻¹ ≤ (Dy.invHi a.hi.neg prec).toRat :=
          Rat.le_trans (rat_inv_antitone hposLo_gt (by grind)) (rat_inv_le_of_one_le_mul hposLo_gt h2)
        have himpl_inv : (-impl)⁻¹ ≤ (Dy.invHi a.implHi.neg prec).toRat :=
          Rat.le_trans (rat_inv_antitone hposImpl_gt (by grind)) (rat_inv_le_of_one_le_mul hposImpl_gt h3)
        rw [hinv_neg_eq exact hexact_ne] at hlo_pos hhi_pos
        have hlo_le : (Dy.invHi a.hi.neg prec).neg.toRat ≤ exact⁻¹ := by
          rw [Dy.neg_toRat]; grind
        have hhi_le : exact⁻¹ ≤ (Dy.invLo a.lo.neg prec).neg.toRat := by
          rw [Dy.neg_toRat]; grind
        have hAbsNN : 0 ≤ (a.relErr.mul (Dy.invHi a.implHi.neg prec)).toRat := by
          rw [Dy.mul_toRat]; exact Rat.mul_nonneg haRel hInvMinNN'
        have hRelNN : 0 ≤ (a.absErr.mul (Dy.invHi a.implHi.neg prec)).toRat := by
          rw [Dy.mul_toRat]; exact Rat.mul_nonneg haAbs hInvMinNN'
        refine ⟨himpl_ne, hexact_ne, hlo_le, hhi_le, hAbsNN, hRelNN, ?_⟩
        have hdiff_eq : impl⁻¹ - exact⁻¹ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by
          have hmul1 : impl * impl⁻¹ = 1 := Rat.mul_inv_cancel impl himpl_ne
          have hmul2 : exact * exact⁻¹ = 1 := Rat.mul_inv_cancel exact hexact_ne
          calc impl⁻¹ - exact⁻¹
              = impl⁻¹ * (exact * exact⁻¹) - (impl * impl⁻¹) * exact⁻¹ := by rw [hmul1, hmul2]; grind
            _ = -(impl - exact) * (impl⁻¹ * exact⁻¹) := by grind
        have hprod_eq : (impl⁻¹ * exact⁻¹).abs = (-impl)⁻¹ * (-exact)⁻¹ := by
          rw [rat_abs_mul', rat_abs_inv himpl_ne, rat_abs_inv hexact_ne,
            rat_abs_of_nonpos' (Rat.le_of_lt himpl_lt), rat_abs_of_nonpos' (Rat.le_of_lt hexact_lt)]
        have hdiff_abs : (impl⁻¹ - exact⁻¹).abs = (impl - exact).abs * ((-impl)⁻¹ * (-exact)⁻¹) := by
          rw [hdiff_eq, rat_abs_mul', rat_abs_neg', hprod_eq]
        rw [hdiff_abs]
        have hprod_nn : 0 ≤ (-impl)⁻¹ * (-exact)⁻¹ :=
          Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hni_pos))
            (Rat.le_of_lt (Rat.inv_pos.mpr hne_pos))
        have hstep1 : (impl - exact).abs * ((-impl)⁻¹ * (-exact)⁻¹) ≤
            (a.absErr.toRat + a.relErr.toRat * exact.abs) * ((-impl)⁻¹ * (-exact)⁻¹) :=
          Rat.mul_le_mul_of_nonneg_right haErr hprod_nn
        have hexact_abs : exact.abs = -exact := rat_abs_of_nonpos' (Rat.le_of_lt hexact_lt)
        have hexact_inv_abs : exact⁻¹.abs = (-exact)⁻¹ := by
          rw [rat_abs_inv hexact_ne, hexact_abs]
        have hexact_cancel : (-exact) * ((-impl)⁻¹ * (-exact)⁻¹) = (-impl)⁻¹ := by
          have hne' : -exact ≠ 0 := by grind
          calc (-exact) * ((-impl)⁻¹ * (-exact)⁻¹)
              = (-impl)⁻¹ * ((-exact) * (-exact)⁻¹) := by grind
            _ = (-impl)⁻¹ * 1 := by rw [Rat.mul_inv_cancel (-exact) hne']
            _ = (-impl)⁻¹ := by grind
        have hstep2 : (a.absErr.toRat + a.relErr.toRat * exact.abs) * ((-impl)⁻¹ * (-exact)⁻¹) =
            a.relErr.toRat * (-impl)⁻¹ + a.absErr.toRat * (-impl)⁻¹ * exact⁻¹.abs := by
          rw [hexact_abs, hexact_inv_abs]
          calc (a.absErr.toRat + a.relErr.toRat * (-exact)) * ((-impl)⁻¹ * (-exact)⁻¹)
              = a.absErr.toRat * (-impl)⁻¹ * (-exact)⁻¹ +
                a.relErr.toRat * ((-exact) * ((-impl)⁻¹ * (-exact)⁻¹)) := by grind
            _ = a.relErr.toRat * (-impl)⁻¹ + a.absErr.toRat * (-impl)⁻¹ * (-exact)⁻¹ := by
                rw [hexact_cancel]; grind
        have ht1 : a.relErr.toRat * (-impl)⁻¹ ≤ a.relErr.toRat * (Dy.invHi a.implHi.neg prec).toRat :=
          Rat.mul_le_mul_of_nonneg_left himpl_inv haRel
        have ht2 : a.absErr.toRat * (-impl)⁻¹ * exact⁻¹.abs ≤
            a.absErr.toRat * (Dy.invHi a.implHi.neg prec).toRat * exact⁻¹.abs := by
          have h := Rat.mul_le_mul_of_nonneg_left himpl_inv haAbs
          exact Rat.mul_le_mul_of_nonneg_right h Rat.abs_nonneg
        simp only [Dy.mul_toRat]
        grind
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

/-- Guarded square-root combinator (`implLo ≥ 0`) with a verified dyadic square-root enclosure
witness:
* When `0 < implLo`: uses the tight Lipschitz/conjugate derivative bound
  `|√impl - √exact| = |impl - exact| / (√impl + √exact)`, halving `relErr` on narrow intervals.
* When `implLo = 0` (`0 ≤ implLo`): falls back to the sound Hölder-1/2 bound
  `|√impl - √exact| ≤ √(totalErr)` verified via `totalErr ≤ errHi^2`. -/
def sqrt? (a : DyEst) (prec : Nat := 32) : Option DyEst :=
  if a.implLo.nonnegB && a.lo.nonnegB && a.lo.leB a.hi then
    let sLo := Dy.sqrtLo a.lo prec
    let sHi := Dy.sqrtHi a.hi prec
    if sLo.nonnegB && sHi.nonnegB &&
       (sLo.mul sLo).leB a.lo && a.hi.leB (sHi.mul sHi) then
      if Dy.zero.ltB a.implLo then
        let iLo := Dy.sqrtLo a.implLo prec
        let denom := iLo.add sLo
        if Dy.zero.ltB iLo && (iLo.mul iLo).leB a.implLo && Dy.zero.ltB denom then
          let invSum := Dy.invHi denom prec
          if invSum.nonnegB && Dy.one.leB (invSum.mul denom) then
            let rScale := Dy.one.min (sHi.mul invSum)
            some { lo := sLo
                   hi := sHi
                   absErr := a.absErr.mul invSum
                   relErr := a.relErr.mul rScale }
          else none
        else
          -- Fallback to Hölder-1/2 bound if `iLo = 0` due to very low `prec`
          let errHi := Dy.sqrtHi a.totalErr prec
          if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then
            some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero }
          else none
      else
        let errHi := Dy.sqrtHi a.totalErr prec
        if errHi.nonnegB && a.totalErr.leB (errHi.mul errHi) then
          some { lo := sLo, hi := sHi, absErr := errHi, relErr := Dy.zero }
        else none
    else none
  else none

/-- **Soundness of `DyEst.sqrt?`**: for any non-negative exact/implemented square roots
(`implSqrt^2 = impl`, `exactSqrt^2 = exact`), `sqrt?` preserves `Holds`. -/
theorem sqrt?_sound {a e' : DyEst} {prec : Nat} {impl exact implSqrt exactSqrt : Rat}
    (ha : a.Holds impl exact)
    (hsqrt : a.sqrt? prec = some e')
    (hImplNN : 0 ≤ implSqrt) (hImplSq : implSqrt * implSqrt = impl)
    (hExactNN : 0 ≤ exactSqrt) (hExactSq : exactSqrt * exactSqrt = exact) :
    e'.Holds implSqrt exactSqrt := by
  have ⟨hiLo, _⟩ := impl_bounds ha
  have htot := err_le_totalErr ha
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  have hHolder : ∀ errHi : Dy, errHi.nonnegB = true → a.totalErr.leB (errHi.mul errHi) = true →
      (implSqrt - exactSqrt).abs ≤ errHi.toRat := by
    intro errHi hnn hsq
    have herrNN := Dy.nonnegB_sound hnn
    have hsqR := Dy.leB_sound hsq
    rw [Dy.mul_toRat] at hsqR
    have hdiff_sq : (implSqrt - exactSqrt).abs * (implSqrt - exactSqrt).abs ≤ (impl - exact).abs := by
      have h1 : (implSqrt - exactSqrt).abs ≤ implSqrt + exactSqrt := by
        rw [rat_abs_le_iff']; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.abs_nonneg (x := implSqrt - exactSqrt))
      have h3 : (implSqrt - exactSqrt).abs * (implSqrt + exactSqrt) =
          ((implSqrt - exactSqrt) * (implSqrt + exactSqrt)).abs := by
        rw [rat_abs_mul', rat_abs_of_nonneg' (by grind : 0 ≤ implSqrt + exactSqrt)]
      have h4 : (implSqrt - exactSqrt) * (implSqrt + exactSqrt) = impl - exact := by
        rw [← hImplSq, ← hExactSq]; grind
      rw [h3, h4] at h2
      exact h2
    exact rat_sq_le_iff Rat.abs_nonneg herrNN (Rat.le_trans hdiff_sq (Rat.le_trans htot hsqR))
  unfold sqrt? at hsqrt
  split at hsqrt
  · dsimp only at hsqrt
    split at hsqrt
    · rename_i hbox
      simp only [Bool.and_eq_true] at hbox
      rcases hbox with ⟨⟨⟨hsLoNN, hsHiNN⟩, hsLoSq⟩, hsHiSq⟩
      have hsLoNN' := Dy.nonnegB_sound hsLoNN
      have hsHiNN' := Dy.nonnegB_sound hsHiNN
      have hsLoSq' := Dy.leB_sound hsLoSq
      have hsHiSq' := Dy.leB_sound hsHiSq
      rw [Dy.mul_toRat] at hsLoSq' hsHiSq'
      have hlo_le : (Dy.sqrtLo a.lo prec).toRat ≤ exactSqrt :=
        rat_sq_le_iff hsLoNN' hExactNN (by rw [hExactSq]; exact Rat.le_trans hsLoSq' haLo)
      have hhi_le : exactSqrt ≤ (Dy.sqrtHi a.hi prec).toRat :=
        rat_sq_le_iff hExactNN hsHiNN' (by rw [hExactSq]; exact Rat.le_trans haHi hsHiSq')
      split at hsqrt
      · split at hsqrt
        · rename_i hlip
          simp only [Bool.and_eq_true] at hlip
          rcases hlip with ⟨⟨hiLoPos, hiLoSq⟩, hDenPos⟩
          split at hsqrt
          · rename_i hinv
            simp only [Option.some.injEq] at hsqrt
            subst hsqrt
            simp only [Bool.and_eq_true] at hinv
            rcases hinv with ⟨hInvNN, hInvMul⟩
            have hiLoPos' : (0 : Rat) < (Dy.sqrtLo a.implLo prec).toRat := by
              simpa using Dy.ltB_sound hiLoPos
            have hiLoSq' := Dy.leB_sound hiLoSq
            rw [Dy.mul_toRat] at hiLoSq'
            have hiLo_le : (Dy.sqrtLo a.implLo prec).toRat ≤ implSqrt :=
              rat_sq_le_iff (Rat.le_of_lt hiLoPos') hImplNN
                (by rw [hImplSq]; exact Rat.le_trans hiLoSq' hiLo)
            have hDenPos' : (0 : Rat) < ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)).toRat := by
              simpa using Dy.ltB_sound hDenPos
            have hInvNN' := Dy.nonnegB_sound hInvNN
            have hInvMul' := Dy.leB_sound hInvMul
            simp only [Dy.mul_toRat, Dy.one_toRat] at hInvMul'
            have hsum_pos : 0 < implSqrt + exactSqrt := by grind
            have hden_le : ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)).toRat ≤
                implSqrt + exactSqrt := by
              rw [Dy.add_toRat]; grind
            have hinv_le : (implSqrt + exactSqrt)⁻¹ ≤
                (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec).toRat :=
              Rat.le_trans (rat_inv_antitone hDenPos' hden_le)
                (rat_inv_le_of_one_le_mul hDenPos' hInvMul')
            have hrScale_nn : 0 ≤ (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec))).toRat := by
              unfold Dy.min
              split
              · simp; decide
              · rw [Dy.mul_toRat]; exact Rat.mul_nonneg hsHiNN' hInvNN'
            have hAbsNN : 0 ≤ (a.absErr.mul (Dy.invHi
                ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec)).toRat := by
              rw [Dy.mul_toRat]; exact Rat.mul_nonneg haAbs hInvNN'
            have hRelNN : 0 ≤ (a.relErr.mul (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec)))).toRat := by
              rw [Dy.mul_toRat]; exact Rat.mul_nonneg haRel hrScale_nn
            refine ⟨hlo_le, hhi_le, hAbsNN, hRelNN, ?_⟩
            have hsum_ne : implSqrt + exactSqrt ≠ 0 := by grind
            have hconj : implSqrt - exactSqrt = (impl - exact) * (implSqrt + exactSqrt)⁻¹ := by
              have hsq : impl - exact = (implSqrt - exactSqrt) * (implSqrt + exactSqrt) := by
                rw [← hImplSq, ← hExactSq]; grind
              rw [hsq, Rat.mul_assoc, Rat.mul_inv_cancel (implSqrt + exactSqrt) hsum_ne, Rat.mul_one]
            rw [hconj, rat_abs_mul',
              rat_abs_of_nonneg' (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))]
            have hstep1 := Rat.mul_le_mul_of_nonneg_right haErr
              (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))
            have hexact_abs : exact.abs = exactSqrt * exactSqrt := by
              rw [← hExactSq, rat_abs_of_nonneg' (Rat.mul_nonneg hExactNN hExactNN)]
            have hexactSqrt_abs : exactSqrt.abs = exactSqrt := rat_abs_of_nonneg' hExactNN
            -- Bound `exactSqrt * (implSqrt + exactSqrt)⁻¹` by BOTH `1` and `sHi * invSum`!
            have hratio_le_one : exactSqrt * (implSqrt + exactSqrt)⁻¹ ≤ 1 := by
              have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : exactSqrt ≤ implSqrt + exactSqrt)
                (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))
              rw [Rat.mul_inv_cancel (implSqrt + exactSqrt) hsum_ne] at h1
              exact h1
            have hratio_le_hi : exactSqrt * (implSqrt + exactSqrt)⁻¹ ≤
                ((Dy.sqrtHi a.hi prec).mul
                  (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec)).toRat := by
              rw [Dy.mul_toRat]
              have h1 := Rat.mul_le_mul_of_nonneg_right hhi_le
                (Rat.le_of_lt (Rat.inv_pos.mpr hsum_pos))
              have h2 := Rat.mul_le_mul_of_nonneg_left hinv_le hsHiNN'
              exact Rat.le_trans h1 h2
            have hratio_le_min : exactSqrt * (implSqrt + exactSqrt)⁻¹ ≤
                (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                  (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec))).toRat := by
              unfold Dy.min
              split
              · simpa using hratio_le_one
              · exact hratio_le_hi
            have ht1 : a.absErr.toRat * (implSqrt + exactSqrt)⁻¹ ≤
                a.absErr.toRat * (Dy.invHi
                  ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec).toRat :=
              Rat.mul_le_mul_of_nonneg_left hinv_le haAbs
            have ht2 : a.relErr.toRat * (exactSqrt * (implSqrt + exactSqrt)⁻¹) * exactSqrt ≤
                a.relErr.toRat * (Dy.one.min ((Dy.sqrtHi a.hi prec).mul
                  (Dy.invHi ((Dy.sqrtLo a.implLo prec).add (Dy.sqrtLo a.lo prec)) prec))).toRat *
                  exactSqrt := by
              have h := Rat.mul_le_mul_of_nonneg_left hratio_le_min haRel
              exact Rat.mul_le_mul_of_nonneg_right h hExactNN
            simp only [Dy.mul_toRat, hexactSqrt_abs]
            rw [hexact_abs] at hstep1
            grind
          · cases hsqrt
        · split at hsqrt
          · rename_i hfb
            simp only [Option.some.injEq] at hsqrt
            subst hsqrt
            simp only [Bool.and_eq_true] at hfb
            have herr := hHolder _ hfb.1 hfb.2
            refine ⟨hlo_le, hhi_le, Dy.nonnegB_sound hfb.1, by simp, ?_⟩
            simp only [Dy.zero_toRat]; grind
          · cases hsqrt
      · split at hsqrt
        · rename_i hfb
          simp only [Option.some.injEq] at hsqrt
          subst hsqrt
          simp only [Bool.and_eq_true] at hfb
          have herr := hHolder _ hfb.1 hfb.2
          refine ⟨hlo_le, hhi_le, Dy.nonnegB_sound hfb.1, by simp, ?_⟩
          simp only [Dy.zero_toRat]; grind
        · cases hsqrt
    · cases hsqrt
  · cases hsqrt

/-! ### 2c. `k`-ULP approximate operation bound (`approxUlp`, TensorLean `Approximate.lean`) -/

/-- `k`-ULP approximate operation bound (`u_k = k * u`, `eta_k = k * eta`), modelling Metal
fast-math intrinsics (`fast_sqrt`, `fast_rsqrt`, `exp2`, `sin`, `cos`, etc.). -/
def approxUlp (e : DyEst) (k : Nat) (u eta : Dy) : DyEst :=
  e.round ((Dy.ofInt k).mul u) ((Dy.ofInt k).mul eta)

/-- Format-specialized `k`-ULP approximate operation bound. -/
def approxUlpFmt (e : DyEst) (k : Nat) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.approxUlp k (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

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

/-- Soundness of `DyEst.approxUlpFmt`. -/
theorem approxUlpFmt_sound {e : DyEst} {k : Nat} {fk : FKind} {ftz : Bool}
    {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hrnd : (impl' - impl).abs ≤
      ((k : Rat) * (Dy.unitRoundoff fk).toRat) * impl.abs +
      (k : Rat) * (Dy.appleRoundEta fk ftz).toRat) :
    (e.approxUlpFmt k fk ftz).Holds impl' exact :=
  approxUlp_sound he (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hrnd

/-! ### 2d. Permutation-invariant unordered sum (`permInvariantSum`, TensorLean §4.4) -/

/-- Minimum exponent of a list of dyadics (invariant under `List.Perm`). -/
def minExpList : List Dy → Int
  | [] => 0
  | d :: rest => min d.e (minExpList rest)

/-- Exact canonical dyadic sum of a list of dyadics aligned at `minExpList xs`:
syntactically invariant under ANY `List.Perm` reordering! -/
def sumDyCanonical (xs : List Dy) : Dy :=
  let e0 := minExpList xs
  let m := xs.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0
  ⟨m, e0⟩

/-- `(1 + u)^n` in GCD-free dyadic arithmetic. -/
def scalePow (u : Dy) : Nat → Dy
  | 0 => Dy.one
  | n + 1 => (Dy.one.add u).mul (scalePow u n)

/-- Higham's `γ_n = (1 + u)^n - 1` in GCD-free dyadic arithmetic. -/
def gammaDy (u : Dy) (n : Nat) : Dy :=
  (scalePow u n).sub Dy.one

/-- Cumulative additive underflow factor `Σ_{j=0}^{n-1} (1 + u)^j` for `n` additions. -/
def etaFactor (u : Dy) : Nat → Dy
  | 0 => Dy.zero
  | n + 1 => Dy.one.add ((Dy.one.add u).mul (etaFactor u n))

/-- `m`-way unordered sum envelope syntactically invariant under `List.Perm` reorderings and
sound for EVERY permutation and EVERY binary reduction tree parenthesization (TensorLean §4.4). -/
def permInvariantSum (es : List DyEst) (u eta : Dy) : DyEst :=
  let n := es.length - 1
  let lo := sumDyCanonical (es.map (·.lo))
  let hi := sumDyCanonical (es.map (·.hi))
  let sumErr := sumDyCanonical (es.map (·.totalErr))
  let sumImpl := sumDyCanonical (es.map (·.implMaxAbs))
  let absErr := sumErr.add (((gammaDy u n).mul sumImpl).add (eta.mul (etaFactor u n)))
  { lo, hi, absErr, relErr := Dy.zero }

/-- Arbitrary binary reduction tree over `(impl, exact)` leaves. -/
inductive SumTree where
  | leaf (impl exact : Rat)
  | node (l r : SumTree) (implOut : Rat)
  deriving Repr, Inhabited

namespace SumTree

/-- Leaves of the reduction tree in left-to-right order. -/
def leaves : SumTree → List (Rat × Rat)
  | .leaf impl exact => [(impl, exact)]
  | .node l r _ => l.leaves ++ r.leaves

/-- Implemented output value at the root of the reduction tree. -/
def val : SumTree → Rat
  | .leaf impl _ => impl
  | .node _ _ out => out

/-- Exact mathematical sum of all leaves. -/
def exactSum : SumTree → Rat
  | .leaf _ exact => exact
  | .node l r _ => l.exactSum + r.exactSum

/-- Unrounded sum of implemented leaf values. -/
def implSum : SumTree → Rat
  | .leaf impl _ => impl
  | .node l r _ => l.implSum + r.implSum

/-- Sum of magnitudes of implemented leaf values (`Σ |impl_i|`). -/
def implAbsSum : SumTree → Rat
  | .leaf impl _ => impl.abs
  | .node l r _ => l.implAbsSum + r.implAbsSum

/-- Every internal addition node satisfies the rounding error model `|out - (l + r)| ≤ u*|l+r| + eta`. -/
def Rounded (u eta : Rat) : SumTree → Prop
  | .leaf _ _ => True
  | .node l r out =>
    l.Rounded u eta ∧ r.Rounded u eta ∧
    (out - (l.val + r.val)).abs ≤ u * (l.val + r.val).abs + eta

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

private theorem ratSum_list_map_perm {α : Type} (f : α → Rat) {xs ys : List α} (h : xs.Perm ys) :
    (xs.map f).foldr (· + ·) 0 = (ys.map f).foldr (· + ·) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem two_nat_pow_cast' {k : Int} (hk : 0 ≤ k) :
    (((2 : Nat) ^ k.toNat : Int) : Rat) = (2 : Rat) ^ k := by
  have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  rw [← hk_eq]
  change ((((2 : Nat) ^ k.toNat : Nat) : Int) : Rat) = (2 : Rat) ^ (k.toNat : Int)
  have hcast : ((((2 : Nat) ^ k.toNat : Nat) : Int) : Rat) = (((2 : Nat) ^ k.toNat : Nat) : Rat) :=
    rfl
  rw [hcast, Rat.natCast_pow]
  rfl

private theorem sumDyCanonical_toRat_aux (e0 : Int) (xs : List Dy) (hle : ∀ d ∈ xs, e0 ≤ d.e) :
    ((xs.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0 : Int) : Rat) *
      (2 : Rat) ^ e0 = (xs.map Dy.toRat).foldr (· + ·) 0 := by
  induction xs with
  | nil => simp
  | cons d rest ih =>
    have hd : e0 ≤ d.e := hle d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, e0 ≤ x.e := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    simp only [List.foldr_cons, List.map_cons, Rat.intCast_add, Rat.intCast_mul]
    have hnn : 0 ≤ d.e - e0 := by omega
    rw [two_nat_pow_cast' hnn]
    have hpow : (2 : Rat) ^ (d.e - e0) * (2 : Rat) ^ e0 = (2 : Rat) ^ d.e := by
      rw [← Rat.zpow_add two_rat_ne_zero']; congr 1; omega
    have hih := ih hrest
    simp only [Dy.toRat]
    calc ((d.m : Rat) * (2 : Rat) ^ (d.e - e0) +
          ((rest.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0 : Int) : Rat)) *
          (2 : Rat) ^ e0
        = (d.m : Rat) * ((2 : Rat) ^ (d.e - e0) * (2 : Rat) ^ e0) +
          ((rest.foldr (fun d acc => d.m * ((2 : Nat) ^ (d.e - e0).toNat : Int) + acc) 0 : Int) : Rat) *
          (2 : Rat) ^ e0 := by grind
      _ = (d.m : Rat) * (2 : Rat) ^ d.e + (rest.map Dy.toRat).foldr (· + ·) 0 := by rw [hpow, hih]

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
    refine ⟨by grind, ?_⟩
    have h0 : (impl - impl).abs = 0 := by unfold Rat.abs; grind
    rw [h0]; grind
  | node l r out ihl ihr =>
    rcases hr with ⟨hrl, hrr, hnode⟩
    obtain ⟨hlVal, hlErr⟩ := ihl hrl
    obtain ⟨hrVal, hrErr⟩ := ihr hrr
    have hlPos := l.leaves_length_pos
    have hrPos := r.leaves_length_pos
    let a := l.leaves.length - 1
    let b := r.leaves.length - 1
    have hlen : (SumTree.node l r out).leaves.length - 1 = a + b + 1 := by
      simp only [SumTree.leaves, List.length_append, a, b]
      omega
    rw [hlen]
    have hAbsL_nn : 0 ≤ l.implAbsSum := by
      clear hlVal hlErr hrVal hrErr hnode hrl hrr ihl ihr a b hlen hlPos hrPos
      induction l with
      | leaf x _ => exact Rat.abs_nonneg
      | node x y _ ix iy => simp only [SumTree.implAbsSum]; grind
    have hAbsR_nn : 0 ≤ r.implAbsSum := by
      clear hlVal hlErr hrVal hrErr hnode hrl hrr ihl ihr a b hlen hlPos hrPos
      induction r with
      | leaf x _ => exact Rat.abs_nonneg
      | node x y _ ix iy => simp only [SumTree.implAbsSum]; grind
    have hScaleA : (scalePow u (a + 1)).toRat ≤ (scalePow u (a + b + 1)).toRat :=
      scalePow_mono hu (by omega)
    have hScaleB : (scalePow u (b + 1)).toRat ≤ (scalePow u (a + b + 1)).toRat :=
      scalePow_mono hu (by omega)
    have hEtaAB : (etaFactor u a).toRat + (etaFactor u b).toRat ≤ (etaFactor u (a + b)).toRat :=
      etaFactor_add_le hu a b
    have hEtaStep : 1 + (1 + u.toRat) * ((etaFactor u a).toRat + (etaFactor u b).toRat) ≤
        (etaFactor u (a + b + 1)).toRat := by
      simp only [etaFactor, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
      have h := Rat.mul_le_mul_of_nonneg_left hEtaAB (by grind : 0 ≤ 1 + u.toRat)
      grind
    have hEtaMul := Rat.mul_le_mul_of_nonneg_left hEtaStep heta
    have hLR : (l.val + r.val).abs ≤ l.val.abs + r.val.abs := rat_abs_add_le' l.val r.val
    have hScaleAStep : (1 + u.toRat) * (scalePow u a).toRat = (scalePow u (a + 1)).toRat := by
      simp [scalePow, Dy.mul_toRat, Dy.add_toRat, Dy.one_toRat]
    have hScaleBStep : (1 + u.toRat) * (scalePow u b).toRat = (scalePow u (b + 1)).toRat := by
      simp [scalePow, Dy.mul_toRat, Dy.add_toRat, Dy.one_toRat]
    have hLA_le : (1 + u.toRat) * ((scalePow u a).toRat * l.implAbsSum) ≤
        (scalePow u (a + b + 1)).toRat * l.implAbsSum := by
      have h := Rat.mul_le_mul_of_nonneg_right hScaleA hAbsL_nn
      rw [← hScaleAStep] at h
      grind
    have hRB_le : (1 + u.toRat) * ((scalePow u b).toRat * r.implAbsSum) ≤
        (scalePow u (a + b + 1)).toRat * r.implAbsSum := by
      have h := Rat.mul_le_mul_of_nonneg_right hScaleB hAbsR_nn
      rw [← hScaleBStep] at h
      grind
    constructor
    · -- Bound `|out|`
      have hout_tri : out.abs ≤ (out - (l.val + r.val)).abs + (l.val + r.val).abs := by
        have h1 := rat_abs_add_le' (out - (l.val + r.val)) (l.val + r.val)
        have h2 : (out - (l.val + r.val)) + (l.val + r.val) = out := by grind
        rw [h2] at h1; exact h1
      have h1u : (1 + u.toRat) * (l.val + r.val).abs ≤
          (1 + u.toRat) * (l.val.abs + r.val.abs) :=
        Rat.mul_le_mul_of_nonneg_left hLR (by grind)
      have hsum_val : (1 + u.toRat) * (l.val.abs + r.val.abs) ≤
          (1 + u.toRat) *
            ((scalePow u a).toRat * l.implAbsSum + eta.toRat * (etaFactor u a).toRat +
             ((scalePow u b).toRat * r.implAbsSum + eta.toRat * (etaFactor u b).toRat)) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      simp only [SumTree.val, SumTree.implAbsSum]
      grind
    · -- Bound `|out - (l.implSum + r.implSum)|`
      have htri1 : (out - (l.implSum + r.implSum)).abs ≤
          (out - (l.val + r.val)).abs + ((l.val - l.implSum) + (r.val - r.implSum)).abs := by
        have heq : out - (l.implSum + r.implSum) =
            (out - (l.val + r.val)) + ((l.val - l.implSum) + (r.val - r.implSum)) := by grind
        rw [heq]; exact rat_abs_add_le' _ _
      have htri2 := rat_abs_add_le' (l.val - l.implSum) (r.val - r.implSum)
      have huLR : u.toRat * (l.val + r.val).abs ≤ u.toRat * (l.val.abs + r.val.abs) :=
        Rat.mul_le_mul_of_nonneg_left hLR hu
      have huSum : u.toRat * (l.val.abs + r.val.abs) ≤
          u.toRat *
            ((scalePow u a).toRat * l.implAbsSum + eta.toRat * (etaFactor u a).toRat +
             ((scalePow u b).toRat * r.implAbsSum + eta.toRat * (etaFactor u b).toRat)) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) hu
      change (out - (l.implSum + r.implSum)).abs ≤
        (gammaDy u (a + b + 1)).toRat * (l.implAbsSum + r.implAbsSum) +
        eta.toRat * (etaFactor u (a + b + 1)).toRat
      simp only [gammaDy, Dy.sub_toRat, Dy.one_toRat] at hlErr hrErr ⊢
      grind

/-- Pointwise relation between two equal-length lists (pure Lean 4 core). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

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
      rw [heq]; exact rat_abs_add_le' _ _
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem sumTree_exactSum_eq (t : SumTree) :
    t.exactSum = (t.leaves.map Prod.snd).foldr (· + ·) 0 := by
  induction t with
  | leaf _ e => simp [SumTree.exactSum, SumTree.leaves]; grind
  | node l r _ ihl ihr =>
    simp only [SumTree.exactSum, SumTree.leaves, List.map_append, List.foldr_append, ihl, ihr]
    clear ihl ihr
    induction (l.leaves.map Prod.snd) with
    | nil => simp; grind
    | cons x xs ih => simp [ih]; grind

private theorem sumTree_implSum_eq (t : SumTree) :
    t.implSum = (t.leaves.map Prod.fst).foldr (· + ·) 0 := by
  induction t with
  | leaf i _ => simp [SumTree.implSum, SumTree.leaves]; grind
  | node l r _ ihl ihr =>
    simp only [SumTree.implSum, SumTree.leaves, List.map_append, List.foldr_append, ihl, ihr]
    clear ihl ihr
    induction (l.leaves.map Prod.fst) with
    | nil => simp; grind
    | cons x xs ih => simp [ih]; grind

private theorem sumTree_implAbsSum_eq (t : SumTree) :
    t.implAbsSum = (t.leaves.map (fun p => p.1.abs)).foldr (· + ·) 0 := by
  induction t with
  | leaf i _ => simp [SumTree.implAbsSum, SumTree.leaves]; grind
  | node l r _ ihl ihr =>
    simp only [SumTree.implAbsSum, SumTree.leaves, List.map_append, List.foldr_append, ihl, ihr]
    clear ihl ihr
    induction (l.leaves.map (fun p => p.1.abs)) with
    | nil => simp; grind
    | cons x xs ih => simp [ih]; grind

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
  · have htri := rat_abs_sub_le' t.val t.implSum t.exactSum
    simp only [permInvariantSum, Dy.add_toRat, Dy.mul_toRat, Dy.zero_toRat, sumDyCanonical_toRat]
    rw [sumDyCanonical_toRat] at hgamma_mul
    grind

/-! ### 2e. Frama-C Numerors bidirectional `absErr ↔ relErr` tightening (`tighten`) -/

/-- Lower bound on `|exact|` over `[e.lo, e.hi]` (positive when `0 ∉ [lo, hi]`, else `0`). -/
def minAbs (e : DyEst) : Dy :=
  if e.lo.nonnegB then e.lo
  else if e.hi.leB Dy.zero then e.hi.neg
  else Dy.zero

theorem minAbs_nonneg (e : DyEst) : (0 : Rat) ≤ e.minAbs.toRat := by
  unfold minAbs
  split
  · rename_i h; exact Dy.nonnegB_sound h
  · split
    · rename_i h
      have hle : e.hi.toRat ≤ 0 := by simpa using Dy.leB_sound h
      rw [Dy.neg_toRat]; grind
    · simp

theorem minAbs_le_abs {e : DyEst} {exact : Rat}
    (hlo : e.lo.toRat ≤ exact) (hhi : exact ≤ e.hi.toRat) :
    e.minAbs.toRat ≤ exact.abs := by
  unfold minAbs
  split
  · rename_i h
    have h0 := Rat.le_trans (Dy.nonnegB_sound h) hlo
    rw [rat_abs_of_nonneg' h0]; exact hlo
  · split
    · rename_i h
      have h0 : exact ≤ 0 := Rat.le_trans hhi (by simpa using Dy.leB_sound h)
      rw [Dy.neg_toRat, rat_abs_of_nonpos' h0]; grind
    · simp

/-- Bidirectional `absErr ↔ relErr` conversion/narrowing (Frama-C Numerors):
* When `preferRel = true` and `minAbs > 0`, folds `absErr` into `relErr` using a verified
  outward upper bound on `1 / minAbs` (`absErr → 0`, `relErr' = relErr + absErr / minAbs`),
  preserving pure relative-error propagation through subsequent multiplications.
* When `preferRel = false`, folds `relErr` into `absErr` using `maxAbs`
  (`absErr' = absErr + relErr * maxAbs`, `relErr → 0`). -/
def tighten (e : DyEst) (preferRel : Bool := true) (prec : Nat := 64) : DyEst :=
  if preferRel then
    let m := e.minAbs
    if Dy.zero.ltB m && !(e.absErr.m == 0) then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then
        { e with absErr := Dy.zero, relErr := e.relErr.add (e.absErr.mul invM) }
      else e
    else e
  else
    { e with absErr := e.totalErr, relErr := Dy.zero }

/-- **Soundness of `DyEst.tighten`** in both directions (`absErr → relErr` when `minAbs > 0`
and `relErr → absErr`). -/
theorem tighten_sound {e : DyEst} {impl exact : Rat} (preferRel : Bool) (prec : Nat)
    (he : e.Holds impl exact) :
    (e.tighten preferRel prec).Holds impl exact := by
  have htot := err_le_totalErr he
  have htotNN := totalErr_nonneg he
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  cases preferRel with
  | false =>
    simp only [tighten, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hlo, hhi, htotNN, by simp, ?_⟩
    simp only [Dy.zero_toRat]
    grind
  | true =>
    by_cases hcond : (Dy.zero.ltB e.minAbs && !(e.absErr.m == 0)) = true
    · by_cases hinv : ((Dy.invHi e.minAbs prec).nonnegB &&
          Dy.one.leB ((Dy.invHi e.minAbs prec).mul e.minAbs)) = true
      · simp only [tighten, ↓reduceIte, hcond, hinv]
        simp only [Bool.and_eq_true] at hinv
        have hInvNN := Dy.nonnegB_sound hinv.1
        have hInvMul := Dy.leB_sound hinv.2
        simp only [Dy.mul_toRat, Dy.one_toRat] at hInvMul
        have hmLe : e.minAbs.toRat ≤ exact.abs := minAbs_le_abs hlo hhi
        have h1_le : (1 : Rat) ≤ (Dy.invHi e.minAbs prec).toRat * exact.abs := by
          have hm := Rat.mul_le_mul_of_nonneg_left hmLe hInvNN
          exact Rat.le_trans hInvMul hm
        have habs_le : e.absErr.toRat ≤
            (e.absErr.toRat * (Dy.invHi e.minAbs prec).toRat) * exact.abs := by
          have h := Rat.mul_le_mul_of_nonneg_left h1_le habs
          grind
        have hRelNN : 0 ≤ (e.relErr.add (e.absErr.mul (Dy.invHi e.minAbs prec))).toRat := by
          simp only [Dy.add_toRat, Dy.mul_toRat]
          have := Rat.mul_nonneg habs hInvNN; grind
        refine ⟨hlo, hhi, by simp, hRelNN, ?_⟩
        simp only [Dy.zero_toRat, Dy.add_toRat, Dy.mul_toRat]
        grind
      · simp only [tighten, ↓reduceIte, hcond, hinv]
        exact ⟨hlo, hhi, habs, hrel, herr⟩
    · simp only [tighten, ↓reduceIte, hcond]
      exact ⟨hlo, hhi, habs, hrel, herr⟩

/-- Frama-C Numerors dual `(absCap, relCap)` bidirectional narrowing step: given valid bounds
`|impl - exact| ≤ absCap` and `|impl - exact| ≤ relCap * |exact|` on `e`, returns the narrowed
pair `(min(absCap, relCap * maxAbs), min(relCap, absCap / minAbs))`. -/
def tightenDual (e : DyEst) (absCap relCap : Dy) (prec : Nat := 64) : Dy × Dy :=
  let abs1 := (e.totalErr.min absCap).min (relCap.mul e.maxAbs)
  let m := e.minAbs
  let rel1 :=
    if Dy.zero.ltB m then
      let invM := Dy.invHi m prec
      if invM.nonnegB && Dy.one.leB (invM.mul m) then
        relCap.min (abs1.mul invM)
      else relCap
    else relCap
  (abs1, rel1)

/-- Soundness of `DyEst.tightenDual`: both narrowed absolute and relative bounds hold simultaneously. -/
theorem tightenDual_sound {e : DyEst} {absCap relCap : Dy} {prec : Nat} {impl exact : Rat}
    (he : e.Holds impl exact)
    (hA : (impl - exact).abs ≤ absCap.toRat)
    (hR : (impl - exact).abs ≤ relCap.toRat * exact.abs)
    (hRnn : 0 ≤ relCap.toRat) :
    let (a', r') := e.tightenDual absCap relCap prec
    (impl - exact).abs ≤ a'.toRat ∧ (impl - exact).abs ≤ r'.toRat * exact.abs := by
  have htot := err_le_totalErr he
  rcases he with ⟨hlo, hhi, _, _, _⟩
  have hmax := abs_le_maxAbs hlo hhi
  have hRmax : (impl - exact).abs ≤ (relCap.mul e.maxAbs).toRat := by
    rw [Dy.mul_toRat]
    exact Rat.le_trans hR (Rat.mul_le_mul_of_nonneg_left hmax hRnn)
  let abs1 := (e.totalErr.min absCap).min (relCap.mul e.maxAbs)
  have habs0 : (impl - exact).abs ≤ (e.totalErr.min absCap).toRat := by
    unfold Dy.min
    split
    · exact htot
    · exact hA
  have habs1 : (impl - exact).abs ≤ abs1.toRat := by
    change (impl - exact).abs ≤
      (if (e.totalErr.min absCap).leB (relCap.mul e.maxAbs) then
        e.totalErr.min absCap else relCap.mul e.maxAbs).toRat
    split
    · exact habs0
    · exact hRmax
  have habs1_nn : 0 ≤ abs1.toRat := Rat.le_trans Rat.abs_nonneg habs1
  unfold tightenDual
  refine ⟨habs1, ?_⟩
  by_cases hmPos : Dy.zero.ltB e.minAbs = true
  · by_cases hinv : ((Dy.invHi e.minAbs prec).nonnegB &&
        Dy.one.leB ((Dy.invHi e.minAbs prec).mul e.minAbs)) = true
    · simp only [hmPos, ↓reduceIte, hinv]
      simp only [Bool.and_eq_true] at hinv
      have hInvNN := Dy.nonnegB_sound hinv.1
      have hInvMul := Dy.leB_sound hinv.2
      simp only [Dy.mul_toRat, Dy.one_toRat] at hInvMul
      have hmLe : e.minAbs.toRat ≤ exact.abs := minAbs_le_abs hlo hhi
      have h1_le : (1 : Rat) ≤ (Dy.invHi e.minAbs prec).toRat * exact.abs :=
        Rat.le_trans hInvMul (Rat.mul_le_mul_of_nonneg_left hmLe hInvNN)
      have habs_to_rel : (impl - exact).abs ≤ (abs1.mul (Dy.invHi e.minAbs prec)).toRat * exact.abs := by
        rw [Dy.mul_toRat]
        have h := Rat.mul_le_mul_of_nonneg_left h1_le habs1_nn
        grind
      change (impl - exact).abs ≤
        (if relCap.leB (abs1.mul (Dy.invHi e.minAbs prec)) then relCap
         else abs1.mul (Dy.invHi e.minAbs prec)).toRat * exact.abs
      split
      · exact hR
      · exact habs_to_rel
    · simp only [hmPos, ↓reduceIte, hinv]
      exact hR
  · simp only [hmPos, ↓reduceIte]
    exact hR

/-! ### 2f. Directed rounding combinator (`roundDir`) -/

/-- Rounding combinator supporting IEEE-754 directed rounding modes (`rne`, `rtz`, `rtp`, `rtn`). -/
def roundDir (e : DyEst) (mode : RoundDir) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.dirUnitRoundoff mode fk) (Dy.dirRoundEta mode fk ftz)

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

/-- Check that a suffix `splits` covers `[prevHi, hi]` continuously (`a_{i+1} ≤ prevHi`,
`a_i ≤ b_i`, `pred a_i b_i = true`, and final `b_last ≥ hi`). -/
def checkDichotomyChain (prevHi hi : Dy) (pred : Dy → Dy → Bool) : List (Dy × Dy) → Bool
  | [] => hi.leB prevHi
  | (a, b) :: rest =>
    a.leB prevHi && a.leB b && pred a b && checkDichotomyChain b hi pred rest

/-- Gappa-style certified interval dichotomy cover checker:
verifies that `splits` is non-empty, starts at `≤ lo`, ends at `≥ hi`, consecutive intervals
overlap or touch (`a_{i+1} ≤ b_i`), every sub-box is non-empty (`a_i ≤ b_i`), and every sub-box
satisfies `pred a_i b_i = true`. -/
def checkDichotomyB (lo hi : Dy) (splits : List (Dy × Dy)) (pred : Dy → Dy → Bool) : Bool :=
  match splits with
  | [] => false
  | (a, b) :: rest =>
    a.leB lo && a.leB b && pred a b && checkDichotomyChain b hi pred rest

private theorem checkDichotomyChain_sound {prevHi hi : Dy} {pred : Dy → Dy → Bool}
    {rest : List (Dy × Dy)} {x : Rat}
    (hchk : checkDichotomyChain prevHi hi pred rest = true)
    (hgt : prevHi.toRat < x) (hhi : x ≤ hi.toRat) :
    ∃ p ∈ rest, p.1.toRat ≤ x ∧ x ≤ p.2.toRat ∧ pred p.1 p.2 = true := by
  induction rest generalizing prevHi with
  | nil =>
    simp only [checkDichotomyChain] at hchk
    have hle := Dy.leB_sound hchk
    exfalso; grind
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [checkDichotomyChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hap, _⟩, hpred⟩, htl⟩
    have ha_le : a.toRat ≤ prevHi.toRat := Dy.leB_sound hap
    by_cases hxb : x ≤ b.toRat
    · exact ⟨(a, b), List.mem_cons_self .., by grind, hxb, hpred⟩
    · have hbx : b.toRat < x := by grind
      obtain ⟨q, hqmem, hqlo, hqhi, hqpred⟩ := ih htl hbx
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
    rcases p with ⟨a, b⟩
    simp only [checkDichotomyB, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨halo, _⟩, hpred⟩, hchain⟩
    have ha_le : a.toRat ≤ lo.toRat := Dy.leB_sound halo
    by_cases hxb : x ≤ b.toRat
    · exact ⟨(a, b), List.mem_cons_self .., by grind, hxb, hpred⟩
    · have hbx : b.toRat < x := by grind
      obtain ⟨q, hqmem, hqlo, hqhi, hqpred⟩ := checkDichotomyChain_sound hchain hbx hhi
      exact ⟨q, List.mem_cons_of_mem _ hqmem, hqlo, hqhi, hqpred⟩

/-- Corollary: if `checkDichotomyB` certifies that a `DyEst` transfer function `build a b`
passes `withinTolB atol rtol` on every sub-box of `[lo, hi]`, then for every `x ∈ [lo, hi]` and
any sound evaluation `(impl, exact)` of `build a b` on the covering sub-box, the global tolerance
`|impl - exact| ≤ atol + rtol * |exact|` holds. -/
theorem checkDichotomyB_withinTol_sound {lo hi atol rtol : Dy} {splits : List (Dy × Dy)}
    (build : Dy → Dy → DyEst) {x : Rat}
    (hchk : checkDichotomyB lo hi splits (fun a b => (build a b).withinTolB atol rtol) = true)
    (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    ∃ p ∈ splits,
      p.1.toRat ≤ x ∧ x ≤ p.2.toRat ∧
      ∀ impl exact : Rat, (build p.1 p.2).Holds impl exact →
        (impl - exact).abs ≤ atol.toRat + rtol.toRat * exact.abs := by
  obtain ⟨p, hp, hplo, hphi, htol⟩ := checkDichotomyB_sound hchk hlo hhi
  exact ⟨p, hp, hplo, hphi, fun _ _ he => DyEst.withinTolB_sound he htol⟩

end AIRLean.Prove
