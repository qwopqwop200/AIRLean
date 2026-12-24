import AIRLean.IR.Syntax

/-!
# GCD-free dyadic round-off envelopes (`Prove/Roundoff.lean`, T1-2)

Fast kernel-reducible dyadic rational arithmetic (`Dy := m * 2^e`, zero `Rat` GCD normalization,
zero division) and inductive affine round-off envelopes (`DyEst`) for verifying bounded numerical
error (`|impl - exact| ≤ atol + rtol * |exact|`) across IEEE-754 (`half`, `bfloat`, `float`,
`double`) and Apple Silicon flush-to-zero (`ftz`) operations.

**CRITICAL TIER SEPARATION**: `BoundedEquivTier.boundedError atol rtol` is strictly separated at
the type level from both `BoundedEquivTier.bitExact` (exact IEEE-754 / `BitVec` equivalence) and
`BoundedEquivTier.idealReal` (unrounded algebraic equivalence over `Q`/`R`).

## Main results
* `Dy.add_toRat`, `Dy.sub_toRat`, `Dy.mul_toRat`, `Dy.leB_sound`, `Dy.shiftRightRoundUp_sound`
* `DyEst.add_sound`, `DyEst.sub_sound`, `DyEst.mul_sound`, `DyEst.fma_sound`, `DyEst.round_sound`
* `DyEst.withinTolB_sound`
* `boundedError_ne_bitExact`, `boundedError_ne_idealReal`
-/

namespace AIRLean.Prove
open AIRLean.IR

/-! ## Rational helper lemmas (pure Lean 4, zero Mathlib) -/

private theorem two_rat_ne_zero : (2 : Rat) ≠ 0 := by decide

private theorem two_zpow_pos (k : Int) : (0 : Rat) < (2 : Rat) ^ k := by
  cases k with
  | ofNat n =>
    change (0 : Rat) < (2 : Rat) ^ n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [Rat.pow_succ]
      have h2 : (0 : Rat) < 2 := by decide
      exact Rat.mul_pos ih h2
  | negSucc n =>
    change (0 : Rat) < ((2 : Rat) ^ (n + 1))⁻¹
    have hpow : (0 : Rat) < (2 : Rat) ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ m ih =>
        rw [Rat.pow_succ]
        have h2 : (0 : Rat) < 2 := by decide
        exact Rat.mul_pos ih h2
    exact Rat.inv_pos.mpr hpow

private theorem two_zpow_nonneg (k : Int) : (0 : Rat) ≤ (2 : Rat) ^ k :=
  Rat.le_of_lt (two_zpow_pos k)

private theorem two_nat_pow_cast {k : Int} (hk : 0 ≤ k) :
    (((2 : Nat) ^ k.toNat : Int) : Rat) = (2 : Rat) ^ k := by
  have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  rw [← hk_eq]
  change ((((2 : Nat) ^ k.toNat : Nat) : Int) : Rat) = (2 : Rat) ^ (k.toNat : Int)
  have hcast : ((((2 : Nat) ^ k.toNat : Nat) : Int) : Rat) = (((2 : Nat) ^ k.toNat : Nat) : Rat) :=
    rfl
  rw [hcast, Rat.natCast_pow]
  rfl

private theorem rat_abs_eq_ite (x : Rat) : x.abs = if 0 ≤ x then x else -x := rfl

private theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs
  by_cases h : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; decide
    · have hneg : ¬ (0 ≤ -x) := by grind
      simp [h, hneg]
  · have hneg : 0 ≤ -x := by grind
    simp [h, hneg]

private theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs
  split <;> grind

private theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx1 := rat_le_abs x
  have hx2 := rat_neg_le_abs x
  have hy1 := rat_le_abs y
  have hy2 := rat_neg_le_abs y
  grind

private theorem rat_abs_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]
  exact rat_abs_add_le (x - y) (y - z)

private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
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

private theorem rat_abs_of_nonneg {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  simp [Rat.abs, h]

private theorem rat_intCast_natAbs (m : Int) : ((m.natAbs : Int) : Rat) = (m : Rat).abs := by
  unfold Rat.abs
  by_cases hm : 0 ≤ m
  · have hcast : (0 : Rat) ≤ (m : Rat) := by
      simpa using (Rat.intCast_le_intCast (a := 0) (b := m)).mpr hm
    simp only [hcast, ↓reduceIte]
    have habs : (m.natAbs : Int) = m := Int.natAbs_of_nonneg hm
    rw [habs]
  · have hm_lt : m < 0 := by omega
    have hcast : ¬ ((0 : Rat) ≤ (m : Rat)) := by
      intro hc
      have := (Rat.intCast_le_intCast (a := 0) (b := m)).mp (by simpa using hc)
      omega
    simp only [hcast, ↓reduceIte]
    have habs : (m.natAbs : Int) = -m := by omega
    rw [habs, Rat.intCast_neg]

/-! ## GCD-free dyadic rationals (`Dy`) -/

/-- Exact GCD-free dyadic rational representing `m * 2^e`. -/
structure Dy where
  m : Int
  e : Int
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Dy

/-- Exact rational denotation `m * 2^e`. -/
def toRat (d : Dy) : Rat := (d.m : Rat) * (2 : Rat) ^ d.e

/-- Constant zero (`0 * 2^0`). -/
def zero : Dy := ⟨0, 0⟩

/-- Constant one (`1 * 2^0`). -/
def one : Dy := ⟨1, 0⟩

/-- Exact power of two (`1 * 2^k`). -/
def pow2 (k : Int) : Dy := ⟨1, k⟩

/-- Integer as a dyadic (`n * 2^0`). -/
def ofInt (n : Int) : Dy := ⟨n, 0⟩

/-- Exact negation (`(-m) * 2^e`). -/
def neg (d : Dy) : Dy := ⟨-d.m, d.e⟩

/-- Exact absolute value (`|m| * 2^e`). -/
def abs (d : Dy) : Dy := ⟨(d.m.natAbs : Int), d.e⟩

/-- Exact multiplication (`(m₁ * m₂) * 2^(e₁ + e₂)`), O(1), zero GCD. -/
def mul (a b : Dy) : Dy :=
  if a.m == 0 || b.m == 0 then zero else ⟨a.m * b.m, a.e + b.e⟩

/-- Exact addition, aligning exponents to `min a.e b.e`, zero GCD. -/
def add (a b : Dy) : Dy :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then
    ⟨a.m + b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int), a.e⟩
  else
    ⟨a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) + b.m, b.e⟩

/-- Exact subtraction (`a + (-b)`). -/
def sub (a b : Dy) : Dy := a.add b.neg

/-- Exact `≤` comparison, zero GCD. -/
def leB (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 ≤ b.m)
  else if b.m == 0 then decide (a.m ≤ 0)
  else if a.e ≤ b.e then
    decide (a.m ≤ b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) ≤ b.m)

/-- Exact `<` comparison (`¬ (b ≤ a)`), zero GCD. -/
def ltB (a b : Dy) : Bool := !(b.leB a)

/-- Non-negativity check (`0 ≤ m`). -/
def nonnegB (a : Dy) : Bool := decide (0 ≤ a.m)

/-- Maximum of two dyadics. -/
def max (a b : Dy) : Dy := if a.leB b then b else a

/-- Minimum of two dyadics. -/
def min (a b : Dy) : Dy := if a.leB b then a else b

/-- Sound upward right-shift by `k` bits (`⌈m / 2^k⌉ * 2^(e + k) ≥ m * 2^e`), keeping mantissas
compact over long error chains without GCD normalization. -/
def shiftRightRoundUp (d : Dy) (k : Nat) : Dy :=
  if k == 0 || d.m == 0 then d
  else
    let s : Int := ((2 : Nat) ^ k : Int)
    let q := d.m.ediv s
    let r := d.m.emod s
    ⟨if r == 0 then q else q + 1, d.e + (k : Int)⟩

/-! ### IEEE-754 and Apple Silicon FTZ rounding parameters -/

/-- Round-to-nearest unit roundoff `u = 2^(-p)` for IEEE-754 format `fk`. -/
def unitRoundoff : FKind → Dy
  | .half => pow2 (-11)
  | .bfloat => pow2 (-8)
  | .float => pow2 (-24)
  | .double => pow2 (-53)

/-- Half the smallest subnormal `η = 2^(emin - p)` for IEEE-754 format `fk`. -/
def subnormalEta : FKind → Dy
  | .half => pow2 (-25)
  | .bfloat => pow2 (-134)
  | .float => pow2 (-150)
  | .double => pow2 (-1075)

/-- Flush-to-zero threshold `τ = 2^emin` (smallest positive normal) for Apple Silicon FTZ mode. -/
def ftzTau : FKind → Dy
  | .half => pow2 (-14)
  | .bfloat => pow2 (-126)
  | .float => pow2 (-126)
  | .double => pow2 (-1022)

/-- Combined additive underflow/FTZ margin (`τ` under FTZ, `η` under IEEE subnormals) for pure
IEEE-754 formats. For Apple Silicon hardware semantics (where `.bfloat` always flushes via fp32 and
`.half` never flushes), see `Dy.appleRoundEta`. -/
def roundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  if ftz then ftzTau fk else subnormalEta fk

/-- Apple Silicon GPU additive underflow/FTZ margin matching `Sem/Float.lean`:
* `.bfloat` ALWAYS flushes subnormals to zero via fp32 (`roundBf`, `Sem/Float.lean:130-132,373-376`),
  regardless of the `ftz` flag, so it always returns `ftzTau .bfloat` (`2^-126`).
* `.half` NEVER flushes subnormals (`Sem/Float.lean:368`), so it always returns `subnormalEta .half` (`2^-25`).
* `.float` and `.double` follow the `ftz` flag (`ftzTau` if `ftz`, `subnormalEta` otherwise). -/
def appleRoundEta (fk : FKind) (ftz : Bool := false) : Dy :=
  match fk with
  | .bfloat => ftzTau .bfloat
  | .half => subnormalEta .half
  | .float => roundEta .float ftz
  | .double => roundEta .double ftz

/-- Maximum finite representable magnitude `(2^p - 1) * 2^(emax - (p - 1))` for IEEE-754 format `fk`. -/
def maxFinite : FKind → Dy
  | .half => ⟨2047, 5⟩
  | .bfloat => ⟨255, 120⟩
  | .float => ⟨16777215, 104⟩
  | .double => ⟨9007199254740991, 971⟩

/-- Exact IEEE-754 round-to-nearest-even (RNE) overflow threshold `2^(emax + 1) - 2^(emax - p)`:
any real magnitude strictly below `rneOverflow fk` rounds to a finite value in format `fk`,
whereas `≥ rneOverflow fk` overflows to `±∞`.
* `.half`: `65520 = 4095 * 2^4`
* `.bfloat`: `2^128 - 2^119 = 511 * 2^119`
* `.float`: `2^128 - 2^103 = 33554431 * 2^103`
* `.double`: `2^1024 - 2^970 = 18014398509481983 * 2^970` -/
def rneOverflow : FKind → Dy
  | .half => ⟨4095, 4⟩
  | .bfloat => ⟨511, 119⟩
  | .float => ⟨33554431, 103⟩
  | .double => ⟨18014398509481983, 970⟩

/-- Maximum unbiased exponent `emax` of IEEE-754 format `fk`. -/
def emaxBits : FKind → Nat
  | .half => 15
  | .bfloat => 127
  | .float => 127
  | .double => 1023

/-- True when converting an integer whose unsigned magnitude takes `magnitudeBits` bits
(i.e. values up to `2^magnitudeBits - 1`) to format `fk` can overflow to `±∞`
(`magnitudeBits > emax`, e.g., `u16` → `half` where `65535 ≥ 65520`). -/
def intToFloatCanOverflow (magnitudeBits : Nat) (fk : FKind) : Bool :=
  decide (magnitudeBits > emaxBits fk)

/-! ### Exact denotation and soundness proofs for `Dy` -/

@[simp] theorem zero_toRat : zero.toRat = 0 := by
  simp [toRat, zero]

@[simp] theorem one_toRat : one.toRat = 1 := by
  simp [toRat, one]

@[simp] theorem pow2_toRat (k : Int) : (pow2 k).toRat = (2 : Rat) ^ k := by
  simp [toRat, pow2]

@[simp] theorem ofInt_toRat (n : Int) : (ofInt n).toRat = (n : Rat) := by
  simp [toRat, ofInt]

@[simp] theorem neg_toRat (d : Dy) : d.neg.toRat = -d.toRat := by
  simp only [toRat, neg, Rat.intCast_neg]
  grind

theorem abs_toRat (d : Dy) : d.abs.toRat = d.toRat.abs := by
  simp only [toRat, abs]
  rw [rat_abs_mul, rat_abs_of_nonneg (two_zpow_nonneg d.e), rat_intCast_natAbs]

theorem nonnegB_sound {a : Dy} (h : a.nonnegB = true) : (0 : Rat) ≤ a.toRat := by
  simp only [nonnegB, decide_eq_true_eq] at h
  have hm : (0 : Rat) ≤ (a.m : Rat) := by
    simpa using (Rat.intCast_le_intCast (a := 0) (b := a.m)).mpr h
  exact Rat.mul_nonneg hm (two_zpow_nonneg a.e)

theorem unitRoundoff_nonneg (fk : FKind) : (0 : Rat) ≤ (unitRoundoff fk).toRat := by
  cases fk <;> (unfold unitRoundoff; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem subnormalEta_nonneg (fk : FKind) : (0 : Rat) ≤ (subnormalEta fk).toRat := by
  cases fk <;> (unfold subnormalEta; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem ftzTau_nonneg (fk : FKind) : (0 : Rat) ≤ (ftzTau fk).toRat := by
  cases fk <;> (unfold ftzTau; rw [pow2_toRat]; exact two_zpow_nonneg _)

theorem roundEta_nonneg (fk : FKind) (ftz : Bool) : (0 : Rat) ≤ (roundEta fk ftz).toRat := by
  unfold roundEta
  split
  · exact ftzTau_nonneg fk
  · exact subnormalEta_nonneg fk

theorem appleRoundEta_bfloat_eq_ftzTau (ftz : Bool) :
    appleRoundEta .bfloat ftz = ftzTau .bfloat := rfl

theorem appleRoundEta_half_eq_subnormalEta (ftz : Bool) :
    appleRoundEta .half ftz = subnormalEta .half := rfl

theorem appleRoundEta_nonneg (fk : FKind) (ftz : Bool) :
    (0 : Rat) ≤ (appleRoundEta fk ftz).toRat := by
  cases fk
  · exact subnormalEta_nonneg .half
  · exact ftzTau_nonneg .bfloat
  · exact roundEta_nonneg .float ftz
  · exact roundEta_nonneg .double ftz

theorem rneOverflow_half_val : (rneOverflow .half).toRat = 65520 := by
  simp only [rneOverflow, toRat]
  have h1 : ((2 : Rat) ^ (4 : Int)) = 16 := by
    change (2 : Rat) ^ (4 : Nat) = 16
    grind
  rw [h1]
  grind

/-- Exactness of GCD-free dyadic multiplication. -/
theorem mul_toRat (a b : Dy) : (a.mul b).toRat = a.toRat * b.toRat := by
  unfold mul
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ha | hb
    · simp [toRat, zero, ha]
    · simp [toRat, zero, hb]
  · simp only [toRat, Rat.intCast_mul, Rat.zpow_add two_rat_ne_zero]
    grind

/-- Exactness of GCD-free dyadic addition. -/
theorem add_toRat (a b : Dy) : (a.add b).toRat = a.toRat + b.toRat := by
  unfold add
  split
  · rename_i ha
    have ha0 : a.m = 0 := beq_iff_eq.mp ha
    simp only [toRat, ha0, Rat.intCast_zero, Rat.zero_mul]
    grind
  · split
    · rename_i hb
      have hb0 : b.m = 0 := beq_iff_eq.mp hb
      simp only [toRat, hb0, Rat.intCast_zero, Rat.zero_mul]
      grind
    · split
      · rename_i hab
        have hnn : 0 ≤ b.e - a.e := by omega
        simp only [toRat, Rat.intCast_add, Rat.intCast_mul, two_nat_pow_cast hnn]
        have hpow : (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e = (2 : Rat) ^ b.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]
          congr 1; omega
        calc ((a.m : Rat) + (b.m : Rat) * (2 : Rat) ^ (b.e - a.e)) * (2 : Rat) ^ a.e
            = (a.m : Rat) * (2 : Rat) ^ a.e +
              (b.m : Rat) * ((2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e) := by grind
          _ = (a.m : Rat) * (2 : Rat) ^ a.e + (b.m : Rat) * (2 : Rat) ^ b.e := by rw [hpow]
      · rename_i hnot
        have hnn : 0 ≤ a.e - b.e := by omega
        simp only [toRat, Rat.intCast_add, Rat.intCast_mul, two_nat_pow_cast hnn]
        have hpow : (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e = (2 : Rat) ^ a.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]
          congr 1; omega
        calc ((a.m : Rat) * (2 : Rat) ^ (a.e - b.e) + (b.m : Rat)) * (2 : Rat) ^ b.e
            = (a.m : Rat) * ((2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e) +
              (b.m : Rat) * (2 : Rat) ^ b.e := by grind
          _ = (a.m : Rat) * (2 : Rat) ^ a.e + (b.m : Rat) * (2 : Rat) ^ b.e := by rw [hpow]

/-- Exactness of GCD-free dyadic subtraction. -/
theorem sub_toRat (a b : Dy) : (a.sub b).toRat = a.toRat - b.toRat := by
  simp only [sub, add_toRat, neg_toRat]
  grind

/-- Soundness of GCD-free dyadic `≤` comparison. -/
theorem leB_sound {a b : Dy} (h : a.leB b = true) : a.toRat ≤ b.toRat := by
  unfold leB at h
  split at h
  · rename_i ha
    have ha0 : a.m = 0 := beq_iff_eq.mp ha
    simp only [decide_eq_true_eq] at h
    have hb0 : (0 : Rat) ≤ (b.m : Rat) := by
      simpa using (Rat.intCast_le_intCast (a := 0) (b := b.m)).mpr h
    simp only [toRat, ha0, Rat.intCast_zero, Rat.zero_mul]
    exact Rat.mul_nonneg hb0 (two_zpow_nonneg b.e)
  · split at h
    · rename_i hb
      have hb0 : b.m = 0 := beq_iff_eq.mp hb
      simp only [decide_eq_true_eq] at h
      have ha0 : (a.m : Rat) ≤ (0 : Rat) := by
        simpa using (Rat.intCast_le_intCast (a := a.m) (b := 0)).mpr h
      simp only [toRat, hb0, Rat.intCast_zero, Rat.zero_mul]
      have hmul := Rat.mul_le_mul_of_nonneg_right ha0 (two_zpow_nonneg a.e)
      simpa using hmul
    · split at h
      · rename_i hab
        simp only [decide_eq_true_eq] at h
        have hnn : 0 ≤ b.e - a.e := by omega
        have hR : (a.m : Rat) ≤ (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) := by
          have hc := (Rat.intCast_le_intCast).mpr h
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := Rat.mul_le_mul_of_nonneg_right hR (two_zpow_nonneg a.e)
        have hpow : (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e = (2 : Rat) ^ b.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (a.m : Rat) * (2 : Rat) ^ a.e
            ≤ (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e := hmul
          _ = (b.m : Rat) * ((2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e) := by grind
          _ = (b.m : Rat) * (2 : Rat) ^ b.e := by rw [hpow]
      · rename_i hnot
        simp only [decide_eq_true_eq] at h
        have hnn : 0 ≤ a.e - b.e := by omega
        have hR : (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) ≤ (b.m : Rat) := by
          have hc := (Rat.intCast_le_intCast).mpr h
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := Rat.mul_le_mul_of_nonneg_right hR (two_zpow_nonneg b.e)
        have hpow : (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e = (2 : Rat) ^ a.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (a.m : Rat) * (2 : Rat) ^ a.e
            = (a.m : Rat) * ((2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e) := by rw [hpow]
          _ = (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e := by grind
          _ ≤ (b.m : Rat) * (2 : Rat) ^ b.e := hmul

/-- Soundness of the negative branch of `leB`: `a.leB b = false → b.toRat ≤ a.toRat`. -/
theorem leB_false_sound {a b : Dy} (h : a.leB b = false) : b.toRat ≤ a.toRat := by
  unfold leB at h
  split at h
  · rename_i ha
    have ha0 : a.m = 0 := beq_iff_eq.mp ha
    simp only [decide_eq_false_iff_not] at h
    have hb0 : (b.m : Rat) ≤ (0 : Rat) := by
      have : b.m ≤ 0 := by omega
      simpa using (Rat.intCast_le_intCast (a := b.m) (b := 0)).mpr this
    simp only [toRat, ha0, Rat.intCast_zero, Rat.zero_mul]
    have hmul := Rat.mul_le_mul_of_nonneg_right hb0 (two_zpow_nonneg b.e)
    simpa using hmul
  · split at h
    · rename_i hb
      have hb0 : b.m = 0 := beq_iff_eq.mp hb
      simp only [decide_eq_false_iff_not] at h
      have ha0 : (0 : Rat) ≤ (a.m : Rat) := by
        have : 0 ≤ a.m := by omega
        simpa using (Rat.intCast_le_intCast (a := 0) (b := a.m)).mpr this
      simp only [toRat, hb0, Rat.intCast_zero, Rat.zero_mul]
      exact Rat.mul_nonneg ha0 (two_zpow_nonneg a.e)
    · split at h
      · rename_i hab
        simp only [decide_eq_false_iff_not] at h
        have hle : b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int) ≤ a.m := by omega
        have hnn : 0 ≤ b.e - a.e := by omega
        have hR : (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) ≤ (a.m : Rat) := by
          have hc := (Rat.intCast_le_intCast).mpr hle
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := Rat.mul_le_mul_of_nonneg_right hR (two_zpow_nonneg a.e)
        have hpow : (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e = (2 : Rat) ^ b.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (b.m : Rat) * (2 : Rat) ^ b.e
            = (b.m : Rat) * ((2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e) := by rw [hpow]
          _ = (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e := by grind
          _ ≤ (a.m : Rat) * (2 : Rat) ^ a.e := hmul
      · rename_i hnot
        simp only [decide_eq_false_iff_not] at h
        have hle : b.m ≤ a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) := by omega
        have hnn : 0 ≤ a.e - b.e := by omega
        have hR : (b.m : Rat) ≤ (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) := by
          have hc := (Rat.intCast_le_intCast).mpr hle
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := Rat.mul_le_mul_of_nonneg_right hR (two_zpow_nonneg b.e)
        have hpow : (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e = (2 : Rat) ^ a.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (b.m : Rat) * (2 : Rat) ^ b.e
            ≤ (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e := hmul
          _ = (a.m : Rat) * ((2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e) := by grind
          _ = (a.m : Rat) * (2 : Rat) ^ a.e := by rw [hpow]

private theorem rat_mul_lt_mul_of_pos_right {x y z : Rat} (hxy : x < y) (hz : 0 < z) :
    x * z < y * z := by
  have hdiff : 0 < y - x := by grind
  have hpos : 0 < (y - x) * z := Rat.mul_pos hdiff hz
  grind

/-- Soundness of GCD-free dyadic strict `<` comparison: `a.ltB b = true → a.toRat < b.toRat`. -/
theorem ltB_sound {a b : Dy} (h : a.ltB b = true) : a.toRat < b.toRat := by
  unfold ltB at h
  have hf : b.leB a = false := by
    cases hb : b.leB a <;> simp [hb] at h ⊢
  unfold leB at hf
  split at hf
  · rename_i hb
    have hb0 : b.m = 0 := beq_iff_eq.mp hb
    simp only [decide_eq_false_iff_not] at hf
    have ha_lt : a.m < 0 := by omega
    have haR : (a.m : Rat) < 0 := by
      have hc := (Rat.intCast_lt_intCast (a := a.m) (b := 0)).mpr ha_lt
      simpa using hc
    simp only [toRat, hb0, Rat.intCast_zero, Rat.zero_mul]
    have hmul := rat_mul_lt_mul_of_pos_right haR (two_zpow_pos a.e)
    simpa using hmul
  · split at hf
    · rename_i ha
      have ha0 : a.m = 0 := beq_iff_eq.mp ha
      simp only [decide_eq_false_iff_not] at hf
      have hb_gt : 0 < b.m := by omega
      have hbR : (0 : Rat) < (b.m : Rat) := by
        have hc := (Rat.intCast_lt_intCast (a := 0) (b := b.m)).mpr hb_gt
        simpa using hc
      simp only [toRat, ha0, Rat.intCast_zero, Rat.zero_mul]
      exact Rat.mul_pos hbR (two_zpow_pos b.e)
    · split at hf
      · rename_i hba
        simp only [decide_eq_false_iff_not] at hf
        have hlt : a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) < b.m := by omega
        have hnn : 0 ≤ a.e - b.e := by omega
        have hR : (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) < (b.m : Rat) := by
          have hc := (Rat.intCast_lt_intCast).mpr hlt
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := rat_mul_lt_mul_of_pos_right hR (two_zpow_pos b.e)
        have hpow : (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e = (2 : Rat) ^ a.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (a.m : Rat) * (2 : Rat) ^ a.e
            = (a.m : Rat) * ((2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e) := by rw [hpow]
          _ = (a.m : Rat) * (2 : Rat) ^ (a.e - b.e) * (2 : Rat) ^ b.e := by grind
          _ < (b.m : Rat) * (2 : Rat) ^ b.e := hmul
      · rename_i hnot
        simp only [decide_eq_false_iff_not] at hf
        have hlt : a.m < b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int) := by omega
        have hnn : 0 ≤ b.e - a.e := by omega
        have hR : (a.m : Rat) < (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) := by
          have hc := (Rat.intCast_lt_intCast).mpr hlt
          rw [Rat.intCast_mul, two_nat_pow_cast hnn] at hc
          exact hc
        have hmul := rat_mul_lt_mul_of_pos_right hR (two_zpow_pos a.e)
        have hpow : (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e = (2 : Rat) ^ b.e := by
          rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
        simp only [toRat]
        calc (a.m : Rat) * (2 : Rat) ^ a.e
            < (b.m : Rat) * (2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e := hmul
          _ = (b.m : Rat) * ((2 : Rat) ^ (b.e - a.e) * (2 : Rat) ^ a.e) := by grind
          _ = (b.m : Rat) * (2 : Rat) ^ b.e := by rw [hpow]

theorem maxFinite_lt_rneOverflow (fk : FKind) :
    (maxFinite fk).toRat < (rneOverflow fk).toRat := by
  apply ltB_sound
  cases fk <;> decide

theorem pow2_emax_lt_rneOverflow (fk : FKind) :
    (pow2 (emaxBits fk : Int)).toRat < (rneOverflow fk).toRat := by
  apply ltB_sound
  cases fk <;> decide

/-- Soundness of `intToFloatCanOverflow`: when `intToFloatCanOverflow bits fk = false`, every
unsigned integer `n < 2^bits` is strictly below `rneOverflow fk` and therefore cannot overflow
to `±∞` under IEEE-754 RNE. -/
theorem intToFloatCanOverflow_false_no_overflow {bits : Nat} {fk : FKind} {n : Nat}
    (hno : intToFloatCanOverflow bits fk = false) (hn : n < 2 ^ bits) :
    (n : Rat) < (rneOverflow fk).toRat := by
  unfold intToFloatCanOverflow at hno
  simp only [decide_eq_false_iff_not, Nat.not_lt] at hno
  have hpow_le : 2 ^ bits ≤ 2 ^ emaxBits fk := Nat.pow_le_pow_right (by omega) hno
  have hn_lt : n < 2 ^ emaxBits fk := Nat.lt_of_lt_of_le hn hpow_le
  have hrat_lt : (n : Rat) < ((2 ^ emaxBits fk : Nat) : Rat) := by
    have h1 : (n : Int) < ((2 ^ emaxBits fk : Nat) : Int) := by omega
    have h2 := (Rat.intCast_lt_intCast).mpr h1
    simpa only [Rat.intCast_natCast] using h2
  have hpow_eq : ((2 ^ emaxBits fk : Nat) : Rat) = (pow2 (emaxBits fk : Int)).toRat := by
    rw [pow2_toRat, Rat.natCast_pow]
    rfl
  rw [hpow_eq] at hrat_lt
  have hlt2 := pow2_emax_lt_rneOverflow fk
  grind

theorem max_ge_left (a b : Dy) : a.toRat ≤ (a.max b).toRat := by
  unfold max
  cases h : a.leB b
  · simp
  · simp [leB_sound h]

theorem max_ge_right (a b : Dy) : b.toRat ≤ (a.max b).toRat := by
  unfold max
  cases h : a.leB b
  · simp [leB_false_sound h]
  · simp

theorem min_le_left (a b : Dy) : (a.min b).toRat ≤ a.toRat := by
  unfold min
  cases h : a.leB b
  · simp [leB_false_sound h]
  · simp

theorem min_le_right (a b : Dy) : (a.min b).toRat ≤ b.toRat := by
  unfold min
  cases h : a.leB b
  · simp
  · simp [leB_sound h]

/-- Soundness of upward right-shift: `d.toRat ≤ (d.shiftRightRoundUp k).toRat`. -/
theorem shiftRightRoundUp_sound (d : Dy) (k : Nat) :
    d.toRat ≤ (d.shiftRightRoundUp k).toRat := by
  unfold shiftRightRoundUp
  split
  · exact Rat.le_refl
  · dsimp only
    let s : Int := ((2 : Nat) ^ k : Int)
    have hs_pos : 0 < s := by
      have : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
      omega
    have hdiv : s * d.m.ediv s + d.m.emod s = d.m := Int.mul_ediv_add_emod d.m s
    have hrem_nn : 0 ≤ d.m.emod s := Int.emod_nonneg d.m (by omega)
    have hrem_lt : d.m.emod s < s := Int.emod_lt_of_pos d.m hs_pos
    have hceil : d.m ≤ (if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1) * s := by
      split
      · rename_i hr0
        have hr : d.m.emod s = 0 := beq_iff_eq.mp hr0
        have : d.m = d.m.ediv s * s := by
          have := hdiv
          rw [hr, Int.add_zero, Int.mul_comm] at this
          exact this.symm
        omega
      · have h1 : (d.m.ediv s + 1) * s = s * d.m.ediv s + s := by grind
        omega
    have hR : (d.m : Rat) ≤
        ((if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1 : Int) : Rat) *
          (s : Rat) := by
      have hc := (Rat.intCast_le_intCast).mpr hceil
      rw [Rat.intCast_mul] at hc
      exact hc
    have hs_rat : (s : Rat) = (2 : Rat) ^ (k : Int) := by
      have hnn : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      have htn : (k : Int).toNat = k := Int.toNat_natCast k
      have := two_nat_pow_cast hnn
      simpa [s, htn] using this
    rw [hs_rat] at hR
    have hmul := Rat.mul_le_mul_of_nonneg_right hR (two_zpow_nonneg d.e)
    have hpow : (2 : Rat) ^ (k : Int) * (2 : Rat) ^ d.e = (2 : Rat) ^ (d.e + (k : Int)) := by
      rw [← Rat.zpow_add two_rat_ne_zero]; congr 1; omega
    simp only [toRat]
    calc (d.m : Rat) * (2 : Rat) ^ d.e
        ≤ ((if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1 : Int) : Rat) *
            (2 : Rat) ^ (k : Int) * (2 : Rat) ^ d.e := hmul
      _ = ((if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1 : Int) : Rat) *
            ((2 : Rat) ^ (k : Int) * (2 : Rat) ^ d.e) := by grind
      _ = ((if (d.m.emod s == 0) = true then d.m.ediv s else d.m.ediv s + 1 : Int) : Rat) *
            (2 : Rat) ^ (d.e + (k : Int)) := by rw [hpow]

end Dy

/-! ## Inductive affine round-off envelope (`DyEst`) -/

/-- Sound interval + affine round-off envelope `[lo, hi]` with additive error `absErr` and
multiplicative relative error `relErr`, denoting:
`lo ≤ exact ≤ hi ∧ 0 ≤ absErr ∧ 0 ≤ relErr ∧ |impl - exact| ≤ absErr + relErr * |exact|`. -/
structure DyEst where
  lo : Dy
  hi : Dy
  absErr : Dy
  relErr : Dy
  deriving DecidableEq, BEq, Repr, Inhabited

namespace DyEst

/-- Upper bound on `|exact|` over the interval `[lo, hi]`. -/
def maxAbs (e : DyEst) : Dy := e.lo.abs.max e.hi.abs

/-- Sound worst-case total error bound `absErr + relErr * maxAbs` over `[lo, hi]`. -/
def totalErr (e : DyEst) : Dy := e.absErr.add (e.relErr.mul e.maxAbs)

/-- Sound upper bound on `|impl|` (`maxAbs + absErr + relErr * maxAbs`) used for IEEE RNE
overflow gating (`roundFmtChecked?`). -/
def implMaxAbs (e : DyEst) : Dy := e.maxAbs.add (e.absErr.add (e.relErr.mul e.maxAbs))

/-- Sound lower bound on the implemented value `impl` (`actualRange` lower endpoint `lo - totalErr`). -/
def implLo (e : DyEst) : Dy := e.lo.sub e.totalErr

/-- Sound upper bound on the implemented value `impl` (`actualRange` upper endpoint `hi + totalErr`). -/
def implHi (e : DyEst) : Dy := e.hi.add e.totalErr

/-- Semantic invariant relating an implemented value `impl` and its ideal exact value `exact`
to the envelope `e`. -/
def Holds (e : DyEst) (impl exact : Rat) : Prop :=
  e.lo.toRat ≤ exact ∧
  exact ≤ e.hi.toRat ∧
  0 ≤ e.absErr.toRat ∧
  0 ≤ e.relErr.toRat ∧
  (impl - exact).abs ≤ e.absErr.toRat + e.relErr.toRat * exact.abs

/-- Existential form: `impl` is within `e` of some exact value in `[e.lo, e.hi]`. -/
def Satisfies (e : DyEst) (impl : Rat) : Prop :=
  ∃ exact : Rat, e.Holds impl exact

theorem abs_le_maxAbs {e : DyEst} {exact : Rat}
    (hlo : e.lo.toRat ≤ exact) (hhi : exact ≤ e.hi.toRat) :
    exact.abs ≤ e.maxAbs.toRat := by
  unfold maxAbs
  have hL : e.lo.toRat.abs ≤ (e.lo.abs.max e.hi.abs).toRat := by
    rw [← Dy.abs_toRat]; exact Dy.max_ge_left _ _
  have hR : e.hi.toRat.abs ≤ (e.lo.abs.max e.hi.abs).toRat := by
    rw [← Dy.abs_toRat]; exact Dy.max_ge_right _ _
  have hhi_abs : e.hi.toRat ≤ e.hi.toRat.abs := rat_le_abs _
  have hlo_abs : -e.lo.toRat ≤ e.lo.toRat.abs := rat_neg_le_abs _
  unfold Rat.abs
  split <;> grind

theorem maxAbs_nonneg (e : DyEst) : (0 : Rat) ≤ e.maxAbs.toRat := by
  unfold maxAbs
  have h1 : (0 : Rat) ≤ e.lo.abs.toRat := by
    rw [Dy.abs_toRat]; exact Rat.abs_nonneg
  exact Rat.le_trans h1 (Dy.max_ge_left _ _)

/-! ### Propagation combinators -/

/-- Exact dyadic constant (zero error). -/
def const (c : Dy) : DyEst :=
  { lo := c, hi := c, absErr := .zero, relErr := .zero }

/-- Exact input variable bounded in `[lo, hi]` (zero initial error). -/
def var (lo hi : Dy) : DyEst :=
  { lo, hi, absErr := .zero, relErr := .zero }

/-- Exact negation (preserves both absolute and relative error). -/
def neg (a : DyEst) : DyEst :=
  { lo := a.hi.neg, hi := a.lo.neg, absErr := a.absErr, relErr := a.relErr }

/-- Exact addition of two noisy envelopes. Preserves pure relative error when both operands share
the same sign (no cancellation); otherwise folds relative-error contributions into `absErr` using
`maxAbs`. -/
def add (a b : DyEst) : DyEst :=
  let lo := a.lo.add b.lo
  let hi := a.hi.add b.hi
  let sameSign :=
    (a.lo.nonnegB && b.lo.nonnegB) || (a.hi.leB .zero && b.hi.leB .zero)
  if sameSign then
    { lo, hi, absErr := a.absErr.add b.absErr, relErr := a.relErr.max b.relErr }
  else
    let absErr :=
      (a.absErr.add b.absErr).add
        ((a.relErr.mul a.maxAbs).add (b.relErr.mul b.maxAbs))
    { lo, hi, absErr, relErr := .zero }

/-- Exact subtraction (`a + (-b)`). -/
def sub (a b : DyEst) : DyEst := a.add b.neg

/-- Exact multiplication of two noisy envelopes. -/
def mul (a b : DyEst) : DyEst :=
  let p1 := a.lo.mul b.lo
  let p2 := a.lo.mul b.hi
  let p3 := a.hi.mul b.lo
  let p4 := a.hi.mul b.hi
  let lo := (p1.min p2).min (p3.min p4)
  let hi := (p1.max p2).max (p3.max p4)
  let relErr := (a.relErr.add b.relErr).add (a.relErr.mul b.relErr)
  let termA := (a.absErr.mul (Dy.one.add b.relErr)).mul b.maxAbs
  let termB := (b.absErr.mul (Dy.one.add a.relErr)).mul a.maxAbs
  let termAB := a.absErr.mul b.absErr
  let absErr := termA.add (termB.add termAB)
  { lo, hi, absErr, relErr }

/-- Unrounded fused multiply-add (`a * b + c`); follow with one `DyEst.round` for hardware FMA. -/
def fma (a b c : DyEst) : DyEst := (a.mul b).add c

/-- Propagate one floating-point rounding step satisfying `|impl' - impl| ≤ u * |impl| + eta`
(covering IEEE-754 `f16`/`bf16`/`f32`/`f64` and Apple Silicon FTZ with `eta = tau`). -/
def round (e : DyEst) (u eta : Dy) : DyEst :=
  let scale := Dy.one.add u
  { lo := e.lo
    hi := e.hi
    absErr := (scale.mul e.absErr).add eta
    relErr := (scale.mul e.relErr).add u }

/-- Convenience rounding combinator for pure IEEE-754 float format `fk` with optional FTZ (`ftz`). -/
def roundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.roundEta fk ftz)

/-- Apple Silicon rounding combinator using `Dy.appleRoundEta` (`.bfloat` always flushes via fp32,
`.half` never flushes, `.float`/`.double` follow `ftz`). -/
def appleRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  e.round (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

/-- Overflow-checked Apple Silicon rounding combinator: returns `none` (fails closed) unless
`e.implMaxAbs < Dy.rneOverflow fk`, guaranteeing the rounded result cannot overflow to `±∞`. -/
def roundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then
    some (e.appleRoundFmt fk ftz)
  else
    none

/-- Apple Silicon FMA rounding combinator:
* For `.bfloat`, Apple GPUs execute `viaF32` double-rounding (round to `.float` with FTZ, then
  round to `.bfloat` with FTZ), so this composes `(e.roundFmt .float true).roundFmt .bfloat true`.
* For `.half`/`.float`/`.double`, performs a single `appleRoundFmt`. -/
def fmaRoundFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  match fk with
  | .bfloat => (e.roundFmt .float true).roundFmt .bfloat true
  | _ => e.appleRoundFmt fk ftz

/-- Overflow-checked Apple Silicon FMA rounding combinator (checking both the intermediate `.float`
stage and the final `.bfloat` stage for `.bfloat` `viaF32`). -/
def fmaRoundFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  match fk with
  | .bfloat =>
    if e.implMaxAbs.ltB (Dy.rneOverflow .float) then
      let e32 := e.roundFmt .float true
      if e32.implMaxAbs.ltB (Dy.rneOverflow .bfloat) then
        some (e32.roundFmt .bfloat true)
      else none
    else none
  | _ => e.roundFmtChecked? fk ftz

/-- True when `e`'s implemented value `impl` is guaranteed subnormal-free in format `fk`
(`impl ≥ τ`, `impl ≤ -τ`, or `impl = 0` over `[implLo, implHi]`), so FTZ input flushing is a no-op. -/
def subnormalFreeB (e : DyEst) (fk : FKind) : Bool :=
  (Dy.ftzTau fk).leB e.implLo ||
  e.implHi.leB (Dy.ftzTau fk).neg ||
  (e.implLo.nonnegB && e.implHi.leB .zero)

/-- Soundly model Apple Silicon FTZ input flushing on an operand of `mul`/`div`/`fma`:
when `ftz = true` and `fk` flushes inputs (`.float` or `.bfloat`, never `.half` or `.double`),
if `e` is not proved `subnormalFreeB`, add `Dy.ftzTau fk` to `absErr` to cover flushing subnormal
inputs to `±0`. -/
def flushInput (e : DyEst) (fk : FKind) (ftz : Bool) : DyEst :=
  if !ftz || fk == .half || fk == .double || e.subnormalFreeB fk then e
  else { e with absErr := e.absErr.add (Dy.ftzTau fk) }

/-- Rounding combinator for floating-point addition/subtraction:
under IEEE-754 without FTZ (`ftz = false`, and not `.bfloat` which always flushes via fp32 on
Apple GPUs; `.half` never flushes), addition/subtraction in the subnormal range is exact
(zero additive underflow margin `eta = 0`). Under FTZ or `.bfloat`, uses `Dy.appleRoundEta`. -/
def roundAddFmt (e : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  let eta := if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz
  e.round (Dy.unitRoundoff fk) eta

/-- Overflow-checked addition/subtraction rounding combinator. -/
def roundAddFmtChecked? (e : DyEst) (fk : FKind) (ftz : Bool := false) : Option DyEst :=
  if e.implMaxAbs.ltB (Dy.rneOverflow fk) then
    some (e.roundAddFmt fk ftz)
  else
    none

/-- Branch-selection combinator avoiding Daisy's unstable-test `IfExpr` bug:
* When `condStable = true`, both the implemented and exact programs are proved to take the same
  branch, so the hull takes pointwise `min`/`max` of intervals and error bounds.
* When `condStable = false` (unstable test: implemented and exact programs may diverge across
  branches), adds the full cross-branch discontinuity bound `max(iHi - eLo, eHi - iLo)` into
  `absErr` with `relErr = 0`. -/
def select (a b : DyEst) (condStable : Bool) : DyEst :=
  let eLo := a.lo.min b.lo
  let eHi := a.hi.max b.hi
  if condStable then
    { lo := eLo, hi := eHi, absErr := a.absErr.max b.absErr, relErr := a.relErr.max b.relErr }
  else
    let iLo := a.implLo.min b.implLo
    let iHi := a.implHi.max b.implHi
    let disc := (iHi.sub eLo).max (eHi.sub iLo)
    { lo := eLo, hi := eHi, absErr := disc, relErr := .zero }

/-- Guarded Sterbenz exact-subtraction test over `actualRange` (`[implLo, implHi]`):
requires no-FTZ (`fk = .half` or `ftz = false ∧ fk ≠ .bfloat`) AND both implemented operands
strictly on the same side of `0` with `y/2 ≤ x ≤ 2*y` (positive) or `2*y ≤ x ≤ y/2` (negative). -/
def sterbenzExactB (a b : DyEst) (fk : FKind) (ftz : Bool) : Bool :=
  let noFtz := fk == .half || (!ftz && fk != .bfloat)
  let two := Dy.ofInt 2
  let posCase :=
    a.implLo.nonnegB && b.implLo.nonnegB &&
    b.implHi.leB (two.mul a.implLo) && a.implHi.leB (two.mul b.implLo)
  let negCase :=
    a.implHi.leB .zero && b.implHi.leB .zero &&
    (two.mul a.implHi).leB b.implLo && (two.mul b.implHi).leB a.implLo
  noFtz && (posCase || negCase)

/-- Guarded floating-point subtraction: skips rounding error when `sterbenzExactB` certifies
exact Sterbenz cancellation over `actualRange` with no FTZ; otherwise applies `roundAddFmt`. -/
def subRoundFmt (a b : DyEst) (fk : FKind) (ftz : Bool := false) : DyEst :=
  if sterbenzExactB a b fk ftz then a.sub b
  else (a.sub b).roundAddFmt fk ftz

/-- Soundly compress `absErr` and `relErr` mantissas by rounding up `shiftBits` bits. -/
def compressErr (e : DyEst) (shiftBits : Nat) : DyEst :=
  { e with
    absErr := e.absErr.shiftRightRoundUp shiftBits
    relErr := e.relErr.shiftRightRoundUp shiftBits }

/-- GCD-free check certifying that `e` implies `|impl - exact| ≤ atol + rtol * |exact|` for
every `(impl, exact)` satisfying `e.Holds impl exact`. -/
def withinTolB (e : DyEst) (atol rtol : Dy) : Bool :=
  (e.absErr.leB atol && e.relErr.leB rtol) ||
  (rtol.leB e.relErr && (e.absErr.add ((e.relErr.sub rtol).mul e.maxAbs)).leB atol) ||
  (rtol.nonnegB && (e.absErr.add (e.relErr.mul e.maxAbs)).leB atol)

/-! ### Soundness theorems for `DyEst` -/

theorem const_sound (c : Dy) : (const c).Holds c.toRat c.toRat := by
  refine ⟨Rat.le_refl, Rat.le_refl, by simp [const], by simp [const], ?_⟩
  simp only [const, Dy.zero_toRat, Rat.abs]
  grind

theorem var_sound {lo hi : Dy} {x : Rat} (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    (var lo hi).Holds x x := by
  refine ⟨hlo, hhi, by simp [var], by simp [var], ?_⟩
  simp only [var, Dy.zero_toRat, Rat.abs]
  grind

theorem neg_sound {a : DyEst} {impl exact : Rat} (ha : a.Holds impl exact) :
    a.neg.Holds (-impl) (-exact) := by
  rcases ha with ⟨hlo, hhi, habs, hrel, herr⟩
  refine ⟨?_, ?_, habs, hrel, ?_⟩
  · simp only [neg, Dy.neg_toRat]; grind
  · simp only [neg, Dy.neg_toRat]; grind
  · have h1 : (-impl - -exact).abs = (impl - exact).abs := by
      have : -impl - -exact = -(impl - exact) := by grind
      rw [this, rat_abs_neg]
    rw [h1, rat_abs_neg]
    exact herr

/-- **Soundness of `DyEst.add`**: adding two sound envelopes yields a sound envelope for
`(impl₁ + impl₂, exact₁ + exact₂)`. -/
theorem add_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.add b).Holds (impl1 + impl2) (exact1 + exact2) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  have hlo : (a.lo.add b.lo).toRat ≤ exact1 + exact2 := by
    rw [Dy.add_toRat]; grind
  have hhi : exact1 + exact2 ≤ (a.hi.add b.hi).toRat := by
    rw [Dy.add_toRat]; grind
  have htri : ((impl1 + impl2) - (exact1 + exact2)).abs ≤
      (impl1 - exact1).abs + (impl2 - exact2).abs := by
    have : (impl1 + impl2) - (exact1 + exact2) = (impl1 - exact1) + (impl2 - exact2) := by grind
    rw [this]
    exact rat_abs_add_le _ _
  unfold add
  dsimp only
  split
  · rename_i hss
    have hsumAbs : (exact1 + exact2).abs = exact1.abs + exact2.abs := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hss
      rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 : 0 ≤ exact1 := Rat.le_trans (Dy.nonnegB_sound h1) haLo
        have he2 : 0 ≤ exact2 := Rat.le_trans (Dy.nonnegB_sound h2) hbLo
        have he12 : 0 ≤ exact1 + exact2 := by grind
        simp [Rat.abs, he1, he2, he12]
      · have he1 : exact1 ≤ 0 := Rat.le_trans haHi (by simpa using Dy.leB_sound h1)
        have he2 : exact2 ≤ 0 := Rat.le_trans hbHi (by simpa using Dy.leB_sound h2)
        have he12 : exact1 + exact2 ≤ 0 := by grind
        unfold Rat.abs
        split <;> split <;> split <;> grind
    have hAbsNN : 0 ≤ (a.absErr.add b.absErr).toRat := by
      rw [Dy.add_toRat]; grind
    have hRelNN : 0 ≤ (a.relErr.max b.relErr).toRat :=
      Rat.le_trans haRel (Dy.max_ge_left _ _)
    refine ⟨hlo, hhi, hAbsNN, hRelNN, ?_⟩
    have hr1 : a.relErr.toRat * exact1.abs ≤ (a.relErr.max b.relErr).toRat * exact1.abs :=
      Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_left _ _) Rat.abs_nonneg
    have hr2 : b.relErr.toRat * exact2.abs ≤ (a.relErr.max b.relErr).toRat * exact2.abs :=
      Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_right _ _) Rat.abs_nonneg
    rw [Dy.add_toRat, hsumAbs]
    grind
  · have hmax1 : exact1.abs ≤ a.maxAbs.toRat := abs_le_maxAbs haLo haHi
    have hmax2 : exact2.abs ≤ b.maxAbs.toRat := abs_le_maxAbs hbLo hbHi
    have h1 : a.relErr.toRat * exact1.abs ≤ a.relErr.toRat * a.maxAbs.toRat :=
      Rat.mul_le_mul_of_nonneg_left hmax1 haRel
    have h2 : b.relErr.toRat * exact2.abs ≤ b.relErr.toRat * b.maxAbs.toRat :=
      Rat.mul_le_mul_of_nonneg_left hmax2 hbRel
    have hnn1 : 0 ≤ a.relErr.toRat * a.maxAbs.toRat :=
      Rat.mul_nonneg haRel (maxAbs_nonneg a)
    have hnn2 : 0 ≤ b.relErr.toRat * b.maxAbs.toRat :=
      Rat.mul_nonneg hbRel (maxAbs_nonneg b)
    have hAbsNN :
        0 ≤ ((a.absErr.add b.absErr).add
          ((a.relErr.mul a.maxAbs).add (b.relErr.mul b.maxAbs))).toRat := by
      simp only [Dy.add_toRat, Dy.mul_toRat]
      grind
    refine ⟨hlo, hhi, hAbsNN, by simp, ?_⟩
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.zero_toRat]
    grind

/-- Soundness of `DyEst.sub`. -/
theorem sub_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.sub b).Holds (impl1 - impl2) (exact1 - exact2) := by
  have h := add_sound ha (neg_sound hb)
  have h1 : impl1 + -impl2 = impl1 - impl2 := by grind
  have h2 : exact1 + -exact2 = exact1 - exact2 := by grind
  simpa [sub, h1, h2] using h

private theorem interval_mul_bounds {a1 a2 b1 b2 x y : Rat}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2)
    {lo hi : Rat}
    (hlo1 : lo ≤ a1 * b1) (hlo2 : lo ≤ a1 * b2) (hlo3 : lo ≤ a2 * b1) (hlo4 : lo ≤ a2 * b2)
    (hhi1 : a1 * b1 ≤ hi) (hhi2 : a1 * b2 ≤ hi) (hhi3 : a2 * b1 ≤ hi) (hhi4 : a2 * b2 ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  have hstep : ∀ (u : Rat), (lo ≤ u * b1 ∧ lo ≤ u * b2 ∧ u * b1 ≤ hi ∧ u * b2 ≤ hi) →
      lo ≤ u * y ∧ u * y ≤ hi := by
    intro u ⟨hl1, hl2, hh1, hh2⟩
    by_cases hu : 0 ≤ u
    · have h1 := Rat.mul_le_mul_of_nonneg_left hy1 hu
      have h2 := Rat.mul_le_mul_of_nonneg_left hy2 hu
      exact ⟨Rat.le_trans hl1 h1, Rat.le_trans h2 hh2⟩
    · have hnu : 0 ≤ -u := by grind
      have h1 := Rat.mul_le_mul_of_nonneg_left hy1 hnu
      have h2 := Rat.mul_le_mul_of_nonneg_left hy2 hnu
      have h1' : u * y ≤ u * b1 := by grind
      have h2' : u * b2 ≤ u * y := by grind
      exact ⟨Rat.le_trans hl2 h2', Rat.le_trans h1' hh1⟩
  have ha1 := hstep a1 ⟨hlo1, hlo2, hhi1, hhi2⟩
  have ha2 := hstep a2 ⟨hlo3, hlo4, hhi3, hhi4⟩
  by_cases hy : 0 ≤ y
  · have h1 := Rat.mul_le_mul_of_nonneg_right hx1 hy
    have h2 := Rat.mul_le_mul_of_nonneg_right hx2 hy
    exact ⟨Rat.le_trans ha1.1 h1, Rat.le_trans h2 ha2.2⟩
  · have hny : 0 ≤ -y := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hx1 hny
    have h2 := Rat.mul_le_mul_of_nonneg_right hx2 hny
    have h1' : x * y ≤ a1 * y := by grind
    have h2' : a2 * y ≤ x * y := by grind
    exact ⟨Rat.le_trans ha2.1 h2', Rat.le_trans h1' ha1.2⟩

/-- **Soundness of `DyEst.mul`**: multiplying two sound envelopes yields a sound envelope for
`(impl₁ * impl₂, exact₁ * exact₂)`. -/
theorem mul_sound {a b : DyEst} {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2) :
    (a.mul b).Holds (impl1 * impl2) (exact1 * exact2) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  let p1 := a.lo.mul b.lo
  let p2 := a.lo.mul b.hi
  let p3 := a.hi.mul b.lo
  let p4 := a.hi.mul b.hi
  let lo := (p1.min p2).min (p3.min p4)
  let hi := (p1.max p2).max (p3.max p4)
  have hlo1 : lo.toRat ≤ a.lo.toRat * b.lo.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.min_le_left _ _) (Dy.min_le_left _ _)
  have hlo2 : lo.toRat ≤ a.lo.toRat * b.hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.min_le_left _ _) (Dy.min_le_right _ _)
  have hlo3 : lo.toRat ≤ a.hi.toRat * b.lo.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.min_le_right _ _) (Dy.min_le_left _ _)
  have hlo4 : lo.toRat ≤ a.hi.toRat * b.hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.min_le_right _ _) (Dy.min_le_right _ _)
  have hhi1 : a.lo.toRat * b.lo.toRat ≤ hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.max_ge_left _ _) (Dy.max_ge_left _ _)
  have hhi2 : a.lo.toRat * b.hi.toRat ≤ hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.max_ge_right _ _) (Dy.max_ge_left _ _)
  have hhi3 : a.hi.toRat * b.lo.toRat ≤ hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.max_ge_left _ _) (Dy.max_ge_right _ _)
  have hhi4 : a.hi.toRat * b.hi.toRat ≤ hi.toRat := by
    rw [← Dy.mul_toRat]
    exact Rat.le_trans (Dy.max_ge_right _ _) (Dy.max_ge_right _ _)
  have hbounds := interval_mul_bounds haLo haHi hbLo hbHi hlo1 hlo2 hlo3 hlo4 hhi1 hhi2 hhi3 hhi4
  let d1 := impl1 - exact1
  let d2 := impl2 - exact2
  have hdecomp : impl1 * impl2 - exact1 * exact2 = d1 * exact2 + exact1 * d2 + d1 * d2 := by
    simp only [d1, d2]; grind
  have htri1 : (d1 * exact2 + exact1 * d2 + d1 * d2).abs ≤
      (d1 * exact2).abs + (exact1 * d2).abs + (d1 * d2).abs := by
    have h1 := rat_abs_add_le (d1 * exact2 + exact1 * d2) (d1 * d2)
    have h2 := rat_abs_add_le (d1 * exact2) (exact1 * d2)
    grind
  rw [rat_abs_mul, rat_abs_mul, rat_abs_mul] at htri1
  have hmax1 : exact1.abs ≤ a.maxAbs.toRat := abs_le_maxAbs haLo haHi
  have hmax2 : exact2.abs ≤ b.maxAbs.toRat := abs_le_maxAbs hbLo hbHi
  have hd1e2 : d1.abs * exact2.abs ≤ (a.absErr.toRat + a.relErr.toRat * exact1.abs) * exact2.abs :=
    Rat.mul_le_mul_of_nonneg_right haErr Rat.abs_nonneg
  have he1d2 : exact1.abs * d2.abs ≤ exact1.abs * (b.absErr.toRat + b.relErr.toRat * exact2.abs) :=
    Rat.mul_le_mul_of_nonneg_left hbErr Rat.abs_nonneg
  have hbd2_nn : 0 ≤ b.absErr.toRat + b.relErr.toRat * exact2.abs := by
    have := Rat.mul_nonneg hbRel (Rat.abs_nonneg (x := exact2)); grind
  have hd1d2 : d1.abs * d2.abs ≤
      (a.absErr.toRat + a.relErr.toRat * exact1.abs) *
        (b.absErr.toRat + b.relErr.toRat * exact2.abs) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hbErr (Rat.abs_nonneg (x := d1))
    have h2 := Rat.mul_le_mul_of_nonneg_right haErr hbd2_nn
    exact Rat.le_trans h1 h2
  have hA1 : 0 ≤ a.absErr.toRat * (1 + b.relErr.toRat) :=
    Rat.mul_nonneg haAbs (by grind)
  have hB1 : 0 ≤ b.absErr.toRat * (1 + a.relErr.toRat) :=
    Rat.mul_nonneg hbAbs (by grind)
  have htA : a.absErr.toRat * (1 + b.relErr.toRat) * exact2.abs ≤
      a.absErr.toRat * (1 + b.relErr.toRat) * b.maxAbs.toRat :=
    Rat.mul_le_mul_of_nonneg_left hmax2 hA1
  have htB : b.absErr.toRat * (1 + a.relErr.toRat) * exact1.abs ≤
      b.absErr.toRat * (1 + a.relErr.toRat) * a.maxAbs.toRat :=
    Rat.mul_le_mul_of_nonneg_left hmax1 hB1
  have hAbsNN :
      0 ≤ ((a.absErr.mul (Dy.one.add b.relErr)).mul b.maxAbs |>.add
            (((b.absErr.mul (Dy.one.add a.relErr)).mul a.maxAbs).add
              (a.absErr.mul b.absErr))).toRat := by
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have h1 := Rat.mul_nonneg hA1 (maxAbs_nonneg b)
    have h2 := Rat.mul_nonneg hB1 (maxAbs_nonneg a)
    have h3 := Rat.mul_nonneg haAbs hbAbs
    grind
  have hRelNN : 0 ≤ ((a.relErr.add b.relErr).add (a.relErr.mul b.relErr)).toRat := by
    simp only [Dy.add_toRat, Dy.mul_toRat]
    have h1 := Rat.mul_nonneg haRel hbRel
    grind
  refine ⟨hbounds.1, hbounds.2, hAbsNN, hRelNN, ?_⟩
  simp only [mul, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat, rat_abs_mul]
  rw [hdecomp]
  grind

/-- Soundness of unrounded `DyEst.fma`. -/
theorem fma_sound {a b c : DyEst} {implA exactA implB exactB implC exactC : Rat}
    (ha : a.Holds implA exactA) (hb : b.Holds implB exactB) (hc : c.Holds implC exactC) :
    (fma a b c).Holds (implA * implB + implC) (exactA * exactB + exactC) :=
  add_sound (mul_sound ha hb) hc

/-- **Soundness of `DyEst.round`**: any rounding step satisfying the standard/FTZ model
`|impl' - impl| ≤ u * |impl| + eta` preserves the `DyEst` envelope. -/
theorem round_sound {e : DyEst} {u eta : Dy} {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hu : 0 ≤ u.toRat) (heta : 0 ≤ eta.toRat)
    (hrnd : (impl' - impl).abs ≤ u.toRat * impl.abs + eta.toRat) :
    (e.round u eta).Holds impl' exact := by
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  have hAbsNN : 0 ≤ (((Dy.one.add u).mul e.absErr).add eta).toRat := by
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u.toRat) habs
    grind
  have hRelNN : 0 ≤ (((Dy.one.add u).mul e.relErr).add u).toRat := by
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u.toRat) hrel
    grind
  refine ⟨hlo, hhi, hAbsNN, hRelNN, ?_⟩
  have htri : (impl' - exact).abs ≤ (impl' - impl).abs + (impl - exact).abs :=
    rat_abs_sub_le impl' impl exact
  have himpl : impl.abs ≤ (impl - exact).abs + exact.abs := by
    have h1 := rat_abs_add_le (impl - exact) exact
    have h2 : (impl - exact) + exact = impl := by grind
    rw [h2] at h1
    exact h1
  have huImpl : u.toRat * impl.abs ≤ u.toRat * ((impl - exact).abs + exact.abs) :=
    Rat.mul_le_mul_of_nonneg_left himpl hu
  have h1u : (1 + u.toRat) * (impl - exact).abs ≤
      (1 + u.toRat) * (e.absErr.toRat + e.relErr.toRat * exact.abs) :=
    Rat.mul_le_mul_of_nonneg_left herr (by grind)
  simp only [round, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
  grind

/-- Soundness of upward mantissa compression (`compressErr`). -/
theorem compressErr_sound {e : DyEst} {impl exact : Rat} (k : Nat)
    (he : e.Holds impl exact) : (e.compressErr k).Holds impl exact := by
  rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
  have hA := Dy.shiftRightRoundUp_sound e.absErr k
  have hR := Dy.shiftRightRoundUp_sound e.relErr k
  refine ⟨hlo, hhi, Rat.le_trans habs hA, Rat.le_trans hrel hR, ?_⟩
  have hm := Rat.mul_le_mul_of_nonneg_right hR (Rat.abs_nonneg (x := exact))
  simp only [compressErr]
  grind

/-- **Soundness of `DyEst.withinTolB`**: when `withinTolB e atol rtol = true`, every `(impl, exact)`
witnessed by `e.Holds` satisfies the allclose bound `|impl - exact| ≤ atol + rtol * |exact|`. -/
theorem withinTolB_sound {e : DyEst} {atol rtol : Dy} {impl exact : Rat}
    (he : e.Holds impl exact) (htol : e.withinTolB atol rtol = true) :
    (impl - exact).abs ≤ atol.toRat + rtol.toRat * exact.abs := by
  rcases he with ⟨hlo, hhi, _, hrel, herr⟩
  unfold withinTolB at htol
  simp only [Bool.or_eq_true, Bool.and_eq_true] at htol
  rcases htol with (⟨hA, hR⟩ | ⟨hR, hA⟩) | ⟨hRnn, hA⟩
  · have hAle := Dy.leB_sound hA
    have hRle := Dy.leB_sound hR
    have hm := Rat.mul_le_mul_of_nonneg_right hRle (Rat.abs_nonneg (x := exact))
    grind
  · have hRle := Dy.leB_sound hR
    have hAle := Dy.leB_sound hA
    simp only [Dy.add_toRat, Dy.mul_toRat, Dy.sub_toRat] at hAle
    have hmax := abs_le_maxAbs hlo hhi
    have hdiff : 0 ≤ e.relErr.toRat - rtol.toRat := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hmax hdiff
    grind
  · have hRnn' := Dy.nonnegB_sound hRnn
    have hAle := Dy.leB_sound hA
    simp only [Dy.add_toRat, Dy.mul_toRat] at hAle
    have hmax := abs_le_maxAbs hlo hhi
    have hm1 := Rat.mul_le_mul_of_nonneg_left hmax hrel
    have hm2 := Rat.mul_nonneg hRnn' (Rat.abs_nonneg (x := exact))
    grind

/-! ### Soundness of overflow gating, Apple `viaF32` FMA, FTZ input flushing, `select`, and Sterbenz -/

theorem err_le_totalErr {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) :
    (impl - exact).abs ≤ e.totalErr.toRat := by
  rcases he with ⟨hlo, hhi, _, hrel, herr⟩
  have hmax := abs_le_maxAbs hlo hhi
  have hm := Rat.mul_le_mul_of_nonneg_left hmax hrel
  simp only [totalErr, Dy.add_toRat, Dy.mul_toRat]
  grind

theorem totalErr_nonneg {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) :
    (0 : Rat) ≤ e.totalErr.toRat :=
  Rat.le_trans Rat.abs_nonneg (err_le_totalErr he)

theorem impl_bounds {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) :
    e.implLo.toRat ≤ impl ∧ impl ≤ e.implHi.toRat := by
  have herr := err_le_totalErr he
  have hiff := (rat_abs_le_iff (impl - exact) e.totalErr.toRat).mp herr
  rcases he with ⟨hlo, hhi, _, _, _⟩
  simp only [implLo, implHi, Dy.sub_toRat, Dy.add_toRat]
  grind

/-- Soundness of `DyEst.implMaxAbs`: `|impl| ≤ e.implMaxAbs.toRat`. -/
theorem implMaxAbs_sound {e : DyEst} {impl exact : Rat} (he : e.Holds impl exact) :
    impl.abs ≤ e.implMaxAbs.toRat := by
  have herr := err_le_totalErr he
  rcases he with ⟨hlo, hhi, _, _, _⟩
  have hmax := abs_le_maxAbs hlo hhi
  have htri : impl.abs ≤ (impl - exact).abs + exact.abs := by
    have h1 := rat_abs_add_le (impl - exact) exact
    have h2 : (impl - exact) + exact = impl := by grind
    rw [h2] at h1
    exact h1
  simp only [implMaxAbs, Dy.add_toRat, Dy.mul_toRat]
  simp only [totalErr, Dy.add_toRat, Dy.mul_toRat] at herr
  grind

/-- **Soundness of `DyEst.roundFmtChecked?`**: when `roundFmtChecked?` succeeds with `some e'`,
`impl` is strictly below `Dy.rneOverflow fk` (cannot overflow to `±∞`) and every rounded `impl'`
satisfying the Apple Silicon rounding model satisfies `e'.Holds impl' exact`. -/
theorem roundFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool} {impl exact : Rat}
    (he : e.Holds impl exact)
    (hchk : e.roundFmtChecked? fk ftz = some e') :
    impl.abs < (Dy.rneOverflow fk).toRat ∧
    ∀ impl', (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs + (Dy.appleRoundEta fk ftz).toRat →
      e'.Holds impl' exact := by
  unfold roundFmtChecked? at hchk
  split at hchk
  · rename_i hlt
    simp only [Option.some.injEq] at hchk
    subst hchk
    have hltR := Dy.ltB_sound hlt
    have himpl := implMaxAbs_sound he
    refine ⟨by grind, fun impl' hrnd => ?_⟩
    exact round_sound he (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hrnd
  · cases hchk

/-- Apple Silicon FMA rounding relation:
* for `.bfloat`: two-step `viaF32` double-rounding (fp32 FTZ then bf16 FTZ);
* for all other formats: single Apple rounding step. -/
def AppleFmaRoundStep (fk : FKind) (ftz : Bool) (impl impl' : Rat) : Prop :=
  match fk with
  | .bfloat =>
    ∃ impl32 : Rat,
      (impl32 - impl).abs ≤ (Dy.unitRoundoff .float).toRat * impl.abs + (Dy.ftzTau .float).toRat ∧
      (impl' - impl32).abs ≤ (Dy.unitRoundoff .bfloat).toRat * impl32.abs + (Dy.ftzTau .bfloat).toRat
  | _ =>
    (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs + (Dy.appleRoundEta fk ftz).toRat

/-- **Soundness of `DyEst.fmaRoundFmt`** (including Apple `.bfloat` `viaF32` double-rounding). -/
theorem fmaRoundFmt_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat}
    (he : e.Holds impl exact) (hstep : AppleFmaRoundStep fk ftz impl impl') :
    (e.fmaRoundFmt fk ftz).Holds impl' exact := by
  cases fk with
  | bfloat =>
    rcases hstep with ⟨impl32, h32, hbf⟩
    have he32 : (e.roundFmt .float true).Holds impl32 exact :=
      round_sound he (Dy.unitRoundoff_nonneg .float) (Dy.roundEta_nonneg .float true) (by
        simpa [Dy.roundEta] using h32)
    exact round_sound he32 (Dy.unitRoundoff_nonneg .bfloat) (Dy.roundEta_nonneg .bfloat true) (by
      simpa [Dy.roundEta] using hbf)
  | half =>
    exact round_sound he (Dy.unitRoundoff_nonneg .half) (Dy.appleRoundEta_nonneg .half ftz) hstep
  | float =>
    exact round_sound he (Dy.unitRoundoff_nonneg .float) (Dy.appleRoundEta_nonneg .float ftz) hstep
  | double =>
    exact round_sound he (Dy.unitRoundoff_nonneg .double) (Dy.appleRoundEta_nonneg .double ftz) hstep

/-- **Soundness of `DyEst.fmaRoundFmtChecked?`**: proves no-overflow at every rounding stage
(including both fp32 and bf16 stages for `.bfloat` `viaF32`) and envelope preservation. -/
theorem fmaRoundFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hchk : e.fmaRoundFmtChecked? fk ftz = some e')
    (hstep : AppleFmaRoundStep fk ftz impl impl') :
    e'.Holds impl' exact ∧
    (fk = .bfloat → impl.abs < (Dy.rneOverflow .float).toRat) ∧
    (fk ≠ .bfloat → impl.abs < (Dy.rneOverflow fk).toRat) := by
  cases fk with
  | bfloat =>
    unfold fmaRoundFmtChecked? at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hlt32
      split at hchk
      · simp only [Option.some.injEq] at hchk
        subst hchk
        have hholds : ((e.roundFmt .float true).roundFmt .bfloat true).Holds impl' exact :=
          fmaRoundFmt_sound (fk := .bfloat) (ftz := ftz) he hstep
        have hlt32R := Dy.ltB_sound hlt32
        have himpl := implMaxAbs_sound he
        exact ⟨hholds, (fun _ => by grind), (fun hne => absurd rfl hne)⟩
      · cases hchk
    · cases hchk
  | half =>
    have ⟨hovf, hholds⟩ := roundFmtChecked?_sound he hchk
    exact ⟨hholds impl' hstep, (fun h => by cases h), (fun _ => hovf)⟩
  | float =>
    have ⟨hovf, hholds⟩ := roundFmtChecked?_sound he hchk
    exact ⟨hholds impl' hstep, (fun h => by cases h), (fun _ => hovf)⟩
  | double =>
    have ⟨hovf, hholds⟩ := roundFmtChecked?_sound he hchk
    exact ⟨hholds impl' hstep, (fun h => by cases h), (fun _ => hovf)⟩

/-- **Soundness of `DyEst.flushInput`**: models FTZ input-flushing (`|impl| < τ → impl' = 0`,
else `impl' = impl`) on `.float`/`.bfloat` when `ftz = true`, preserving zero extra error when
`subnormalFreeB` holds and adding `τ` to `absErr` otherwise. -/
theorem flushInput_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hflush :
      if ftz && (fk == .float || fk == .bfloat) then
        (impl.abs < (Dy.ftzTau fk).toRat → impl' = 0) ∧
        (¬ (impl.abs < (Dy.ftzTau fk).toRat) → impl' = impl)
      else impl' = impl) :
    (e.flushInput fk ftz).Holds impl' exact := by
  have hcases : (ftz && (fk == .float || fk == .bfloat)) = false ∨
      (ftz = true ∧ (fk = .float ∨ fk = .bfloat)) := by
    cases ftz <;> cases fk <;> decide
  rcases hcases with hno | ⟨rfl, hfk⟩
  · have heq : impl' = impl := by simpa [hno] using hflush
    subst heq
    have hcond : (!ftz || fk == .half || fk == .double || e.subnormalFreeB fk) = true := by
      cases ftz <;> cases fk
      · simp
      · simp
      · simp
      · simp
      · change (false || true || false || e.subnormalFreeB .half) = true; simp
      · exfalso; revert hno; decide
      · exfalso; revert hno; decide
      · change (false || false || true || e.subnormalFreeB .double) = true; simp
    simpa [flushInput, hcond] using he
  · have hfl : (impl.abs < (Dy.ftzTau fk).toRat → impl' = 0) ∧
        (¬ (impl.abs < (Dy.ftzTau fk).toRat) → impl' = impl) := by
      have ht : (true && (fk == .float || fk == .bfloat)) = true := by
        rcases hfk with rfl | rfl <;> decide
      simpa [ht] using hflush
    unfold flushInput
    by_cases hsf : e.subnormalFreeB fk = true
    · have hcond : (!true || fk == .half || fk == .double || e.subnormalFreeB fk) = true := by
        simp [hsf]
      simp only [hcond, ↓reduceIte]
      have ⟨hilo, hihi⟩ := impl_bounds he
      unfold subnormalFreeB at hsf
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hsf
      have heq : impl' = impl := by
        rcases hsf with (hpos | hneg) | ⟨hge0, hle0⟩
        · have htau := Dy.leB_sound hpos
          have hnn := Dy.ftzTau_nonneg fk
          have habs : (Dy.ftzTau fk).toRat ≤ impl.abs := by
            have hle : (Dy.ftzTau fk).toRat ≤ impl := Rat.le_trans htau hilo
            have h0 : 0 ≤ impl := Rat.le_trans hnn hle
            rw [rat_abs_of_nonneg h0]; exact hle
          exact hfl.2 (by grind)
        · have htau := Dy.leB_sound hneg
          rw [Dy.neg_toRat] at htau
          have hnn := Dy.ftzTau_nonneg fk
          have hle : impl ≤ -(Dy.ftzTau fk).toRat := Rat.le_trans hihi htau
          have habs : (Dy.ftzTau fk).toRat ≤ impl.abs := by
            have h1 := rat_neg_le_abs impl
            grind
          exact hfl.2 (by grind)
        · have h0a := Rat.le_trans (Dy.nonnegB_sound hge0) hilo
          have h0b := Rat.le_trans hihi (by simpa using Dy.leB_sound hle0)
          have hzero : impl = 0 := by grind
          by_cases hlt : impl.abs < (Dy.ftzTau fk).toRat
          · rw [hfl.1 hlt, hzero]
          · exact hfl.2 hlt
      simpa [heq] using he
    · have hsfF : e.subnormalFreeB fk = false := by
        cases hb : e.subnormalFreeB fk
        · rfl
        · exact absurd hb hsf
      have hcond : (!true || fk == .half || fk == .double || e.subnormalFreeB fk) = false := by
        rcases hfk with rfl | rfl <;> simp [hsfF] <;> decide
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rcases he with ⟨hlo, hhi, habs, hrel, herr⟩
      have htauNN := Dy.ftzTau_nonneg fk
      have hAbsNN : 0 ≤ (e.absErr.add (Dy.ftzTau fk)).toRat := by
        rw [Dy.add_toRat]; grind
      refine ⟨hlo, hhi, hAbsNN, hrel, ?_⟩
      have hdiff : (impl' - impl).abs ≤ (Dy.ftzTau fk).toRat := by
        by_cases hlt : impl.abs < (Dy.ftzTau fk).toRat
        · rw [hfl.1 hlt]
          have : (0 - impl).abs = impl.abs := by
            have h1 : (0 : Rat) - impl = -impl := by grind
            rw [h1, rat_abs_neg]
          rw [this]; exact Rat.le_of_lt hlt
        · rw [hfl.2 hlt]
          have h0 : (impl - impl).abs = 0 := by simp only [Rat.abs]; grind
          rw [h0]; exact htauNN
      have htri := rat_abs_sub_le impl' impl exact
      rw [Dy.add_toRat]
      grind

/-- **Soundness of `DyEst.roundAddFmt`**: IEEE `ftz = false` add/sub (and `.half`) needs `eta = 0`;
FTZ add/sub and `.bfloat` use `Dy.appleRoundEta`. -/
theorem roundAddFmt_sound {e : DyEst} {fk : FKind} {ftz : Bool} {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hrnd : (impl' - impl).abs ≤ (Dy.unitRoundoff fk).toRat * impl.abs +
      (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat) :
    (e.roundAddFmt fk ftz).Holds impl' exact := by
  have hetaNN : (0 : Rat) ≤
      (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat := by
    split
    · simp
    · exact Dy.appleRoundEta_nonneg fk ftz
  exact round_sound he (Dy.unitRoundoff_nonneg fk) hetaNN hrnd

/-- **Soundness of `DyEst.select` (stable test)**: when `impl` and `exact` take the same branch,
the stable hull preserves `Holds`. -/
theorem select_stable_sound {a b : DyEst} {implA exactA implB exactB : Rat}
    (ha : a.Holds implA exactA) (hb : b.Holds implB exactB) (c : Bool) :
    (select a b true).Holds (if c then implA else implB) (if c then exactA else exactB) := by
  rcases ha with ⟨haLo, haHi, haAbs, haRel, haErr⟩
  rcases hb with ⟨hbLo, hbHi, hbAbs, hbRel, hbErr⟩
  have hAbsNN : 0 ≤ (a.absErr.max b.absErr).toRat := Rat.le_trans haAbs (Dy.max_ge_left _ _)
  have hRelNN : 0 ≤ (a.relErr.max b.relErr).toRat := Rat.le_trans haRel (Dy.max_ge_left _ _)
  cases c <;> simp only [select, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨Rat.le_trans (Dy.min_le_right _ _) hbLo, Rat.le_trans hbHi (Dy.max_ge_right _ _),
      hAbsNN, hRelNN, ?_⟩
    have h1 := Dy.max_ge_right a.absErr b.absErr
    have h2 := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_right a.relErr b.relErr) (Rat.abs_nonneg (x := exactB))
    grind
  · refine ⟨Rat.le_trans (Dy.min_le_left _ _) haLo, Rat.le_trans haHi (Dy.max_ge_left _ _),
      hAbsNN, hRelNN, ?_⟩
    have h1 := Dy.max_ge_left a.absErr b.absErr
    have h2 := Rat.mul_le_mul_of_nonneg_right (Dy.max_ge_left a.relErr b.relErr) (Rat.abs_nonneg (x := exactA))
    grind

/-- **Soundness of `DyEst.select` (unstable test)**: avoids Daisy's `IfExpr` bug by soundly
bounding cross-branch divergence for EVERY pair `(cImpl, cExact)` of branch choices! -/
theorem select_unstable_sound {a b : DyEst} {implA exactA implB exactB : Rat}
    (ha : a.Holds implA exactA) (hb : b.Holds implB exactB) (cImpl cExact : Bool) :
    (select a b false).Holds (if cImpl then implA else implB) (if cExact then exactA else exactB) := by
  have ⟨hiALo, hiAHi⟩ := impl_bounds ha
  have ⟨hiBLo, hiBHi⟩ := impl_bounds hb
  rcases ha with ⟨haLo, haHi, _, _, _⟩
  rcases hb with ⟨hbLo, hbHi, _, _, _⟩
  let eLo := a.lo.min b.lo
  let eHi := a.hi.max b.hi
  let iLo := a.implLo.min b.implLo
  let iHi := a.implHi.max b.implHi
  have heLo : eLo.toRat ≤ (if cExact then exactA else exactB) := by
    cases cExact
    · exact Rat.le_trans (Dy.min_le_right _ _) hbLo
    · exact Rat.le_trans (Dy.min_le_left _ _) haLo
  have heHi : (if cExact then exactA else exactB) ≤ eHi.toRat := by
    cases cExact
    · exact Rat.le_trans hbHi (Dy.max_ge_right _ _)
    · exact Rat.le_trans haHi (Dy.max_ge_left _ _)
  have hiLo : iLo.toRat ≤ (if cImpl then implA else implB) := by
    cases cImpl
    · exact Rat.le_trans (Dy.min_le_right _ _) hiBLo
    · exact Rat.le_trans (Dy.min_le_left _ _) hiALo
  have hiHi : (if cImpl then implA else implB) ≤ iHi.toRat := by
    cases cImpl
    · exact Rat.le_trans hiBHi (Dy.max_ge_right _ _)
    · exact Rat.le_trans hiAHi (Dy.max_ge_left _ _)
  have h1 : (iHi.sub eLo).toRat ≤ ((iHi.sub eLo).max (eHi.sub iLo)).toRat := Dy.max_ge_left _ _
  have h2 : (eHi.sub iLo).toRat ≤ ((iHi.sub eLo).max (eHi.sub iLo)).toRat := Dy.max_ge_right _ _
  rw [Dy.sub_toRat] at h1 h2
  have hdiff : ((if cImpl then implA else implB) - (if cExact then exactA else exactB)).abs ≤
      ((iHi.sub eLo).max (eHi.sub iLo)).toRat := by
    rw [rat_abs_le_iff]
    grind
  have hDiscNN : 0 ≤ ((iHi.sub eLo).max (eHi.sub iLo)).toRat :=
    Rat.le_trans Rat.abs_nonneg hdiff
  refine ⟨heLo, heHi, hDiscNN, by simp [select], ?_⟩
  simp only [select, Bool.false_eq_true, ↓reduceIte, Dy.zero_toRat]
  grind

/-- **Soundness of `DyEst.sterbenzExactB`**: when `sterbenzExactB a b fk ftz = true`, FTZ is off
(or `fk = .half`) and the implemented values `(impl1, impl2)` satisfy Sterbenz's exact-subtraction
hypothesis (`impl2 / 2 ≤ impl1 ≤ 2 * impl2` for same-sign operands). -/
theorem sterbenzExactB_sound {a b : DyEst} {fk : FKind} {ftz : Bool}
    {impl1 exact1 impl2 exact2 : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2)
    (hs : sterbenzExactB a b fk ftz = true) :
    (fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat)) ∧
    ((0 ≤ impl1 ∧ 0 ≤ impl2 ∧ impl2 ≤ 2 * impl1 ∧ impl1 ≤ 2 * impl2) ∨
     (impl1 ≤ 0 ∧ impl2 ≤ 0 ∧ 2 * impl1 ≤ impl2 ∧ 2 * impl2 ≤ impl1)) := by
  have ⟨haLo, haHi⟩ := impl_bounds ha
  have ⟨hbLo, hbHi⟩ := impl_bounds hb
  have hnoFtzProp : (fk == .half || (!ftz && fk != .bfloat)) = true →
      (fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat)) := by
    cases fk <;> cases ftz <;> decide
  unfold sterbenzExactB at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  rcases hs with ⟨hnoFtz, hpos | hneg⟩
  · have hnf : fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat) := by
      apply hnoFtzProp
      rcases hnoFtz with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, h2]
    refine ⟨hnf, .inl ?_⟩
    rcases hpos with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' := Rat.le_trans (Dy.nonnegB_sound h1) haLo
    have h2' := Rat.le_trans (Dy.nonnegB_sound h2) hbLo
    have h3' := Dy.leB_sound h3
    have h4' := Dy.leB_sound h4
    simp only [Dy.mul_toRat, Dy.ofInt_toRat] at h3' h4'
    exact ⟨h1', h2', by grind, by grind⟩
  · have hnf : fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat) := by
      apply hnoFtzProp
      rcases hnoFtz with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1, h2]
    refine ⟨hnf, .inr ?_⟩
    rcases hneg with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' := Rat.le_trans haHi (by simpa using Dy.leB_sound h1)
    have h2' := Rat.le_trans hbHi (by simpa using Dy.leB_sound h2)
    have h3' := Dy.leB_sound h3
    have h4' := Dy.leB_sound h4
    simp only [Dy.mul_toRat, Dy.ofInt_toRat] at h3' h4'
    exact ⟨h1', h2', by grind, by grind⟩

/-- **Soundness of `DyEst.subRoundFmt`**: combines guarded Sterbenz exact subtraction with
`roundAddFmt`. -/
theorem subRoundFmt_sound {a b : DyEst} {fk : FKind} {ftz : Bool}
    {impl1 exact1 impl2 exact2 implOut : Rat}
    (ha : a.Holds impl1 exact1) (hb : b.Holds impl2 exact2)
    (hstep :
      if sterbenzExactB a b fk ftz then implOut = impl1 - impl2
      else (implOut - (impl1 - impl2)).abs ≤
        (Dy.unitRoundoff fk).toRat * (impl1 - impl2).abs +
        (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat) :
    (subRoundFmt a b fk ftz).Holds implOut (exact1 - exact2) := by
  unfold subRoundFmt
  split
  · rename_i hs
    have heq : implOut = impl1 - impl2 := by simpa [hs] using hstep
    subst heq
    exact sub_sound ha hb
  · rename_i hs
    have hrnd : (implOut - (impl1 - impl2)).abs ≤
        (Dy.unitRoundoff fk).toRat * (impl1 - impl2).abs +
        (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat := by
      simpa [hs] using hstep
    exact roundAddFmt_sound (sub_sound ha hb) hrnd

end DyEst

/-! ## Bounded equivalence tier separation -/

/-- Explicit equivalence tier separating:
* `bitExact`: bit-for-bit IEEE-754 / `BitVec` equivalence (`Prove/Equiv.lean`),
* `boundedError atol rtol`: bounded numerical round-off equivalence (`|impl - exact| ≤ atol + rtol * |exact|`),
* `idealReal`: unrounded algebraic equivalence over `Q`/`R` (`Prove/IdealReal.lean`). -/
inductive BoundedEquivTier where
  | bitExact
  | boundedError (atol rtol : Rat)
  | idealReal
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Human-readable label explicitly stating the semantics and guarantees of each tier. -/
def BoundedEquivTier.label : BoundedEquivTier → String
  | .bitExact => "bit-exact"
  | .boundedError _ _ => "bounded-error (|impl - exact| <= atol + rtol * |exact|)"
  | .idealReal => "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"

/-- Type-level separation: bounded numerical equivalence is NEVER bit-exact IEEE-754 equivalence. -/
theorem boundedError_ne_bitExact (atol rtol : Rat) :
    BoundedEquivTier.boundedError atol rtol ≠ BoundedEquivTier.bitExact := by
  intro h
  cases h

/-- Type-level separation: bounded numerical equivalence is NEVER unrounded ideal-real equivalence. -/
theorem boundedError_ne_idealReal (atol rtol : Rat) :
    BoundedEquivTier.boundedError atol rtol ≠ BoundedEquivTier.idealReal := by
  intro h
  cases h

/-- Label separation between `boundedError` and `bitExact`. -/
theorem boundedError_label_ne_bitExact (atol rtol : Rat) :
    (BoundedEquivTier.boundedError atol rtol).label ≠ BoundedEquivTier.bitExact.label := by
  simp [BoundedEquivTier.label]

/-- Label separation between `boundedError` and `idealReal`. -/
theorem boundedError_label_ne_idealReal (atol rtol : Rat) :
    (BoundedEquivTier.boundedError atol rtol).label ≠ BoundedEquivTier.idealReal.label := by
  simp [BoundedEquivTier.label]

end AIRLean.Prove
