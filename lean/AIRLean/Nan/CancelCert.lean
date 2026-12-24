import AIRLean.IR.Syntax
import AIRLean.Fuzz.Check

/-!
# Catastrophic Cancellation & Absorption Witness Certifier (`Nan/CancelCert.lean`)

Pure Lean exact rational/dyadic certifier for three pervasive numerical-instability classes:
1. **Catastrophic cancellation (`CancelWitness` / `checkCancelWitness`)**:
   `|a + b| ≪ max(|a|, |b|)` losing at least `k` leading mantissa bits
   (`2^k * |a + b| ≤ max(|a|, |b|)` with opposite-sign nonzero operands `a * b < 0`).
2. **Absorption (`AbsorptionWitness` / `checkAbsorptionWitness`)**:
   `round(a + b) = a` while `b ≠ 0` (e.g., EMA / optimizer weight updates where `|b|` lies strictly
   below half the neighbor spacing at `a`, causing 100% of the update `b` to be silently dropped).
3. **Naive variance refutation (`exactVariance` / `negativeVariance_refutes_exact`)**:
   Proves `exactVariance xs = exactSecondMoment xs - (exactMean xs)^2 ≥ 0` over exact `Rat`, so
   any negative computed variance (`computedVar < 0`) strictly refutes exact arithmetic.

## Headline theorems
* `cancelWitness_sound` — verified cancellation witness guarantees opposite signs and `≥ k` bits
  of magnitude loss (`2^k * |a + b| ≤ max(|a|, |b|)`)
* `absorptionWitness_sound` — verified absorption witness guarantees `b ≠ 0`, `got = a`,
  `got ≠ a + b`, and `|b|` strictly below the format's half-spacing step at `a`
* `exactVariance_nonneg` — exact sample variance is always `≥ 0`
* `negativeVariance_refutes_exact` — any negative computed variance strictly differs from
  `exactVariance xs` for every sample list `xs`
-/

namespace AIRLean.Nan.CancelCert

open AIRLean.IR (FKind)
open AIRLean.Fuzz (pow2 flog2)

/-! ## Local rational helper lemmas -/

private theorem rat_abs_nonneg (x : Rat) : (0 : Rat) ≤ x.abs := Rat.abs_nonneg

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hm := Rat.mul_nonneg hn hn
    grind

/-! ## 1. Catastrophic Cancellation Certifier -/

/-- Witness of catastrophic cancellation in `a + b` (for `fsub a b`, pass `(a, -b)`):
* `a`, `b`: exact operand values
* `k`: minimum number of leading significand bits cancelled (`k ≥ 1`)
* `got`: optional rounded result produced by the kernel
* `tol`: optional absolute error threshold (`|got - (a + b)| > tol`) -/
structure CancelWitness where
  format : FKind
  a : Rat
  b : Rat
  k : Nat
  got : Option Rat := none
  tol : Option Rat := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact rational verifier for catastrophic cancellation:
checks `k ≥ 1`, opposite-sign nonzero operands (`a * b < 0`), positive dominant magnitude,
and `2^k * |a + b| ≤ max(|a|, |b|)` (losing at least `k` leading bits).
When both `got` and `tol` are provided, also requires `|got - (a + b)| > tol`. -/
def checkCancelWitness (w : CancelWitness) : Bool :=
  let dom := max w.a.abs w.b.abs
  let core :=
    decide (1 ≤ w.k) &&
    decide (w.a * w.b < 0) &&
    decide (0 < dom) &&
    decide ((2 : Rat) ^ w.k * (w.a + w.b).abs ≤ dom)
  let errOk := match w.got, w.tol with
    | some g, some t => decide (t < (g - (w.a + w.b)).abs)
    | _, _ => true
  core && errOk

/-- **Soundness of `checkCancelWitness`**: an accepted cancellation witness has opposite-sign
operands with positive dominant magnitude, loses at least `k ≥ 1` bits of significance
(`2^k * |a + b| ≤ max(|a|, |b|)`), and if `(got, tol)` are given, exceeds `tol`. -/
theorem cancelWitness_sound {w : CancelWitness} (h : checkCancelWitness w = true) :
    1 ≤ w.k ∧
    w.a * w.b < 0 ∧
    0 < max w.a.abs w.b.abs ∧
    (2 : Rat) ^ w.k * (w.a + w.b).abs ≤ max w.a.abs w.b.abs ∧
    (∀ g t, w.got = some g → w.tol = some t → t < (g - (w.a + w.b)).abs) := by
  unfold checkCancelWitness at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hk, hsign⟩, hdom⟩, hcancel⟩, herr⟩
  refine ⟨hk, hsign, hdom, hcancel, ?_⟩
  intro g t hg ht
  rw [hg, ht] at herr
  exact decide_eq_true_eq.mp herr

/-! ## 2. Absorption Certifier (`round(a + b) == a` while `b ≠ 0`) -/

/-- Significand precision `p` (including hidden bit) of IEEE-754 format `fk`. -/
def precBits : FKind → Nat
  | .half => 11
  | .bfloat => 8
  | .float => 24
  | .double => 53

/-- Minimum normal exponent `emin` of IEEE-754 format `fk`. -/
def eminExp : FKind → Int
  | .half => -14
  | .bfloat => -126
  | .float => -126
  | .double => -1022

/-- Exact ULP spacing `2^(max(⌊log₂|a|⌋, emin) - p + 1)` of format `fk` at `a`. -/
def ulpSpacing (fk : FKind) (a : Rat) : Rat :=
  let e : Int := if pow2 (eminExp fk) ≤ a.abs then flog2 a.abs else eminExp fk
  pow2 (e - (precBits fk : Int) + 1)

/-- Conservative strict half-spacing threshold below which ANY round-to-nearest mode maps
`a + b` back to `a` (accounting for the half-ULP lower binade step when `|a|` is an exact
power of 2 and `b` has opposite sign to `a`, where the lower neighbor is `ulp/2` away and its
midpoint is `ulp/4` away). -/
def absorptionHalfStep (fk : FKind) (a b : Rat) : Rat :=
  let u := ulpSpacing fk a
  if a * b < 0 then u / 4 else u / 2

/-- Witness of floating-point absorption in `a + b` (e.g., EMA or optimizer weight update):
`got = a` even though `b ≠ 0` and `|b| < absorptionHalfStep format a b`. -/
structure AbsorptionWitness where
  format : FKind
  a : Rat
  b : Rat
  got : Rat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact rational verifier for floating-point absorption (`round(a + b) == a` while `b ≠ 0`). -/
def checkAbsorptionWitness (w : AbsorptionWitness) : Bool :=
  decide (w.a ≠ 0) &&
  decide (w.b ≠ 0) &&
  decide (w.got = w.a) &&
  decide (w.b.abs < absorptionHalfStep w.format w.a w.b)

/-- **Soundness of `checkAbsorptionWitness`**: an accepted absorption witness proves that
a nonzero update `b ≠ 0` was completely absorbed (`got = a`, so `got ≠ a + b` and the
exact error `|got - (a + b)| = |b| > 0` equals 100% of the update), with `|b|` strictly
within the format's rounding absorption radius at `a`. -/
theorem absorptionWitness_sound {w : AbsorptionWitness} (h : checkAbsorptionWitness w = true) :
    w.a ≠ 0 ∧
    w.b ≠ 0 ∧
    w.got = w.a ∧
    w.got ≠ w.a + w.b ∧
    (w.got - (w.a + w.b)).abs = w.b.abs ∧
    w.b.abs < absorptionHalfStep w.format w.a w.b := by
  unfold checkAbsorptionWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hgot⟩, hrad⟩
  refine ⟨ha, hb, hgot, ?_, ?_, hrad⟩
  · intro heq
    rw [hgot] at heq
    have : w.b = 0 := by grind
    exact hb this
  · rw [hgot]
    have hdiff : w.a - (w.a + w.b) = -w.b := by grind
    rw [hdiff]
    unfold Rat.abs
    by_cases hpos : 0 ≤ w.b
    · have hne : ¬ (0 ≤ -w.b) := by grind
      simp [hpos, hne]
    · have hnp : 0 ≤ -w.b := by grind
      simp [hpos, hnp]

/-! ## 3. Exact Sample Variance and Negative-Variance Refutation -/

/-- Exact rational sum of a list of rationals. -/
def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

/-- Exact rational mean `E[x] = (1/n) * ∑ x_i` (0 on empty list). -/
def exactMean (xs : List Rat) : Rat :=
  if xs.isEmpty then 0 else sumRat xs / (xs.length : Rat)

/-- Exact rational second moment `E[x^2] = (1/n) * ∑ x_i^2` (0 on empty list). -/
def exactSecondMoment (xs : List Rat) : Rat :=
  if xs.isEmpty then 0 else sumRat (xs.map fun x => x * x) / (xs.length : Rat)

/-- Exact rational sample variance `Var(x) = (1/n) * ∑ (x_i - μ)^2` (0 on empty list). -/
def exactVariance (xs : List Rat) : Rat :=
  if xs.isEmpty then 0
  else
    let mu := exactMean xs
    sumRat (xs.map fun x => (x - mu) * (x - mu)) / (xs.length : Rat)

private theorem sumRat_sq_dev_nonneg (mu : Rat) :
    ∀ xs : List Rat, 0 ≤ sumRat (xs.map fun x => (x - mu) * (x - mu))
  | [] => by simp [sumRat]
  | x :: xs => by
    simp only [List.map_cons, sumRat]
    have h1 : 0 ≤ (x - mu) * (x - mu) := rat_sq_nonneg (x - mu)
    have h2 := sumRat_sq_dev_nonneg mu xs
    grind

private theorem sumRat_sq_dev_expand (mu : Rat) :
    ∀ xs : List Rat,
      sumRat (xs.map fun x => (x - mu) * (x - mu)) =
      sumRat (xs.map fun x => x * x) - 2 * mu * sumRat xs + (xs.length : Rat) * (mu * mu)
  | [] => by simp [sumRat]; grind
  | x :: xs => by
    simp only [List.map_cons, sumRat, List.length_cons, Rat.natCast_add]
    rw [sumRat_sq_dev_expand mu xs]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]
    grind

/-- Exact sample variance is always non-negative (`0 ≤ exactVariance xs`) for every list `xs`. -/
theorem exactVariance_nonneg (xs : List Rat) : (0 : Rat) ≤ exactVariance xs := by
  unfold exactVariance
  cases xs with
  | nil => simp
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hnum := sumRat_sq_dev_nonneg (exactMean (x :: rest)) (x :: rest)
    have hlenPos : (0 : Rat) < ((x :: rest).length : Rat) := by
      simp only [List.length_cons]
      have hnat : (0 : Nat) < rest.length + 1 := Nat.succ_pos _
      simpa using (Rat.natCast_lt_natCast (a := 0) (b := rest.length + 1)).mpr hnat
    have hinv : (0 : Rat) ≤ (((x :: rest).length : Rat))⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr hlenPos)
    exact Rat.mul_nonneg hnum hinv

/-- Classic variance identity `Var(x) = E[x^2] - E[x]^2` over exact rationals. -/
theorem exactVariance_eq_secondMoment_sub_sq (xs : List Rat) :
    exactVariance xs = exactSecondMoment xs - exactMean xs * exactMean xs := by
  cases xs with
  | nil => simp [exactVariance, exactSecondMoment, exactMean]; grind
  | cons x rest =>
    have hlenPos : (0 : Rat) < ((x :: rest).length : Rat) := by
      simp only [List.length_cons]
      have hnat : (0 : Nat) < rest.length + 1 := Nat.succ_pos _
      simpa using (Rat.natCast_lt_natCast (a := 0) (b := rest.length + 1)).mpr hnat
    have hlenNe : ((x :: rest).length : Rat) ≠ 0 := by grind
    simp only [exactVariance, exactSecondMoment, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [sumRat_sq_dev_expand (exactMean (x :: rest)) (x :: rest)]
    have hmu : sumRat (x :: rest) = ((x :: rest).length : Rat) * exactMean (x :: rest) := by
      simp only [exactMean, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Rat.div_def]
      calc sumRat (x :: rest)
          = sumRat (x :: rest) * 1 := by grind
        _ = sumRat (x :: rest) * (((x :: rest).length : Rat) * ((x :: rest).length : Rat)⁻¹) := by
            rw [Rat.mul_inv_cancel _ hlenNe]
        _ = ((x :: rest).length : Rat) * (sumRat (x :: rest) * ((x :: rest).length : Rat)⁻¹) := by
            grind
    rw [hmu]
    simp only [Rat.div_def]
    have hcancel : ((x :: rest).length : Rat) * ((x :: rest).length : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ hlenNe
    calc (sumRat ((x :: rest).map fun x => x * x) -
            2 * exactMean (x :: rest) * (((x :: rest).length : Rat) * exactMean (x :: rest)) +
            ((x :: rest).length : Rat) * (exactMean (x :: rest) * exactMean (x :: rest))) *
          ((x :: rest).length : Rat)⁻¹
        = sumRat ((x :: rest).map fun x => x * x) * ((x :: rest).length : Rat)⁻¹ -
          (exactMean (x :: rest) * exactMean (x :: rest)) *
          (((x :: rest).length : Rat) * ((x :: rest).length : Rat)⁻¹) := by grind
      _ = sumRat ((x :: rest).map fun x => x * x) * ((x :: rest).length : Rat)⁻¹ -
          exactMean (x :: rest) * exactMean (x :: rest) := by rw [hcancel]; grind

/-- **Negative computed variance refutes exact arithmetic**: whenever a kernel (such as naive
one-pass `E[x^2] - E[x]^2` under catastrophic cancellation) produces `computedVar < 0`, it
strictly disagrees with `exactVariance xs` for EVERY sample vector `xs`, with error at least
`-computedVar > 0`. -/
theorem negativeVariance_refutes_exact (xs : List Rat) {computedVar : Rat}
    (hneg : computedVar < 0) :
    computedVar ≠ exactVariance xs ∧
    -computedVar ≤ (computedVar - exactVariance xs).abs ∧
    0 < (computedVar - exactVariance xs).abs := by
  have hv := exactVariance_nonneg xs
  have hdiffNeg : computedVar - exactVariance xs < 0 := by grind
  have habs : (computedVar - exactVariance xs).abs = exactVariance xs - computedVar := by
    unfold Rat.abs
    have hnot : ¬ (0 ≤ computedVar - exactVariance xs) := by grind
    simp [hnot]
    grind
  refine ⟨by grind, ?_, ?_⟩
  · rw [habs]; grind
  · rw [habs]; grind

/-- Executable verifier checking that `computedVar` refutes exact variance on `xs` either by
being negative (`computedVar < 0`) or by exceeding a non-negative tolerance `tol ≥ 0`
(`tol < |computedVar - exactVariance xs|`). -/
def checkVarianceRefutation (xs : List Rat) (computedVar tol : Rat) : Bool :=
  decide (computedVar < 0) || (decide (0 ≤ tol) && decide (tol < (computedVar - exactVariance xs).abs))

theorem checkVarianceRefutation_sound {xs : List Rat} {computedVar tol : Rat}
    (h : checkVarianceRefutation xs computedVar tol = true) :
    computedVar ≠ exactVariance xs ∧
    (computedVar < 0 ∨ (0 ≤ tol ∧ tol < (computedVar - exactVariance xs).abs)) := by
  unfold checkVarianceRefutation at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hneg | ⟨htol, herr⟩
  · exact ⟨(negativeVariance_refutes_exact xs hneg).1, Or.inl hneg⟩
  · refine ⟨?_, Or.inr ⟨htol, herr⟩⟩
    intro heq
    subst heq
    have h0 : (exactVariance xs - exactVariance xs).abs = 0 := by
      unfold Rat.abs; grind
    rw [h0] at herr
    grind

end AIRLean.Nan.CancelCert
