import AIRLean.IR.Syntax
import AIRLean.Fuzz.Check
import AIRLean.Nan.FastMathDivDefs

/-!
# Catastrophic Cancellation & Absorption Witness Certifier (`Nan/CancelCert.lean`)

Exact rational certifier and soundness proofs for catastrophic cancellation (`checkCancelWitness`),
absorption (`checkAbsorptionWitness`), and naive variance refutation (`exactVariance`,
`negativeVariance_refutes_exact`, `checkVarianceRefutation`).
-/

namespace AIRLean.Nan.CancelCert

open AIRLean.IR (FKind)
open AIRLean.Fuzz (pow2 flog2)
export AIRLean.Nan.FastMathDiv (precBits eminExp ulpSpacing)

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  have : 0 ≤ x ∨ 0 ≤ -x := by grind
  rcases this with h | h <;> have := Rat.mul_nonneg h h <;> grind

private theorem rat_len_pos (x : Rat) (rest : List Rat) : (0 : Rat) < ((x :: rest).length : Rat) := by
  simp only [List.length_cons]
  simpa using (Rat.natCast_lt_natCast (a := 0) (b := rest.length + 1)).mpr (Nat.succ_pos _)

/-! ## 1. Catastrophic Cancellation Certifier -/

structure CancelWitness where
  format : FKind
  a : Rat
  b : Rat
  k : Nat
  got : Option Rat := none
  tol : Option Rat := none
  deriving BEq, DecidableEq, Repr, Inhabited

def checkCancelWitness (w : CancelWitness) : Bool :=
  let dom := max w.a.abs w.b.abs
  let core := decide (1 ≤ w.k) && decide (w.a * w.b < 0) && decide (0 < dom) &&
    decide ((2 : Rat) ^ w.k * (w.a + w.b).abs ≤ dom)
  let errOk := match w.got, w.tol with
    | some g, some t => decide (t < (g - (w.a + w.b)).abs)
    | _, _ => true
  core && errOk

theorem cancelWitness_sound {w : CancelWitness} (h : checkCancelWitness w = true) :
    1 ≤ w.k ∧ w.a * w.b < 0 ∧ 0 < max w.a.abs w.b.abs ∧
    (2 : Rat) ^ w.k * (w.a + w.b).abs ≤ max w.a.abs w.b.abs ∧
    (∀ g t, w.got = some g → w.tol = some t → t < (g - (w.a + w.b)).abs) := by
  simp only [checkCancelWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hk, hsign⟩, hdom⟩, hcancel⟩, herr⟩
  exact ⟨hk, hsign, hdom, hcancel, fun g t hg ht => by rw [hg, ht] at herr; exact decide_eq_true_eq.mp herr⟩

/-! ## 2. Absorption Certifier -/

def absorptionHalfStep (fk : FKind) (a b : Rat) : Rat :=
  let u := ulpSpacing fk a
  if a * b < 0 then u / 4 else u / 2

structure AbsorptionWitness where
  format : FKind
  a : Rat
  b : Rat
  got : Rat
  deriving BEq, DecidableEq, Repr, Inhabited

def checkAbsorptionWitness (w : AbsorptionWitness) : Bool :=
  decide (w.a ≠ 0) && decide (w.b ≠ 0) && decide (w.got = w.a) &&
  decide (w.b.abs < absorptionHalfStep w.format w.a w.b)

theorem absorptionWitness_sound {w : AbsorptionWitness} (h : checkAbsorptionWitness w = true) :
    w.a ≠ 0 ∧ w.b ≠ 0 ∧ w.got = w.a ∧ w.got ≠ w.a + w.b ∧
    (w.got - (w.a + w.b)).abs = w.b.abs ∧ w.b.abs < absorptionHalfStep w.format w.a w.b := by
  simp only [checkAbsorptionWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hgot⟩, hrad⟩
  refine ⟨ha, hb, hgot, by grind, ?_, hrad⟩
  rw [hgot, show w.a - (w.a + w.b) = -w.b by grind]; simp [Rat.abs]; split <;> split <;> grind

/-! ## 3. Exact Sample Variance and Negative-Variance Refutation -/

def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

def exactMean (xs : List Rat) : Rat :=
  if xs.isEmpty then 0 else sumRat xs / (xs.length : Rat)

def exactSecondMoment (xs : List Rat) : Rat :=
  if xs.isEmpty then 0 else sumRat (xs.map fun x => x * x) / (xs.length : Rat)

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
    have _ := rat_sq_nonneg (x - mu); have _ := sumRat_sq_dev_nonneg mu xs; grind

private theorem sumRat_sq_dev_expand (mu : Rat) :
    ∀ xs : List Rat,
      sumRat (xs.map fun x => (x - mu) * (x - mu)) =
      sumRat (xs.map fun x => x * x) - 2 * mu * sumRat xs + (xs.length : Rat) * (mu * mu)
  | [] => by simp [sumRat]; grind
  | x :: xs => by
    simp only [List.map_cons, sumRat, List.length_cons, Rat.natCast_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [sumRat_sq_dev_expand mu xs, h1]; grind

theorem exactVariance_nonneg (xs : List Rat) : (0 : Rat) ≤ exactVariance xs := by
  cases xs with
  | nil => simp [exactVariance]
  | cons x rest =>
    simp only [exactVariance, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact Rat.mul_nonneg (sumRat_sq_dev_nonneg _ _) (Rat.le_of_lt (Rat.inv_pos.mpr (rat_len_pos x rest)))

theorem exactVariance_eq_secondMoment_sub_sq (xs : List Rat) :
    exactVariance xs = exactSecondMoment xs - exactMean xs * exactMean xs := by
  cases xs with
  | nil => simp [exactVariance, exactSecondMoment, exactMean]; grind
  | cons x rest =>
    have hlenPos := rat_len_pos x rest
    have hlenNe : ((x :: rest).length : Rat) ≠ 0 := by grind
    have hcancel := Rat.mul_inv_cancel _ hlenNe
    simp only [exactVariance, exactSecondMoment, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [sumRat_sq_dev_expand (exactMean (x :: rest)) (x :: rest)]
    have hmu : sumRat (x :: rest) = ((x :: rest).length : Rat) * exactMean (x :: rest) := by
      simp only [exactMean, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Rat.div_def]
      calc sumRat (x :: rest) = sumRat (x :: rest) * (((x :: rest).length : Rat) * ((x :: rest).length : Rat)⁻¹) := by rw [hcancel]; grind
        _ = ((x :: rest).length : Rat) * (sumRat (x :: rest) * ((x :: rest).length : Rat)⁻¹) := by grind
    rw [hmu]; simp only [Rat.div_def]
    calc _ = sumRat ((x :: rest).map fun x => x * x) * ((x :: rest).length : Rat)⁻¹ -
              (exactMean (x :: rest) * exactMean (x :: rest)) * (((x :: rest).length : Rat) * ((x :: rest).length : Rat)⁻¹) := by grind
      _ = _ := by rw [hcancel]; grind

theorem negativeVariance_refutes_exact (xs : List Rat) {computedVar : Rat}
    (hneg : computedVar < 0) :
    computedVar ≠ exactVariance xs ∧
    -computedVar ≤ (computedVar - exactVariance xs).abs ∧
    0 < (computedVar - exactVariance xs).abs := by
  have hv := exactVariance_nonneg xs
  have habs : (computedVar - exactVariance xs).abs = exactVariance xs - computedVar := by
    simp [Rat.abs]; split <;> grind
  exact ⟨by grind, by rw [habs]; grind, by rw [habs]; grind⟩

def checkVarianceRefutation (xs : List Rat) (computedVar tol : Rat) : Bool :=
  decide (computedVar < 0) || (decide (0 ≤ tol) && decide (tol < (computedVar - exactVariance xs).abs))

theorem checkVarianceRefutation_sound {xs : List Rat} {computedVar tol : Rat}
    (h : checkVarianceRefutation xs computedVar tol = true) :
    computedVar ≠ exactVariance xs ∧
    (computedVar < 0 ∨ (0 ≤ tol ∧ tol < (computedVar - exactVariance xs).abs)) := by
  simp only [checkVarianceRefutation, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hneg | ⟨htol, herr⟩
  · exact ⟨(negativeVariance_refutes_exact xs hneg).1, .inl hneg⟩
  · exact ⟨fun heq => by subst heq; simp [Rat.abs] at herr; grind, .inr ⟨htol, herr⟩⟩

end AIRLean.Nan.CancelCert
