/-!
# Stage D 3-Way Compiler & `[[function_constant]]` Specialization Triangulation Decider

Given exact, taint-free, UB-free, 3x-deterministic output byte digests:
* 3-Way optimization triangulation: `(leanHash, optGpuHash, unoptGpuHash)` (`-O2` GPU vs `-O0` GPU
  vs Lean reference evaluator).
* `[[function_constant]]` specialization triangulation: `(leanHash, fcGpuHash, constGpuHash)`.

Cleanly classifies:
* `agx-compiler-miscompile`: exact agreement between `-O0` GPU and Lean, and disagreement with `-O2` GPU.
* `fc-specialization-miscompile`: exact agreement between constant-folded GPU and Lean, and
  disagreement with `[[function_constant]]`-specialized GPU.
* `evaluator-drift`: both GPU configurations agree with each other, yet disagree with Lean.
* `agree`: all three digests agree.
* `inconclusive`: non-triangulable divergence (e.g., `-O0` disagrees with Lean and `-O2`).
* `insufficient-precond`: required exact/taint-free/UB-free/3x-deterministic preconditions not met.

## Proved Theorems
* `triangulate_disjoint`: every pair of classification predicates is mutually exclusive.
* `triangulate_miscompile_witness`: `agx-compiler-miscompile` holds iff all preconditions hold,
  `unoptGpuHash = leanHash`, and `optGpuHash ≠ leanHash`.
* `triangulateFc_miscompile_witness`: `fc-specialization-miscompile` holds iff all preconditions
  hold, `constGpuHash = leanHash`, and `fcGpuHash ≠ leanHash`.
* `triangulate_agree_iff`, `triangulate_evaluator_drift_iff`: exact bidirectional characterizations.
-/

namespace AIRLean.Verdict.CompilerTriangulate

/-- Mandatory Stage-D triangulation preconditions (zero-FP gate). -/
structure TriangulatePrecond where
  taintFree : Bool
  ubFree : Bool
  deterministic3x : Bool
  exactOutput : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- All preconditions hold. -/
def TriangulatePrecond.ok (p : TriangulatePrecond) : Bool :=
  p.taintFree && p.ubFree && p.deterministic3x && p.exactOutput

/-- Input digests for 3-way `-O2` vs `-O0` vs Lean triangulation. -/
structure TriangulateInput where
  precond : TriangulatePrecond
  leanHash : String
  optGpuHash : String
  unoptGpuHash : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Input digests for `[[function_constant]]` specialization triangulation. -/
structure FcTriangulateInput where
  precond : TriangulatePrecond
  leanHash : String
  fcGpuHash : String
  constGpuHash : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mutually exclusive Stage-D triangulation verdict. -/
inductive TriangulateVerdict where
  | agree
  | agxCompilerMiscompile
  | fcSpecializationMiscompile
  | evaluatorDrift
  | inconclusive
  | insufficientPrecond
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical rule/verdict string identifier. -/
def TriangulateVerdict.toString : TriangulateVerdict → String
  | .agree => "agree"
  | .agxCompilerMiscompile => "agx-compiler-miscompile"
  | .fcSpecializationMiscompile => "fc-specialization-miscompile"
  | .evaluatorDrift => "evaluator-drift"
  | .inconclusive => "inconclusive"
  | .insufficientPrecond => "insufficient-precond"

instance : ToString TriangulateVerdict := ⟨TriangulateVerdict.toString⟩

/-- 3-way (`-O2` GPU vs `-O0` GPU vs Lean) compiler triangulation decider. -/
def triangulate (inp : TriangulateInput) : TriangulateVerdict :=
  if !inp.precond.ok then
    .insufficientPrecond
  else if inp.optGpuHash == inp.leanHash && inp.unoptGpuHash == inp.leanHash then
    .agree
  else if inp.unoptGpuHash == inp.leanHash && inp.optGpuHash != inp.leanHash then
    .agxCompilerMiscompile
  else if inp.optGpuHash == inp.unoptGpuHash && inp.optGpuHash != inp.leanHash then
    .evaluatorDrift
  else
    .inconclusive

/-- `[[function_constant]]` specialization triangulation decider. -/
def triangulateFc (inp : FcTriangulateInput) : TriangulateVerdict :=
  if !inp.precond.ok then
    .insufficientPrecond
  else if inp.fcGpuHash == inp.leanHash && inp.constGpuHash == inp.leanHash then
    .agree
  else if inp.constGpuHash == inp.leanHash && inp.fcGpuHash != inp.leanHash then
    .fcSpecializationMiscompile
  else if inp.fcGpuHash == inp.constGpuHash && inp.fcGpuHash != inp.leanHash then
    .evaluatorDrift
  else
    .inconclusive

/-! ## Specification Predicates & Proved Theorems -/

def IsInsufficientPrecond (inp : TriangulateInput) : Prop :=
  inp.precond.ok = false

def IsAgree (inp : TriangulateInput) : Prop :=
  inp.precond.ok = true ∧ inp.optGpuHash = inp.leanHash ∧ inp.unoptGpuHash = inp.leanHash

def IsAgxMiscompile (inp : TriangulateInput) : Prop :=
  inp.precond.ok = true ∧ inp.unoptGpuHash = inp.leanHash ∧ inp.optGpuHash ≠ inp.leanHash

def IsEvaluatorDrift (inp : TriangulateInput) : Prop :=
  inp.precond.ok = true ∧ inp.optGpuHash = inp.unoptGpuHash ∧ inp.optGpuHash ≠ inp.leanHash

def IsInconclusive (inp : TriangulateInput) : Prop :=
  inp.precond.ok = true ∧ inp.unoptGpuHash ≠ inp.leanHash ∧ inp.optGpuHash ≠ inp.unoptGpuHash

/-- Every `agx-compiler-miscompile` verdict requires satisfied preconditions, exact agreement
between `-O0` GPU and Lean, and disagreement with `-O2` GPU (and conversely). -/
theorem triangulate_miscompile_witness (inp : TriangulateInput) :
    triangulate inp = .agxCompilerMiscompile ↔
      (inp.precond.ok = true ∧ inp.unoptGpuHash = inp.leanHash ∧ inp.optGpuHash ≠ inp.leanHash) := by
  unfold triangulate
  cases hok : inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ho : inp.optGpuHash = inp.leanHash
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · simp [ho, hu]
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · by_cases heq : inp.optGpuHash = inp.unoptGpuHash
        · simp [hu, heq]
        · simp [ho, hu, heq]

/-- Bidirectional characterization of `agree`. -/
theorem triangulate_agree_iff (inp : TriangulateInput) :
    triangulate inp = .agree ↔ IsAgree inp := by
  unfold triangulate IsAgree
  cases hok : inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ho : inp.optGpuHash = inp.leanHash
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · simp [ho, hu]
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · by_cases heq : inp.optGpuHash = inp.unoptGpuHash
        · simp [hu, heq]
        · simp [ho, hu, heq]

/-- Bidirectional characterization of `evaluator-drift`. -/
theorem triangulate_evaluator_drift_iff (inp : TriangulateInput) :
    triangulate inp = .evaluatorDrift ↔ IsEvaluatorDrift inp := by
  unfold triangulate IsEvaluatorDrift
  cases hok : inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ho : inp.optGpuHash = inp.leanHash
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · simp [ho, hu]
    · by_cases hu : inp.unoptGpuHash = inp.leanHash
      · simp [ho, hu]
      · by_cases heq : inp.optGpuHash = inp.unoptGpuHash
        · simp [hu, heq]
        · simp [ho, hu, heq]

/-- Mutual exclusivity (disjointness) of all triangulation verdict classifications. -/
theorem triangulate_disjoint (inp : TriangulateInput) :
    (¬ (IsAgree inp ∧ IsAgxMiscompile inp)) ∧
    (¬ (IsAgree inp ∧ IsEvaluatorDrift inp)) ∧
    (¬ (IsAgxMiscompile inp ∧ IsEvaluatorDrift inp)) ∧
    (¬ (IsInsufficientPrecond inp ∧ IsAgree inp)) ∧
    (¬ (IsInsufficientPrecond inp ∧ IsAgxMiscompile inp)) ∧
    (¬ (IsInsufficientPrecond inp ∧ IsEvaluatorDrift inp)) ∧
    (¬ (IsInconclusive inp ∧ IsAgree inp)) ∧
    (¬ (IsInconclusive inp ∧ IsAgxMiscompile inp)) ∧
    (¬ (IsInconclusive inp ∧ IsEvaluatorDrift inp)) := by
  unfold IsAgree IsAgxMiscompile IsEvaluatorDrift IsInsufficientPrecond IsInconclusive
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, ho, _⟩, ⟨_, _, hne⟩⟩; exact hne ho
  · rintro ⟨⟨_, ho, _⟩, ⟨_, _, hne⟩⟩; exact hne ho
  · rintro ⟨⟨_, hu, hne⟩, ⟨_, heq, _⟩⟩; exact hne (heq.trans hu)
  · rintro ⟨hf, ⟨ht, _⟩⟩; rw [hf] at ht; cases ht
  · rintro ⟨hf, ⟨ht, _⟩⟩; rw [hf] at ht; cases ht
  · rintro ⟨hf, ⟨ht, _⟩⟩; rw [hf] at ht; cases ht
  · rintro ⟨⟨_, hune, _⟩, ⟨_, _, hu⟩⟩; exact hune hu
  · rintro ⟨⟨_, hune, _⟩, ⟨_, hu, _⟩⟩; exact hune hu
  · rintro ⟨⟨_, _, hne⟩, ⟨_, heq, _⟩⟩; exact hne heq

/-- Every `fc-specialization-miscompile` verdict requires satisfied preconditions, exact agreement
between the constant-folded GPU and Lean, and disagreement with the `[[function_constant]]` GPU. -/
theorem triangulateFc_miscompile_witness (inp : FcTriangulateInput) :
    triangulateFc inp = .fcSpecializationMiscompile ↔
      (inp.precond.ok = true ∧ inp.constGpuHash = inp.leanHash ∧ inp.fcGpuHash ≠ inp.leanHash) := by
  unfold triangulateFc
  cases hok : inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hf : inp.fcGpuHash = inp.leanHash
    · by_cases hc : inp.constGpuHash = inp.leanHash
      · simp [hf, hc]
      · simp [hf, hc]
    · by_cases hc : inp.constGpuHash = inp.leanHash
      · simp [hf, hc]
      · by_cases heq : inp.fcGpuHash = inp.constGpuHash
        · simp [hc, heq]
        · simp [hf, hc, heq]

/-- Precondition failure always yields `insufficientPrecond` (never a false miscompile). -/
theorem triangulate_precond_fail_safe (inp : TriangulateInput) (h : inp.precond.ok = false) :
    triangulate inp = .insufficientPrecond := by
  simp [triangulate, h]

/-- Precondition failure in `triangulateFc` always yields `insufficientPrecond`. -/
theorem triangulateFc_precond_fail_safe (inp : FcTriangulateInput) (h : inp.precond.ok = false) :
    triangulateFc inp = .insufficientPrecond := by
  simp [triangulateFc, h]

end AIRLean.Verdict.CompilerTriangulate
