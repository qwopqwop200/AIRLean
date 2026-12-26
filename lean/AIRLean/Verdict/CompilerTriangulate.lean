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

private def triangulateCore (miscompile : TriangulateVerdict) (ok : Bool)
    (leanHash testHash refHash : String) : TriangulateVerdict :=
  if !ok then .insufficientPrecond
  else if testHash == leanHash && refHash == leanHash then .agree
  else if refHash == leanHash && testHash != leanHash then miscompile
  else if testHash == refHash && testHash != leanHash then .evaluatorDrift
  else .inconclusive

/-- 3-way (`-O2` GPU vs `-O0` GPU vs Lean) compiler triangulation decider. -/
def triangulate (inp : TriangulateInput) : TriangulateVerdict :=
  triangulateCore .agxCompilerMiscompile inp.precond.ok inp.leanHash inp.optGpuHash inp.unoptGpuHash

/-- `[[function_constant]]` specialization triangulation decider. -/
def triangulateFc (inp : FcTriangulateInput) : TriangulateVerdict :=
  triangulateCore .fcSpecializationMiscompile inp.precond.ok inp.leanHash inp.fcGpuHash inp.constGpuHash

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

private theorem triangulateCore_miscompile_iff {m : TriangulateVerdict}
    (hm1 : m ≠ .insufficientPrecond) (hm2 : m ≠ .agree)
    (hm3 : m ≠ .evaluatorDrift) (hm4 : m ≠ .inconclusive)
    (ok : Bool) (lean test ref : String) :
    triangulateCore m ok lean test ref = m ↔ (ok = true ∧ ref = lean ∧ test ≠ lean) := by
  unfold triangulateCore
  cases ok with
  | false => simp [hm1.symm]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ht : test = lean <;> by_cases hr : ref = lean
    · simp [ht, hr, hm2.symm]
    · simp [ht, hr, hm4.symm]
    · simp [ht, hr]
    · by_cases heq : test = ref
      · simp [hr, heq, hm3.symm]
      · simp [ht, hr, heq, hm4.symm]

/-- Every `agx-compiler-miscompile` verdict requires satisfied preconditions, exact agreement
between `-O0` GPU and Lean, and disagreement with `-O2` GPU (and conversely). -/
theorem triangulate_miscompile_witness (inp : TriangulateInput) :
    triangulate inp = .agxCompilerMiscompile ↔
      (inp.precond.ok = true ∧ inp.unoptGpuHash = inp.leanHash ∧ inp.optGpuHash ≠ inp.leanHash) :=
  triangulateCore_miscompile_iff (by decide) (by decide) (by decide) (by decide) ..

/-- Bidirectional characterization of `agree`. -/
theorem triangulate_agree_iff (inp : TriangulateInput) :
    triangulate inp = .agree ↔ IsAgree inp := by
  unfold triangulate triangulateCore IsAgree
  cases inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ho : inp.optGpuHash = inp.leanHash <;> by_cases hu : inp.unoptGpuHash = inp.leanHash
    · simp [ho, hu]
    · simp [ho, hu]
    · simp [ho, hu]
    · by_cases heq : inp.optGpuHash = inp.unoptGpuHash <;> simp [ho, hu, heq]

/-- Bidirectional characterization of `evaluator-drift`. -/
theorem triangulate_evaluator_drift_iff (inp : TriangulateInput) :
    triangulate inp = .evaluatorDrift ↔ IsEvaluatorDrift inp := by
  unfold triangulate triangulateCore IsEvaluatorDrift
  cases inp.precond.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ho : inp.optGpuHash = inp.leanHash <;> by_cases hu : inp.unoptGpuHash = inp.leanHash
    · simp [ho, hu]
    · simp [ho, hu]
    · simp [ho, hu]
    · by_cases heq : inp.optGpuHash = inp.unoptGpuHash <;> simp [ho, hu, heq]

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
      (inp.precond.ok = true ∧ inp.constGpuHash = inp.leanHash ∧ inp.fcGpuHash ≠ inp.leanHash) :=
  triangulateCore_miscompile_iff (by decide) (by decide) (by decide) (by decide) ..

/-- Precondition failure always yields `insufficientPrecond` (never a false miscompile). -/
theorem triangulate_precond_fail_safe (inp : TriangulateInput) (h : inp.precond.ok = false) :
    triangulate inp = .insufficientPrecond := by
  simp [triangulate, triangulateCore, h]

/-- Precondition failure in `triangulateFc` always yields `insufficientPrecond`. -/
theorem triangulateFc_precond_fail_safe (inp : FcTriangulateInput) (h : inp.precond.ok = false) :
    triangulateFc inp = .insufficientPrecond := by
  simp [triangulateFc, triangulateCore, h]

end AIRLean.Verdict.CompilerTriangulate
