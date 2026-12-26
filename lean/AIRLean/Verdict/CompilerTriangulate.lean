/-! # Stage D 3-Way Compiler & `[[function_constant]]` Triangulation Decider -/

namespace AIRLean.Verdict.CompilerTriangulate

structure TriangulatePrecond where
  taintFree : Bool
  ubFree : Bool
  deterministic3x : Bool
  exactOutput : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def TriangulatePrecond.ok (p : TriangulatePrecond) : Bool :=
  p.taintFree && p.ubFree && p.deterministic3x && p.exactOutput

structure TriangulateInput where
  precond : TriangulatePrecond
  leanHash : String
  optGpuHash : String
  unoptGpuHash : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure FcTriangulateInput where
  precond : TriangulatePrecond
  leanHash : String
  fcGpuHash : String
  constGpuHash : String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TriangulateVerdict where
  | agree | agxCompilerMiscompile | fcSpecializationMiscompile
  | evaluatorDrift | inconclusive | insufficientPrecond
  deriving Repr, BEq, DecidableEq, Inhabited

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

def triangulate (inp : TriangulateInput) : TriangulateVerdict :=
  triangulateCore .agxCompilerMiscompile inp.precond.ok inp.leanHash inp.optGpuHash inp.unoptGpuHash

def triangulateFc (inp : FcTriangulateInput) : TriangulateVerdict :=
  triangulateCore .fcSpecializationMiscompile inp.precond.ok inp.leanHash inp.fcGpuHash inp.constGpuHash

/-! ## Specification Predicates & Proved Theorems -/

def IsInsufficientPrecond (inp : TriangulateInput) : Prop := inp.precond.ok = false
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
  cases ok <;> simp [hm1.symm] <;> grind

theorem triangulate_miscompile_witness (inp : TriangulateInput) :
    triangulate inp = .agxCompilerMiscompile ↔
      (inp.precond.ok = true ∧ inp.unoptGpuHash = inp.leanHash ∧ inp.optGpuHash ≠ inp.leanHash) :=
  triangulateCore_miscompile_iff (by decide) (by decide) (by decide) (by decide) ..

theorem triangulate_agree_iff (inp : TriangulateInput) :
    triangulate inp = .agree ↔ IsAgree inp := by
  unfold triangulate triangulateCore IsAgree; cases h : inp.precond.ok <;> simp [h] <;> grind

theorem triangulate_evaluator_drift_iff (inp : TriangulateInput) :
    triangulate inp = .evaluatorDrift ↔ IsEvaluatorDrift inp := by
  unfold triangulate triangulateCore IsEvaluatorDrift; cases h : inp.precond.ok <;> simp [h] <;> grind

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
  unfold IsAgree IsAgxMiscompile IsEvaluatorDrift IsInsufficientPrecond IsInconclusive; grind

theorem triangulateFc_miscompile_witness (inp : FcTriangulateInput) :
    triangulateFc inp = .fcSpecializationMiscompile ↔
      (inp.precond.ok = true ∧ inp.constGpuHash = inp.leanHash ∧ inp.fcGpuHash ≠ inp.leanHash) :=
  triangulateCore_miscompile_iff (by decide) (by decide) (by decide) (by decide) ..

theorem triangulate_precond_fail_safe (inp : TriangulateInput) (h : inp.precond.ok = false) :
    triangulate inp = .insufficientPrecond := by simp [triangulate, triangulateCore, h]

theorem triangulateFc_precond_fail_safe (inp : FcTriangulateInput) (h : inp.precond.ok = false) :
    triangulateFc inp = .insufficientPrecond := by simp [triangulateFc, triangulateCore, h]

end AIRLean.Verdict.CompilerTriangulate
