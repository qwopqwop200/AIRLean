import AIRLean.Overflow.AccumBoundsDefs

/-!
# Loop-carried integer reduction accumulator overflow bounds (`T1-4b`)

Inductive bound model for loop-carried 32-bit signed integer reduction accumulators such as
`i8 * i8 -> i32`, `i16 * i16 -> i32`, and `i32` sum reductions:

  `|acc_k| ≤ |acc_0| + k * maxStep`

Zero false positives by design:
* When `accumSafeSigned32B s = true`, `accumSafeSigned32B_sound` proves that NO signed 32-bit
  overflow can occur at any iteration `k ≤ s.tripCount`.
* When `accumExceedsSigned32B s = true`, `accumExceedsSigned32B_witness` exhibits a concrete
  extremal per-iteration step in `[s.stepLo, s.stepHi]` whose sum after `s.tripCount` iterations
  strictly exceeds `2^31 - 1` or falls strictly below `-2^31`.
* Accumulator overflow findings are strictly `SUSPECT` (`AccumVerdict.suspect`), never `DEFINITE`,
  unless backed by exact untainted witness replay (real kernel inputs may not hit extremal bounds).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-- Whether `v` lies inside signed 32-bit range `[-2^31, 2^31 - 1]`. -/
def inSigned32 (v : Int) : Prop := i32Min ≤ v ∧ v ≤ i32Max

/-- Well-formedness of an `IntAccumSpec`: `stepLo ≤ stepHi` and both endpoints satisfy `|·| ≤ maxStep`. -/
def IntAccumSpec.wf (s : IntAccumSpec) : Prop :=
  s.stepLo ≤ s.stepHi ∧ s.stepLo.natAbs ≤ s.maxStep ∧ s.stepHi.natAbs ≤ s.maxStep

/-! ### Soundness & Witness Theorems -/

/-- **Inductive magnitude bound**: `|acc_k| ≤ |acc_0| + k * maxStep`. -/
theorem accumRun_abs_le (initVal : Int) (steps : Nat → Int) (maxStep : Nat) :
    ∀ k, (∀ j, j < k → (steps j).natAbs ≤ maxStep) →
      (accumRun initVal steps k).natAbs ≤ initVal.natAbs + k * maxStep := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [accumRun]
  | succ k ih =>
    intro hstep
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hcur := hstep k (Nat.lt_succ_self k)
    simp only [accumRun]
    have htri := Int.natAbs_add_le (accumRun initVal steps k) (steps k)
    have hmul : (k + 1) * maxStep = k * maxStep + maxStep := Nat.succ_mul k maxStep
    omega

/-- Constant per-iteration step closed form: `acc_k = initVal + k * c`. -/
theorem accumRun_const (initVal c : Int) :
    ∀ k, accumRun initVal (fun _ => c) k = initVal + (k : Int) * c := by
  intro k
  induction k with
  | zero => simp [accumRun]
  | succ k ih =>
    simp only [accumRun, ih]
    have h1 : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]
    omega

/-- **Soundness of `accumSafeSigned32B`**: if `accumSafeSigned32B s = true`, then for every
step sequence bounded by `s.maxStep` and every iteration `k ≤ s.tripCount`, the accumulator
value stays strictly within signed 32-bit bounds `[-2^31, 2^31 - 1]` (no overflow). -/
theorem accumSafeSigned32B_sound (s : IntAccumSpec) (steps : Nat → Int)
    (hsafe : accumSafeSigned32B s = true)
    (hstep : ∀ j, j < s.tripCount → (steps j).natAbs ≤ s.maxStep) :
    ∀ k, k ≤ s.tripCount → inSigned32 (accumRun s.initVal steps k) := by
  intro k hk
  have hsafe' : s.initVal.natAbs + s.tripCount * s.maxStep ≤ 2 ^ 31 - 1 :=
    of_decide_eq_true hsafe
  have habs := accumRun_abs_le s.initVal steps s.maxStep k
    (fun j hj => hstep j (Nat.lt_of_lt_of_le hj hk))
  have hmul : k * s.maxStep ≤ s.tripCount * s.maxStep := Nat.mul_le_mul_right s.maxStep hk
  have hle : (accumRun s.initVal steps k).natAbs ≤ 2 ^ 31 - 1 :=
    Nat.le_trans habs (Nat.le_trans (Nat.add_le_add_left hmul _) hsafe')
  unfold inSigned32 i32Min i32Max
  omega

/-- **Concrete witness for `accumExceedsSigned32B`**: whenever `accumExceedsSigned32B s = true`
on a well-formed spec `s`, there exists a concrete extremal step `step ∈ [s.stepLo, s.stepHi]`
with `|step| ≤ s.maxStep` such that running `s.tripCount` iterations exceeds `2^31 - 1` or
falls below `-2^31`. -/
theorem accumExceedsSigned32B_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRun s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRun s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨hlo_le_hi, hlo_abs, hhi_abs⟩ := hwf
  simp only [accumExceedsSigned32B, decide_eq_true_eq] at hex
  rcases hex with h1 | h2 | h3 | h4
  · refine ⟨s.stepHi, hlo_le_hi, Int.le_refl _, hhi_abs, Or.inl ?_⟩
    rw [accumRun_const]; exact h1
  · refine ⟨s.stepHi, hlo_le_hi, Int.le_refl _, hhi_abs, Or.inr ?_⟩
    rw [accumRun_const]; exact h2
  · refine ⟨s.stepLo, Int.le_refl _, hlo_le_hi, hlo_abs, Or.inr ?_⟩
    rw [accumRun_const]; exact h3
  · refine ⟨s.stepLo, Int.le_refl _, hlo_le_hi, hlo_abs, Or.inl ?_⟩
    rw [accumRun_const]; exact h4

/-- `accumSafeSigned32B` and `accumExceedsSigned32B` are mutually exclusive on well-formed specs. -/
theorem accumSafe_disjoint_exceeds (s : IntAccumSpec) (hwf : s.wf) :
    ¬ (accumSafeSigned32B s = true ∧ accumExceedsSigned32B s = true) := by
  rintro ⟨hsafe, hex⟩
  obtain ⟨step, _, _, habs, hover⟩ := accumExceedsSigned32B_witness s hwf hex
  have hin := accumSafeSigned32B_sound s (fun _ => step) hsafe (fun _ _ => habs) s.tripCount (Nat.le_refl _)
  unfold inSigned32 at hin
  omega

/-- Every canonical reduction step kind yields a well-formed `IntAccumSpec`. -/
theorem IntAccumSpec.ofKind_wf (kind : AccumStepKind) (tripCount : Nat) (initVal : Int := 0) :
    (IntAccumSpec.ofKind kind tripCount initVal).wf := by
  cases kind <;> simp [IntAccumSpec.ofKind, IntAccumSpec.wf, AccumStepKind.stepRange,
    AccumStepKind.maxStep] <;> omega

/-- Negating the step interval preserves well-formedness. -/
theorem IntAccumSpec.negateStep_wf (s : IntAccumSpec) (hwf : s.wf) : s.negateStep.wf := by
  obtain ⟨hlo_le_hi, hlo_abs, hhi_abs⟩ := hwf
  refine ⟨by simp only [IntAccumSpec.negateStep]; omega, ?_, ?_⟩
  · simpa [IntAccumSpec.negateStep] using hhi_abs
  · simpa [IntAccumSpec.negateStep] using hlo_abs

/-- Subtracting `steps k` each iteration equals adding `-steps k` each iteration. -/
theorem accumRunSub_eq_neg (initVal : Int) (steps : Nat → Int) :
    ∀ k, accumRunSub initVal steps k = accumRun initVal (fun j => -steps j) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [accumRunSub, accumRun, ih]
    omega

/-- **Concrete witness for subtracting accumulators**: whenever `accumExceedsSigned32B s.negateStep`
holds on a well-formed spec `s`, there exists a concrete step `step ∈ [s.stepLo, s.stepHi]` with
`|step| ≤ s.maxStep` whose subtracting recurrence strictly exceeds `i32Max` or falls below `i32Min`. -/
theorem accumExceedsSigned32B_negateStep_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s.negateStep = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRunSub s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRunSub s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨negStep, hlo, hhi, habs, hover⟩ :=
    accumExceedsSigned32B_witness s.negateStep (s.negateStep_wf hwf) hex
  refine ⟨-negStep, ?_, ?_, ?_, ?_⟩
  · simp only [IntAccumSpec.negateStep] at hhi; omega
  · simp only [IntAccumSpec.negateStep] at hlo; omega
  · simpa [IntAccumSpec.negateStep] using habs
  · rw [accumRunSub_eq_neg]
    simpa [IntAccumSpec.negateStep] using hover

/-- Extremal `i8 * i8 -> i32` step values (`16384` and `-16256`) are achieved by concrete signed
8-bit inputs `(-128, -128)` and `(-128, 127)`. -/
theorem i8MulI8_extremal_achievable :
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = 16384) ∧
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = -16256) := by
  exact ⟨⟨-128, -128, by omega, by omega, by omega, by omega, by decide⟩,
         ⟨-128, 127, by omega, by omega, by omega, by omega, by decide⟩⟩

/-- Extremal `i16 * i16 -> i32` step values (`1073741824` and `-1073709056`) are achieved by
concrete signed 16-bit inputs `(-32768, -32768)` and `(-32768, 32767)`. -/
theorem i16MulI16_extremal_achievable :
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = 1073741824) ∧
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = -1073709056) := by
  exact ⟨⟨-32768, -32768, by omega, by omega, by omega, by omega, by decide⟩,
         ⟨-32768, 32767, by omega, by omega, by omega, by omega, by decide⟩⟩

/-- Soundness of `classifyAccum .safe`: backed by `accumSafeSigned32B`. -/
theorem classifyAccum_safe_sound {s : IntAccumSpec} (h : classifyAccum s = .safe) :
    accumSafeSigned32B s = true := by
  unfold classifyAccum at h
  split at h
  · assumption
  · split at h <;> cases h

/-- Witness backing of `classifyAccum .suspect`: backed by `accumExceedsSigned32B`. -/
theorem classifyAccum_suspect_exceeds {s : IntAccumSpec} {r : String}
    (h : classifyAccum s = .suspect r) :
    accumExceedsSigned32B s = true := by
  unfold classifyAccum at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

end AIRLean.Overflow
