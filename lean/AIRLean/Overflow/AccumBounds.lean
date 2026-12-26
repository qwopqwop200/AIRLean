import AIRLean.Overflow.AccumBoundsDefs

namespace AIRLean.Overflow
open AIRLean.IR

def inSigned32 (v : Int) : Prop := i32Min ≤ v ∧ v ≤ i32Max
def IntAccumSpec.wf (s : IntAccumSpec) : Prop :=
  s.stepLo ≤ s.stepHi ∧ s.stepLo.natAbs ≤ s.maxStep ∧ s.stepHi.natAbs ≤ s.maxStep

theorem accumRun_abs_le (initVal : Int) (steps : Nat → Int) (maxStep : Nat) :
    ∀ k, (∀ j, j < k → (steps j).natAbs ≤ maxStep) →
      (accumRun initVal steps k).natAbs ≤ initVal.natAbs + k * maxStep
  | 0, _ => by simp [accumRun]
  | k + 1, h => by
    have h1 := accumRun_abs_le initVal steps maxStep k fun j hj => h j (by omega)
    have h2 := h k (by omega)
    have h3 := Int.natAbs_add_le (accumRun initVal steps k) (steps k)
    have h4 : (k + 1) * maxStep = k * maxStep + maxStep := Nat.succ_mul k maxStep
    simp only [accumRun]; omega

theorem accumRun_const (initVal c : Int) :
    ∀ k, accumRun initVal (fun _ => c) k = initVal + (k : Int) * c
  | 0 => by simp [accumRun]
  | k + 1 => by simp only [accumRun, accumRun_const initVal c k]; grind

theorem accumSafeSigned32B_sound (s : IntAccumSpec) (steps : Nat → Int)
    (hsafe : accumSafeSigned32B s = true) (hstep : ∀ j, j < s.tripCount → (steps j).natAbs ≤ s.maxStep) :
    ∀ k, k ≤ s.tripCount → inSigned32 (accumRun s.initVal steps k) := by
  intro k hk
  have : s.initVal.natAbs + s.tripCount * s.maxStep ≤ 2 ^ 31 - 1 := of_decide_eq_true hsafe
  have := accumRun_abs_le s.initVal steps s.maxStep k fun j hj => hstep j (by omega)
  have := Nat.mul_le_mul_right s.maxStep hk; unfold inSigned32 i32Min i32Max; omega

theorem accumExceedsSigned32B_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRun s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRun s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨hlo, hla, hha⟩ := hwf; simp only [accumExceedsSigned32B, decide_eq_true_eq] at hex
  rcases hex with h | h | h | h
  · exact ⟨s.stepHi, hlo, Int.le_refl _, hha, .inl (by rw [accumRun_const]; exact h)⟩
  · exact ⟨s.stepHi, hlo, Int.le_refl _, hha, .inr (by rw [accumRun_const]; exact h)⟩
  · exact ⟨s.stepLo, Int.le_refl _, hlo, hla, .inr (by rw [accumRun_const]; exact h)⟩
  · exact ⟨s.stepLo, Int.le_refl _, hlo, hla, .inl (by rw [accumRun_const]; exact h)⟩

theorem accumSafe_disjoint_exceeds (s : IntAccumSpec) (hwf : s.wf) :
    ¬ (accumSafeSigned32B s = true ∧ accumExceedsSigned32B s = true) := by
  rintro ⟨hsafe, hex⟩; obtain ⟨step, _, _, habs, _⟩ := accumExceedsSigned32B_witness s hwf hex
  have := accumSafeSigned32B_sound s (fun _ => step) hsafe (fun _ _ => habs) s.tripCount (Nat.le_refl _)
  unfold inSigned32 at this; omega

theorem IntAccumSpec.ofKind_wf (kind : AccumStepKind) (tripCount : Nat) (initVal : Int := 0) :
    (IntAccumSpec.ofKind kind tripCount initVal).wf := by
  cases kind <;> simp [IntAccumSpec.ofKind, IntAccumSpec.wf, AccumStepKind.stepRange, AccumStepKind.maxStep] <;> omega

theorem IntAccumSpec.negateStep_wf (s : IntAccumSpec) (hwf : s.wf) : s.negateStep.wf := by
  obtain ⟨_, hlo, hhi⟩ := hwf
  exact ⟨by simp only [IntAccumSpec.negateStep]; omega,
    by simpa [IntAccumSpec.negateStep] using hhi, by simpa [IntAccumSpec.negateStep] using hlo⟩

theorem accumRunSub_eq_neg (initVal : Int) (steps : Nat → Int) :
    ∀ k, accumRunSub initVal steps k = accumRun initVal (fun j => -steps j) k
  | 0 => rfl
  | k + 1 => by simp only [accumRunSub, accumRun, accumRunSub_eq_neg initVal steps k]; omega

theorem accumExceedsSigned32B_negateStep_witness (s : IntAccumSpec) (hwf : s.wf)
    (hex : accumExceedsSigned32B s.negateStep = true) :
    ∃ step : Int, s.stepLo ≤ step ∧ step ≤ s.stepHi ∧ step.natAbs ≤ s.maxStep ∧
      (accumRunSub s.initVal (fun _ => step) s.tripCount > i32Max ∨
       accumRunSub s.initVal (fun _ => step) s.tripCount < i32Min) := by
  obtain ⟨ns, hlo, hhi, habs, hover⟩ := accumExceedsSigned32B_witness s.negateStep (s.negateStep_wf hwf) hex
  simp only [IntAccumSpec.negateStep] at hlo hhi habs hover
  exact ⟨-ns, by omega, by omega, by simpa using habs, by rw [accumRunSub_eq_neg]; simpa using hover⟩

theorem i8MulI8_extremal_achievable :
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = 16384) ∧
    (∃ a b : Int, -128 ≤ a ∧ a ≤ 127 ∧ -128 ≤ b ∧ b ≤ 127 ∧ a * b = -16256) :=
  ⟨⟨-128, -128, by decide⟩, ⟨-128, 127, by decide⟩⟩

theorem i16MulI16_extremal_achievable :
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = 1073741824) ∧
    (∃ a b : Int, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a * b = -1073709056) :=
  ⟨⟨-32768, -32768, by decide⟩, ⟨-32768, 32767, by decide⟩⟩

theorem classifyAccum_safe_sound {s : IntAccumSpec} (h : classifyAccum s = .safe) : accumSafeSigned32B s = true := by
  unfold classifyAccum at h; repeat' (first | assumption | cases h | split at h)

theorem classifyAccum_suspect_exceeds {s : IntAccumSpec} {r : String} (h : classifyAccum s = .suspect r) :
    accumExceedsSigned32B s = true := by
  unfold classifyAccum at h; repeat' (first | assumption | cases h | split at h)

end AIRLean.Overflow
