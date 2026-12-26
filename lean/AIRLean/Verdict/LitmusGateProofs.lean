import AIRLean.Verdict.LitmusGate
import AIRLean.Model.Litmus

/-!
# Soundness proofs for `AIRLean.Verdict.LitmusGate`

Zero-FP, reproducibility, and completeness theorems for `decideLitmus`, decoupled from the
runtime definitions in `AIRLean.Verdict.LitmusGate`.
-/

namespace AIRLean.Verdict.LitmusGate

open AIRLean.Model.Litmus
open AIRLean.Verdict

/-! ## Zero-FP & Reproducibility Theorems -/

/-- **Headline theorem 1 (Zero-FP)**: Any observation whose outcome is allowed by both the MSL
specification and `HardwareProfile` is NEVER flagged and ALWAYS has tier `.none`. -/
theorem litmusGate_zero_fp_allowed (obs : LitmusObservation)
    (hmsl : allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = true)
    (hprof : allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = true) :
    (decideLitmus obs).flagged = false ∧ (decideLitmus obs).tier = .none := by
  unfold decideLitmus
  cases hw : (obs.weakCount == 0) with
  | true => simp
  | false => simp [hmsl, hprof]

/-- **Headline theorem 2 (Reproducibility gate)**: A `CONFIRMED` litmus verdict strictly requires
`weakCount > 0`, `hardwareConfirmed = true`, `reproducibleRuns ≥ 2`, and
`weakCount ≤ totalIterations`. -/
theorem litmusGate_confirmed_requires_repro (obs : LitmusObservation)
    (hconf : (decideLitmus obs).tier = .confirmed) :
    obs.weakCount > 0 ∧
    obs.hardwareConfirmed = true ∧
    obs.reproducibleRuns ≥ 2 ∧
    obs.weakCount ≤ obs.totalIterations := by
  unfold decideLitmus at hconf
  cases hw : (obs.weakCount == 0) with
  | true => simp [hw] at hconf
  | false =>
    have hwpos : obs.weakCount > 0 := by
      have hne : obs.weakCount ≠ 0 := by
        intro h0
        simp [h0] at hw
      omega
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hconf
    cases hmsl : allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome with
    | false =>
      simp only [hmsl, Bool.not_false, ↓reduceIte, flagVerdict] at hconf
      cases hrep : isReproducibleConfirmed obs with
      | false => simp [hrep] at hconf
      | true =>
        unfold isReproducibleConfirmed at hrep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep
        exact ⟨hwpos, hrep.1.1, hrep.1.2, hrep.2⟩
    | true =>
      simp only [hmsl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hconf
      cases hprof : allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome with
      | true => simp [hprof] at hconf
      | false =>
        simp only [hprof, Bool.not_false, ↓reduceIte, flagVerdict] at hconf
        cases hrep : isReproducibleConfirmed obs with
        | false => simp [hrep] at hconf
        | true =>
          unfold isReproducibleConfirmed at hrep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep
          exact ⟨hwpos, hrep.1.1, hrep.1.2, hrep.2⟩

/-- Corollary: a single flaky run (`reproducibleRuns < 2`) NEVER produces a `CONFIRMED` verdict. -/
theorem litmusGate_single_run_never_confirmed (obs : LitmusObservation)
    (hsingle : obs.reproducibleRuns < 2) :
    (decideLitmus obs).tier ≠ .confirmed := by
  intro hconf
  have hrepro := (litmusGate_confirmed_requires_repro obs hconf).2.2.1
  omega

/-- Zero weak observations always classify as `.consistent` and are never flagged. -/
theorem litmusGate_consistent_when_zero (obs : LitmusObservation)
    (hzero : obs.weakCount = 0) :
    (decideLitmus obs).classification = .consistent ∧
    (decideLitmus obs).tier = .none ∧
    (decideLitmus obs).flagged = false := by
  simp [decideLitmus, hzero]

/-- Reproducible hardware-confirmed MSL spec violation yields `CONFIRMED msl-spec-violation`. -/
theorem litmusGate_mslViolation_confirmed (obs : LitmusObservation)
    (hpos : obs.weakCount > 0)
    (hmsl : allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = false)
    (hhw : obs.hardwareConfirmed = true)
    (hrep : obs.reproducibleRuns ≥ 2)
    (hbound : obs.weakCount ≤ obs.totalIterations) :
    (decideLitmus obs).classification = .mslSpecViolation ∧
    (decideLitmus obs).tier = .confirmed ∧
    (decideLitmus obs).flagged = true := by
  have hwne : (obs.weakCount == 0) = false := by
    cases h : obs.weakCount with
    | zero => omega
    | succ _ => rfl
  have hrc : isReproducibleConfirmed obs = true := by
    simp [isReproducibleConfirmed, hhw, hrep, hbound]
  simp [decideLitmus, flagVerdict, hwne, hmsl, hrc]

/-- Reproducible hardware-confirmed profile drift yields `CONFIRMED profile-drift`. -/
theorem litmusGate_profileDrift_confirmed (obs : LitmusObservation)
    (hpos : obs.weakCount > 0)
    (hmsl : allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = true)
    (hprof : allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = false)
    (hhw : obs.hardwareConfirmed = true)
    (hrep : obs.reproducibleRuns ≥ 2)
    (hbound : obs.weakCount ≤ obs.totalIterations) :
    (decideLitmus obs).classification = .profileDrift ∧
    (decideLitmus obs).tier = .confirmed ∧
    (decideLitmus obs).flagged = true := by
  have hwne : (obs.weakCount == 0) = false := by
    cases h : obs.weakCount with
    | zero => omega
    | succ _ => rfl
  have hrc : isReproducibleConfirmed obs = true := by
    simp [isReproducibleConfirmed, hhw, hrep, hbound]
  simp [decideLitmus, flagVerdict, hwne, hmsl, hprof, hrc]

/-- Every `CONFIRMED` verdict is either an `msl-spec-violation` or a `profile-drift`. -/
theorem litmusGate_confirmed_implies_violation_or_drift (obs : LitmusObservation)
    (hconf : (decideLitmus obs).tier = .confirmed) :
    (decideLitmus obs).classification = .mslSpecViolation ∨
    (decideLitmus obs).classification = .profileDrift := by
  unfold decideLitmus at hconf ⊢
  cases hw : (obs.weakCount == 0) with
  | true => simp [hw] at hconf
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hmsl : allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome with
    | false =>
      simp [flagVerdict]
    | true =>
      simp only [hmsl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
      cases hprof : allowedUnderProfile obs.profile obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome with
      | true => simp [hprof] at hconf
      | false =>
        simp [flagVerdict]

/-- End-to-end corollary: any reproducible hardware-confirmed `CoRR` weak outcome is unconditionally
classified as `CONFIRMED msl-spec-violation`. -/
theorem litmusGate_corr_weak_confirmed (obs : LitmusObservation)
    (hkind : obs.test.kind = .CoRR)
    (hweak : isWeakOutcome .CoRR obs.weakOutcome = true)
    (hpos : obs.weakCount > 0)
    (hhw : obs.hardwareConfirmed = true)
    (hrep : obs.reproducibleRuns ≥ 2)
    (hbound : obs.weakCount ≤ obs.totalIterations) :
    (decideLitmus obs).classification = .mslSpecViolation ∧
    (decideLitmus obs).tier = .confirmed ∧
    (decideLitmus obs).flagged = true := by
  have hmsl :
      allowedUnderMslSpec obs.test.kind obs.test.scope obs.test.order obs.test.fence obs.weakOutcome = false := by
    rw [hkind]
    exact corr_never_reorders_under_msl obs.test.scope obs.test.order obs.test.fence obs.weakOutcome hweak
  exact litmusGate_mslViolation_confirmed obs hpos hmsl hhw hrep hbound

end AIRLean.Verdict.LitmusGate
