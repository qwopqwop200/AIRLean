import Lean.Data.Json
import AIRLean.Prove.AtomicCell
import AIRLean.Prove.RoundoffExt
import AIRLean.Prove.UniversalSafety
import AIRLean.Prove.DeterminismCertDefs

/-! # End-to-End Bit-Exact & Bounded-Drift Float-Atomic Determinism Gate (`airlean verify-det`) -/

namespace AIRLean.Prove.DeterminismCert
open Lean (Json)
open AIRLean.Prove
open AIRLean.Prove.UniversalSafety

theorem floatAtomic_rejected_by_strictDet (u eta : Dy) (terms : List DyEst) (retUsed : Bool) :
    checkRmwDeterminismB .strictDet (.floatAdd u eta terms retUsed) = false := rfl

theorem strictDet_rejects_spec_with_floatAtomic (spec : DetGateSpec) (hmode : spec.mode = .strictDet)
    {u eta : Dy} {terms : List DyEst} {retUsed : Bool} (hmem : AtomicRmwSpec.floatAdd u eta terms retUsed ∈ spec.rmws) :
    checkDetGateB spec = false := by
  apply Bool.eq_false_iff.mpr; intro htrue
  simp only [checkDetGateB, hmode, Bool.and_eq_true, List.all_eq_true] at htrue; cases htrue.2 _ hmem

theorem strictDet_sound (spec : DetGateSpec) (hmode : spec.mode = .strictDet) (h : checkDetGateB spec = true) :
    spec.crossTgDisjoint = true ∧ spec.benignWWAllAgree = true ∧
    (∀ t1 t2, t1 < spec.gridDim → t2 < spec.gridDim → t1 ≠ t2 →
      DisjointWriteRanges spec.writes t1 t2 ∨ EpochDrfPair spec.writes spec.barriers t1 t2) ∧
    (∀ r ∈ spec.rmws, ∃ (op : AtomicRedOp) (w : Nat), r = .intRed op w false ∧ 0 < w ∧
      ∀ (base : BitVec w) (cs1 cs2 : List (Bool × BitVec w)), cs1.Perm cs2 → foldRed op base cs1 = foldRed op base cs2) := by
  unfold checkDetGateB at h; rw [hmode] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hcross, hbenign⟩, hdrf⟩, hrmws⟩ := h
  refine ⟨hcross, hbenign, fun t1 t2 ht1 ht2 hne => ?_, fun r hr => ?_⟩
  · rcases hdrf with huniv | hepoch
    · exact Or.inl (checkUniversalDrfB_sound spec.gridDim spec.writes huniv t1 t2 ht1 ht2 hne)
    · exact Or.inr (checkEpochDrfB_sound spec.gridDim spec.writes spec.barriers hepoch t1 t2 ht1 ht2 hne)
  · have hok := hrmws r hr
    cases r with
    | intRed op w retUsed =>
      simp only [checkRmwDeterminismB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      exact ⟨op, w, hok.1 ▸ rfl, hok.2, fun base _ _ hperm => foldRed_perm op hperm base⟩
    | floatAdd _ _ _ _ | nonCommuting _ => simp [checkRmwDeterminismB] at hok

theorem boundedFloatDet_sound {maxDrift u eta : Dy} {terms : List DyEst} {retUsed : Bool}
    (h : checkRmwDeterminismB (.boundedFloatDet maxDrift) (.floatAdd u eta terms retUsed) = true) :
    retUsed = false ∧
    ∀ {terms' : List DyEst} {t : DyEst.SumTree},
      terms'.Perm terms → DyEst.ListRel (fun e p => e.Holds p.1 p.2) terms' t.leaves →
      t.Rounded u.toRat eta.toRat → (t.val - t.exactSum).abs ≤ maxDrift.toRat := by
  simp only [checkRmwDeterminismB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hret, huB⟩, hetaB⟩, hdriftB⟩ := h
  have hu : 0 ≤ u.toRat := by simpa [Dy.zero_toRat] using Dy.leB_sound huB
  have heta : 0 ≤ eta.toRat := by simpa [Dy.zero_toRat] using Dy.leB_sound hetaB
  have hmax := Dy.leB_sound hdriftB
  refine ⟨hret, fun hperm hleaves hrnd => ?_⟩
  have herr := (DyEst.permInvariantSum_sound hu heta hperm hleaves hrnd).2.2.2.2
  rw [show (DyEst.permInvariantSum terms u eta).relErr = Dy.zero from rfl, Dy.zero_toRat] at herr; grind

theorem nondetWitness_refutes_det (w : NondetWitness) (h : checkNondetWitnessB w = true)
    (outA outB : Nat → UInt8) (hA : outA w.diffByteOffset = w.byteA) (hB : outB w.diffByteOffset = w.byteB) :
    w.inputsIdentical = true ∧ outA ≠ outB := by
  simp only [checkNondetWitnessB, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1, fun heq => h.2 (by rw [← hA, ← hB, heq])⟩

end AIRLean.Prove.DeterminismCert
