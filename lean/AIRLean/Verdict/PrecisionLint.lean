import AIRLean.Verdict.PrecisionLintDefs
import AIRLean.Prove.PrecisionGate

/-! # Mixed-precision narrowing lint soundness proofs (`Verdict/PrecisionLint.lean`) -/

namespace AIRLean.Verdict.PrecisionLint
open Lean AIRLean.IR AIRLean.Prove AIRLean.JsonUtil

theorem ofFunction_all_suspect (fn : Function) (fuel : Nat := defaultFuel) :
    ∀ x ∈ ofFunction fn fuel, x.tier = tierSuspect ∧ x.kind = precisionKind ∧ x.rule = precisionRule := fun x hx => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact ⟨rfl, rfl, rfl⟩

theorem ofFunction_never_definite (fn : Function) (fuel : Nat := defaultFuel) :
    ∀ x ∈ ofFunction fn fuel, x.tier ≠ tierDefinite ∧ x.tier ≠ tierConfirmed := fun x hx => by
  rw [(ofFunction_all_suspect fn fuel x hx).1]; exact ⟨by decide, by decide⟩

theorem ofModule_all_suspect (m : AIRLean.IR.Module) (kernel : Option String := none)
    (fuel : Nat := defaultFuel) :
    ∀ entry ∈ ofModule m kernel fuel, ∀ x ∈ entry.2,
      x.tier = tierSuspect ∧ x.kind = precisionKind ∧ x.rule = precisionRule := fun entry hentry x hx => by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hentry; exact ofFunction_all_suspect f fuel x hx

theorem ofFunction_empty_iff_precGateOk (fn : Function) (fuel : Nat := defaultFuel) :
    ofFunction fn fuel = [] ↔ precGateOk fn fuel = true := by
  rw [ofFunction, List.map_eq_nil_iff, precGateOk_iff_no_findings fn fuel]

end AIRLean.Verdict.PrecisionLint
