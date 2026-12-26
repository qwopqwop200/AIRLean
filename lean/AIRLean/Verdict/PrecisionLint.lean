import AIRLean.Verdict.PrecisionLintDefs
import AIRLean.Prove.PrecisionGate

/-!
# Mixed-precision narrowing lint (`Verdict/PrecisionLint.lean`, T1-4a)

Soundness and tier-safety proofs for `PrecisionLint`. Runtime definitions live in
`AIRLean.Verdict.PrecisionLintDefs`.

## Main results
* `ofFunction_all_suspect` — every lead from `ofFunction` has `tier = tierSuspect` and
  `rule = precisionRule`
* `ofFunction_never_definite` — no lead from `ofFunction` ever has tier `DEFINITE` or `CONFIRMED`
* `ofModule_all_suspect` — every lead across a module has `tier = tierSuspect` and
  `rule = precisionRule`
* `ofFunction_empty_iff_precGateOk` — `ofFunction fn fuel = [] ↔ precGateOk fn fuel = true`
-/

namespace AIRLean.Verdict.PrecisionLint
open Lean AIRLean.IR AIRLean.Prove AIRLean.JsonUtil

/-! ## Soundness & tier-safety proofs -/

/-- **Zero-FP tier invariant**: every lead emitted by `ofFunction` strictly has tier `SUSPECT`
(`"suspect"`), kind `"lint-lead"`, and rule `"precision-narrowing-lead"`. -/
theorem ofFunction_all_suspect (fn : Function) (fuel : Nat := defaultFuel) :
    ∀ x ∈ ofFunction fn fuel,
      x.tier = tierSuspect ∧ x.kind = precisionKind ∧ x.rule = precisionRule := by
  intro x hx
  unfold ofFunction at hx
  rw [List.mem_map] at hx
  obtain ⟨f, _, rfl⟩ := hx
  exact ⟨rfl, rfl, rfl⟩

/-- No lead emitted by `ofFunction` can ever carry tier `DEFINITE` or `CONFIRMED`. -/
theorem ofFunction_never_definite (fn : Function) (fuel : Nat := defaultFuel) :
    ∀ x ∈ ofFunction fn fuel, x.tier ≠ tierDefinite ∧ x.tier ≠ tierConfirmed := by
  intro x hx
  have hsus := (ofFunction_all_suspect fn fuel x hx).1
  rw [hsus]
  constructor <;> decide

/-- Module-wide tier invariant: every lead emitted by `ofModule` strictly has tier `SUSPECT`
and rule `"precision-narrowing-lead"`. -/
theorem ofModule_all_suspect (m : AIRLean.IR.Module) (kernel : Option String := none)
    (fuel : Nat := defaultFuel) :
    ∀ entry ∈ ofModule m kernel fuel, ∀ x ∈ entry.2,
      x.tier = tierSuspect ∧ x.kind = precisionKind ∧ x.rule = precisionRule := by
  intro entry hentry x hx
  unfold ofModule at hentry
  rw [List.mem_map] at hentry
  obtain ⟨f, _, rfl⟩ := hentry
  exact ofFunction_all_suspect f fuel x hx

/-- `ofFunction` produces no leads if and only if `precGateOk` passes. -/
theorem ofFunction_empty_iff_precGateOk (fn : Function) (fuel : Nat := defaultFuel) :
    ofFunction fn fuel = [] ↔ precGateOk fn fuel = true := by
  unfold ofFunction
  rw [List.map_eq_nil_iff, precGateOk_iff_no_findings fn fuel]

end AIRLean.Verdict.PrecisionLint
