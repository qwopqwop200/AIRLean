import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Prove.PrecisionGate
import AIRLean.Verdict.Py

/-!
# Mixed-precision narrowing lint (`Verdict/PrecisionLint.lean`, T1-4a)

Wraps `AIRLean.Prove.PrecisionGate` into a Lean-decided static lint report over AIR functions and
modules.

**ZERO FALSE POSITIVES BY DESIGN**: every lead emitted by `ofFunction` and `ofModule` has tier
`SUSPECT` (`"suspect"`), kind `"lint-lead"`, and rule `"precision-narrowing-lead"` — NEVER
`DEFINITE` or `CONFIRMED`. A static narrowing lead is a triage signal for differential/GPU or
round-off envelope verification, never an unverified confirmed bug.

## Main results
* `ofFunction_all_suspect` — every lead from `ofFunction` has `tier = tierSuspect` and
  `rule = precisionRule`
* `ofFunction_never_definite` — no lead from `ofFunction` ever has tier `DEFINITE` or `CONFIRMED`
* `ofModule_all_suspect` — every lead across a module has `tier = tierSuspect` and
  `rule = precisionRule`
* `ofFunction_empty_iff_precGateOk` — `ofFunction fn fuel = [] ↔ precGateOk fn fuel = true`
-/

namespace AIRLean.Verdict.PrecisionLint
open Lean AIRLean.IR AIRLean.Prove

/-- Canonical tier strings matching `AIRLean.Verdict.Guards`. -/
def tierSuspect : String := "suspect"
def tierDefinite : String := "definite"
def tierConfirmed : String := "confirmed"

/-- Lint finding kind and rule id for mixed-precision narrowing leads. -/
def precisionKind : String := "lint-lead"
def precisionRule : String := "precision-narrowing-lead"

/-- One mixed-precision narrowing lint lead emitted by Lean. Always tier `SUSPECT`. -/
structure PrecisionLead where
  function : String
  block : String
  line : Nat
  pattern : PrecisionPattern
  fkind : FKind
  truncLine : Nat
  tier : String
  kind : String
  rule : String
  detail : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lift a `PrecisionFinding` from `PrecisionGate` into a strictly `SUSPECT` `PrecisionLead`. -/
def ofFinding (f : PrecisionFinding) : PrecisionLead :=
  { function := f.function
    block := f.block
    line := f.line
    pattern := f.pattern
    fkind := f.fkind
    truncLine := f.truncLine
    tier := tierSuspect
    kind := precisionKind
    rule := precisionRule
    detail := f.detail }

/-- Scan one IR function for mixed-precision narrowing leads (always `SUSPECT`). -/
def ofFunction (fn : Function) (fuel : Nat := defaultFuel) : List PrecisionLead :=
  (analyzeFunction fn fuel).map ofFinding

/-- Scan a module (or a single named kernel when `kernel = some k`) for mixed-precision narrowing
leads. Declarations with empty bodies are skipped when scanning the full module. -/
def ofModule (m : AIRLean.IR.Module) (kernel : Option String := none) (fuel : Nat := defaultFuel) :
    List (String × List PrecisionLead) :=
  let fns : List AIRLean.IR.Function := match kernel with
    | some k => m.functions.filter (fun (f : AIRLean.IR.Function) => f.name == k)
    | none => m.functions.filter (fun (f : AIRLean.IR.Function) => !f.isDecl)
  fns.map fun (f : AIRLean.IR.Function) => (f.name, ofFunction f fuel)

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

/-! ## JSON interface (`precision-leads`) -/

def leadJson (x : PrecisionLead) : Json :=
  Json.mkObj [
    ("function", .str x.function),
    ("block", .str x.block),
    ("line", .num x.line),
    ("pattern", .str x.pattern.code),
    ("fkind", .str (fkindLabel x.fkind)),
    ("trunc_line", .num x.truncLine),
    ("tier", .str x.tier),
    ("kind", .str x.kind),
    ("rule", .str x.rule),
    ("detail", .str x.detail),
  ]

def answer (j : Json) : Except String Json := do
  let text ← match AIRLean.Verdict.get j "text" with
    | .str s => pure s
    | _ => throw "precision-leads: missing text"
  let kernel : Option String := match AIRLean.Verdict.get j "kernel" with
    | .str s => if s.isEmpty then none else some s
    | _ => none
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m =>
    let ks := (ofModule m kernel).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]
    return Json.mkObj [("kernels", .arr ks.toArray)]

end AIRLean.Verdict.PrecisionLint
