import Lean.Data.Json

/-! # Canonical assumption registry (`Verdict/Assumptions.lean`) -/

namespace AIRLean.Verdict.Assumptions
open Lean

inductive AssumptionCategory where
  | hardware | memoryModel | runtime | compiler | numeric | api
  deriving Repr, DecidableEq, BEq

def AssumptionCategory.toString : AssumptionCategory → String
  | .hardware => "hardware" | .memoryModel => "memory-model" | .runtime => "runtime"
  | .compiler => "compiler" | .numeric => "numeric" | .api => "api"

instance : ToString AssumptionCategory := ⟨AssumptionCategory.toString⟩

/-- Quad-state runtime status of an assumption (`.violated` blocks `CONFIRMED`/`DEFINITE`). -/
inductive TriggerState where
  | triggered | notTriggered | unknown | violated
  deriving Repr, DecidableEq, BEq

def TriggerState.toJson : TriggerState → Json
  | .triggered => .bool true | .notTriggered => .bool false
  | .unknown => .null | .violated => .str "violated"

abbrev AssumptionState := TriggerState
abbrev TriggerState.notApplicable : TriggerState := .notTriggered

structure AssumptionSpec where
  id : String
  category : AssumptionCategory
  summary : String
  deriving Repr, DecidableEq, BEq

def AssumptionSpec.toJson (s : AssumptionSpec) : Json :=
  Json.mkObj [("id", .str s.id), ("category", .str s.category.toString), ("summary", .str s.summary)]

private def registryRows : List (String × AssumptionCategory × String) := [
  ("A-MEM", .memoryModel, "Race-free Metal programs execute sequentially consistently on Apple Silicon hardware."),
  ("A-SIMD", .hardware, "Lanes of one SIMD group execute in lock-step with reconvergence at immediate post-dominators; branch arms execute sequentially in compiler-chosen order."),
  ("A-CMD", .runtime, "Metal orders GPU commands only through modelled Metal 3/4 fences, events, tracked resources, host synchronisation, serial encoders, and barriers."),
  ("A-OBS", .api, "Host code observes GPU completion only through completions, event values, and memory written by kernels."),
  ("A-REPORT", .api, "Metal reports command-buffer completion only once status reaches Completed, in queue order."),
  ("A-RETAIN", .api, "A retained command buffer keeps its referenced buffers alive, and purging may wait for in-flight GPU work."),
  ("A-RES", .api, "Every Metal residency call uses a selector matching the modelled residency words."),
  ("A-ACCESS", .api, "A kernel may read or write any buffer argument declared in its AIR that is not marked unused."),
  ("A-OBE", .hardware, "Threadgroups launch in index order, resident threadgroups stay scheduled while others spin, and at most C are resident concurrently."),
  ("A-RLX", .memoryModel, "Metal memory_order_relaxed atomics provide per-location atomicity and modification order without happens-before."),
  ("A-REPLAY", .runtime, "Single-threadgroup witness replay assumes no earlier cross-threadgroup or later out-of-bounds store alters loads before the claimed fault."),
  ("A-LLVM14", .compiler, "Apple AIR integer, pointer, lifetime, and control-flow instructions follow LLVM 14 LangRef semantics."),
  ("A-APPLE-FLOAT", .numeric, "Apple Silicon GPU floating-point arithmetic follows IEEE 754 with measured Apple Silicon FTZ, rounding, and math-table rules."),
  ("A-IEEE754", .numeric, "Floating-point operations and special-value rules follow IEEE 754-2019."),
  ("A-MEASURED", .hardware, "Verdict rests on GPU probe behaviour measured on a validated Apple Silicon hardware/macOS profile."),
  ("A-LAUNCH-LIMITS", .hardware, "Launches exceeding device threads-per-threadgroup or 64 KiB threadgroup-memory limits are silently skipped or truncated as measured."),
  ("A-GRID-WRAP", .hardware, "Grid dimensions whose total thread count exceeds 2^32 wrap modulo 2^32 on Apple Silicon as measured."),
  ("A-MERGED-LOAD", .hardware, "Unaligned loads exhibit measured Apple Silicon merged-load behaviour."),
  ("A-GPU-VALIDATION", .runtime, "Apple Metal Shader Validation reports out-of-bounds, misaligned, or stack-overflow GPU faults faithfully."),
  ("A-DETERMINISTIC-NO-ATOMICS", .hardware, "A race-free, atomic-free Metal compute kernel produces identical output bytes across repeated runs with identical exact inputs."),
  ("A-GPU-OBSERVATION", .runtime, "Recorded GPU execution outputs and driver status codes faithfully reflect hardware execution of the replayed launch."),
  ("A-HOST-CONTRACT", .api, "Stage C symbolic-sizes verdicts rest on the caller-supplied host launch-contract precondition (bound by pre_sha256)."),
  ("A-IDEAL-REAL", .numeric, "Opt-in exact-real algebraic equivalence tier (Prove.IdealReal) models floating-point arithmetic over exact reals and is never bit-exact."),
  ("A-PROVE-DISJOINT-BUFS", .memoryModel, "Prove-mode equivalence assumes distinct unaliased [[buffer(n)]] device buffer slots do not overlap in GPU memory."),
  ("A-OPAQUE-POINTWISE", .numeric, "Prove-mode opaque floating-point and math-intrinsic congruence assumes deterministic pointwise functions of operands (ignoring NaN payload differences and external rounding state).")
]

/-- Canonical registry of every assumption ID cited across `Verdict/Trust.lean` and `docs/lean.md`. -/
def registry : List AssumptionSpec :=
  registryRows.map fun (id, category, summary) => { id, category, summary }

def validIds : List String := registry.map (·.id)
def isKnown (id : String) : Bool := validIds.contains id
def lookup (id : String) : Option AssumptionSpec := registry.find? (·.id == id)

theorem registry_nonempty : registry ≠ [] := by decide
theorem registry_count : registry.length = 25 := by decide
theorem registry_ids_nodup : validIds.Nodup := by decide
theorem isKnown_iff_mem (id : String) : isKnown id = true ↔ id ∈ validIds := List.contains_iff_mem

end AIRLean.Verdict.Assumptions
