import Lean.Data.Json

/-!
# Canonical assumption registry (`Verdict/Assumptions.lean`)

Single source of truth for every hardware, memory-model, runtime, compiler, numeric, and API
assumption identifier referenced by per-finding trust records (`Verdict/Trust.lean`) and
documented in `docs/lean.md` ("Assumptions and gaps").
-/

namespace AIRLean.Verdict.Assumptions
open Lean

/-- Broad domain category of a trust-base assumption. -/
inductive AssumptionCategory where
  | hardware
  | memoryModel
  | runtime
  | compiler
  | numeric
  | api
  deriving Repr, DecidableEq, BEq

def AssumptionCategory.toString : AssumptionCategory → String
  | .hardware => "hardware"
  | .memoryModel => "memory-model"
  | .runtime => "runtime"
  | .compiler => "compiler"
  | .numeric => "numeric"
  | .api => "api"

instance : ToString AssumptionCategory := ⟨AssumptionCategory.toString⟩

/-- Quad-state runtime status of an assumption on a finding (`true`, `false`, `null`, or
`"violated"` in JSON). `.violated` marks an assumption observed to be broken at runtime and blocks
`CONFIRMED`/`DEFINITE` verdicts. -/
inductive TriggerState where
  | triggered
  | notTriggered
  | unknown
  | violated
  deriving Repr, DecidableEq, BEq

def TriggerState.toJson : TriggerState → Json
  | .triggered => .bool true
  | .notTriggered => .bool false
  | .unknown => .null
  | .violated => .str "violated"

/-- Alias for `TriggerState` used in trust-record refinement. -/
abbrev AssumptionState := TriggerState

/-- Semantic alias for `TriggerState.notTriggered` when runtime facts prove an assumption
does not apply to the kernel/launch. -/
abbrev TriggerState.notApplicable : TriggerState := .notTriggered

/-- Canonical specification entry for one assumption ID. -/
structure AssumptionSpec where
  id : String
  category : AssumptionCategory
  summary : String
  deriving Repr, DecidableEq, BEq

def AssumptionSpec.toJson (s : AssumptionSpec) : Json :=
  Json.mkObj [
    ("id", .str s.id),
    ("category", .str s.category.toString),
    ("summary", .str s.summary)
  ]

/-- Canonical registry of every assumption ID cited across `Verdict/Trust.lean` and `docs/lean.md`. -/
def registry : List AssumptionSpec := [
  { id := "A-MEM",
    category := .memoryModel,
    summary := "Race-free Metal programs execute sequentially consistently on Apple Silicon hardware." },
  { id := "A-SIMD",
    category := .hardware,
    summary := "Lanes of one SIMD group execute in lock-step with reconvergence at immediate post-dominators; branch arms execute sequentially in compiler-chosen order." },
  { id := "A-CMD",
    category := .runtime,
    summary := "Metal orders GPU commands only through modelled Metal 3/4 fences, events, tracked resources, host synchronisation, serial encoders, and barriers." },
  { id := "A-OBS",
    category := .api,
    summary := "Host code observes GPU completion only through completions, event values, and memory written by kernels." },
  { id := "A-REPORT",
    category := .api,
    summary := "Metal reports command-buffer completion only once status reaches Completed, in queue order." },
  { id := "A-RETAIN",
    category := .api,
    summary := "A retained command buffer keeps its referenced buffers alive, and purging may wait for in-flight GPU work." },
  { id := "A-RES",
    category := .api,
    summary := "Every Metal residency call uses a selector matching the modelled residency words." },
  { id := "A-ACCESS",
    category := .api,
    summary := "A kernel may read or write any buffer argument declared in its AIR that is not marked unused." },
  { id := "A-OBE",
    category := .hardware,
    summary := "Threadgroups launch in index order, resident threadgroups stay scheduled while others spin, and at most C are resident concurrently." },
  { id := "A-RLX",
    category := .memoryModel,
    summary := "Metal memory_order_relaxed atomics provide per-location atomicity and modification order without happens-before." },
  { id := "A-REPLAY",
    category := .runtime,
    summary := "Single-threadgroup witness replay assumes no earlier cross-threadgroup or later out-of-bounds store alters loads before the claimed fault." },
  { id := "A-LLVM14",
    category := .compiler,
    summary := "Apple AIR integer, pointer, lifetime, and control-flow instructions follow LLVM 14 LangRef semantics." },
  { id := "A-APPLE-FLOAT",
    category := .numeric,
    summary := "Apple Silicon GPU floating-point arithmetic follows IEEE 754 with measured Apple Silicon FTZ, rounding, and math-table rules." },
  { id := "A-IEEE754",
    category := .numeric,
    summary := "Floating-point operations and special-value rules follow IEEE 754-2019." },
  { id := "A-MEASURED",
    category := .hardware,
    summary := "Verdict rests on GPU probe behaviour measured on a validated Apple Silicon hardware/macOS profile." },
  { id := "A-LAUNCH-LIMITS",
    category := .hardware,
    summary := "Launches exceeding device threads-per-threadgroup or 64 KiB threadgroup-memory limits are silently skipped or truncated as measured." },
  { id := "A-GRID-WRAP",
    category := .hardware,
    summary := "Grid dimensions whose total thread count exceeds 2^32 wrap modulo 2^32 on Apple Silicon as measured." },
  { id := "A-MERGED-LOAD",
    category := .hardware,
    summary := "Unaligned loads exhibit measured Apple Silicon merged-load behaviour." },
  { id := "A-GPU-VALIDATION",
    category := .runtime,
    summary := "Apple Metal Shader Validation reports out-of-bounds, misaligned, or stack-overflow GPU faults faithfully." },
  { id := "A-DETERMINISTIC-NO-ATOMICS",
    category := .hardware,
    summary := "A race-free, atomic-free Metal compute kernel produces identical output bytes across repeated runs with identical exact inputs." },
  { id := "A-GPU-OBSERVATION",
    category := .runtime,
    summary := "Recorded GPU execution outputs and driver status codes faithfully reflect hardware execution of the replayed launch." },
  { id := "A-HOST-CONTRACT",
    category := .api,
    summary := "Stage C symbolic-sizes verdicts rest on the caller-supplied host launch-contract precondition (bound by pre_sha256)." },
  { id := "A-IDEAL-REAL",
    category := .numeric,
    summary := "Opt-in exact-real algebraic equivalence tier (Prove.IdealReal) models floating-point arithmetic over exact reals and is never bit-exact." },
  { id := "A-PROVE-DISJOINT-BUFS",
    category := .memoryModel,
    summary := "Prove-mode equivalence assumes distinct unaliased [[buffer(n)]] device buffer slots do not overlap in GPU memory." },
  { id := "A-OPAQUE-POINTWISE",
    category := .numeric,
    summary := "Prove-mode opaque floating-point and math-intrinsic congruence assumes deterministic pointwise functions of operands (ignoring NaN payload differences and external rounding state)." }
]

/-- All canonical assumption IDs in `registry`. -/
def validIds : List String := registry.map (·.id)

/-- True iff `id` is registered in `registry`. -/
def isKnown (id : String) : Bool := validIds.contains id

/-- Look up the canonical specification for `id`, if registered. -/
def lookup (id : String) : Option AssumptionSpec :=
  registry.find? (·.id == id)

/-- JSON serialization of the full assumption registry. -/
def registryJson : Json :=
  .arr (registry.map AssumptionSpec.toJson).toArray

theorem registry_nonempty : registry ≠ [] := by decide

theorem registry_count : registry.length = 25 := by decide

theorem registry_ids_nodup : validIds.Nodup := by decide

theorem isKnown_iff_mem (id : String) : isKnown id = true ↔ id ∈ validIds :=
  List.contains_iff_mem

end AIRLean.Verdict.Assumptions
