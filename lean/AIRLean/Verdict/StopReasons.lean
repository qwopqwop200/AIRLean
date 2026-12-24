import Lean.Data.Json

/-!
# Canonical stop-reason codes and orthogonal per-stage checks (`Verdict/StopReasons.lean`)

Single source of truth for canonical machine-readable stop / incomplete / not-analysed reason
codes (`StopReason`) and the orthogonal per-stage status matrix (`CheckStatus`, `ChecksMatrix`).
Legacy human-readable stop reasons from coverage, replay, and pipeline reports map deterministically
to canonical codes via `StopReason.fromLegacy`.
-/

namespace AIRLean.Verdict.StopReasons
open Lean

/-- Canonical stop / incomplete / not-analysed reasons across all AIRLean stages. -/
inductive StopReason where
  | ok
  | timeLimit
  | stepLimit
  | moveLimit
  | traceLimit
  | byteLimit
  | oom
  | unsupportedConstruct
  | noAir
  | appleCode
  | tensorOps
  | bufferTooLarge
  | interpreterError
  | interrupted
  | budgetExceeded
  | filtered
  | unchanged
  | unverifiedHardware
  | solverTimeout
  | solverConflictLimit
  deriving DecidableEq, Repr, Inhabited

/-- Complete enumeration of all 20 canonical stop reasons. -/
def StopReason.all : List StopReason := [
  .ok,
  .timeLimit,
  .stepLimit,
  .moveLimit,
  .traceLimit,
  .byteLimit,
  .oom,
  .unsupportedConstruct,
  .noAir,
  .appleCode,
  .tensorOps,
  .bufferTooLarge,
  .interpreterError,
  .interrupted,
  .budgetExceeded,
  .filtered,
  .unchanged,
  .unverifiedHardware,
  .solverTimeout,
  .solverConflictLimit
]

/-- Canonical `snake_case` wire code for each `StopReason`. -/
def StopReason.code : StopReason → String
  | .ok => "ok"
  | .timeLimit => "time_limit"
  | .stepLimit => "step_limit"
  | .moveLimit => "move_limit"
  | .traceLimit => "trace_limit"
  | .byteLimit => "byte_limit"
  | .oom => "oom"
  | .unsupportedConstruct => "unsupported_construct"
  | .noAir => "no_air"
  | .appleCode => "apple_code"
  | .tensorOps => "tensor_ops"
  | .bufferTooLarge => "buffer_too_large"
  | .interpreterError => "interpreter_error"
  | .interrupted => "interrupted"
  | .budgetExceeded => "budget_exceeded"
  | .filtered => "filtered"
  | .unchanged => "unchanged"
  | .unverifiedHardware => "unverified_hardware"
  | .solverTimeout => "solver_timeout"
  | .solverConflictLimit => "solver_conflict_limit"

instance : ToString StopReason := ⟨StopReason.code⟩

/-- JSON encoding of a `StopReason` as its canonical code string. -/
def StopReason.toJson (r : StopReason) : Json := .str r.code

/-- Parse a canonical `snake_case` code string into a `StopReason`. -/
def StopReason.fromCode? : String → Option StopReason
  | "ok" => some .ok
  | "time_limit" => some .timeLimit
  | "step_limit" => some .stepLimit
  | "move_limit" => some .moveLimit
  | "trace_limit" => some .traceLimit
  | "byte_limit" => some .byteLimit
  | "oom" => some .oom
  | "unsupported_construct" => some .unsupportedConstruct
  | "no_air" => some .noAir
  | "apple_code" => some .appleCode
  | "tensor_ops" => some .tensorOps
  | "buffer_too_large" => some .bufferTooLarge
  | "interpreter_error" => some .interpreterError
  | "interrupted" => some .interrupted
  | "budget_exceeded" => some .budgetExceeded
  | "filtered" => some .filtered
  | "unchanged" => some .unchanged
  | "unverified_hardware" => some .unverifiedHardware
  | "solver_timeout" => some .solverTimeout
  | "solver_conflict_limit" => some .solverConflictLimit
  | _ => none

/-- True iff the stop reason represents a resource limit (time, steps, moves, trace, bytes,
memory, wall budget, or solver timeout/conflict cap). -/
def StopReason.isResourceLimit : StopReason → Bool
  | .timeLimit
  | .stepLimit
  | .moveLimit
  | .traceLimit
  | .byteLimit
  | .oom
  | .budgetExceeded
  | .solverTimeout
  | .solverConflictLimit => true
  | _ => false

/-- Substring predicate helper using total list-based search. -/
private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Whole-word predicate helper splitting on non-alphanumeric characters. -/
private def hasWord (haystack word : String) : Bool :=
  let rec go (cs : List Char) (cur : List Char) : Bool :=
    match cs with
    | [] => String.ofList cur.reverse == word
    | c :: rest =>
      if c.isAlphanum then go rest (c :: cur)
      else if String.ofList cur.reverse == word then true
      else go rest []
  go haystack.toList []

/-- Map a legacy human-readable stop / not-analysed reason string (or canonical code) to a
canonical `StopReason`. Specific patterns are matched before generic ones; unrecognised
non-empty error strings fail closed to `.interpreterError`. -/
def StopReason.fromLegacy (s : String) : StopReason :=
  let low := s.trimAscii.toString.toLower
  match StopReason.fromCode? low with
  | some r => r
  | none =>
    if low.isEmpty || low == "ok" then .ok
    else if hasSubstr low "solver timeout" || hasSubstr low "sat timeout"
            || hasSubstr low "cadical timeout" then .solverTimeout
    else if hasSubstr low "solver conflict" || hasSubstr low "conflict limit" then
      .solverConflictLimit
    else if hasSubstr low "buffer too large" then .bufferTooLarge
    else if hasSubstr low "tensor op" then .tensorOps
    else if hasSubstr low "apple code" then .appleCode
    else if low == "no air" || hasSubstr low "no air"
            || hasSubstr low "kernel not found in air index"
            || hasSubstr low "compile failed"
            || hasSubstr low "air index is for another version"
            || hasSubstr low "metallib extract failed" then .noAir
    else if hasSubstr low "unchanged" then .unchanged
    else if low == "filtered" || hasSubstr low "filtered" then .filtered
    else if hasSubstr low "interrupted" || hasSubstr low "sigint" then .interrupted
    else if hasSubstr low "unverified hardware" || hasSubstr low "untested hardware"
            || hasSubstr low "untested_hardware" then .unverifiedHardware
    else if hasSubstr low "out of memory" || hasSubstr low "memory limit"
            || hasSubstr low "sigkill" || hasWord low "oom" then .oom
    else if hasSubstr low "step limit" || hasSubstr low "step budget"
            || hasSubstr low "out of steps" || hasSubstr low "max_steps" then .stepLimit
    else if hasSubstr low "move limit" || hasSubstr low "move budget"
            || hasSubstr low "scheduler moves" then .moveLimit
    else if hasSubstr low "trace limit" || hasSubstr low "trace cap" then .traceLimit
    else if hasSubstr low "byte limit" || hasSubstr low "byte budget" then .byteLimit
    else if hasSubstr low "time limit" || hasSubstr low "timeout"
            || hasSubstr low "timed out" || hasSubstr low "time_limited" then .timeLimit
    else if hasSubstr low "budget" then .budgetExceeded
    else if hasSubstr low "unsupported" || hasSubstr low "not modelled"
            || hasSubstr low "grid not known" || hasSubstr low "linked functions"
            || hasSubstr low "interpreter off" then .unsupportedConstruct
    else .interpreterError

/-- Orthogonal execution status of an individual analysis stage. -/
inductive CheckStatus where
  | passed
  | failed
  | incomplete
  | notRun
  | notRequested
  deriving DecidableEq, Repr, Inhabited

/-- Complete enumeration of all 5 check statuses. -/
def CheckStatus.all : List CheckStatus := [
  .passed,
  .failed,
  .incomplete,
  .notRun,
  .notRequested
]

/-- Canonical `snake_case` wire string for a `CheckStatus`. -/
def CheckStatus.toString : CheckStatus → String
  | .passed => "passed"
  | .failed => "failed"
  | .incomplete => "incomplete"
  | .notRun => "not_run"
  | .notRequested => "not_requested"

instance : ToString CheckStatus := ⟨CheckStatus.toString⟩

/-- JSON encoding of a `CheckStatus`. -/
def CheckStatus.toJson (s : CheckStatus) : Json := .str s.toString

/-- Orthogonal per-stage check status matrix covering stages A–D and inter-dispatch hazards. -/
structure ChecksMatrix where
  stageA : CheckStatus := .notRun
  stageB : CheckStatus := .notRun
  stageC : CheckStatus := .notRun
  stageD : CheckStatus := .notRun
  interDispatch : CheckStatus := .notRun
  deriving DecidableEq, Repr, Inhabited

/-- JSON serialization of a `ChecksMatrix`. -/
def ChecksMatrix.toJson (m : ChecksMatrix) : Json :=
  Json.mkObj [
    ("stage_a", m.stageA.toJson),
    ("stage_b", m.stageB.toJson),
    ("stage_c", m.stageC.toJson),
    ("stage_d", m.stageD.toJson),
    ("inter_dispatch", m.interDispatch.toJson)
  ]

/-! ## Headline Theorems -/

/-- Every `StopReason` has a unique canonical `snake_case` code. -/
theorem StopReason.code_injective : ∀ a b : StopReason, a.code = b.code → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The `.ok` stop reason is never classified as a resource limit. -/
theorem StopReason.ok_not_resourceLimit : StopReason.ok.isResourceLimit = false := rfl

/-- Every `CheckStatus` has a unique canonical string representation. -/
theorem CheckStatus.toString_injective : ∀ a b : CheckStatus, a.toString = b.toString → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `StopReason.fromCode?` is a left inverse of `StopReason.code`. -/
theorem StopReason.fromCode?_code (r : StopReason) : StopReason.fromCode? r.code = some r := by
  cases r <;> rfl

/-- Every `StopReason` appears in `StopReason.all`. -/
theorem StopReason.all_complete (r : StopReason) : r ∈ StopReason.all := by
  cases r <;> decide

end AIRLean.Verdict.StopReasons
