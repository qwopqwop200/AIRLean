import Lean.Data.Json

/-! # Canonical stop-reason codes and orthogonal per-stage checks (`Verdict/StopReasons.lean`) -/

namespace AIRLean.Verdict.StopReasons
open Lean

inductive StopReason where
  | ok | timeLimit | stepLimit | moveLimit | traceLimit | byteLimit | oom
  | unsupportedConstruct | noAir | appleCode | tensorOps | bufferTooLarge
  | interpreterError | interrupted | budgetExceeded | filtered | unchanged
  | unverifiedHardware | solverTimeout | solverConflictLimit
  deriving DecidableEq, Repr, Inhabited

def StopReason.code : StopReason → String
  | .ok => "ok" | .timeLimit => "time_limit" | .stepLimit => "step_limit"
  | .moveLimit => "move_limit" | .traceLimit => "trace_limit" | .byteLimit => "byte_limit"
  | .oom => "oom" | .unsupportedConstruct => "unsupported_construct" | .noAir => "no_air"
  | .appleCode => "apple_code" | .tensorOps => "tensor_ops" | .bufferTooLarge => "buffer_too_large"
  | .interpreterError => "interpreter_error" | .interrupted => "interrupted"
  | .budgetExceeded => "budget_exceeded" | .filtered => "filtered" | .unchanged => "unchanged"
  | .unverifiedHardware => "unverified_hardware" | .solverTimeout => "solver_timeout"
  | .solverConflictLimit => "solver_conflict_limit"
def StopReason.all : List StopReason := [
  .ok, .timeLimit, .stepLimit, .moveLimit, .traceLimit, .byteLimit, .oom,
  .unsupportedConstruct, .noAir, .appleCode, .tensorOps, .bufferTooLarge,
  .interpreterError, .interrupted, .budgetExceeded, .filtered, .unchanged,
  .unverifiedHardware, .solverTimeout, .solverConflictLimit]
instance : ToString StopReason := ⟨StopReason.code⟩
def StopReason.toJson (r : StopReason) : Json := .str r.code
def StopReason.fromCode? (s : String) : Option StopReason := StopReason.all.find? (·.code == s)

def StopReason.isResourceLimit : StopReason → Bool
  | .timeLimit | .stepLimit | .moveLimit | .traceLimit | .byteLimit
  | .oom | .budgetExceeded | .solverTimeout | .solverConflictLimit => true
  | _ => false

private def hasSubstr (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1

private def hasWord (haystack word : String) : Bool :=
  let rec go : List Char → List Char → Bool
    | [], cur => String.ofList cur.reverse == word
    | c :: rest, cur =>
      if c.isAlphanum then go rest (c :: cur)
      else String.ofList cur.reverse == word || go rest []
  go haystack.toList []

private def legacyStopRules : List (List String × List String × StopReason) := [
  (["solver timeout", "sat timeout", "cadical timeout"], [], .solverTimeout),
  (["solver conflict", "conflict limit"], [], .solverConflictLimit),
  (["buffer too large"], [], .bufferTooLarge), (["tensor op"], [], .tensorOps),
  (["apple code"], [], .appleCode),
  (["no air", "kernel not found in air index", "compile failed",
    "air index is for another version", "metallib extract failed"], [], .noAir),
  (["unchanged"], [], .unchanged), (["filtered"], [], .filtered),
  (["interrupted", "sigint"], [], .interrupted),
  (["unverified hardware", "untested hardware", "untested_hardware"], [], .unverifiedHardware),
  (["out of memory", "memory limit", "sigkill"], ["oom"], .oom),
  (["step limit", "step budget", "out of steps", "max_steps"], [], .stepLimit),
  (["move limit", "move budget", "scheduler moves"], [], .moveLimit),
  (["trace limit", "trace cap"], [], .traceLimit), (["byte limit", "byte budget"], [], .byteLimit),
  (["time limit", "timeout", "timed out", "time_limited"], [], .timeLimit),
  (["budget"], [], .budgetExceeded),
  (["unsupported", "not modelled", "grid not known", "linked functions", "interpreter off"], [], .unsupportedConstruct)]

def StopReason.fromLegacy (s : String) : StopReason :=
  let low := s.trimAscii.toString.toLower
  (StopReason.fromCode? low).getD <|
    if low.isEmpty || low == "ok" then .ok
    else ((legacyStopRules.find? fun (subs, words, _) =>
      subs.any (hasSubstr low) || words.any (hasWord low)).map (·.2.2)).getD .interpreterError

inductive CheckStatus where
  | passed | failed | incomplete | notRun | notRequested
  deriving DecidableEq, Repr, Inhabited

def CheckStatus.toString : CheckStatus → String
  | .passed => "passed" | .failed => "failed" | .incomplete => "incomplete"
  | .notRun => "not_run" | .notRequested => "not_requested"
def CheckStatus.all : List CheckStatus := [.passed, .failed, .incomplete, .notRun, .notRequested]
instance : ToString CheckStatus := ⟨CheckStatus.toString⟩
def CheckStatus.toJson (s : CheckStatus) : Json := .str s.toString

structure ChecksMatrix where
  stageA : CheckStatus := .notRun
  stageB : CheckStatus := .notRun
  stageC : CheckStatus := .notRun
  stageD : CheckStatus := .notRun
  interDispatch : CheckStatus := .notRun
  deriving DecidableEq, Repr, Inhabited

def ChecksMatrix.toJson (m : ChecksMatrix) : Json :=
  Json.mkObj [("stage_a", m.stageA.toJson), ("stage_b", m.stageB.toJson),
    ("stage_c", m.stageC.toJson), ("stage_d", m.stageD.toJson), ("inter_dispatch", m.interDispatch.toJson)]

/-! ## Headline Theorems -/

theorem StopReason.fromCode?_code (r : StopReason) : StopReason.fromCode? r.code = some r := by
  cases r <;> rfl

theorem StopReason.code_injective : ∀ a b : StopReason, a.code = b.code → a = b := fun a b h => by
  have := congrArg StopReason.fromCode? h; simpa [StopReason.fromCode?_code] using this

theorem StopReason.ok_not_resourceLimit : StopReason.ok.isResourceLimit = false := rfl

theorem CheckStatus.toString_injective : ∀ a b : CheckStatus, a.toString = b.toString → a = b := fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end AIRLean.Verdict.StopReasons
