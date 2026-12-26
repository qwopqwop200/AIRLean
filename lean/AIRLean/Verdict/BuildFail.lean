import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.Observed

/-! # Kernel build-failure verdict rules (`AIRLean.Verdict.BuildFail`) -/

namespace AIRLean.Verdict.BuildFail

open Lean AIRLean.Verdict
open AIRLean.JsonUtil (jGet jStr)
open AIRLean.Verdict.Observed (pyLower pyStrip)

def isApplePath (p : String) : Bool := p.startsWith "/System/" || p.startsWith "/usr/lib/"
def isApple (libPath callerImg : String) : Bool := isApplePath libPath || isApplePath callerImg

def firstNonEmptyLine (s : String) : String :=
  ((s.splitOn "\n").find? fun ln => !(pyStrip ln).isEmpty).map pyStrip |>.getD ""

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def containsWord (hay needle : String) : Bool :=
  let ns := needle.toList
  if ns.isEmpty then false
  else
    let rec go (prevWord : Bool) : List Char → Bool
      | [] => false
      | c :: cs =>
        let hit := !prevWord && ns.isPrefixOf (c :: cs) &&
          match (c :: cs).drop ns.length with | [] => true | d :: _ => !isWordChar d
        hit || go (isWordChar c) cs
    go false hay.toList

def missingCues : List String :=
  ["not found", "missing", "unable to load", "program_source",
   "failed to create", "failed to find", "failed to compile",
   "failed to load", "could not load", "cannot load", "mtlcompiler",
   "mtllibraryerrordomain", "compile error", "compilation failed"]

def errorMarkers : List String :=
  ["error:", "failed", "unable to", "not found", "missing", "program_source",
   "mtlcompiler", "mtllibrary", "metallib", "undeclared", "invalid", "undefined"]

def errorMatchesExit (errText fnName stderrTail : String) : Bool :=
  let tail := pyLower stderrTail
  let fl := pyLower (firstNonEmptyLine errText)
  let fnLo := pyLower fnName
  (fl.length ≥ 16 && errorMarkers.any (contains fl ·) && contains tail fl) ||
  (fnLo.length ≥ 4 && (tail.splitOn "\n").any fun ln => containsWord ln fnLo && missingCues.any (contains ln ·))

def decide (libPath callerImg errText fnName stderrTail : String) (exitCode : Int) :
    String × String :=
  if isApple libPath callerImg then
    (SUSPECT, "Apple library or caller")
  else if exitCode == 0 then
    (SUSPECT, "program recovered and exited 0 (feature probe)")
  else if !errorMatchesExit errText fnName stderrTail then
    (SUSPECT, "program exit stderr does not match the build failure")
  else
    (DEFINITE, "non-Apple kernel build failure matching program exit")

def answer (j : Json) : Json :=
  let lp := jStr j "library_path"; let ci := jStr j "caller_image"
  let err := jStr j "error"; let fn := jStr j "name"; let tail := jStr j "stderr_tail"
  let rc := (strictInt (jGet j "exit_code")).getD 0
  let (tier, why) := decide lp ci err fn tail rc
  Json.mkObj [("tier", .str tier), ("why", .str why),
              ("apple", .bool (isApple lp ci)),
              ("matched_exit", .bool (rc != 0 && errorMatchesExit err fn tail))]

theorem build_fail_definite_requires_non_apple_and_exit
    {lp ci err fn tail : String} {rc : Int}
    (h : (decide lp ci err fn tail rc).1 = DEFINITE) :
    isApple lp ci = false ∧ rc ≠ 0 ∧ errorMatchesExit err fn tail = true := by
  unfold decide at h
  cases ha : isApple lp ci <;> cases hrc : (rc == 0) <;> cases hm : errorMatchesExit err fn tail <;>
    simp_all [SUSPECT, DEFINITE]

theorem build_fail_recovered_is_suspect
    {lp ci err fn tail : String} {rc : Int} (h : rc = 0) :
    (decide lp ci err fn tail rc).1 = SUSPECT := by
  subst h; unfold decide; cases isApple lp ci <;> simp

end AIRLean.Verdict.BuildFail
