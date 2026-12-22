import Lean.Data.Json
import AIRLean.Verdict.Observed

/-!
# Kernel build-failure verdict rules

Decides the tier of a recorded Metal library, function, or compute-pipeline creation failure
(`phase = "build-failed"` in `<rec>.meta.jsonl`):

* `DEFINITE` iff the failing library/caller is not Apple-owned (`/System/`, `/usr/lib/`), the
  recorded program exited with a non-zero status, AND its stderr contains the build failure's
  error text (or the failing function name alongside a Metal build/missing-kernel cue).
* `SUSPECT` otherwise — in particular, any recovered feature probe where the program exited 0
  or proceeded past the probe is always `SUSPECT`, never `DEFINITE`.
-/

namespace AIRLean.Verdict.BuildFail

open Lean AIRLean.Verdict
open AIRLean.Verdict.Observed (pyLower pyStrip)

def DEFINITE := "definite"
def SUSPECT := "suspect"

def isApplePath (p : String) : Bool :=
  p.startsWith "/System/" || p.startsWith "/usr/lib/"

def isApple (libPath callerImg : String) : Bool :=
  isApplePath libPath || isApplePath callerImg

def firstNonEmptyLine (s : String) : String :=
  match (s.splitOn "\n").find? fun ln => !(pyStrip ln).isEmpty with
  | some ln => pyStrip ln
  | none => ""

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def containsWord (hay needle : String) : Bool :=
  let hs := hay.toList
  let ns := needle.toList
  if ns.isEmpty then false
  else
    let rec go (prevWord : Bool) : List Char → Bool
      | [] => false
      | c :: cs =>
        let hit := !prevWord && ns.isPrefixOf (c :: cs) &&
          match (c :: cs).drop ns.length with
          | [] => true
          | d :: _ => !isWordChar d
        hit || go (isWordChar c) cs
    go false hs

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
  if fl.length ≥ 16 && errorMarkers.any (contains fl ·) && contains tail fl then true
  else if fnLo.length ≥ 4 && (tail.splitOn "\n").any (fun ln =>
      containsWord ln fnLo && missingCues.any (contains ln ·)) then true
  else false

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

def intField (j : Json) (k : String) : Int :=
  match get j k with
  | .num n => if n.exponent == 0 then n.mantissa else 0
  | _ => 0

private def strField (j : Json) (k : String) : String :=
  match get j k with | .str s => s | _ => ""

def answer (j : Json) : Json :=
  let lp := strField j "library_path"
  let ci := strField j "caller_image"
  let err := strField j "error"
  let fn := strField j "name"
  let tail := strField j "stderr_tail"
  let rc := intField j "exit_code"
  let (tier, why) := decide lp ci err fn tail rc
  Json.mkObj [("tier", .str tier), ("why", .str why),
              ("apple", .bool (isApple lp ci)),
              ("matched_exit", .bool (rc != 0 && errorMatchesExit err fn tail))]

theorem build_fail_definite_requires_non_apple_and_exit
    {lp ci err fn tail : String} {rc : Int}
    (h : (decide lp ci err fn tail rc).1 = DEFINITE) :
    isApple lp ci = false ∧ rc ≠ 0 ∧ errorMatchesExit err fn tail = true := by
  unfold decide at h
  by_cases ha : isApple lp ci = true
  · simp [ha, SUSPECT, DEFINITE] at h
  · have hfa : isApple lp ci = false := Bool.eq_false_iff.mpr ha
    by_cases hrc : rc == 0
    · simp [hfa, hrc, SUSPECT, DEFINITE] at h
    · have hne : rc ≠ 0 := by simpa using hrc
      by_cases hm : errorMatchesExit err fn tail = true
      · exact ⟨hfa, hne, hm⟩
      · have hfm : errorMatchesExit err fn tail = false := Bool.eq_false_iff.mpr hm
        simp [hfa, hrc, hfm, SUSPECT, DEFINITE] at h

theorem build_fail_recovered_is_suspect
    {lp ci err fn tail : String} {rc : Int} (h : rc = 0) :
    (decide lp ci err fn tail rc).1 = SUSPECT := by
  subst h
  unfold decide
  by_cases ha : isApple lp ci = true <;> simp [ha]

end AIRLean.Verdict.BuildFail
