import AIRLean.Verdict.Py

/-!
# Custom / JIT kernel identity check (`kernel-identity`)

Checks whether a Metal pipeline dispatched for a custom or JIT kernel call (`torch.mps.compile_shader`,
`mx.fast.metal_kernel`) actually contains the source passed to that call:

* `clean`: either source is unavailable, or the dispatched pipeline source contains the expected
  call source as a substring.
* `definite`: the expected source is absent from the dispatched pipeline source, the call is
  eager (`lazy = false`), the mark bracket is unambiguous (`ambiguous = false`,
  `dispatches_in_call = 1`), and the pipeline is not Apple code (`apple = false`).
* `suspect`: the expected source is absent, but the call is lazily evaluated (`lazy = true`),
  the mark bracket is ambiguous (`ambiguous = true` or `dispatches_in_call ≠ 1`), or the pipeline
  is Apple code (`apple = true`).
-/

namespace AIRLean.Verdict.KernelIdentity
open Lean

inductive Outcome where
  | clean
  | suspect
  | definite
  deriving Repr, DecidableEq

def Outcome.name : Outcome → String
  | .clean => "clean"
  | .suspect => "suspect"
  | .definite => "definite"

/-- Pure substring check: `needle` occurs inside `hay` (requires `!needle.isEmpty`). -/
def containsSubstr (hay needle : String) : Bool :=
  !needle.isEmpty && (hay.splitOn needle).length > 1

/-- Normalize CRLF and bare CR line endings to LF. -/
def normLF (s : String) : String :=
  (s.replace "\r\n" "\n").replace "\r" "\n"

/-- True when `line` is a preprocessor `#include` directive (ignoring surrounding whitespace). -/
def isIncludeLine (line : String) : Bool :=
  line.trimAscii.toString.startsWith "#include"

/-- Split `expected` around `#include` lines into trimmed, non-empty contiguous code chunks,
returning `(hasInclude, chunks)`. -/
def nonIncludeChunks (expected : String) : Bool × List String :=
  let lines := (normLF expected).splitOn "\n"
  let rec go : List String → List String → List String → Bool → Bool × List String
    | [], cur, acc, seenInc =>
      let chunk := ("\n".intercalate cur.reverse).trimAscii.toString
      let acc' := if chunk.isEmpty then acc else chunk :: acc
      (seenInc, acc'.reverse)
    | ln :: lns, cur, acc, seenInc =>
      if isIncludeLine ln then
        let chunk := ("\n".intercalate cur.reverse).trimAscii.toString
        let acc' := if chunk.isEmpty then acc else chunk :: acc
        go lns [] acc' true
      else
        go lns (ln :: cur) acc seenInc
  go lines [] [] false

/-- True when every non-empty chunk in `chunks` occurs in `hay` in order. -/
def containsOrdered : String → List String → Bool
  | _, [] => true
  | hay, c :: cs =>
    match hay.splitOn c with
    | [] | [_] => false
    | _ :: rest => containsOrdered (c.intercalate rest) cs

/-- True when `pipeline` contains `expected` verbatim (or after normalizing line endings), or
(when `expected` has `#include` directives that a framework such as PyTorch `compile_shader`
expands before Metal compilation) contains every non-`#include` chunk of `expected` in order. -/
def matchesSource (pipeline expected : String) : Bool :=
  if containsSubstr pipeline expected then true
  else
    let pipe := normLF pipeline
    let exp := normLF expected
    if containsSubstr pipe exp then true
    else
      let p := nonIncludeChunks exp
      p.1 && !p.2.isEmpty && containsOrdered pipe p.2

/-- Verdict rule for custom / JIT kernel identity. -/
def decide (expected pipeline : String) (lazy ambiguous apple : Bool) (dispatchesInCall : Nat) :
    Outcome :=
  if expected.isEmpty || pipeline.isEmpty ||
      expected.trimAscii.toString.isEmpty || pipeline.trimAscii.toString.isEmpty then .clean
  else if matchesSource pipeline expected then .clean
  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect
  else .definite

def why (expected pipeline : String) (lazy ambiguous apple : Bool) (dispatchesInCall : Nat) :
    String :=
  if expected.isEmpty || pipeline.isEmpty ||
      expected.trimAscii.toString.isEmpty || pipeline.trimAscii.toString.isEmpty then
    "source unavailable"
  else if matchesSource pipeline expected then "pipeline source contains call source"
  else if apple then "Apple pipeline is capped at SUSPECT"
  else if lazy then "lazy evaluation (pipeline order may not match Python call)"
  else if ambiguous || dispatchesInCall != 1 then
    "ambiguous mark bracket (multiple or overlapping dispatches)"
  else "eager call's dispatched pipeline source does not contain the call's source"

/-! ## Soundness theorems -/

theorem matchesSource_of_containsSubstr {pipeline expected : String}
    (h : containsSubstr pipeline expected = true) :
    matchesSource pipeline expected = true := by
  unfold matchesSource
  simp [h]

theorem match_is_clean {expected pipeline : String} {lazy ambiguous apple : Bool} {n : Nat}
    (h : containsSubstr pipeline expected = true) :
    decide expected pipeline lazy ambiguous apple n = .clean := by
  unfold decide
  split
  · rfl
  · simp [matchesSource_of_containsSubstr h]

theorem lazy_never_definite {expected pipeline : String} {ambiguous apple : Bool} {n : Nat} :
    decide expected pipeline true ambiguous apple n ≠ .definite := by
  unfold decide
  split
  · simp
  · split
    · simp
    · simp

theorem ambiguous_never_definite {expected pipeline : String} {lazy apple : Bool} {n : Nat} :
    decide expected pipeline lazy true apple n ≠ .definite := by
  unfold decide
  split
  · simp
  · split
    · simp
    · simp

theorem definite_sound {expected pipeline : String} {lazy ambiguous apple : Bool} {n : Nat}
    (h : decide expected pipeline lazy ambiguous apple n = .definite) :
    expected.isEmpty = false ∧
    pipeline.isEmpty = false ∧
    matchesSource pipeline expected = false ∧
    apple = false ∧
    lazy = false ∧
    ambiguous = false ∧
    n = 1 := by
  unfold decide at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2 h3
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at h1 h2 h3
        exact ⟨h1.1.1.1, h1.1.1.2, h2, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩

/-! ## JSON interface (`verdictcheck` `kernel-identity`) -/

def strOf (j : Json) (k : String) : String :=
  match Verdict.get j k with
  | .str s => s
  | _ => ""

def boolOf (j : Json) (k : String) : Bool :=
  match Verdict.get j k with
  | .bool b => b
  | _ => false

def natOf (j : Json) (k : String) : Nat :=
  match Verdict.strictInt (Verdict.get j k) with
  | some i => if i ≥ 0 then i.toNat else 0
  | none => 0

def answer (j : Json) : Json :=
  let expected := strOf j "expected_source"
  let pipeline := strOf j "pipeline_source"
  let lazy := boolOf j "lazy"
  let ambiguous := boolOf j "ambiguous"
  let apple := boolOf j "apple"
  let n := natOf j "dispatches_in_call"
  let res := decide expected pipeline lazy ambiguous apple n
  Json.mkObj [
    ("tier", .str res.name),
    ("matched", .bool (matchesSource pipeline expected)),
    ("why", .str (why expected pipeline lazy ambiguous apple n)),
  ]

end AIRLean.Verdict.KernelIdentity
