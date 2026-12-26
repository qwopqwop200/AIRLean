import AIRLean.JsonUtil
import AIRLean.Verdict.Py

/-! # Custom / JIT kernel identity check (`kernel-identity`) -/

namespace AIRLean.Verdict.KernelIdentity
open Lean

inductive Outcome where
  | clean | suspect | definite
  deriving Repr, DecidableEq

def Outcome.name : Outcome → String
  | .clean => "clean" | .suspect => "suspect" | .definite => "definite"

def containsSubstr (hay needle : String) : Bool :=
  !needle.isEmpty && (hay.splitOn needle).length > 1

def normLF (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"
def isIncludeLine (line : String) : Bool := line.trimAscii.toString.startsWith "#include"

def nonIncludeChunks (expected : String) : Bool × List String :=
  let flush (cur acc : List String) : List String :=
    let chunk := ("\n".intercalate cur.reverse).trimAscii.toString
    if chunk.isEmpty then acc else chunk :: acc
  let rec go : List String → List String → List String → Bool → Bool × List String
    | [], cur, acc, seenInc => (seenInc, (flush cur acc).reverse)
    | ln :: lns, cur, acc, seenInc =>
      if isIncludeLine ln then go lns [] (flush cur acc) true else go lns (ln :: cur) acc seenInc
  go ((normLF expected).splitOn "\n") [] [] false

def containsOrdered : String → List String → Bool
  | _, [] => true
  | hay, c :: cs => match hay.splitOn c with
    | [] | [_] => false
    | _ :: rest => containsOrdered (c.intercalate rest) cs

def matchesSource (pipeline expected : String) : Bool :=
  if containsSubstr pipeline expected then true
  else
    let pipe := normLF pipeline; let exp := normLF expected
    if containsSubstr pipe exp then true
    else let p := nonIncludeChunks exp; p.1 && !p.2.isEmpty && containsOrdered pipe p.2

private def blankPair (a b : String) : Bool :=
  a.isEmpty || b.isEmpty || a.trimAscii.toString.isEmpty || b.trimAscii.toString.isEmpty

def decide (expected pipeline : String) (lazy ambiguous apple : Bool) (dispatchesInCall : Nat) :
    Outcome :=
  if blankPair expected pipeline then .clean
  else if matchesSource pipeline expected then .clean
  else if apple || lazy || ambiguous || dispatchesInCall != 1 then .suspect
  else .definite

def why (expected pipeline : String) (lazy ambiguous apple : Bool) (dispatchesInCall : Nat) :
    String :=
  if blankPair expected pipeline then "source unavailable"
  else if matchesSource pipeline expected then "pipeline source contains call source"
  else if apple then "Apple pipeline is capped at SUSPECT"
  else if lazy then "lazy evaluation (pipeline order may not match Python call)"
  else if ambiguous || dispatchesInCall != 1 then "ambiguous mark bracket (multiple or overlapping dispatches)"
  else "eager call's dispatched pipeline source does not contain the call's source"

/-! ## Soundness theorems -/

theorem matchesSource_of_containsSubstr {pipeline expected : String}
    (h : containsSubstr pipeline expected = true) :
    matchesSource pipeline expected = true := by simp [matchesSource, h]

theorem match_is_clean {expected pipeline : String} {lazy ambiguous apple : Bool} {n : Nat}
    (h : containsSubstr pipeline expected = true) :
    decide expected pipeline lazy ambiguous apple n = .clean := by
  unfold decide; split <;> first | rfl | simp [matchesSource_of_containsSubstr h]

theorem lazy_never_definite {expected pipeline : String} {ambiguous apple : Bool} {n : Nat} :
    decide expected pipeline true ambiguous apple n ≠ .definite := by
  unfold decide; split
  · simp
  · split <;> simp

theorem ambiguous_never_definite {expected pipeline : String} {lazy apple : Bool} {n : Nat} :
    decide expected pipeline lazy true apple n ≠ .definite := by
  unfold decide; split
  · simp
  · split <;> simp

theorem definite_sound {expected pipeline : String} {lazy ambiguous apple : Bool} {n : Nat}
    (h : decide expected pipeline lazy ambiguous apple n = .definite) :
    expected.isEmpty = false ∧
    pipeline.isEmpty = false ∧
    matchesSource pipeline expected = false ∧
    apple = false ∧
    lazy = false ∧
    ambiguous = false ∧
    n = 1 := by
  unfold decide blankPair at h
  repeat first | cases h | split at h
  rename_i h1 h2 h3
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at h1 h2 h3
  exact ⟨h1.1.1.1, h1.1.1.2, h2, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩

/-! ## JSON interface (`verdictcheck` `kernel-identity`) -/

def natOf (j : Json) (k : String) : Nat :=
  match Verdict.strictInt (JsonUtil.jGet j k) with | some (.ofNat n) => n | _ => 0

def answer (j : Json) : Json :=
  let expected := JsonUtil.jStr j "expected_source"
  let pipeline := JsonUtil.jStr j "pipeline_source"
  let lazy := JsonUtil.jBool j "lazy"
  let ambiguous := JsonUtil.jBool j "ambiguous"
  let apple := JsonUtil.jBool j "apple"
  let n := natOf j "dispatches_in_call"
  Json.mkObj [
    ("tier", .str (decide expected pipeline lazy ambiguous apple n).name),
    ("matched", .bool (matchesSource pipeline expected)),
    ("why", .str (why expected pipeline lazy ambiguous apple n))]

end AIRLean.Verdict.KernelIdentity
