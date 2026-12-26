import AIRLean.JsonUtil
import AIRLean.Verdict.Py

/-! # The fuzzer's gate for a wrong output (`Cmd.FuzzCheck` / `Cmd.VerdictCheck`) -/

namespace AIRLean.Verdict.FuzzGate
open Lean AIRLean.Verdict

def hardKinds : List String :=
  ["value", "special", "index", "exact", "unwritten", "shape", "dtype", "crash", "invalid"]

def halfTypes : List String := ["float16", "bfloat16"]
def text (j : Json) : String := (JsonUtil.asStr? j).getD ""

def hard (j : Json) : Bool :=
  let kind := text (get j "kind")
  hardKinds.contains kind || (kind == "tie" && isTrue (get j "tie_documented"))

def cpuOk (j : Json) : Bool :=
  let kind := text (get j "kind"); let half := halfTypes.contains (text (get j "dtype"))
  let cpu := get j "cpu"; let cpu32 := get j "cpu32"
  let cpuRan := match cpu with | .str s => !s.isEmpty && s != "error" | _ => false
  (pyEq cpu (.str "pass") && !(kind == "special" && half && pyEq cpu32 (.str "special"))) ||
    (kind == "exact" && isTrue (get j "exact_ref") && half && isTrue (get j "half_acc") &&
      cpuRan && pyEq cpu32 (.str "pass"))

def leanElement (j : Json) : Bool :=
  match get j "lean" with
  | .arr a => a.toList.any fun
    | .arr #[g, c] => pyEq g (.str "confirmed") && pyEq c (.str "within")
    | _ => false
  | _ => false

def reps3 (j : Json) : Bool :=
  match strictInt (get j "reps") with
  | some r => r == 3
  | none => false

def rule (j : Json) : List (String × Bool) :=
  [("hard kind", hard j), ("3/3", reps3 j), ("cpu", cpuOk j),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED")), ("lean element", leanElement j)]

theorem rule_confirmed {j : Json} (h : ∀ c ∈ rule j, c.2 = true) :
    hard j = true ∧ reps3 j = true ∧ cpuOk j = true ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true ∧ leanElement j = true := by
  simp only [rule, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  exact h

end AIRLean.Verdict.FuzzGate
