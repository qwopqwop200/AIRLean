import AIRLean.JsonUtil
import AIRLean.Verdict.Guards

/-!
# The fuzzer's gate for a wrong output (`Cmd.FuzzCheck` / `Cmd.VerdictCheck`)

A fuzz case whose GPU output differs from the reference is CONFIRMED by what the GPU and the CPU
did on it and by Lean's check of the failing elements. The fuzz driver runs the library and reports
the observations (trusted inputs, not checked); the rule is here, as a list of named conditions that
`lake exe airlean-bin verdictcheck` answers for `observed` requests with path `fuzz`
(`AIRLean.Verdict.Observed.rules`):

* `hard kind`: the mismatch is not a soft one: a value error past the fuzzer's candidate margin
  (`value`; whether the element is really wrong is `lean element`'s question) or a hard kind
  (`tolerance.HARD_KINDS`: a wrong special value, index or exact value, an element left
  unwritten, ...), or a tie broken against a documented first-occurrence rule. `semantics` and
  an undocumented tie never are.
* `3/3`: the original case failed the same way in 3 of 3 GPU runs.
* `cpu`: the library's CPU backend on the same inputs ran and has no candidate mismatch (`pass`),
  and for a special value in float16 or bfloat16 its float32 path does not show the same
  special-value behaviour; or (half-precision arbitration) an exact design whose
  CPU path in float16 or bfloat16 accumulates in that type (measured: `half_acc`), where the
  CPU's float32 path passes instead (a CPU path that raised is no arbiter).
* `fresh`: the minimised case's standalone repro reproduced in a fresh process.
* `lean element`: `fuzzcheck` (`AIRLean.Fuzz`) confirms a failing element of the minimised case
  and finds the CPU's value of that element within the same bound (`lean`: the pairs of its
  answers, GPU then CPU).

Observations: `kind`, `dtype`, `tie_documented`, `reps`, `cpu` and `cpu32` (`pass`, `error`, the
CPU's candidate mismatch kind, or null when not run), `exact_ref`, `half_acc`, `fresh`, `lean`.
-/

namespace AIRLean.Verdict.FuzzGate
open Lean AIRLean.Verdict

/-- `tolerance.HARD_KINDS` and `value` (a value error past the candidate margin). -/
def hardKinds : List String :=
  ["value", "special", "index", "exact", "unwritten", "shape", "dtype", "crash", "invalid"]

def halfTypes : List String := ["float16", "bfloat16"]

def text (j : Json) : String := (JsonUtil.asStr? j).getD ""

def hard (j : Json) : Bool :=
  let kind := text (get j "kind")
  hardKinds.contains kind || (kind == "tie" && isTrue (get j "tie_documented"))

def cpuOk (j : Json) : Bool :=
  let kind := text (get j "kind")
  let half := halfTypes.contains (text (get j "dtype"))
  let cpu := get j "cpu"
  let cpu32 := get j "cpu32"
  let cpuRan := match cpu with | .str s => !s.isEmpty && s != "error" | _ => false
  (pyEq cpu (.str "pass") && !(kind == "special" && half && pyEq cpu32 (.str "special"))) ||
    (kind == "exact" && isTrue (get j "exact_ref") && half && isTrue (get j "half_acc") &&
      cpuRan && pyEq cpu32 (.str "pass"))

/-- Some element whose GPU value fuzzcheck confirms and whose CPU value it finds within. -/
def leanElement (j : Json) : Bool :=
  match get j "lean" with
  | .arr a => a.toList.any fun e => match e with
    | .arr #[g, c] => pyEq g (.str "confirmed") && pyEq c (.str "within")
    | _ => false
  | _ => false

def reps3 (j : Json) : Bool :=
  match strictInt (get j "reps") with
  | some r => r == 3
  | none => false

/-- The conditions of the rule, by name. -/
def rule (j : Json) : List (String × Bool) :=
  [("hard kind", hard j), ("3/3", reps3 j), ("cpu", cpuOk j),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED")), ("lean element", leanElement j)]

/-- A finding the rule confirms has a hard (or documented-tie) mismatch, reproduced 3/3, a CPU
backend that passes (or, for an exact design, a float32 CPU path that passes), a fresh-process
repro, and an element Lean confirms wrong on the GPU and within the bound on the CPU. -/
theorem rule_confirmed {j : Json} (h : ∀ c ∈ rule j, c.2 = true) :
    hard j = true ∧ reps3 j = true ∧ cpuOk j = true ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true ∧ leanElement j = true := by
  simp only [rule, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  exact h

end AIRLean.Verdict.FuzzGate
