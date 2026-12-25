import AIRLean.Verdict.Py

/-!
# When an advisory AIR patch is shown (`AIRLean.Report.PatchGen` / `Cmd.ReportCmd`)

`AIRLean.Report.PatchGen` builds candidate edits of a kernel's AIR (a barrier, a bounds guard) and
the native pipeline runs each again on stage B's engine; whether a candidate is shown is decided
here, for `lake exe airlean-bin verdictcheck`'s `patch-accept` requests. Advice only: no finding,
tier or exit status rests on it.

Observations: `before` and `after`, the findings of the original and of the patched run as
`[kind, original AIR line]` pairs (a patched line maps back to the original one; null when it is
new); `gone`, the finding and its partner; the threadgroups each run ran (`base_tgs`, `tgs`);
the notes of each (`base_notes`, `notes`); `unsupported`, why the patched run stopped (null: it
did not).

* `reported`: the original run still reports the finding (the first pair of `gone`);
* `complete`: the patched run stopped for nothing, ran every threadgroup the original ran, and
  has no note the original did not (adaptive sampling aside);
* `gone`: the patched run reports neither the finding nor its partner;
* `nothing new`: every finding of the patched run is one of the original's.
-/

namespace AIRLean.Verdict.PatchAccept
open Lean AIRLean.Verdict

def list (j : Json) (k : String) : List Json :=
  match get j k with
  | .arr a => a.toList
  | _ => []

def notesOk (j : Json) : Bool :=
  let base := list j "base_notes"
  (list j "notes").all fun n =>
    base.contains n || match n with
      | .str s => s.startsWith "adaptive sampling"
      | _ => false

/-- The conditions, by name. -/
def rule (j : Json) : List (String × Bool) :=
  let before := list j "before"
  let after := list j "after"
  let gone := list j "gone"
  [("reported", match gone.head? with | some f => before.contains f | none => false),
   ("complete", get? j "unsupported" == some .null &&
      (list j "base_tgs").all (list j "tgs").contains && notesOk j),
   ("gone", !after.any gone.contains),
   ("nothing new", after.all before.contains)]

/-- `{"accept": b, "missing": [names]}`. -/
def answer (j : Json) : Except String Json :=
  let miss := (rule j).filterMap fun (n, ok) => if ok then none else some n
  .ok (Json.mkObj [("accept", .bool miss.isEmpty), ("missing", toJson miss)])

end AIRLean.Verdict.PatchAccept
