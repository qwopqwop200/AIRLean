import AIRLean.JsonUtil

/-! # When an advisory AIR patch is shown (`AIRLean.Verdict.PatchAccept`) -/

namespace AIRLean.Verdict.PatchAccept
open Lean AIRLean.JsonUtil

def notesOk (j : Json) : Bool :=
  let base := jArr j "base_notes"
  (jArr j "notes").all fun n => base.contains n || (asStr? n).any (·.startsWith "adaptive sampling")

def rule (j : Json) : List (String × Bool) :=
  let before := jArr j "before"; let after := jArr j "after"; let gone := jArr j "gone"
  [("reported", gone.head?.any before.contains),
   ("complete", jGet? j "unsupported" == some .null && (jArr j "base_tgs").all (jArr j "tgs").contains && notesOk j),
   ("gone", !after.any gone.contains),
   ("nothing new", after.all before.contains)]

def answer (j : Json) : Except String Json :=
  let miss := (rule j).filterMap fun (n, ok) => if ok then none else some n
  .ok (Json.mkObj [("accept", .bool miss.isEmpty), ("missing", toJson miss)])

end AIRLean.Verdict.PatchAccept
