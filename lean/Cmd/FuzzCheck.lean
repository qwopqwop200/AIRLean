import AIRLean.Fuzz.More
import AIRLean.Verdict.Seal
import Cmd.JsonRpc

namespace AIRLean.Cmd.FuzzCheck

/-! `lake exe airlean-bin fuzzcheck`: decides fuzz CONFIRMED findings (`AIRLean.Fuzz.More`)
in batch over stdin→stdout (`key=value` requests → `id verdict lo=.. hi=.. bound=.. why=..`). -/

open AIRLean.Cmd.JsonRpc

def main : IO Unit :=
  runLinesUnitIO fun l => do
    let ans := AIRLean.Fuzz.answerAll l
    let ans ← if (ans.splitOn " ").getD 1 "" == "confirmed" then
      try
        AIRLean.Verdict.Seal.appendRecord
          { decider := "fuzzcheck", source := "fuzz", kind := "numeric", tier := AIRLean.Verdict.Seal.CONFIRMED }
        pure ans
      catch e =>
        let id := (ans.splitOn " ").getD 0 "0"
        let msg := ((toString e).replace "\n" " ").replace "\r" " "
        pure s!"{id} unchecked why=seal-error: {msg}"
    else pure ans
    pure (some ans)

end AIRLean.Cmd.FuzzCheck
