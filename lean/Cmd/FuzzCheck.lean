import AIRLean.Fuzz.More
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.FuzzCheck

/-!
`lake exe airlean-bin fuzzcheck`: decides fuzz CONFIRMED findings (`AIRLean.Fuzz.Check`, `AIRLean.Fuzz.More`). Reads one request
per line on stdin (`key=value` tokens: `id`, `op`, `dt`, `gpu`, `ref` and the op's inputs) and
answers each with one line, `id verdict lo=.. hi=.. bound=.. why=..`, `verdict` one of
`confirmed`, `within`, `unchecked`. Batch: one process, many requests, output flushed per line.
-/

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let l := line.trimAsciiEnd.toString
  unless l.isEmpty do
    let ans := AIRLean.Fuzz.answerAll l
    let ans ←
      if (ans.splitOn " ").getD 1 "" == "confirmed" then
        try
          AIRLean.Verdict.Seal.appendRecord
            { decider := "fuzzcheck", source := "fuzz", kind := "numeric",
              tier := AIRLean.Verdict.Seal.CONFIRMED }
          pure ans
        catch e =>
          let id := (ans.splitOn " ").getD 0 "0"
          let msg := ((toString e).replace "\n" " ").replace "\r" " "
          pure s!"{id} unchecked why=seal-error: {msg}"
      else
        pure ans
    out.putStrLn ans
    out.flush
  loop inp out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)

end AIRLean.Cmd.FuzzCheck
