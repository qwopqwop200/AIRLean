import AIRLean.Fuzz.More

/-!
`lake exe fuzzcheck`: decides fuzz CONFIRMED findings (`AIRLean.Fuzz.Check`, `AIRLean.Fuzz.More`). Reads one request
per line on stdin (`key=value` tokens: `id`, `op`, `dt`, `gpu`, `ref` and the op's inputs) and
answers each with one line, `id verdict lo=.. hi=.. bound=.. why=..`, `verdict` one of
`confirmed`, `within`, `unchecked`. Batch: one process, many requests, output flushed per line.
-/

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let l := line.trimAsciiEnd.toString
  unless l.isEmpty do
    out.putStrLn (AIRLean.Fuzz.answerAll l)
    out.flush
  loop inp out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
