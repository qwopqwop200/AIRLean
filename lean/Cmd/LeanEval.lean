import AIRLean.Sem.EvalDriver

namespace AIRLean.Cmd.LeanEval

/-!
Thin CLI entrypoint for `lake exe airlean-bin leaneval`.
All evaluation, finder, Stage D reference, observation, symbolic search, parallel-TG
sequential-recheck, and strict CLI option parsing logic lives in `AIRLean.Sem.EvalDriver`.
-/

def main (args : List String) : IO UInt32 :=
  LeanEval.runCli args

end AIRLean.Cmd.LeanEval
