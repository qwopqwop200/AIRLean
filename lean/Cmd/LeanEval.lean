import AIRLean.Sem.EvalDriver

namespace AIRLean.Cmd.LeanEval

/-- Thin CLI entrypoint for `lake exe airlean-bin leaneval` (`AIRLean.Sem.EvalDriver`). -/
def main (args : List String) : IO UInt32 := LeanEval.runCli args

end AIRLean.Cmd.LeanEval
