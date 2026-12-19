import Cmd.VerdictCheck
import Cmd.CoverageCheck
import Cmd.HazardCheck
import Cmd.NanCheck
import Cmd.ApiCheck
import Cmd.SymbCheck
import Cmd.FuzzCheck
import Cmd.OverflowCheck
import Cmd.AirCheck
import Cmd.MonitorCheck
import Cmd.LeanEval
import Cmd.ProveCheck

/-! Multicall Lean executable `airlean-bin`: dispatches `verdictcheck` .. `proveCheck` by first argument. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | "verdictcheck" :: _ => AIRLean.Cmd.VerdictCheck.main
  | "coveragecheck" :: _ => AIRLean.Cmd.CoverageCheck.main
  | "hazardcheck" :: _ => AIRLean.Cmd.HazardCheck.main
  | "nancheck" :: _ => AIRLean.Cmd.NanCheck.main
  | "apicheck" :: _ => AIRLean.Cmd.ApiCheck.main
  | "symbcheck" :: rest => AIRLean.Cmd.SymbCheck.main rest
  | "fuzzcheck" :: _ => do AIRLean.Cmd.FuzzCheck.main; pure 0
  | "overflowcheck" :: _ => do AIRLean.Cmd.OverflowCheck.main; pure 0
  | "airlean-check" :: rest => AIRLean.Cmd.AirCheck.main rest
  | "monitorcheck" :: rest => AIRLean.Cmd.MonitorCheck.main rest
  | "leaneval" :: rest => AIRLean.Cmd.LeanEval.main rest
  | "proveCheck" :: rest => AIRLean.Cmd.ProveCheck.main rest
  | cmd :: _ => do IO.eprintln s!"airlean-bin: unknown subcommand '{cmd}' (expected one of: verdictcheck, coveragecheck, hazardcheck, nancheck, apicheck, symbcheck, fuzzcheck, overflowcheck, airlean-check, monitorcheck, leaneval, proveCheck)"; pure 2
  | [] => do IO.eprintln "airlean-bin: missing subcommand (expected one of: verdictcheck, coveragecheck, hazardcheck, nancheck, apicheck, symbcheck, fuzzcheck, overflowcheck, airlean-check, monitorcheck, leaneval, proveCheck)"; pure 2
