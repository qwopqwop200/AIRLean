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
import Cmd.MetallibParse
import Cmd.WaveCheck
import Cmd.NativeCli

/-! Multicall Lean executable `airlean-bin`: dispatches `verdictcheck` .. `proveCheck`, plus `metallibparse`, `wavecheck`, and `nativecli`, by first argument. -/

private def expectedCmds : String :=
  "verdictcheck, coveragecheck, hazardcheck, nancheck, apicheck, symbcheck, fuzzcheck, overflowcheck, airlean-check, monitorcheck, leaneval, proveCheck, metallibparse, wavecheck, nativecli"

private def rejectArgs (cmd : String) : IO UInt32 := do
  IO.eprintln s!"airlean-bin: {cmd} takes no arguments"
  pure 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verdictcheck"] => AIRLean.Cmd.VerdictCheck.main
  | "verdictcheck" :: _ => rejectArgs "verdictcheck"
  | ["coveragecheck"] => AIRLean.Cmd.CoverageCheck.main
  | "coveragecheck" :: _ => rejectArgs "coveragecheck"
  | ["hazardcheck"] => AIRLean.Cmd.HazardCheck.main
  | "hazardcheck" :: _ => rejectArgs "hazardcheck"
  | ["nancheck"] => AIRLean.Cmd.NanCheck.main
  | "nancheck" :: _ => rejectArgs "nancheck"
  | ["apicheck"] => AIRLean.Cmd.ApiCheck.main
  | "apicheck" :: _ => rejectArgs "apicheck"
  | "symbcheck" :: rest => AIRLean.Cmd.SymbCheck.main rest
  | ["fuzzcheck"] => do AIRLean.Cmd.FuzzCheck.main; pure 0
  | "fuzzcheck" :: _ => rejectArgs "fuzzcheck"
  | ["overflowcheck"] => do AIRLean.Cmd.OverflowCheck.main; pure 0
  | "overflowcheck" :: _ => rejectArgs "overflowcheck"
  | "airlean-check" :: rest => AIRLean.Cmd.AirCheck.main rest
  | "monitorcheck" :: rest => AIRLean.Cmd.MonitorCheck.main rest
  | "leaneval" :: rest => AIRLean.Cmd.LeanEval.main rest
  | "proveCheck" :: rest => AIRLean.Cmd.ProveCheck.main rest
  | "metallibparse" :: rest => AIRLean.Cmd.MetallibParse.main rest
  | ["wavecheck"] => AIRLean.Cmd.WaveCheck.main
  | "wavecheck" :: _ => rejectArgs "wavecheck"
  | "nativecli" :: rest => AIRLean.Cmd.NativeCli.main rest
  | cmd :: _ => do IO.eprintln s!"airlean-bin: unknown subcommand '{cmd}' (expected one of: {expectedCmds})"; pure 2
  | [] => do IO.eprintln s!"airlean-bin: missing subcommand (expected one of: {expectedCmds})"; pure 2
