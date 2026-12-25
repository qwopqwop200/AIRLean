import Cmd.AccessCheck
import Cmd.EvalTest
import Cmd.MemCheck
import Cmd.RecRead
import Cmd.IntCheck
import Cmd.BoundsGen
import Cmd.AirParse
import Cmd.GroupTest
import Cmd.FloatCheck
import Cmd.ShadowCheck
import Cmd.SymbEnum
import Cmd.Drtest
import CmdTest.NativeSuite

/-! Multicall Lean executable `airlean-test`: dispatches 13 test/reference subcommands (`accesscheck` .. `native-suite`) by first argument. -/

private def expectedCmds : String :=
  "accesscheck, evaltest, memcheck, recread, intcheck, boundsgen, airparse, grouptest, floatcheck, shadowcheck, symbenum, drtest, native-suite"

private def rejectArgs (cmd : String) : IO UInt32 := do
  IO.eprintln s!"airlean-test: {cmd} takes no arguments"
  pure 2

def main (args : List String) : IO UInt32 := do
  match args with
  | "accesscheck" :: rest => AIRLean.Cmd.AccessCheck.main rest
  | "evaltest" :: rest => AIRLean.Cmd.EvalTest.main rest
  | ["memcheck"] => AIRLean.Cmd.MemCheck.main
  | "memcheck" :: _ => rejectArgs "memcheck"
  | "recread" :: rest => AIRLean.Cmd.RecRead.main rest
  | ["intcheck"] => do AIRLean.Cmd.IntCheck.main; pure 0
  | "intcheck" :: _ => rejectArgs "intcheck"
  | "boundsgen" :: rest => AIRLean.Cmd.BoundsGen.main rest
  | "airparse" :: rest => AIRLean.Cmd.AirParse.main rest
  | "grouptest" :: rest => AIRLean.Cmd.GroupTest.main rest
  | "floatcheck" :: rest => AIRLean.Cmd.FloatCheck.main rest
  | ["shadowcheck"] => AIRLean.Cmd.ShadowCheck.main
  | "shadowcheck" :: _ => rejectArgs "shadowcheck"
  | "symbenum" :: rest => AIRLean.Cmd.SymbEnum.main rest
  | "drtest" :: rest => AIRLean.Cmd.Drtest.main rest
  | "native-suite" :: rest => AIRLean.Cmd.NativeSuite.main rest
  | cmd :: _ => do IO.eprintln s!"airlean-test: unknown subcommand '{cmd}' (expected one of: {expectedCmds})"; pure 2
  | [] => do IO.eprintln s!"airlean-test: missing subcommand (expected one of: {expectedCmds})"; pure 2
