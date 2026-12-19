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

/-! Multicall Lean executable `airlean-test`: dispatches `accesscheck` .. `symbenum` by first argument. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | "accesscheck" :: rest => AIRLean.Cmd.AccessCheck.main rest
  | "evaltest" :: rest => AIRLean.Cmd.EvalTest.main rest
  | "memcheck" :: _ => AIRLean.Cmd.MemCheck.main
  | "recread" :: rest => AIRLean.Cmd.RecRead.main rest
  | "intcheck" :: _ => do AIRLean.Cmd.IntCheck.main; pure 0
  | "boundsgen" :: rest => AIRLean.Cmd.BoundsGen.main rest
  | "airparse" :: rest => AIRLean.Cmd.AirParse.main rest
  | "grouptest" :: rest => AIRLean.Cmd.GroupTest.main rest
  | "floatcheck" :: rest => AIRLean.Cmd.FloatCheck.main rest
  | "shadowcheck" :: _ => AIRLean.Cmd.ShadowCheck.main
  | "symbenum" :: rest => AIRLean.Cmd.SymbEnum.main rest
  | cmd :: _ => do IO.eprintln s!"airlean-test: unknown subcommand '{cmd}' (expected one of: accesscheck, evaltest, memcheck, recread, intcheck, boundsgen, airparse, grouptest, floatcheck, shadowcheck, symbenum)"; pure 2
  | [] => do IO.eprintln "airlean-test: missing subcommand (expected one of: accesscheck, evaltest, memcheck, recread, intcheck, boundsgen, airparse, grouptest, floatcheck, shadowcheck, symbenum)"; pure 2
