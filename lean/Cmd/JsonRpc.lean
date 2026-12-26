import Lean.Data.Json
import AIRLean.Verdict.JsonLax

/-! Shared NDJSON stdin/stdout RPC loop drivers and lightweight helpers for `Cmd.*`.
Every loop trims blank lines, flushes stdout per response, and uses `while true do` (zero `partial def`). -/

namespace AIRLean.Cmd.JsonRpc
open Lean

def errJson (msg : String) : Json := Json.mkObj [("ok", .bool false), ("error", .str msg)]
def bareErrJson (msg : String) : Json := Json.mkObj [("error", .str msg)]
def notJsonErr (e : String) : Json := errJson s!"not JSON: {e}"
def okJson (fields : List (String × Json) := []) : Json := Json.mkObj (("ok", .bool true) :: fields)
def pingJson (engine : String) (ops : List String) : Json := okJson [("engine", .str engine), ("ops", .arr (ops.map .str).toArray)]
def parseJson (s : String) (lax : Bool := true) : Except String Json := if lax then AIRLean.Verdict.JsonLax.parse s else Json.parse s

def splitWords (s : String) : List String := (s.trimAscii.toString.splitOn " ").filter (· ≠ "")
def jArrMap {α : Type} (xs : List α) (f : α → Json) : Json := .arr (xs.map f).toArray
def liftEx (r : Except String Json) : IO Json := pure (match r with | .ok ans => ans | .error e => errJson e)

def optOf {α : Type} (v : Json) (f : Json → Except String α) : Except String (Option α) :=
  match v with | .null => pure none | x => some <$> f x

/-- Stdin→stdout line loop with early exit code support (`.error code` exits immediately). -/
def runLinesExitIO (handleLine : String → IO (Except UInt32 (Option String))) : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  let mut code : UInt32 := 0
  while true do
    let line ← inp.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    unless trimmed.isEmpty do
      match ← handleLine trimmed with
      | .ok (some resp) => out.putStrLn resp; out.flush
      | .ok none => pure ()
      | .error exitCode => code := exitCode; break
  return code

def runLinesIO (handleLine : String → IO (Option String)) : IO UInt32 :=
  runLinesExitIO fun line => .ok <$> handleLine line

def runLinesUnitIO (handleLine : String → IO (Option String)) : IO Unit := do
  let _ ← runLinesIO handleLine

def runJsonLoopIO (handle : Json → IO Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runLinesIO fun line => do
    let res ← match parseJson line lax with | .ok j => handle j | .error e => pure (onParseErr e)
    pure (some res.compress)

def runJsonLoopUnitIO (handle : Json → IO Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO Unit := do
  let _ ← runJsonLoopIO handle lax onParseErr

end AIRLean.Cmd.JsonRpc
