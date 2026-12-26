import Lean.Data.Json
import AIRLean.Verdict.JsonLax

/-!
# Shared NDJSON stdin/stdout RPC loop drivers for `Cmd.*`

Reusable newline-delimited JSON (and line-oriented text) stdin→stdout drivers
shared across `Cmd.*` entrypoints. Every loop trims blank lines, flushes stdout
after each response line, and uses `while true do` (zero `partial def`).
-/

namespace AIRLean.Cmd.JsonRpc
open Lean

/-- Standard structured error envelope `{"ok": false, "error": msg}`. -/
def errJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

/-- Bare error envelope `{"error": msg}` used by legacy checker protocols. -/
def bareErrJson (msg : String) : Json :=
  Json.mkObj [("error", .str msg)]

/-- Structured JSON parse-error helper matching `{"ok": false, "error": "not JSON: ..."}`. -/
def notJsonErr (e : String) : Json :=
  errJson s!"not JSON: {e}"

/-- Standard structured success envelope `{"ok": true, ...fields}`. -/
def okJson (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

/-- Standard ping response `{"ok": true, "engine": engine, "ops": ops}`. -/
def pingJson (engine : String) (ops : List String) : Json :=
  okJson [("engine", .str engine), ("ops", .arr (ops.map .str).toArray)]

/-- Parse a JSON line using `JsonLax.parse` (`lax = true`) or strict `Json.parse`. -/
def parseJson (s : String) (lax : Bool := true) : Except String Json :=
  if lax then AIRLean.Verdict.JsonLax.parse s else Json.parse s

/-- Core stdin→stdout line loop with early exit code support.
Reads lines until EOF, trims ASCII whitespace, skips empty lines, and writes and
flushes every `some out` response. Returning `.error code` exits immediately with `code`. -/
def runLinesExitIO (handleLine : String → IO (Except UInt32 (Option String))) : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  let mut code : UInt32 := 0
  while true do
    let line ← inp.getLine
    if line.isEmpty then
      break
    let trimmed := line.trimAscii.toString
    unless trimmed.isEmpty do
      match ← handleLine trimmed with
      | .ok (some resp) =>
        out.putStrLn resp
        out.flush
      | .ok none => pure ()
      | .error exitCode =>
        code := exitCode
        break
  return code

/-- Core stdin→stdout line loop flushing stdout on every `some out`. -/
def runLinesIO (handleLine : String → IO (Option String)) : IO UInt32 :=
  runLinesExitIO fun line => .ok <$> handleLine line

/-- `Unit`-returning stdin→stdout line loop (e.g. `FuzzCheck`, `IntCheck`). -/
def runLinesUnitIO (handleLine : String → IO (Option String)) : IO Unit := do
  let _ ← runLinesIO handleLine

/-- NDJSON stdin→stdout loop with an `IO` request handler. -/
def runJsonLoopIO (handle : Json → IO Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runLinesIO fun line => do
    let res ← match parseJson line lax with
      | .ok j => handle j
      | .error e => pure (onParseErr e)
    pure (some res.compress)

/-- NDJSON stdin→stdout loop with a pure request handler. -/
def runJsonLoop (handle : Json → Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runJsonLoopIO (fun j => pure (handle j)) lax onParseErr

/-- `Unit`-returning NDJSON stdin→stdout loop with an `IO` request handler
(e.g. `OverflowCheck`). -/
def runJsonLoopUnitIO (handle : Json → IO Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO Unit := do
  let _ ← runJsonLoopIO handle lax onParseErr

/-- `Unit`-returning NDJSON stdin→stdout loop with a pure request handler. -/
def runJsonLoopUnit (handle : Json → Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO Unit := do
  let _ ← runJsonLoop handle lax onParseErr

/-- NDJSON stdin→stdout loop for pure `Except String Json` handlers. -/
def runExceptLoop (handle : Json → Except String Json) (lax : Bool := true)
    (errPrefix : String := "")
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runJsonLoop (fun j =>
    match handle j with
    | .ok res => res
    | .error e => errJson (if errPrefix.isEmpty then e else s!"{errPrefix}{e}"))
    lax onParseErr

/-- Extract `"op"` from `j`, dispatch to `dispatch` (falling back to `pingJson` for `"ping"`
when `dispatch` returns `.error`), and wrap any `.error` with `errJson`. -/
def dispatchOpIO (engine : String) (ops : List String)
    (dispatch : String → Json → IO (Except String Json)) (j : Json) : IO Json := do
  match (j.getObjVal? "op").toOption with
  | some (.str "ping") =>
    match ← dispatch "ping" j with
    | .ok res => pure res
    | .error _ => pure (pingJson engine ops)
  | some (.str op) =>
    match ← dispatch op j with
    | .ok res => pure res
    | .error e => pure (errJson e)
  | some other =>
    pure (errJson s!"{engine}: op must be a string, got {other.compress}")
  | none =>
    pure (errJson s!"{engine}: missing 'op' field")

/-- NDJSON `"op"`-dispatched stdin→stdout loop with an `IO` dispatcher. -/
def runOpLoopIO (engine : String) (ops : List String)
    (dispatch : String → Json → IO (Except String Json)) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runJsonLoopIO (dispatchOpIO engine ops dispatch) lax onParseErr

/-- NDJSON `"op"`-dispatched stdin→stdout loop with a pure dispatcher. -/
def runOpLoop (engine : String) (ops : List String)
    (dispatch : String → Json → Except String Json) (lax : Bool := true)
    (onParseErr : String → Json := fun e => errJson s!"invalid JSON: {e}") : IO UInt32 :=
  runOpLoopIO engine ops (fun op j => pure (dispatch op j)) lax onParseErr

end AIRLean.Cmd.JsonRpc
