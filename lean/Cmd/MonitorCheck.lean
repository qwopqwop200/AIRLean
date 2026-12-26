import AIRLean.Sem.MonitorDriver
import Cmd.JsonRpc

namespace AIRLean.Cmd.MonitorCheck

/-!
Thin CLI entrypoint for `lake exe airlean-bin monitorcheck`.
All taint-monitor execution and finding-tier logic lives in `AIRLean.Sem.MonitorDriver`
(`MonitorCheck.*`).
-/

open Lean (Json)
open AIRLean.Cmd.JsonRpc

def main (args : List String) : IO UInt32 := do
  let table (f : String) : IO ByteArray := do
    let t ← IO.FS.readBinFile f
    if t.size != 1 <<< 23 then throw (IO.userError s!"{f}: not a reciprocal table")
    pure t
  if args == ["--case"] then
    return ← runLinesIO fun raw => do
      let dir : System.FilePath := raw
      let r ← try (MonitorCheck.writeCase dir).run
        catch e => pure (.error (toString e))
      pure (some (Json.compress (match r with
        | .ok () => Json.mkObj [("case", dir.toString), ("status", "ok")]
        | .error e => Json.mkObj [("case", dir.toString),
            ("status", if e.startsWith "unsupported: " then "unsupported" else "error"), ("reason", e)])))
  let (math?, args) ← match args with
    | "--math" :: f :: rest =>
      match AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
      | .ok t => pure (some t, rest)
      | .error e => throw (IO.userError s!"{f}: {e}")
    | _ => pure (none, args)
  if let (some t, ["--eval"]) := (math?, args) then
    return ← runLinesIO fun raw =>
      pure (some (match raw.splitOn " " with
        | [n, x] => match AIRLean.Sem.MathTab.fn? t true n, x.toNat? with
          | some (_, g), some b =>
            if b < 2 ^ 64 then toString (g b.toUInt64) else "error"
          | _, _ => "none"
        | _ => "error"))
  let rcp? ← match math?, args with
    | _, ["--rcp", f] => some <$> table f
    | none, ["--fdiv", f] => do
      let t ← table f
      return ← runLinesIO fun raw =>
        pure (some (match raw.splitOn " " |>.map String.toNat? with
          | [some x, some y] =>
            if x < 2 ^ 64 && y < 2 ^ 64 then
              toString (AIRLean.Sem.FastDiv.fdiv t x.toUInt64 y.toUInt64)
            else "error"
          | _ => "error"))
    | _, [] => pure none
    | _, _ =>
      IO.eprintln "usage: monitorcheck [--math FILE] [--rcp FILE] < CASES | monitorcheck --case | monitorcheck --fdiv FILE | monitorcheck --math FILE --eval"
      return 2
  runLinesIO fun dir => do
    let r ← try (MonitorCheck.runCase rcp? dir math?).run
      catch e => pure (.error (toString e))
    pure (some (MonitorCheck.jsonOf dir r).compress)

end AIRLean.Cmd.MonitorCheck
