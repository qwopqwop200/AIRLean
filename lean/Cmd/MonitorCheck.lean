import AIRLean.Sem.MonitorDriver

namespace AIRLean.Cmd.MonitorCheck

/-!
Thin CLI entrypoint for `lake exe airlean-bin monitorcheck`.
All taint-monitor execution and finding-tier logic lives in `AIRLean.Sem.MonitorDriver`
(`MonitorCheck.*`).
-/

open Lean (Json)

def main (args : List String) : IO UInt32 := do
  let table (f : String) : IO ByteArray := do
    let t ← IO.FS.readBinFile f
    if t.size != 1 <<< 23 then throw (IO.userError s!"{f}: not a reciprocal table")
    pure t
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  if args == ["--case"] then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let raw := line.trimAscii.toString
      if raw.isEmpty then continue
      let dir : System.FilePath := raw
      let r ← try (MonitorCheck.writeCase dir).run
        catch e => pure (.error (toString e))
      out.putStrLn (Json.compress (match r with
        | .ok () => Json.mkObj [("case", dir.toString), ("status", "ok")]
        | .error e => Json.mkObj [("case", dir.toString),
            ("status", if e.startsWith "unsupported: " then "unsupported" else "error"), ("reason", e)]))
      out.flush
    return 0
  let (math?, args) ← match args with
    | "--math" :: f :: rest =>
      match AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
      | .ok t => pure (some t, rest)
      | .error e => throw (IO.userError s!"{f}: {e}")
    | _ => pure (none, args)
  if let (some t, ["--eval"]) := (math?, args) then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let raw := line.trimAscii.toString
      if raw.isEmpty then continue
      match raw.splitOn " " with
      | [n, x] => match AIRLean.Sem.MathTab.fn? t true n, x.toNat? with
        | some (_, g), some b =>
          if b < 2 ^ 64 then out.putStrLn (toString (g b.toUInt64))
          else out.putStrLn "error"
        | _, _ => out.putStrLn "none"
      | _ => out.putStrLn "error"
      out.flush
    return 0
  let rcp? ← match math?, args with
    | _, ["--rcp", f] => some <$> table f
    | none, ["--fdiv", f] => do
      let t ← table f
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let raw := line.trimAscii.toString
        if raw.isEmpty then continue
        match raw.splitOn " " |>.map String.toNat? with
        | [some x, some y] =>
          if x < 2 ^ 64 && y < 2 ^ 64 then
            out.putStrLn (toString (AIRLean.Sem.FastDiv.fdiv t x.toUInt64 y.toUInt64))
          else
            out.putStrLn "error"
        | _ => out.putStrLn "error"
        out.flush
      return 0
    | _, [] => pure none
    | _, _ =>
      IO.eprintln "usage: monitorcheck [--math FILE] [--rcp FILE] < CASES | monitorcheck --case | monitorcheck --fdiv FILE | monitorcheck --math FILE --eval"
      return 2
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let dir := line.trimAscii.toString
    if dir.isEmpty then continue
    let r ← try (MonitorCheck.runCase rcp? dir math?).run
      catch e => pure (.error (toString e))
    out.putStrLn (MonitorCheck.jsonOf dir r).compress
    out.flush
  return 0

end AIRLean.Cmd.MonitorCheck
