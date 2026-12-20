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
      let r ← (do
        let (c, file, _) ← MonitorCheck.loadCase dir
        IO.FS.createDirAll (dir / "case")
        IO.FS.writeFile (dir / "case" / "case.json") c.compress
        for a in (c.getObjValD "allocs").getArr?.toOption.getD #[] do
          let f ← MonitorCheck.jstr (← MonitorCheck.jget a "file")
          IO.FS.writeBinFile (dir / "case" / f) (← file f) : MonitorCheck.M Unit).run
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
        | some (_, g), some b => out.putStrLn (toString (g b.toUInt64))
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
        | [some x, some y] => out.putStrLn (toString (AIRLean.Sem.FastDiv.fdiv t x.toUInt64 y.toUInt64))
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
    let r ← (MonitorCheck.runCase rcp? dir math?).run
    out.putStrLn (MonitorCheck.jsonOf dir r).compress
    out.flush
  return 0

end AIRLean.Cmd.MonitorCheck
