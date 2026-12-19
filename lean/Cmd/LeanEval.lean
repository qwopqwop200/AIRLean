import AIRLean.Sem.EvalDriver

namespace AIRLean.Cmd.LeanEval

/-!
Thin CLI entrypoint for `lake exe airlean-bin leaneval`.
All evaluation, finder, Stage D reference, observation, symbolic search, and parallel-TG
sequential-recheck logic lives in `AIRLean.Sem.EvalDriver` (`LeanEval.*`).
-/

open Lean (Json)
open AIRLean.Sem

def main (args : List String) : IO UInt32 := do
  if args == ["--case"] then return ← LeanEval.dumpCases
  if args == ["--layout"] then return ← LeanEval.layoutFacts
  let trace := args.contains "--trace"
  let rcp? ← match args.dropWhile (· != "--rcp") with
    | _ :: f :: _ => do
      let t ← IO.FS.readBinFile f
      if t.size != 1 <<< 23 then throw (IO.userError s!"{f}: not a reciprocal table")
      pure (some t)
    | _ => pure none
  let math? ← match args.dropWhile (· != "--math") with
    | _ :: f :: _ => match MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
      | .ok t => pure (some t)
      | .error e => throw (IO.userError s!"{f}: {e}")
    | _ => pure none
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  let mut failed := false
  let cadArg? := match args.dropWhile (· != "--cadical") with
    | _ :: p :: _ => if p.isEmpty then none else some p
    | _ => none
  let cad ← if args.contains "--symb" || args.contains "--symb-debug" then
      match cadArg? with
      | some p => pure p
      | none => LeanEval.cadicalPath
    else pure ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    if path.isEmpty then continue
    let mode := if args.contains "--births" then some "births"
      else if args.contains "--precision" then some "precision"
      else if args.contains "--symb" || args.contains "--symb-debug" then some "symb" else none
    let r ← try (match mode with
        | some "symb" => LeanEval.symb path cad (args.contains "--symb-debug") rcp? math?
        | some m => LeanEval.observe path m rcp? math?
        | none => LeanEval.run path trace rcp? math?).run catch e => pure (.error
      (Json.mkObj [("status", "error"), ("reason", toString e)]).compress)
    if let .error s := r then
      if (Json.parse s).toOption.any (fun j => (j.getObjValAs? String "status").toOption == some "error") then
        failed := true
    let body := match r with
      | .ok j => j.compress
      | .error s => s
    out.putStrLn s!"\{\"case\":{(Json.str path).compress},{body.drop 1}"
    out.flush
  return if failed then 4 else 0

end AIRLean.Cmd.LeanEval
