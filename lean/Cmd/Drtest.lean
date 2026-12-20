import AIRLean.Sem.EvalDriver

namespace AIRLean.Cmd.Drtest

/-!
`lake exe airlean-test drtest`: batch differential & randomized AIR test runner.

Reads JSON objects one per line on stdin:
* single-case UB check: `{"case": PATH}` → runs `LeanEval.run` in-process and reports
  `{"status": "clean"|"findings"|"unsupported"|"error", "n_findings": N, ...}`
* differential pair check: `{"case_a": PATH_A, "case_b": PATH_B}` → runs both cases in-process
  and checks that neither has findings and their exact output buffer summaries agree.

Avoids per-kernel process startup overhead for `airsmith` / DRT campaigns.
-/

open Lean (Json)
open AIRLean.Sem

def runOne (path : String) : IO (Except String Json) := do
  try
    (LeanEval.run path false none none).run
  catch e =>
    return .error (Json.mkObj [("status", "error"), ("reason", toString e)]).compress

def parseResult (r : Except String Json) : Json :=
  match r with
  | .ok j => j
  | .error s =>
    match Json.parse s with
    | .ok j => j
    | .error _ => Json.mkObj [("status", "error"), ("reason", s)]

def findingsOf (j : Json) : Array Json :=
  match j.getObjVal? "findings" with
  | .ok (.arr a) => a
  | _ => #[]

def diffBuffers (ja jb : Json) : List String :=
  match ja.getObjVal? "buffers", jb.getObjVal? "buffers" with
  | .ok (.obj ma), .ok (.obj mb) =>
    ma.toList.filterMap fun (k, va) =>
      match mb.get? k with
      | some vb => if va.compress == vb.compress then none else some k
      | none => some k
  | _, _ => []

def handleLine (line : String) : IO Json := do
  let req ← match Json.parse line with
    | .ok j => pure j
    | .error e => return Json.mkObj [("status", "error"), ("reason", s!"bad json: {e}")]
  match req.getObjValAs? String "case_a", req.getObjValAs? String "case_b" with
  | .ok pa, .ok pb =>
    let ja := parseResult (← runOne pa)
    let jb := parseResult (← runOne pb)
    let sa := (ja.getObjValAs? String "status").toOption.getD "error"
    let sb := (jb.getObjValAs? String "status").toOption.getD "error"
    if sa != "ok" || sb != "ok" then
      return Json.mkObj [("status", sa), ("status_b", sb),
        ("reason_a", ja.getObjValD "reason"), ("reason_b", jb.getObjValD "reason")]
    let fa := findingsOf ja
    let fb := findingsOf jb
    if !fa.isEmpty || !fb.isEmpty then
      return Json.mkObj [("status", "ub"), ("findings_a", .num fa.size), ("findings_b", .num fb.size)]
    let diffs := diffBuffers ja jb
    if diffs.isEmpty then
      return Json.mkObj [("status", "agree"), ("diff_buffers", .arr #[])]
    else
      return Json.mkObj [("status", "differ"), ("diff_buffers", .arr (diffs.map .str).toArray)]
  | _, _ =>
    match req.getObjValAs? String "case" with
    | .ok p =>
      let j := parseResult (← runOne p)
      let s := (j.getObjValAs? String "status").toOption.getD "error"
      if s != "ok" then
        return Json.mkObj [("status", s), ("reason", j.getObjValD "reason")]
      let fs := findingsOf j
      return Json.mkObj [("status", if fs.isEmpty then "clean" else "findings"),
        ("n_findings", .num fs.size), ("findings", .arr fs)]
    | .error _ =>
      return Json.mkObj [("status", "error"), ("reason", "expected 'case' or ('case_a', 'case_b')")]

def main (_args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let ans ← handleLine trimmed
    out.putStrLn ans.compress
    out.flush
  return 0

end AIRLean.Cmd.Drtest
