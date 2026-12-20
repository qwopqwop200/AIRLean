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

def diffBuffers (ja jb : Json) : Except String (List String) :=
  match ja.getObjVal? "memory", jb.getObjVal? "memory" with
  | .ok (.obj ma), .ok (.obj mb) =>
    let diffA := ma.toList.filterMap fun (k, va) =>
      match mb.get? k with
      | some vb => if va.compress == vb.compress then none else some k
      | none => some k
    let diffB := mb.toList.filterMap fun (k, _) =>
      match ma.get? k with
      | some _ => none
      | none => some k
    .ok (diffA ++ diffB)
  | _, _ => .error "missing 'memory' object in evaluator output"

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
      return Json.mkObj [("status", .str (if sa != "ok" then sa else sb)),
        ("status_a", .str sa), ("status_b", .str sb),
        ("reason_a", ja.getObjValD "reason"), ("reason_b", jb.getObjValD "reason")]
    let fa := findingsOf ja
    let fb := findingsOf jb
    if !fa.isEmpty || !fb.isEmpty then
      return Json.mkObj [("status", "ub"), ("findings_a", .num fa.size), ("findings_b", .num fb.size)]
    match diffBuffers ja jb with
    | .error e =>
      return Json.mkObj [("status", "error"), ("reason", .str e)]
    | .ok [] =>
      return Json.mkObj [("status", "agree"), ("diff_buffers", .arr #[])]
    | .ok diffs =>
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

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: drtest"
    return 2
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
