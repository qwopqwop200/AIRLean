import AIRLean.Sem.EvalDriver
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.Drtest

/-! `lake exe airlean-test drtest`: batch differential & randomized AIR test runner
over NDJSON (`{"case": PATH}` or `{"case_a": PATH_A, "case_b": PATH_B}`). -/

open Lean (Json)
open AIRLean.Sem AIRLean.JsonUtil AIRLean.Cmd.JsonRpc

private def errResp (msg : String) : Json :=
  Json.mkObj [("status", "error"), ("reason", .str msg)]

def runOne (path : String) : IO (Except String Json) := do
  try (LeanEval.run path false none none).run
  catch e => return .error (errResp (toString e)).compress

def parseResult : Except String Json → Json
  | .ok j => j
  | .error s => match Json.parse s with | .ok j => j | .error _ => errResp s

def findingsOf (j : Json) : Array Json := (jArr j "findings").toArray

def diffBuffers (ja jb : Json) : Except String (List String) :=
  match ja.getObjVal? "memory", jb.getObjVal? "memory" with
  | .ok (.obj ma), .ok (.obj mb) =>
    let diffA := ma.toList.filterMap fun (k, va) =>
      match mb.get? k with | some vb => if va.compress == vb.compress then none else some k | none => some k
    let diffB := mb.toList.filterMap fun (k, _) => if ma.contains k then none else some k
    .ok (diffA ++ diffB)
  | _, _ => .error "missing 'memory' object in evaluator output"

def handleReq (req : Json) : IO Json := do
  let runCase (p : String) : IO (Json × String) := do
    let j := parseResult (← runOne p)
    pure (j, jStr j "status" "error")
  match req.getObjValAs? String "case_a", req.getObjValAs? String "case_b" with
  | .ok pa, .ok pb =>
    let ((ja, sa), (jb, sb)) := (← runCase pa, ← runCase pb)
    if sa != "ok" || sb != "ok" then
      return Json.mkObj [("status", .str (if sa != "ok" then sa else sb)),
        ("status_a", .str sa), ("status_b", .str sb),
        ("reason_a", ja.getObjValD "reason"), ("reason_b", jb.getObjValD "reason")]
    let (fa, fb) := (findingsOf ja, findingsOf jb)
    if !fa.isEmpty || !fb.isEmpty then
      return Json.mkObj [("status", "ub"), ("findings_a", .num fa.size), ("findings_b", .num fb.size)]
    return match diffBuffers ja jb with
      | .error e => errResp e
      | .ok [] => Json.mkObj [("status", "agree"), ("diff_buffers", .arr #[])]
      | .ok diffs => Json.mkObj [("status", "differ"), ("diff_buffers", jStrArr diffs)]
  | _, _ =>
    match req.getObjValAs? String "case" with
    | .ok p =>
      let (j, s) ← runCase p
      if s != "ok" then return Json.mkObj [("status", s), ("reason", j.getObjValD "reason")]
      let fs := findingsOf j
      return Json.mkObj [("status", if fs.isEmpty then "clean" else "findings"),
        ("n_findings", .num fs.size), ("findings", .arr fs)]
    | .error _ => return errResp "expected 'case' or ('case_a', 'case_b')"

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do IO.eprintln "usage: drtest"; return 2
  runJsonLoopIO (lax := false) (onParseErr := fun e => errResp s!"bad json: {e}") handleReq

end AIRLean.Cmd.Drtest
