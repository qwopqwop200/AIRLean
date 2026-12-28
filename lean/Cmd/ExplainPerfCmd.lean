import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.IR.CpuIrNormDefs
import AIRLean.Report.ExplainCore
import AIRLean.Report.PatchGen
import AIRLean.Report.PerfDiff
import Cmd.JsonRpc

/-! Persistent compiled native JSON-RPC dispatcher (`ExplainPerfCmd`). Total (zero `partial def`). -/

namespace AIRLean.Cmd.ExplainPerfCmd

open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson liftEx jArrMap okJson runJsonLoopIO)
open AIRLean.IR.CpuIrNorm AIRLean.Report.ExplainCore AIRLean.Report.PatchGen AIRLean.Report.PerfDiff

def handleNormalizeCpuIr (j : Json) : Except String Json := do
  let some irText := jStr? j "ir_text" <|> jStr? j "text"
    | throw "normalize_cpu_ir: missing string field 'ir_text'"
  let res := normalizeCpuIr irText (jBool j "promote_device_addrspace" true) (jBool j "emit_kernel_metadata" true)
  pure (okJson [("ir_text", .str res.irText), ("valid", .bool res.valid),
    ("parse_error", jOptStr res.parseError), ("functions", jArrMap res.functions NormalizedFunction.toJson)])

def handleExplainSlice (j : Json) : Except String Json := do
  let trace := ((jArr? j "trace").getD (jArr j "steps")).map TraceStep.fromJson
  let target : TraceStep ←
    match [jGet j "target", jGet j "fault"].find? (fun | .obj _ => true | _ => false), jStr? j "fault_instruction" with
    | some obj, _ => pure (TraceStep.fromJson obj)
    | none, some instr => pure { line := jNat j "fault_line", op := "fault", instruction := instr }
    | none, none => throw "explain_slice: missing 'target' or 'fault' object"
  let n := jNat j "last"
  let clippedTrace := if n > 0 then clipLast n trace else trace
  let sliced := causalSlice clippedTrace target
  let findingOpt : Option FindingInfo := match jGet j "finding" with
    | f@(.obj _) => some {
        fingerprint := jStr f "fingerprint", kind := jStr f "kind", tier := jStr f "tier",
        line := jNat f "line" target.line, src := jStr f "src", message := jStr f "message",
        thread := match jGet? f "thread" with | some .null | none => none | some t => some t,
        otherThread := match jGet? f "other_thread" with | some .null | none => none | some t => some t }
    | _ => none
  let doc : ExplainDoc := {
    recording := jStr j "recording", seq := jInt j "seq" 0, kernel := jStr j "kernel",
    finding := findingOpt, hit := jBool j "hit" true, steps := clippedTrace, target := some target,
    causalSliceSteps := sliced, notes := jStrList j "notes", airPath := jStr j "air_path" }
  pure (okJson [("total_steps", .num clippedTrace.length), ("causal_slice", jArrMap sliced SlicedStep.toJson),
    ("text_lines", jStrArr (formatCausalSliceText sliced clippedTrace.length)),
    ("plain_text", .str (renderExplainPlainText doc)), ("explain_v1", renderExplainV1Json doc)])

def handlePatchGen (j : Json) : Except String Json := do
  let lines : List String ← match jArr? j "lines", jStr? j "ir_text" with
    | some xs, _ => pure (xs.filterMap asStr?)
    | none, some s => pure (s.splitOn "\n")
    | none, none => throw "patch_gen: missing 'lines' array or 'ir_text' string"
  let siteObj := match jGet j "site" with | s@(.obj _) => s | _ => j
  let site := PatchSite.fromJson siteObj
  let base := patchGen lines site
  let phiLines := jNatList siteObj "phi_lines"
  let finalPatched := if base.ok && site.kind == .guard && !phiLines.isEmpty
    then rewritePhiLines base.patchedLines phiLines site.predLabel else base.patchedLines
  pure ({ base with patchedLines := finalPatched } : PatchResult).toJson

def handlePerfSummary (j : Json) : Except String Json :=
  pure (okJson [("summary", (perfSummary (((jArr? j "records").getD (jArr j "notes")).map PerfRecord.fromJson)).toJson)])

def handlePerfDiff (j : Json) : Except String Json :=
  let diffRes := perfDiff ((jArr j "old").map PerfRecord.fromJson) ((jArr j "new").map PerfRecord.fromJson)
  pure (okJson [("diff", diffRes.toJson), ("text", .str (formatPerfDiffText diffRes))])

private def opTable : List (String × (Json → Except String Json)) := [
  ("normalize_cpu_ir", handleNormalizeCpuIr), ("explain_slice", handleExplainSlice),
  ("patch_gen", handlePatchGen), ("perf_summary", handlePerfSummary), ("perf_diff", handlePerfDiff)]

def supportedOps : List String := "ping" :: opTable.map Prod.fst

def handlePing : Json := okJson [("service", .str "explain_perf"), ("ops", jStrArr supportedOps)]

def handleRequestPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => pure handlePing
  | .str op => match opTable.lookup op with | some h => h j | none => throw s!"explain_perf: unknown op '{op}'"
  | other => throw s!"explain_perf: 'op' must be a string, got {other.compress}"

def handleRequest (j : Json) : IO Json := liftEx (handleRequestPure j)

def main : IO UInt32 := runJsonLoopIO handleRequest

end AIRLean.Cmd.ExplainPerfCmd
