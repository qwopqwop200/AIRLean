import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.IR.CpuIrNormDefs
import AIRLean.Report.ExplainCore
import AIRLean.Report.PatchGen
import AIRLean.Report.PerfDiff
import Cmd.JsonRpc

/-!
# Persistent Compiled Native JSON-RPC Dispatcher (`ExplainPerfCmd`)

Handles newline-delimited JSON-RPC requests for the pure-Lean CPU-IR normalizer,
witness-thread backward causal slicer (`explain-v1`), advisory AIR patch synthesizer,
and performance rollup / `perf diff` regression classifier:

* `"ping"` → `{"ok": true, "service": "explain_perf", "ops": [...]}`
* `"normalize_cpu_ir"` → `AIRLean.IR.CpuIrNorm.normalizeCpuIr`
* `"explain_slice"` → `AIRLean.Report.ExplainCore.causalSlice` / `causalSliceClipped` + `renderExplainV1Json` + `renderExplainPlainText`
* `"patch_gen"` → `AIRLean.Report.PatchGen.patchGen` (+ optional `rewritePhiLines`)
* `"perf_summary"` → `AIRLean.Report.PerfDiff.perfSummary`
* `"perf_diff"` → `AIRLean.Report.PerfDiff.perfDiff` + `formatPerfDiffText`

All definitions are total (zero `sorry`, zero `partial def`).
-/

namespace AIRLean.Cmd.ExplainPerfCmd

open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson okJson runJsonLoopIO)
open AIRLean.IR.CpuIrNorm
open AIRLean.Report.ExplainCore
open AIRLean.Report.PatchGen
open AIRLean.Report.PerfDiff

def supportedOps : List String :=
  ["ping", "normalize_cpu_ir", "explain_slice", "patch_gen", "perf_summary", "perf_diff"]

/-! ## Pure Request Handlers -/

def handlePing : Json :=
  okJson [("service", .str "explain_perf"), ("ops", jStrArr supportedOps)]

def handleNormalizeCpuIr (j : Json) : Except String Json := do
  let irText ← match jStr? j "ir_text" <|> jStr? j "text" with
    | some s => pure s
    | none => throw "normalize_cpu_ir: missing string field 'ir_text'"
  let res := normalizeCpuIr irText (jBool j "promote_device_addrspace" true) (jBool j "emit_kernel_metadata" true)
  pure (okJson [
    ("ir_text", .str res.irText),
    ("valid", .bool res.valid),
    ("parse_error", jOptStr res.parseError),
    ("functions", .arr (res.functions.map NormalizedFunction.toJson).toArray)
  ])

def handleExplainSlice (j : Json) : Except String Json := do
  let trace := ((jArr? j "trace").getD (jArr j "steps")).map TraceStep.fromJson
  let target : TraceStep ←
    match jGet j "target", jGet j "fault", jStr? j "fault_instruction" with
    | t@(.obj _), _, _ => pure (TraceStep.fromJson t)
    | _, f@(.obj _), _ => pure (TraceStep.fromJson f)
    | _, _, some instr => pure { line := jNat j "fault_line", op := "fault", instruction := instr }
    | _, _, none => throw "explain_slice: missing 'target' or 'fault' object"
  let clippedTrace :=
    match jNat? j "last" with
    | some n => if n > 0 then clipLast n trace else trace
    | none => trace
  let sliced := causalSlice clippedTrace target
  let findingOpt : Option FindingInfo :=
    match jGet j "finding" with
    | f@(.obj _) =>
      some {
        fingerprint := jStr f "fingerprint"
        kind := jStr f "kind"
        tier := jStr f "tier"
        line := jNat f "line" target.line
        src := jStr f "src"
        message := jStr f "message"
      }
    | _ => none
  let doc : ExplainDoc := {
    recording := jStr j "recording"
    seq := jInt j "seq" 0
    kernel := jStr j "kernel"
    finding := findingOpt
    hit := jBool j "hit" true
    steps := clippedTrace
    target := some target
    causalSliceSteps := sliced
    notes := jStrList j "notes"
    airPath := jStr j "air_path"
  }
  let textLines := formatCausalSliceText sliced clippedTrace.length
  pure (okJson [
    ("total_steps", .num clippedTrace.length),
    ("causal_slice", .arr (sliced.map SlicedStep.toJson).toArray),
    ("text_lines", jStrArr textLines),
    ("plain_text", .str (renderExplainPlainText doc)),
    ("explain_v1", renderExplainV1Json doc)
  ])

def handlePatchGen (j : Json) : Except String Json := do
  let lines : List String ←
    match jArr? j "lines", jStr? j "ir_text" with
    | some xs, _ => pure (xs.filterMap asStr?)
    | none, some s => pure (s.splitOn "\n")
    | none, none => throw "patch_gen: missing 'lines' array or 'ir_text' string"
  let siteObj := match jGet j "site" with | s@(.obj _) => s | _ => j
  let site := PatchSite.fromJson siteObj
  let base := patchGen lines site
  let phiLines := jNatList siteObj "phi_lines"
  let finalPatched :=
    if base.ok && site.kind == .guard && !phiLines.isEmpty then
      rewritePhiLines base.patchedLines phiLines site.predLabel
    else base.patchedLines
  pure ({ base with patchedLines := finalPatched } : PatchResult).toJson

def handlePerfSummary (j : Json) : Except String Json := do
  let recs := ((jArr? j "records").getD (jArr j "notes")).map PerfRecord.fromJson
  pure (okJson [("summary", (perfSummary recs).toJson)])

def handlePerfDiff (j : Json) : Except String Json := do
  let diffRes := perfDiff ((jArr j "old").map PerfRecord.fromJson) ((jArr j "new").map PerfRecord.fromJson)
  pure (okJson [("diff", diffRes.toJson), ("text", .str (formatPerfDiffText diffRes))])

/-- Pure JSON-RPC request dispatcher. -/
def handleRequestPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => pure handlePing
  | .str "normalize_cpu_ir" => handleNormalizeCpuIr j
  | .str "explain_slice" => handleExplainSlice j
  | .str "patch_gen" => handlePatchGen j
  | .str "perf_summary" => handlePerfSummary j
  | .str "perf_diff" => handlePerfDiff j
  | .str op => throw s!"explain_perf: unknown op '{op}'"
  | other => throw s!"explain_perf: 'op' must be a string, got {other.compress}"

/-- IO JSON-RPC request handler (`handleRequest : Json → IO Json`). -/
def handleRequest (j : Json) : IO Json :=
  pure (match handleRequestPure j with | .ok resp => resp | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (`main : IO UInt32`, zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest

end AIRLean.Cmd.ExplainPerfCmd
