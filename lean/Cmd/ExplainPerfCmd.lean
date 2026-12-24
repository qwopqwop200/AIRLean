import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.IR.CpuIrNorm
import AIRLean.Report.ExplainCore
import AIRLean.Report.PatchGen
import AIRLean.Report.PerfDiff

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
open AIRLean.IR.CpuIrNorm
open AIRLean.Report.ExplainCore
open AIRLean.Report.PatchGen
open AIRLean.Report.PerfDiff

def supportedOps : List String :=
  ["ping", "normalize_cpu_ir", "explain_slice", "patch_gen", "perf_summary", "perf_diff"]

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match jGet j k with | .str s => s | _ => d

private def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match jGet j k with | .bool b => b | _ => d

private def jNat? (j : Json) (k : String) : Option Nat :=
  match jGet j k with
  | .num ⟨m, 0⟩ => if m ≥ 0 then some m.toNat else none
  | _ => none

private def jInt (j : Json) (k : String) (d : Int := 0) : Int :=
  match jGet j k with
  | .num ⟨m, 0⟩ => m
  | _ => d

private def jArr (j : Json) (k : String) : List Json :=
  match jGet j k with
  | .arr xs => xs.toList
  | _ => []

private def jStrList (j : Json) (k : String) : List String :=
  (jArr j k).filterMap fun | .str s => some s | _ => none

private def jNatList (j : Json) (k : String) : List Nat :=
  (jArr j k).filterMap fun
    | .num ⟨m, 0⟩ => if m ≥ 0 then some m.toNat else none
    | _ => none

/-! ## Pure Request Handlers -/

def handlePing : Json :=
  Json.mkObj [
    ("ok", .bool true),
    ("service", .str "explain_perf"),
    ("ops", .arr (supportedOps.map .str).toArray)
  ]

def handleNormalizeCpuIr (j : Json) : Except String Json := do
  let irText ← match jGet j "ir_text" with
    | .str s => pure s
    | _ =>
      match jGet j "text" with
      | .str s => pure s
      | _ => throw "normalize_cpu_ir: missing string field 'ir_text'"
  let promote := jBool j "promote_device_addrspace" true
  let emitMeta := jBool j "emit_kernel_metadata" true
  let res := normalizeCpuIr irText promote emitMeta
  pure (Json.mkObj [
    ("ok", .bool true),
    ("ir_text", .str res.irText),
    ("valid", .bool res.valid),
    ("parse_error", match res.parseError with | some e => .str e | none => .null),
    ("functions", .arr (res.functions.map NormalizedFunction.toJson).toArray)
  ])

def handleExplainSlice (j : Json) : Except String Json := do
  let traceJson :=
    match jGet j "trace" with
    | .arr xs => xs.toList
    | _ => jArr j "steps"
  let trace := traceJson.map TraceStep.fromJson
  let target : TraceStep ←
    match jGet j "target" with
    | .obj _ => pure (TraceStep.fromJson (jGet j "target"))
    | _ =>
      match jGet j "fault" with
      | .obj _ => pure (TraceStep.fromJson (jGet j "fault"))
      | _ =>
        match jGet j "fault_instruction" with
        | .str instr =>
          pure { line := (jNat? j "fault_line").getD 0, op := "fault", instruction := instr }
        | _ => throw "explain_slice: missing 'target' or 'fault' object"
  let clippedTrace :=
    match jNat? j "last" with
    | some n => if n > 0 then clipLast n trace else trace
    | none => trace
  let sliced := causalSlice clippedTrace target
  let findingOpt : Option FindingInfo :=
    match jGet j "finding" with
    | .obj _ =>
      let f := jGet j "finding"
      some {
        fingerprint := jStr f "fingerprint"
        kind := jStr f "kind"
        tier := jStr f "tier"
        line := (jNat? f "line").getD target.line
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
  pure (Json.mkObj [
    ("ok", .bool true),
    ("total_steps", .num clippedTrace.length),
    ("causal_slice", .arr (sliced.map SlicedStep.toJson).toArray),
    ("text_lines", .arr (textLines.map .str).toArray),
    ("plain_text", .str (renderExplainPlainText doc)),
    ("explain_v1", renderExplainV1Json doc)
  ])

def handlePatchGen (j : Json) : Except String Json := do
  let lines : List String ←
    match jGet j "lines" with
    | .arr xs => pure (xs.toList.filterMap fun | .str s => some s | _ => none)
    | _ =>
      match jGet j "ir_text" with
      | .str s => pure (s.splitOn "\n")
      | _ => throw "patch_gen: missing 'lines' array or 'ir_text' string"
  let siteObj := match jGet j "site" with | .obj _ => jGet j "site" | _ => j
  let site := PatchSite.fromJson siteObj
  let base := patchGen lines site
  let phiLines := jNatList siteObj "phi_lines"
  let finalPatched :=
    if base.ok && site.kind == .guard && !phiLines.isEmpty then
      rewritePhiLines base.patchedLines phiLines site.predLabel
    else base.patchedLines
  let res : PatchResult := { base with patchedLines := finalPatched }
  pure res.toJson

def handlePerfSummary (j : Json) : Except String Json := do
  let recsJson :=
    match jGet j "records" with
    | .arr xs => xs.toList
    | _ => jArr j "notes"
  let recs := recsJson.map PerfRecord.fromJson
  let sum := perfSummary recs
  pure (Json.mkObj [
    ("ok", .bool true),
    ("summary", sum.toJson)
  ])

def handlePerfDiff (j : Json) : Except String Json := do
  let oldRecs := (jArr j "old").map PerfRecord.fromJson
  let newRecs := (jArr j "new").map PerfRecord.fromJson
  let diffRes := perfDiff oldRecs newRecs
  pure (Json.mkObj [
    ("ok", .bool true),
    ("diff", diffRes.toJson),
    ("text", .str (formatPerfDiffText diffRes))
  ])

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
  match handleRequestPure j with
  | .ok resp => pure resp
  | .error e => pure (Json.mkObj [("ok", .bool false), ("error", .str e)])

/-- Persistent newline-delimited JSON-RPC loop (`main : IO UInt32`, zero `partial def`). -/
def main : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  while true do
    let line ← inp.getLine
    if line.isEmpty then
      break
    let trimmed := line.trimAscii.toString
    unless trimmed.isEmpty do
      let resp ← match AIRLean.Verdict.JsonLax.parse trimmed with
        | .ok j => handleRequest j
        | .error e => pure (Json.mkObj [("ok", .bool false), ("error", .str s!"invalid JSON: {e}")])
      out.putStrLn resp.compress
      out.flush
  return 0

end AIRLean.Cmd.ExplainPerfCmd
