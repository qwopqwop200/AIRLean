import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.DiffCheck
import Cmd.WaveCheck

/-!
# Pure Lean 4 Native CLI Dispatcher (`AIRLean.Cmd.NativeCli`)

Standalone Python-free native CLI core exposing kernel-checked Lean 4 checkers:
* `report-lint <findings.json> <report.md>` — lint a Markdown report against `findings-v1`
  ground truth and `AIRLean.Verdict.Assumptions.validIds` (JSON stdout, exit 0/1).
* `verify-receipt <receipt.json>` — verify structural, badge, taint, exit-code, digest,
  and assumption integrity of an `airlean-verify-opt` receipt (JSON stdout, exit 0/1).
* `diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <tiers>] [--include-suppressed]`
  — diff two `findings-v1` documents and compute canonical CI exit code (JSON stdout, exit 0/1/3).
* `metal-info [--host-bin <path>]` — query the standalone ObjC Metal host binary
  (`out/bin/airlean-metal-host`) via `IO.Process` for native GPU device properties with zero Python.

**TCB invariant**: 100% pure Lean 4 + standard `IO`/`IO.Process` (zero `sorry`, zero `partial def`,
zero `unsafe`, zero `@[extern]`, zero `@[export]`, zero `@[init]`). All Metal/OS FFI lives
strictly outside Lean's TCB in the separate `airlean-metal-host` binary (`lean/ffi/metal_host.m`).
-/

namespace AIRLean.Cmd.NativeCli
open Lean
open AIRLean.Verdict.ReportLint
open AIRLean.Verdict.DiffCheck

private def usageText : String :=
  String.intercalate "\n" [
    "usage: nativecli <subcommand> [args...]",
    "  report-lint <findings.json> <report.md>",
    "  verify-receipt <receipt.json>",
    "  diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]",
    "  metal-info [--host-bin <path>]",
    "  metallib-audit <file.metallib>",
    "  wavecheck <op> <json-file>"
  ]

private def readJsonFile (path : String) : IO (Except String Json) := do
  try
    let text ← IO.FS.readFile path
    pure (AIRLean.Verdict.JsonLax.parse text)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def readTextFile (path : String) : IO (Except String String) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok text)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def emitJson (j : Json) : IO Unit :=
  IO.println j.compress

private def runReportLint (findingsPath reportPath : String) : IO UInt32 := do
  match ← readJsonFile findingsPath with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok doc =>
    match ← readTextFile reportPath with
    | .error e =>
      emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
      pure 2
    | .ok reportText =>
      match extractGroundTruth doc with
      | .error e =>
        emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
        pure 2
      | .ok gt =>
        let errs := checkReportGT reportText gt
        let ok := errs.isEmpty
        emitJson (Json.mkObj [
          ("ok", .bool ok),
          ("error_count", .num errs.length),
          ("errors", .arr (errs.map LintError.toJson).toArray),
          ("ground_truth", gt.toJson)
        ])
        pure (if ok then 0 else 1)

private def runVerifyReceipt (receiptPath : String) : IO UInt32 := do
  match ← readJsonFile receiptPath with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok doc =>
    match verifyOptReceipt doc with
    | .ok rc =>
      emitJson (Json.mkObj [
        ("ok", .bool true),
        ("receipt", rc.toJson)
      ])
      pure 0
    | .error e =>
      emitJson (Json.mkObj [
        ("ok", .bool false),
        ("error", .str e)
      ])
      pure 1

private structure DiffFlags where
  failOnTiers : List Tier := defaultFailOnTiers
  failOnCoverageDrop : Bool := false
  includeSuppressed : Bool := false

private def parseTierList (raw : String) : List Tier :=
  (raw.splitOn ",").filterMap fun part =>
    let t := part.trimAscii.toString
    if t.isEmpty then none else some (Tier.ofString t)

private def parseDiffFlags (flags : DiffFlags) : List String → Except String DiffFlags
  | [] => .ok flags
  | "--fail-on-coverage-drop" :: rest =>
    parseDiffFlags { flags with failOnCoverageDrop := true } rest
  | "--include-suppressed" :: rest =>
    parseDiffFlags { flags with includeSuppressed := true } rest
  | "--fail-on" :: val :: rest =>
    let tiers := parseTierList val
    if tiers.isEmpty then
      .error "diff: --fail-on requires at least one tier (e.g. confirmed,definite)"
    else
      parseDiffFlags { flags with failOnTiers := tiers } rest
  | "--fail-on" :: [] =>
    .error "diff: --fail-on requires a value"
  | arg :: _ =>
    .error s!"diff: unknown option '{arg}'"

private def runDiff (oldPath newPath : String) (flagArgs : List String) : IO UInt32 := do
  match parseDiffFlags {} flagArgs with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok flags =>
    match ← readJsonFile oldPath with
    | .error e =>
      emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
      pure 2
    | .ok oldJson =>
      match ← readJsonFile newPath with
      | .error e =>
        emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
        pure 2
      | .ok newJson =>
        match FindingsDoc.ofJson oldJson, FindingsDoc.ofJson newJson with
        | .error e, _ =>
          emitJson (Json.mkObj [("ok", .bool false), ("error", .str s!"{oldPath}: {e}")])
          pure 2
        | _, .error e =>
          emitJson (Json.mkObj [("ok", .bool false), ("error", .str s!"{newPath}: {e}")])
          pure 2
        | .ok oldDoc, .ok newDoc =>
          let result := diffDocs oldDoc newDoc flags.includeSuppressed
          let exitNat := decideDiffExit flags.failOnTiers flags.failOnCoverageDrop result
          emitJson (result.toJson exitNat)
          pure exitNat.toUInt32

private def findExistingPath : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do
    if ← p.pathExists then pure (some p)
    else findExistingPath ps

private def locateMetalHost (explicit? : Option String) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← fp.pathExists then pure (some fp) else pure none
  | none =>
    let envPath? ← IO.getEnv "AIRLEAN_METAL_HOST"
    let envCandidates : List System.FilePath := match envPath? with
      | some p => if p.isEmpty then [] else [p]
      | none => []
    let defaultCandidates : List System.FilePath := [
      System.FilePath.mk "out/bin/airlean-metal-host",
      System.FilePath.mk "../out/bin/airlean-metal-host"
    ]
    findExistingPath (envCandidates ++ defaultCandidates)

private def runMetalInfo (explicitBin? : Option String) : IO UInt32 := do
  match ← locateMetalHost explicitBin? with
  | none =>
    emitJson (Json.mkObj [
      ("ok", .bool false),
      ("available", .bool false),
      ("error", .str "airlean-metal-host binary not found; build it with scripts/build_native_host.sh")
    ])
    pure 1
  | some hostBin =>
    try
      let out ← IO.Process.output {
        cmd := hostBin.toString
        args := #["--info"]
      }
      let trimmed := out.stdout.trimAscii.toString
      if out.exitCode == 0 && !trimmed.isEmpty then
        IO.println trimmed
        pure 0
      else if !trimmed.isEmpty then
        IO.println trimmed
        pure 1
      else
        let errMsg :=
          if out.stderr.trimAscii.toString.isEmpty then
            s!"airlean-metal-host exited with status {out.exitCode}"
          else
            out.stderr.trimAscii.toString
        emitJson (Json.mkObj [
          ("ok", .bool false),
          ("available", .bool false),
          ("error", .str errMsg)
        ])
        pure 1
    catch e =>
      emitJson (Json.mkObj [
        ("ok", .bool false),
        ("available", .bool false),
        ("error", .str s!"failed to execute airlean-metal-host: {e}")
      ])
      pure 1

private def runMetallibAudit (path : String) : IO UInt32 := do
  let res ← AIRLean.Cmd.WaveCheck.auditMetallibPath path
  emitJson res
  match res.getObjVal? "ok" with
  | .ok (.bool true) => pure 0
  | _ => pure 1

private def attachOp (op : String) (j : Json) : Json :=
  match j with
  | .obj kv => .obj (kv.insert "op" (.str op))
  | _ => Json.mkObj [("op", .str op)]

private def runWavecheckOneShot (op : String) (jsonPath? : Option String) : IO UInt32 := do
  let req? : Except String Json ← match jsonPath? with
    | none => pure (.ok (Json.mkObj [("op", .str op)]))
    | some p => do
      match ← readJsonFile p with
      | .error e => pure (.error e)
      | .ok j => pure (.ok (attachOp op j))
  match req? with
  | .error e =>
    emitJson (Json.mkObj [("ok", .bool false), ("error", .str e)])
    pure 2
  | .ok req =>
    let res ← AIRLean.Cmd.WaveCheck.answerIO req
    emitJson res
    match res.getObjVal? "error" with
    | .ok _ => pure 1
    | .error _ => pure 0

/-- Main entrypoint for the pure Lean 4 native CLI dispatcher. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | ["help"] =>
    IO.println usageText
    pure 0
  | ["report-lint", findingsPath, reportPath] =>
    runReportLint findingsPath reportPath
  | "report-lint" :: _ =>
    IO.eprintln "usage: nativecli report-lint <findings.json> <report.md>"
    pure 2
  | ["verify-receipt", receiptPath] =>
    runVerifyReceipt receiptPath
  | "verify-receipt" :: _ =>
    IO.eprintln "usage: nativecli verify-receipt <receipt.json>"
    pure 2
  | "diff" :: oldPath :: newPath :: flagArgs =>
    runDiff oldPath newPath flagArgs
  | "diff" :: _ =>
    IO.eprintln "usage: nativecli diff <old.json> <new.json> [--fail-on-coverage-drop] [--fail-on <t1,t2>] [--include-suppressed]"
    pure 2
  | ["metal-info"] =>
    runMetalInfo none
  | ["metal-info", "--host-bin", hostBin] =>
    runMetalInfo (some hostBin)
  | "metal-info" :: _ =>
    IO.eprintln "usage: nativecli metal-info [--host-bin <path>]"
    pure 2
  | ["metallib-audit", path] =>
    runMetallibAudit path
  | "metallib-audit" :: _ =>
    IO.eprintln "usage: nativecli metallib-audit <file.metallib>"
    pure 2
  | ["wavecheck", op] =>
    runWavecheckOneShot op none
  | ["wavecheck", op, jsonPath] =>
    runWavecheckOneShot op (some jsonPath)
  | "wavecheck" :: _ =>
    IO.eprintln "usage: nativecli wavecheck <op> <json-file>"
    pure 2
  | _ =>
    IO.eprintln usageText
    pure 2

end AIRLean.Cmd.NativeCli
