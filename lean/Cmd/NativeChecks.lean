import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.OptGate
import AIRLean.Verdict.ReportLint
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.StopReasons
import AIRLean.Verdict.AutoHarness
import AIRLean.Rec.Codec
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.RelSimCheckDefs
import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.VerifiedRewritesDefs
import AIRLean.IR.Parse
import AIRLean.IR.Metallib
import AIRLean.Sem.EvalDriver
import AIRLean.Native.MetalHost
import AIRLean.Native.MetalToolchain
import AIRLean.Native.Pipeline
import Cmd.WaveCheck
import Cmd.ReportCmd
import Cmd.EngineCmd
import Cmd.RecCmd
import Cmd.HazardExtCmd
import Cmd.ExplainPerfCmd
import Cmd.UtilCmd
import Cmd.ProveCheck
import Cmd.NanCheck
import Cmd.AirCheck

/-!
# Pure Lean 4 Native Specialized Check Handlers (`AIRLean.Cmd.NativeChecks`)

Direct in-process Lean 4 handlers for every specialized AIRLean CLI subcommand, calling
`AIRLean.Cmd.WaveCheck`, `AIRLean.Cmd.ReportCmd`, `AIRLean.Cmd.EngineCmd`, `AIRLean.Cmd.RecCmd`,
`AIRLean.Cmd.HazardExtCmd`, `AIRLean.Cmd.ExplainPerfCmd`, `AIRLean.Cmd.UtilCmd`,
`AIRLean.Cmd.ProveCheck`, `AIRLean.Cmd.NanCheck`, `AIRLean.Cmd.AirCheck`, `LeanEval`, and
`AIRLean.Native.Pipeline` directly in-process with zero Python and zero JSON-RPC round-trips.

**TCB invariant**: 100% pure Lean 4 + standard `IO`/`IO.Process` (zero `sorry`, zero
`partial def`, zero FFI, standard 3 axioms only).

## Headline theorems
* `demoKernelBuggy_nonempty`
* `demoKernelFixed_nonempty`
* `checkExitCode_valid`
* `envScript_sets_dyld`
* `completionScript_supported_shells`
-/

namespace AIRLean.Cmd.NativeChecks

open Lean
open AIRLean.Native.Pipeline

/-! ## Canonical exit-code clamping, demo kernels, env & shell completions + proofs -/

/-- Clamp any raw check exit code into the canonical AIRLean CLI range `{0, 1, 2, 3, 4}`. -/
def clampCheckExitCode : Nat → UInt32
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 4

/-- Headline theorem: every native check exit code lies in `{0, 1, 2, 3, 4}`. -/
theorem checkExitCode_valid (n : Nat) :
    clampCheckExitCode n ∈ ([0, 1, 2, 3, 4] : List UInt32) := by
  cases n with
  | zero => simp [clampCheckExitCode]
  | succ n1 =>
    cases n1 with
    | zero => simp [clampCheckExitCode]
    | succ n2 =>
      cases n2 with
      | zero => simp [clampCheckExitCode]
      | succ n3 =>
        cases n3 with
        | zero => simp [clampCheckExitCode]
        | succ _ => simp [clampCheckExitCode]

/-- Built-in buggy Metal compute kernel for `airlean demo`: thread 15 writes `out[16]`
    past the 16-element (64-byte) output buffer, triggering `oob-write` DEFINITE. -/
def demoKernelBuggy : String :=
  "#include <metal_stdlib>\n" ++
  "using namespace metal;\n" ++
  "kernel void airlean_demo_buggy(device const float* inp [[buffer(0)]],\n" ++
  "                               device float* out [[buffer(1)]],\n" ++
  "                               uint i [[thread_position_in_grid]]) {\n" ++
  "    out[i + 1] = inp[i];\n" ++
  "}\n"

/-- Built-in fixed twin Metal compute kernel for `airlean demo`: guards `i + 1 < 16`
    so all 16 threads stay in bounds and Stage B reports 0 findings. -/
def demoKernelFixed : String :=
  "#include <metal_stdlib>\n" ++
  "using namespace metal;\n" ++
  "kernel void airlean_demo_fixed(device const float* inp [[buffer(0)]],\n" ++
  "                               device float* out [[buffer(1)]],\n" ++
  "                               uint i [[thread_position_in_grid]]) {\n" ++
  "    if (i + 1 < 16) {\n" ++
  "        out[i + 1] = inp[i];\n" ++
  "    }\n" ++
  "}\n"

private theorem isEmpty_append_false {a b : String} (ha : a.isEmpty = false) :
    (a ++ b).isEmpty = false := by
  simp only [String.isEmpty, beq_eq_false_iff_ne, ne_eq, String.utf8ByteSize_append] at ha ⊢
  omega

/-- Headline theorem: built-in buggy demo kernel source is non-empty. -/
theorem demoKernelBuggy_nonempty : demoKernelBuggy.isEmpty = false := by
  unfold demoKernelBuggy
  simp only [String.append_assoc]
  exact isEmpty_append_false (by decide)

/-- Headline theorem: built-in fixed demo kernel source is non-empty. -/
theorem demoKernelFixed_nonempty : demoKernelFixed.isEmpty = false := by
  unfold demoKernelFixed
  simp only [String.append_assoc]
  exact isEmpty_append_false (by decide)

/-- POSIX single-quote helper for shell script emission. -/
def shellSingleQuote (s : String) : String :=
  let escaped := String.intercalate "'\\''" (s.splitOn "'")
  s!"'{escaped}'"

/-- Pure shell `export` script generator for `airlean env`. -/
def renderEnvScript (dylibPath outPath : String) : String :=
  "export " ++ "DYLD_INSERT_LIBRARIES=" ++ shellSingleQuote dylibPath ++ "\n" ++
  "export " ++ "MTLREC_OUT=" ++ shellSingleQuote outPath ++ "\n" ++
  s!"# programs started from this shell now record into {outPath}; run `airlean analyze {outPath}`\n"

/-- Headline theorem: `renderEnvScript` always sets both `DYLD_INSERT_LIBRARIES` and `MTLREC_OUT`. -/
theorem envScript_sets_dyld (dylibPath outPath : String) :
    (∃ pre post, renderEnvScript dylibPath outPath = pre ++ "DYLD_INSERT_LIBRARIES=" ++ post) ∧
    (∃ pre post, renderEnvScript dylibPath outPath = pre ++ "MTLREC_OUT=" ++ post) := by
  constructor
  · refine ⟨"export ",
      shellSingleQuote dylibPath ++ "\nexport MTLREC_OUT=" ++ shellSingleQuote outPath ++ "\n" ++
      s!"# programs started from this shell now record into {outPath}; run `airlean analyze {outPath}`\n",
      ?_⟩
    simp [renderEnvScript, String.append_assoc]
  · refine ⟨"export DYLD_INSERT_LIBRARIES=" ++ shellSingleQuote dylibPath ++ "\nexport ",
      shellSingleQuote outPath ++ "\n" ++
      s!"# programs started from this shell now record into {outPath}; run `airlean analyze {outPath}`\n",
      ?_⟩
    simp [renderEnvScript, String.append_assoc]

/-- Supported shell names for `airlean completion`. -/
def supportedCompletionShells : List String := ["bash", "zsh", "fish"]

private def allSubcommandsStr : String :=
  "analyze check demo kernel metallib-audit hw-litmus verify-opt prove verify-det webgpu-gate const-time air-reduce check-batch-invariant diff report osv rec explain merge init doctor clean env completion setup nan-origin verify-cert"

private def bashCompletionScript : String :=
  "# bash completion for airlean (generated by `airlean completion bash`)\n" ++
  "_airlean_complete() {\n" ++
  "  local cur=\"${COMP_WORDS[COMP_CWORD]}\"\n" ++
  "  if [[ ${COMP_CWORD} -eq 1 ]]; then\n" ++
  s!"    COMPREPLY=( $(compgen -W \"{allSubcommandsStr}\" -- \"$cur\") )\n" ++
  "  fi\n" ++
  "}\n" ++
  "complete -F _airlean_complete airlean\n"

private def zshCompletionScript : String :=
  "#compdef airlean\n" ++
  "# zsh completion for airlean (generated by `airlean completion zsh`)\n" ++
  "_airlean() {\n" ++
  s!"  local -a subcmds=({allSubcommandsStr})\n" ++
  "  _describe 'command' subcmds\n" ++
  "}\n" ++
  "compdef _airlean airlean\n"

private def fishCompletionScript : String :=
  "# fish completion for airlean (generated by `airlean completion fish`)\n" ++
  "complete -c airlean -f\n" ++
  s!"for cmd in {allSubcommandsStr}\n" ++
  "  complete -c airlean -n '__fish_use_subcommand' -a $cmd\n" ++
  "end\n"

/-- Generate shell completion script for `bash`, `zsh`, or `fish`. -/
def generateCompletionScript : String → Option String
  | "bash" => some bashCompletionScript
  | "zsh" => some zshCompletionScript
  | "fish" => some fishCompletionScript
  | shell =>
    match shell.trimAscii.toString.toLower with
    | "bash" => some bashCompletionScript
    | "zsh" => some zshCompletionScript
    | "fish" => some fishCompletionScript
    | _ => none

private theorem bashCompletionScript_nonempty : bashCompletionScript.isEmpty = false := by
  unfold bashCompletionScript
  simp only [String.append_assoc]
  exact isEmpty_append_false (by decide)

private theorem zshCompletionScript_nonempty : zshCompletionScript.isEmpty = false := by
  unfold zshCompletionScript
  simp only [String.append_assoc]
  exact isEmpty_append_false (by decide)

private theorem fishCompletionScript_nonempty : fishCompletionScript.isEmpty = false := by
  unfold fishCompletionScript
  simp only [String.append_assoc]
  exact isEmpty_append_false (by decide)

/-- Headline theorem: `bash`, `zsh`, and `fish` completion generators always succeed and return non-empty scripts. -/
theorem completionScript_supported_shells :
    ∀ s ∈ (["bash", "zsh", "fish"] : List String),
      ∃ script, generateCompletionScript s = some script ∧ script.isEmpty = false := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨bashCompletionScript, rfl, bashCompletionScript_nonempty⟩
  · exact ⟨zshCompletionScript, rfl, zshCompletionScript_nonempty⟩
  · exact ⟨fishCompletionScript, rfl, fishCompletionScript_nonempty⟩

/-! ## Shared JSON and file helpers -/

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jStr? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

private def jStrD (j : Json) (k : String) (d : String := "") : String :=
  (jStr? j k).getD d

private def jBoolD (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jNat? (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .ok (.num ⟨m, 0⟩) => if m ≥ 0 then some m.toNat else none
  | _ => none

private def jNatList (j : Json) (k : String) : List Nat :=
  match j.getObjVal? k with
  | .ok (.arr a) =>
    a.toList.filterMap fun x =>
      match x with
      | .num ⟨m, 0⟩ => if m ≥ 0 then some m.toNat else none
      | _ => none
  | _ => []

private def jStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) =>
    a.toList.filterMap fun x =>
      match x with
      | .str s => some s
      | _ => none
  | _ => []

private def withOp (op : String) (j : Json) : Json :=
  match j with
  | .obj kv => .obj (kv.insert "op" (.str op))
  | _ => Json.mkObj [("op", .str op)]

private def readJsonFile (path : String) : IO (Except String Json) := do
  try
    let txt ← IO.FS.readFile path
    pure (AIRLean.Verdict.JsonLax.parse txt)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

private def exitFromRespJson (res : Json) : UInt32 :=
  match res.getObjVal? "exit_code" with
  | .ok (.num ⟨m, 0⟩) => if m ≥ 0 then clampCheckExitCode m.toNat else 4
  | _ =>
    match res.getObjVal? "error" with
    | .ok (.str _) => 4
    | _ =>
      match res.getObjVal? "ok" with
      | .ok (.bool false) => 1
      | _ => 0

private def callWaveCheck (op : String) (argsJson : Json) : IO (UInt32 × Json) := do
  let req := withOp op argsJson
  let res ← AIRLean.Cmd.WaveCheck.answerIO req
  pure (exitFromRespJson res, res)

/-! ## 1. `runDemoIO` -/

/-- Run built-in buggy/fixed Metal kernel check: compiles inline `.metal` via `xcrun metal`,
    runs `LeanEval.run` in-process, and verifies `oob-write` DEFINITE on buggy & 0 findings on fixed. -/
def runDemoIO : IO (UInt32 × String) := do
  let baseDirFp ← IO.FS.createTempDir
  let baseDir := baseDirFp.toString
  let buggyDir := s!"{baseDir}/buggy"
  let fixedDir := s!"{baseDir}/fixed"
  try
    IO.FS.createDirAll buggyDir
    IO.FS.createDirAll fixedDir
    let buggyMetal := s!"{buggyDir}/kernel.metal"
    let buggyLl := s!"{buggyDir}/kernel.ll"
    let fixedMetal := s!"{fixedDir}/kernel.metal"
    let fixedLl := s!"{fixedDir}/kernel.ll"
    IO.FS.writeFile buggyMetal demoKernelBuggy
    IO.FS.writeFile fixedMetal demoKernelFixed
    match ← compileMetalToLl buggyMetal buggyLl with
    | .error e =>
      try IO.FS.removeDirAll baseDir catch _ => pure ()
      return (4, s!"demo failed to compile buggy kernel: {e}\n")
    | .ok () => pure ()
    match ← compileMetalToLl fixedMetal fixedLl with
    | .error e =>
      try IO.FS.removeDirAll baseDir catch _ => pure ()
      return (4, s!"demo failed to compile fixed kernel: {e}\n")
    | .ok () => pure ()
    let buggyCase ← match ← buildSyntheticCaseDir buggyDir buggyLl "airlean_demo_buggy" [16, 1, 1] [16, 1, 1] [64, 64] with
      | .ok d => pure d
      | .error e =>
        try IO.FS.removeDirAll baseDir catch _ => pure ()
        return (4, s!"demo buggy case error: {e}\n")
    let fixedCase ← match ← buildSyntheticCaseDir fixedDir fixedLl "airlean_demo_fixed" [16, 1, 1] [16, 1, 1] [64, 64] with
      | .ok d => pure d
      | .error e =>
        try IO.FS.removeDirAll baseDir catch _ => pure ()
        return (4, s!"demo fixed case error: {e}\n")
    let buggyEval ← match ← runStageBOnCaseDir buggyCase with
      | .ok j => pure j
      | .error e =>
        try IO.FS.removeDirAll baseDir catch _ => pure ()
        return (4, s!"demo buggy Stage B error: {e}\n")
    let fixedEval ← match ← runStageBOnCaseDir fixedCase with
      | .ok j => pure j
      | .error e =>
        try IO.FS.removeDirAll baseDir catch _ => pure ()
        return (4, s!"demo fixed Stage B error: {e}\n")
    try IO.FS.removeDirAll baseDir catch _ => pure ()
    let buggyFindings := parseEvalFindings buggyEval "airlean_demo_buggy" none "sem"
    let fixedFindings := parseEvalFindings fixedEval "airlean_demo_fixed" none "sem"
    let hasOobWriteDefinite := buggyFindings.any fun f =>
      f.kind == "oob-write" && (f.tier == .definite || f.tier == .confirmed)
    let fixedClean := fixedFindings.isEmpty
    let ok := hasOobWriteDefinite && fixedClean
    let report :=
      "AIRLean Native Demo (100% Lean 4, zero Python)\n" ++
      s!"1. Buggy kernel (`airlean_demo_buggy`): {buggyFindings.length} finding(s)" ++
      (if hasOobWriteDefinite then " [PASS: oob-write DEFINITE proved]\n" else " [FAIL: expected oob-write DEFINITE]\n") ++
      s!"2. Fixed kernel (`airlean_demo_fixed`): {fixedFindings.length} finding(s)" ++
      (if fixedClean then " [PASS: 0 findings]\n" else " [FAIL: unexpected finding]\n")
    pure (if ok then 0 else 1, report)
  catch e =>
    try IO.FS.removeDirAll baseDir catch _ => pure ()
    pure (4, s!"demo tool error: {e}\n")

/-! ## 2. `runKernelIO` -/

/-- Standalone `.metal`/`.metallib`/`.ll` kernel checker supporting `--list-kernels`,
    `--abi-schema`, `--tg-sweep`, `--auto`, `--msl-matrix`, `--no-gpu`, and `--no-sem`. -/
def runKernelIO (metalOrLibPath : String) (kernel? : Option String)
    (grid tg : List Nat) (opts : Json) : IO (UInt32 × Json) := do
  let listKernels := jBoolD opts "list_kernels" false
  let abiSchema? := jStr? opts "abi_schema"
  let tgSweep := jBoolD opts "tg_sweep" false
  let autoHarness := jBoolD opts "auto" false
  let mslMatrix := jBoolD opts "msl_matrix" false
  let noGpu := jBoolD opts "no_gpu" false
  let noSem := jBoolD opts "no_sem" false
  let symbolic := jBoolD opts "symbolic" false
  let strictComplete := jBoolD opts "strict_complete" (jBoolD opts "strict-complete" false)
  let bufSizes := jNatList opts "buffer_sizes"
  let maxTgs := (jNat? opts "max_tgs").getD 16
  let maxSteps := (jNat? opts "max_steps").getD 100000
  let seed := (jNat? opts "seed").getD 1
  let defineFlags : List String := (jStrList opts "define").map fun d =>
    if d.startsWith "-D" then d else "-D" ++ d
  let failOn : List AIRLean.Engine.ShardMerge.Tier :=
    match jStr? opts "fail_on" with
    | some raw =>
      let ts := (raw.splitOn ",").filterMap fun p =>
        let t := p.trimAscii.toString
        if t.isEmpty then none else some (normalizeTier t)
      if ts.isEmpty then [.confirmed, .definite] else ts
    | none => [.confirmed, .definite]

  -- Fast path for `--list-kernels` on `.metallib` without invoking external tools
  if listKernels && metalOrLibPath.endsWith ".metallib" then
    try
      let bytes ← IO.FS.readBinFile metalOrLibPath
      match AIRLean.IR.Metallib.parseMetallib bytes with
      | .error e =>
        return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok mlib =>
        let ks := mlib.functions.filter (·.kind == .kernel) |>.map (·.name)
        return (0, Json.mkObj [
          ("ok", .bool true),
          ("path", .str metalOrLibPath),
          ("kernels", .arr (ks.map .str).toArray)
        ])
    catch e =>
      return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])

  let tag ← IO.monoMsNow
  let workDir := s!"/tmp/airlean-kernel-{tag}"
  try IO.FS.createDirAll workDir catch _ => pure ()

  let llPath ← match ← extractAirFromPath metalOrLibPath workDir kernel? defineFlags with
    | .ok p => pure p
    | .error e =>
      try IO.FS.removeDirAll workDir catch _ => pure ()
      return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])

  let airBytes ← try IO.FS.readBinFile llPath catch e =>
    try IO.FS.removeDirAll workDir catch _ => pure ()
    return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])

  let mod ← match AIRLean.IR.Parse.parseModule airBytes with
    | .ok m => pure m
    | .error e =>
      try IO.FS.removeDirAll workDir catch _ => pure ()
      return (4, Json.mkObj [("ok", .bool false), ("error", .str s!"AIR parse error at line {e.line}: {e.msg}")])

  let allKernels := mod.kernels.map (·.name)
  if listKernels then
    try IO.FS.removeDirAll workDir catch _ => pure ()
    return (0, Json.mkObj [
      ("ok", .bool true),
      ("path", .str metalOrLibPath),
      ("kernels", .arr (allKernels.map .str).toArray)
    ])

  let targetKernel ← match kernel? with
    | some k => pure k
    | none =>
      match allKernels.head? with
      | some k => pure k
      | none =>
        try IO.FS.removeDirAll workDir catch _ => pure ()
        return (2, Json.mkObj [("ok", .bool false), ("error", .str "no kernels found in module")])

  let mut findings : List PipelineFinding := []
  let mut extras : List (String × Json) := []
  let mut toolFailures : List String := []

  -- Optional `--auto` harness inference via `HazardExtCmd`
  if autoHarness then
    let airText ← try IO.FS.readFile llPath catch _ => pure ""
    let autoRes ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
      ("op", .str "auto_harness"),
      ("air_text", .str airText),
      ("kernel", .str targetKernel)
    ])
    extras := extras ++ [("auto_harness", autoRes)]

  -- Optional `--abi-schema` check via `WaveCheck` (`abi_layout`)
  if let some schemaPath := abiSchema? then
    match ← readJsonFile schemaPath with
    | .error e => toolFailures := toolFailures ++ [s!"abi-schema: {e}"]
    | .ok schemaJson =>
      let abiRes ← AIRLean.Cmd.WaveCheck.answerIO (withOp "abi_layout" schemaJson)
      extras := extras ++ [("abi_check", abiRes)]

  -- Optional `--msl-matrix` compilation matrix across MSL standards
  if mslMatrix && metalOrLibPath.endsWith ".metal" then
    let stds := ["metal3.0", "metal3.1", "metal3.2"]
    let mut matrixRows : Array Json := #[]
    for st in stds do
      let outLl := s!"{workDir}/{st}.ll"
      match ← compileMetalToLl metalOrLibPath outLl [s!"-std={st}"] with
      | .ok () =>
        let txt ← try IO.FS.readFile outLl catch _ => pure ""
        let sha := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash txt.toUTF8)
        matrixRows := matrixRows.push (Json.mkObj [
          ("std", .str st), ("ok", .bool true), ("air_sha256", .str sha)
        ])
      | .error e =>
        matrixRows := matrixRows.push (Json.mkObj [
          ("std", .str st), ("ok", .bool false), ("error", .str e)
        ])
    extras := extras ++ [("msl_matrix", .arr matrixRows)]

  -- Stage B (+ optional `--tg-sweep` & `--symbolic`)
  let mut stageBRan : Bool := false
  let mut stageBIncomplete : Bool := false
  let mut stageCRan : Bool := false
  let mut stageCIncomplete : Bool := false
  if !noSem then
    let dim3 (xs : List Nat) (fb : Nat × Nat × Nat) : Nat × Nat × Nat :=
      match xs with
      | [x] => (max 1 x, 1, 1)
      | [x, y] => (max 1 x, max 1 y, 1)
      | x :: y :: z :: _ => (max 1 x, max 1 y, max 1 z)
      | [] => fb
    let cdiv (a b : Nat) : Nat := if b == 0 then 1 else max 1 ((a + b - 1) / b)
    let sweepTgs : List (List Nat) :=
      if tgSweep then [[1, 1, 1], [32, 1, 1], [64, 1, 1], [128, 1, 1], [256, 1, 1]]
      else [if tg.isEmpty then [16, 1, 1] else tg]
    let runGrid := if grid.isEmpty then [16, 1, 1] else grid
    let (gx, gy, gz) := dim3 runGrid (16, 1, 1)
    let mut sweepIdx : Nat := 0
    for curTg in sweepTgs do
      let (tx, ty, tz) := dim3 curTg (min gx 16, 1, 1)
      let totalTgs := cdiv gx tx * cdiv gy ty * cdiv gz tz
      if totalTgs > maxTgs then
        stageBIncomplete := true
      let subDir := s!"{workDir}/case-{sweepIdx}"
      sweepIdx := sweepIdx + 1
      match ← buildSyntheticCaseDir subDir llPath targetKernel runGrid curTg bufSizes maxTgs maxSteps seed with
      | .error e =>
        stageBIncomplete := true
        toolFailures := toolFailures ++ [e]
      | .ok caseDir =>
        match ← runStageBOnCaseDir caseDir with
        | .error e =>
          stageBIncomplete := true
          toolFailures := toolFailures ++ [e]
        | .ok evJson =>
          stageBRan := true
          let evFindings := parseEvalFindings evJson targetKernel none "sem"
          findings := findings ++ evFindings
          let evStatus := jStrD evJson "status"
          if evStatus != "ok" && evFindings.isEmpty then
            stageBIncomplete := true
          if symbolic then
            match ← runStageCOnCaseDir caseDir (jStr? opts "cadical") with
            | .ok symJson =>
              stageCRan := true
              let symFindings := parseEvalFindings symJson targetKernel none "symb"
              findings := findings ++ symFindings
              let symStatus := jStrD symJson "status"
              if symStatus != "ok" && symFindings.isEmpty then
                stageCIncomplete := true
            | .error e =>
              stageCIncomplete := true
              extras := extras ++ [("symbolic_note", .str e)]

  -- Optional GPU host info when `--no-gpu` is false and `AIRLEAN_NO_GPU != "1"`
  let mut gpuHostOk : Bool := false
  let noGpuEnv ← IO.getEnv "AIRLEAN_NO_GPU"
  if !noGpu && noGpuEnv != some "1" then
    match ← runMetalHostInfo (jStr? opts "host_bin") with
    | .ok j =>
      gpuHostOk := true
      extras := extras ++ [("gpu_host", j)]
    | .error msg => extras := extras ++ [("gpu_host_note", .str msg)]

  try IO.FS.removeDirAll workDir catch _ => pure ()

  let (finalFindings, groups) := finalizeFindings [] findings
  let hasActiveFor (src : String) : Bool :=
    finalFindings.any fun f => f.source == src && findingFailsGate failOn f
  let checks : AIRLean.Verdict.StopReasons.ChecksMatrix := {
    stageA :=
      if noGpu then .notRequested
      else if hasActiveFor "gpu" then .failed
      else if gpuHostOk then .passed
      else .notRun
    stageB :=
      if noSem then .notRequested
      else if hasActiveFor "sem" then .failed
      else if !stageBRan then .notRun
      else if stageBIncomplete then .incomplete
      else .passed
    stageC :=
      if !symbolic then .notRequested
      else if hasActiveFor "symb" then .failed
      else if !stageCRan then .notRun
      else if stageCIncomplete || stageBIncomplete then .incomplete
      else .passed
    stageD := .notRequested
    interDispatch := .notRequested
  }
  let untrusted : List String :=
    if strictComplete then
      (incompleteStageLabels checks).map fun lbl => s!"strict-complete: {lbl}"
    else []
  let exitNat := decidePipelineExit finalFindings failOn toolFailures untrusted
  let exitCode := clampCheckExitCode exitNat
  let doc := Json.mkObj ([
    ("ok", .bool (exitNat == 0)),
    ("schema_version", .str findingsV1SchemaVersion),
    ("path", .str metalOrLibPath),
    ("kernel", .str targetKernel),
    ("exit_code", .num exitNat),
    ("findings", .arr (finalFindings.map PipelineFinding.toJson).toArray),
    ("groups", .arr (groups.map AIRLean.Engine.FindingsCore.FindingGroup.toJson).toArray),
    ("tool_failures", .arr (toolFailures.map .str).toArray),
    ("untrusted", .arr (untrusted.map .str).toArray),
    ("checks", checks.toJson)
  ] ++ extras)
  pure (exitCode, doc)

/-! ## 3. `runMetallibAuditIO` -/

/-- Audit an Apple `.metallib` container directly via `AIRLean.Cmd.WaveCheck.auditMetallibPath`. -/
def runMetallibAuditIO (path : String) (kernel? : Option String := none)
    (noLints : Bool := false) : IO (UInt32 × Json) := do
  let raw ← AIRLean.Cmd.WaveCheck.auditMetallibPath path
  let filtered := match raw with
    | .obj kv =>
      let kv1 := match kernel? with
        | none => kv
        | some k =>
          match kv.get? "functions" with
          | some (.arr fns) =>
            let kept := fns.filter fun fn => jStrD fn "name" == k
            kv.insert "functions" (.arr kept)
          | _ => kv
      let kv2 := if noLints then kv1.insert "lints" (.arr #[]) else kv1
      .obj kv2
    | other => other
  let ok := match filtered.getObjVal? "ok" with | .ok (.bool true) => true | _ => false
  pure (if ok then 0 else 1, filtered)

/-! ## 4. `runHwLitmusIO` -/

private def firstCsvToken (raw fallback : String) : String :=
  match (raw.splitOn ",").filterMap (fun p =>
    let t := p.trimAscii.toString
    if t.isEmpty then none else some t) with
  | x :: _ => x
  | [] => fallback

private def encodeUInt32LeB64 (n : Nat) : String :=
  let b : ByteArray := ByteArray.mk #[
    UInt8.ofNat (n &&& 0xFF),
    UInt8.ofNat ((n >>> 8) &&& 0xFF),
    UInt8.ofNat ((n >>> 16) &&& 0xFF),
    UInt8.ofNat ((n >>> 24) &&& 0xFF)
  ]
  AIRLean.Verdict.AutoHarness.base64Encode b

private def parseLitmusKindOpt : String → Option AIRLean.Model.Litmus.LitmusKind
  | "MP" => some .MP | "SB" => some .SB | "LB" => some .LB
  | "IRIW" => some .IRIW | "CoRR" => some .CoRR | "WRC" => some .WRC | "RWC" => some .RWC
  | _ => none

private def countLitmusWeak (kind : AIRLean.Model.Litmus.LitmusKind)
    (hist : Array Nat) (trials : Nat) : Nat :=
  let rec go (k remaining acc : Nat) : Nat :=
    match remaining with
    | 0 => acc
    | rem + 1 =>
      let base := 4 * k
      let out : AIRLean.Model.Litmus.LitmusOutcome := {
        r0 := hist.getD base 0
        r1 := hist.getD (base + 1) 0
        r2 := hist.getD (base + 2) 0
        r3 := hist.getD (base + 3) 0
      }
      let acc' := if AIRLean.Model.Litmus.isWeakOutcome kind out then acc + 1 else acc
      go (k + 1) rem acc'
  go 0 trials 0

/-- Run hardware weak-memory litmus kernel generation and/or observation gating directly via
    `AIRLean.Cmd.WaveCheck.answerIO` (`litmus_kernel` / `litmus_gate`), with optional live GPU
    execution via `AIRLean.Native.MetalHost.runLitmus`. -/
def runHwLitmusIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op"
  if op == "litmus_kernel" then
    return ← callWaveCheck "litmus_kernel" argsJson
  if op == "litmus_gate" then
    return ← callWaveCheck "litmus_gate" argsJson
  let kind := firstCsvToken ((jStr? argsJson "kind").getD ((jStr? argsJson "kinds").getD "MP")) "MP"
  let scope := firstCsvToken ((jStr? argsJson "scope").getD ((jStr? argsJson "scopes").getD "device")) "device"
  let order := firstCsvToken ((jStr? argsJson "order").getD ((jStr? argsJson "orders").getD "relaxed")) "relaxed"
  let fence := firstCsvToken ((jStr? argsJson "fence").getD ((jStr? argsJson "fences").getD "none")) "none"
  let cacheThrash := !jBoolD argsJson "no_cache_thrash" false
  let stride := max 1 ((jNat? argsJson "stride").getD 64)
  let kernelReq := Json.mkObj [
    ("kind", .str kind),
    ("scope", .str scope),
    ("order", .str order),
    ("fence", .str fence),
    ("cache_thrash", .bool cacheThrash),
    ("stride", .num stride)
  ]
  let live := jBoolD argsJson "live" false || jBoolD argsJson "gpu" false
  let noGpuEnv ← IO.getEnv "AIRLEAN_NO_GPU"
  if live && noGpuEnv != some "1" then
    let kernelRes ← AIRLean.Cmd.WaveCheck.answerIO (withOp "litmus_kernel" kernelReq)
    if !jBoolD kernelRes "ok" false then
      return (2, kernelRes)
    let some kindVal := parseLitmusKindOpt kind
      | return (2, Json.mkObj [("ok", .bool false), ("error", .str s!"litmus: unknown kind '{kind}'"), ("litmus_kernel", kernelRes)])
    let hostBin? := jStr? argsJson "host_bin"
    match ← AIRLean.Native.MetalHost.locateMetalHost hostBin? with
    | none =>
      return (3, Json.mkObj [
        ("ok", .bool false),
        ("error", .str "airlean-metal-host binary not found for live --litmus run"),
        ("litmus_kernel", kernelRes)
      ])
    | some _ =>
      let src := jStrD kernelRes "source"
      let kname := jStrD kernelRes "kernel_name"
      let nActors := max 1 ((jNat? kernelRes "num_actors").getD 2)
      let usesScratch := jBoolD kernelRes "uses_scratch" cacheThrash
      let trials := max 1 ((jNat? argsJson "iterations").getD ((jNat? argsJson "trials").getD 1024))
      let numRuns := max 1 ((jNat? argsJson "runs").getD 3)
      let seedBase := (jNat? argsJson "seed").getD 1
      let isTgScope := scope == "threadgroup"
      let grid := if isTgScope then (trials, 1, 1) else (trials * nActors, 1, 1)
      let tg := if isTgScope then (nActors * 32, 1, 1) else (32, 1, 1)
      let xyBytes := if isTgScope then 4 else trials * stride * 4
      let outRegBytes := 4 * trials * 4
      let baseBuffers : List AIRLean.Native.MetalHost.ReplayBufferSpec := [
        { index := 0, length := xyBytes },
        { index := 1, length := xyBytes },
        { index := 2, length := outRegBytes }
      ] ++ (if usesScratch then [{ index := 3, length := 4096 * 4 }] else [])
      let mut totalIters : Nat := 0
      let mut totalWeak : Nat := 0
      let mut reproRuns : Nat := 0
      let mut perRunWeak : Array Json := #[]
      let mut totalElapsedNs : Nat := 0
      let mut lastDevice : String := ""
      let mut lastGpuFamily : String := ""
      for runIdx in [0:numRuns] do
        let runSeed := seedBase + runIdx * 1009
        let bytesArgs : List AIRLean.Native.MetalHost.ReplayBytesSpec := [
          { index := 4, dataB64 := encodeUInt32LeB64 trials },
          { index := 5, dataB64 := encodeUInt32LeB64 runSeed }
        ] ++ (if usesScratch then [{ index := 6, dataB64 := encodeUInt32LeB64 4095 }] else [])
        let spec : AIRLean.Native.MetalHost.LitmusRunSpec := {
          source := src
          kernel := kname
          dispatchKind := "threadgroups"
          grid := grid
          threadgroup := tg
          buffers := baseBuffers
          bytesArgs := bytesArgs
          histogramBufferIndex := some 2
          trials := trials
          runs := 1
        }
        match ← AIRLean.Native.MetalHost.runLitmus spec hostBin? with
        | .error e =>
          return (4, Json.mkObj [
            ("ok", .bool false),
            ("error", .str e),
            ("litmus_kernel", kernelRes)
          ])
        | .ok res =>
          if !res.ok then
            return (4, Json.mkObj [
              ("ok", .bool false),
              ("error", .str (res.error.getD "airlean-metal-host --litmus failed")),
              ("litmus_kernel", kernelRes),
              ("gpu_observations", res.toJson)
            ])
          let runWeak := countLitmusWeak kindVal res.histogram.toArray trials
          totalIters := totalIters + trials
          totalWeak := totalWeak + runWeak
          if runWeak > 0 then
            reproRuns := reproRuns + 1
          perRunWeak := perRunWeak.push (.num runWeak)
          totalElapsedNs := totalElapsedNs + res.elapsedNs
          lastDevice := res.device
          lastGpuFamily := res.gpuFamily
      let profileFields : List (String × Json) :=
        match argsJson.getObjVal? "profile" with
        | .ok (.obj kv) => [("profile", .obj kv)]
        | _ =>
          match jStr? argsJson "profile_id" <|> jStr? argsJson "profile" with
          | some pid => [("profile_id", .str pid)]
          | none => []
      let gateReq := Json.mkObj ([
        ("op", .str "litmus_gate"),
        ("kind", .str kind),
        ("scope", .str scope),
        ("order", .str order),
        ("fence", .str fence),
        ("total_iterations", .num totalIters),
        ("weak_count", .num totalWeak),
        ("hardware_confirmed", .bool true),
        ("reproducible_runs", .num reproRuns)
      ] ++ profileFields)
      let gateRes ← AIRLean.Cmd.WaveCheck.answerIO gateReq
      let ec : UInt32 :=
        if (gateRes.getObjVal? "error").isOk then 4
        else if jStrD gateRes "tier" == "confirmed" then 1
        else 0
      let obsSummary := Json.mkObj [
        ("ok", .bool true),
        ("device", .str lastDevice),
        ("gpu_family", .str lastGpuFamily),
        ("kernel", .str kname),
        ("runs", .num numRuns),
        ("trials", .num trials),
        ("total_iterations", .num totalIters),
        ("weak_count", .num totalWeak),
        ("reproducible_runs", .num reproRuns),
        ("per_run_weak", .arr perRunWeak),
        ("elapsed_ns", .num totalElapsedNs)
      ]
      return (ec, Json.mkObj [
        ("ok", .bool (ec == 0)),
        ("litmus_kernel", kernelRes),
        ("gpu_observations", obsSummary),
        ("gate", gateRes)
      ])
  else if (argsJson.getObjVal? "observations").isOk || (argsJson.getObjVal? "trials").isOk then
    callWaveCheck "litmus_gate" argsJson
  else
    callWaveCheck "litmus_kernel" kernelReq

/-! ## 5. `runVerifyOptIO` -/

/-- Verify an optimized Metal kernel against a reference kernel: compiles/parses both kernels,
    checks Stage B safety, runs optional `ProveCheck` / `FpCert` / `WaveCheck` (`opt_trace_gate`,
    `cpu_ref_gate`, `dual_ad`), and obtains the Lean-decided verdict from `AIRLean.Verdict.OptGate`. -/
def runVerifyOptIO (refPath optPath : String) (optsJson : Json := Json.mkObj []) :
    IO (UInt32 × Json) := do
  -- Direct gate / lint pass-through when structured summary JSON is supplied
  if (optsJson.getObjVal? "compile_ok").isOk then
    match AIRLean.Verdict.OptGate.answerGate optsJson with
    | .ok j =>
      let ec := (jNat? j "exit_code").getD 1
      return (clampCheckExitCode ec, j)
    | .error e =>
      return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])

  let tag ← IO.monoMsNow
  let workDir := s!"/tmp/airlean-verify-opt-{tag}"
  let refDir := s!"{workDir}/ref"
  let optDir := s!"{workDir}/opt"
  try
    IO.FS.createDirAll refDir
    IO.FS.createDirAll optDir
  catch _ => pure ()

  let refLlRes ← extractAirFromPath refPath refDir (jStr? optsJson "kernel")
  let optLlRes ← extractAirFromPath optPath optDir (jStr? optsJson "kernel2" <|> jStr? optsJson "kernel")
  let compileOk := refLlRes.isOk && optLlRes.isOk

  let mut strongSafetyBugs : Nat := 0
  let mut suspectSafetyBugs : Nat := 0
  let mut safetyFindings : List PipelineFinding := []
  let mut equivStatusStr := "skipped"
  let mut extraChecks : List (String × Json) := []

  if compileOk then
    let refLl := refLlRes.toOption.getD ""
    let optLl := optLlRes.toOption.getD ""
    let optAirBytes ← try IO.FS.readBinFile optLl catch _ => pure .empty
    let kname? := jStr? optsJson "kernel2" <|> jStr? optsJson "kernel" <|>
      match AIRLean.IR.Parse.parseModule optAirBytes with
      | .ok m => m.kernels.head?.map (·.name)
      | .error _ => none
    if let some kname := kname? then
      let grid := let g := jNatList optsJson "grid"; if g.isEmpty then [16, 1, 1] else g
      let tg := let t := jNatList optsJson "tg"; if t.isEmpty then [16, 1, 1] else t
      let bufSizes := jNatList optsJson "buffer_sizes"
      if let .ok caseDir ← buildSyntheticCaseDir optDir optLl kname grid tg bufSizes then
        if let .ok evJson ← runStageBOnCaseDir caseDir then
          safetyFindings := parseEvalFindings evJson kname none "sem"
          strongSafetyBugs := (safetyFindings.filter fun f => f.tier == .confirmed || f.tier == .definite).length
          suspectSafetyBugs := (safetyFindings.filter fun f => f.tier == .suspect).length
    -- Optional FP error certificate check
    if let some fpCertPath := jStr? optsJson "fp_cert" then
      let txt ← try IO.FS.readFile fpCertPath catch _ => pure ""
      let fpRes := AIRLean.Prove.FpCert.verifyFpCertJson txt
      extraChecks := extraChecks ++ [("fp_cert", fpRes)]
      if jStrD fpRes "status" == "proved" then
        equivStatusStr := "proved"
      else if jStrD fpRes "status" == "refuted" then
        equivStatusStr := "refuted"
    -- Optional ProveCheck equivalence if `spec` is supplied
    if let some specPath := jStr? optsJson "spec" then
      let cad ← match jStr? optsJson "cadical" with
        | some c => pure c
        | none => LeanEval.cadicalPath
      let po : AIRLean.Cmd.ProveCheck.ProveCheck.Opts := {
        spec := specPath
        air := refLl
        equiv := some optLl
        kernel2 := jStr? optsJson "kernel2"
        equivTier := jStrD optsJson "equiv_tier" "bit-exact"
        cadical := cad
        timeout := (jNat? optsJson "timeout").getD 60
        samples := (jNat? optsJson "samples").getD 16
      }
      let pr ← try (AIRLean.Cmd.ProveCheck.ProveCheck.runEquiv po optLl).run catch e =>
        pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]))
      let pj := match pr with | .ok j => j | .error j => j
      extraChecks := extraChecks ++ [("prove_equiv", pj)]
      let st := jStrD pj "status"
      if st == "proved" || st == "refuted" || st == "unknown" then
        equivStatusStr := st
    -- Optional WaveCheck sub-gates (`opt_trace`, `cpu_ref`, `dual_ad`)
    if let .ok ot := optsJson.getObjVal? "opt_trace" then
      let r ← AIRLean.Cmd.WaveCheck.answerIO (withOp "opt_trace_gate" ot)
      extraChecks := extraChecks ++ [("opt_trace_gate", r)]
    if let .ok cr := optsJson.getObjVal? "cpu_ref" then
      let r ← AIRLean.Cmd.WaveCheck.answerIO (withOp "cpu_ref_gate" cr)
      extraChecks := extraChecks ++ [("cpu_ref_gate", r)]
    if let .ok da := optsJson.getObjVal? "dual_ad" then
      let r ← AIRLean.Cmd.WaveCheck.answerIO (withOp "dual_ad" da)
      extraChecks := extraChecks ++ [("dual_ad", r)]

  try IO.FS.removeDirAll workDir catch _ => pure ()

  let gateReq : AIRLean.Verdict.OptGate.OptGateReq := {
    compileOk
    strongSafety := strongSafetyBugs
    suspectSafety := suspectSafetyBugs
    diffMismatch := jBoolD optsJson "diff_mismatch" ((jNat? optsJson "diff_mismatches").getD 0 > 0)
    equivStatus := (AIRLean.Verdict.OptGate.EquivStatus.ofString equivStatusStr).getD .skipped
    equivTier := (AIRLean.Verdict.OptGate.EquivTierKind.ofString (jStrD optsJson "equiv_tier" "bit-exact")).getD .bitExact
    strict := jBoolD optsJson "strict" false
    allowIdealReal := jBoolD optsJson "allow_ideal_real" (jBoolD optsJson "allow_approx" false)
    allowBoundedError := jBoolD optsJson "allow_bounded_error" (jBoolD optsJson "allow_approx" false)
  }
  let gateRes := AIRLean.Verdict.OptGate.decide gateReq
  let ec := clampCheckExitCode gateRes.verdict.exitCode
  let out := Json.mkObj ([
    ("ok", .bool (gateRes.verdict == .accept)),
    ("ref", .str refPath),
    ("opt", .str optPath),
    ("compile_ok", .bool compileOk),
    ("gate", gateRes.toJson),
    ("safety_findings", .arr (safetyFindings.map PipelineFinding.toJson).toArray)
  ] ++ extraChecks)
  pure (ec, out)

/-! ## 6. `runProveIO` -/

private def parseDefinePair (raw : String) : String × Option String :=
  let cleaned := if raw.startsWith "-D" then (raw.drop 2).toString else raw
  match cleaned.splitOn "=" with
  | [] => ("", none)
  | [k] => (k.trimAscii.toString, none)
  | k :: rest => (k.trimAscii.toString, some (String.intercalate "=" rest))

private def parseFcValForType (mtlType valStr : String) : Except String AIRLean.Verdict.AutoHarness.FcVal :=
  let v := valStr.trimAscii.toString
  let low := v.toLower
  match mtlType with
  | "bool" =>
    if low == "true" || low == "1" then .ok (.bool true)
    else if low == "false" || low == "0" then .ok (.bool false)
    else .error s!"invalid bool function constant value '{valStr}'"
  | "half" | "bfloat" | "float" =>
    match Json.parse v with
    | .ok (.num jn) => .ok (.float jn.toFloat)
    | _ =>
      match v.toInt? with
      | some i =>
        let f := if i < 0 then -(Float.ofNat i.natAbs) else Float.ofNat i.toNat
        .ok (.float f)
      | none => .error s!"invalid floating-point function constant value '{valStr}'"
  | _ =>
    match v.toInt? with
    | some i => .ok (.int i)
    | none =>
      if low == "true" then .ok (.int 1)
      else if low == "false" then .ok (.int 0)
      else .error s!"invalid integer function constant value '{valStr}'"

private def translateProveFc (sp : String) : Except String String := do
  match sp.splitOn "=" with
  | idxS :: rhsParts =>
    if rhsParts.isEmpty then
      throw s!"bad --fc '{sp}': expected INDEX=TYPE:VAL or INDEX=HEX"
    let rhs := String.intercalate "=" rhsParts
    if idxS.trimAscii.toString.toNat?.isNone then
      throw s!"bad --fc '{sp}': index '{idxS}' must be a non-negative integer"
    match rhs.splitOn ":" with
    | tyS :: valParts =>
      if valParts.isEmpty then
        pure sp
      else
        let valS := String.intercalate ":" valParts
        match AIRLean.Verdict.AutoHarness.fcTypeSpec? tyS with
        | none => throw s!"bad --fc '{sp}': unsupported type '{tyS}'"
        | some (mtlType, _) =>
          let fcVal ← parseFcValForType mtlType valS
          let enc ← AIRLean.Verdict.AutoHarness.encodeFcValue mtlType fcVal
          let raw ← AIRLean.Rec.Codec.base64 enc.rawB64
          let hex := AIRLean.Rec.Sha256.hex raw
          pure s!"{idxS.trimAscii.toString}={hex}"
    | [] => throw s!"bad --fc '{sp}': empty value"
  | [] => throw s!"bad --fc '{sp}': expected INDEX=TYPE:VAL or INDEX=HEX"

private def translateProveFcs : List String → Except String (List String)
  | [] => .ok []
  | sp :: rest => do
    let h ← translateProveFc sp
    let tl ← translateProveFcs rest
    pure (h :: tl)

private def compileProveInputToLl (inputPath workDir : String)
    (defines : List (String × Option String)) : IO (Except (UInt32 × String) String) := do
  if inputPath.endsWith ".ll" then
    pure (.ok inputPath)
  else if inputPath.endsWith ".metallib" then
    match ← extractAirFromPath inputPath workDir none [] with
    | .ok p => pure (.ok p)
    | .error e => pure (.error (4, e))
  else
    let opts : AIRLean.Native.MetalToolchain.CompileOpts := {
      fastMath := true
      defines := defines
    }
    match ← AIRLean.Native.MetalToolchain.compileMetalToLL inputPath workDir opts with
    | .ok p => pure (.ok p)
    | .error e =>
      let ec : UInt32 := if AIRLean.Native.MetalToolchain.isMissingToolchainError e then 4 else 2
      pure (.error (ec, e))

/-- Direct in-process Lean proof engine handler (`AIRLean.Cmd.ProveCheck`). -/
def runProveIO (argsJson : Json) : IO (UInt32 × Json) := do
  -- Proof-carrying certificate & universal safety direct paths (zero SAT)
  if let some fpPath := jStr? argsJson "fp_cert" then
    let text ← try IO.FS.readFile fpPath catch e =>
      return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])
    let out := AIRLean.Prove.FpCert.verifyFpCertJson text
    return (if jStrD out "status" == "proved" then 0 else 1, out)
  if let some symPath := jStr? argsJson "symbolic_n" then
    let text ← try IO.FS.readFile symPath catch e =>
      return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])
    let out := AIRLean.Prove.RelSimCheck.verifyParamNCertJson text
    return (if jStrD out "status" == "proved" then 0 else 1, out)
  if let some rwPath := jStr? argsJson "verify_rewrite" then
    match ← readJsonFile rwPath with
    | .error e => return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])
    | .ok j =>
      match AIRLean.Prove.VerifiedRewrites.RewriteCert.ofJson? j with
      | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok cert =>
        let ok := AIRLean.Prove.VerifiedRewrites.checkRewriteCertB cert
        let errB := AIRLean.Prove.VerifiedRewrites.totalErrorBound cert
        return (if ok then 0 else 1, Json.mkObj [
          ("status", .str (if ok then "proved" else "refuted")),
          ("mode", .str "verified-rewrite"),
          ("steps", .num cert.steps.length),
          ("exact", .bool (errB.m == 0))
        ])
  if let some scPath := jStr? argsJson "safety_cert" then
    match ← readJsonFile scPath with
    | .error e => return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])
    | .ok j =>
      match AIRLean.Prove.UniversalSafety.UniversalSafetyCert.ofJson? j with
      | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok cert =>
        let ok := AIRLean.Prove.UniversalSafety.checkUniversalSafetyB cert
        return (if ok then 0 else 1, Json.mkObj [
          ("status", .str (if ok then "proved" else "refuted")),
          ("mode", .str "universal-safety-cert"),
          ("grid_dim", .num cert.gridDim)
        ])
  if let some airPath := jStr? argsJson "safety_all" then
    let text ← try IO.FS.readFile airPath catch e =>
      return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])
    match AIRLean.IR.Parse.parseModule text.toUTF8 with
    | .error e =>
      return (4, Json.mkObj [("status", .str "error"), ("reason", .str s!"AIR parse failed: {e.msg}")])
    | .ok m =>
      let kname := jStrD argsJson "kernel"
      let grid := (jNat? argsJson "grid").getD 1
      let rep := AIRLean.Prove.UniversalSafety.analyzeModuleUniversalSafety m kname grid []
      let j := rep.toJson
      return (if jStrD j "status" == "proved" then 0 else 1, j)

  -- Full SAT-backed ProveCheck (`spec` + `air` + optional `equiv`)
  -- Supports both explicit JSON keys (`air`, `spec`) and CLI positionals (`[FILE.metal|.metallib|.ll, SPEC]`).
  let pos := jStrList argsJson "positionals"
  let airRaw := match jStr? argsJson "air" with
    | some s => s
    | none => pos[0]?.getD ""
  let spec := match jStr? argsJson "spec" with
    | some s => s
    | none => pos[1]?.getD ""
  if spec.isEmpty || airRaw.isEmpty then
    return (2, Json.mkObj [("ok", .bool false), ("error", .str "prove: requires 'spec' and 'air' (or a certificate mode)")])
  let onlyList := jStrList argsJson "only"
  let cert? := jStr? argsJson "cert"
  let checkCert? := jStr? argsJson "check_cert"
  if !onlyList.isEmpty && (cert?.isSome || checkCert?.isSome) then
    return (2, Json.mkObj [("status", .str "error"), ("reason", .str "--only cannot be combined with --cert or --check-cert")])
  let fcs ← match translateProveFcs (jStrList argsJson "fc") with
    | .ok xs => pure xs
    | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
  let defines := (jStrList argsJson "define").filterMap fun raw =>
    let (k, v) := parseDefinePair raw
    if k.isEmpty then none else some (k, v)
  let equivRaw? := jStr? argsJson "equiv"
  let needsCompile := !airRaw.endsWith ".ll" ||
    (match equivRaw? with | some ep => !ep.endsWith ".ll" | none => false)
  let tmpDir? : Option System.FilePath ←
    if needsCompile then
      let d ← IO.FS.createTempDir
      pure (some d)
    else pure none
  try
    let airWorkDir := match tmpDir? with | some d => (d / "main").toString | none => ""
    let airLl ← match ← compileProveInputToLl airRaw airWorkDir defines with
      | .ok p => pure p
      | .error (ec, e) =>
        return (ec, Json.mkObj [("ok", .bool false), ("error", .str e)])
    let equivLl? : Option String ← match equivRaw? with
      | none => pure none
      | some ep =>
        let eqWorkDir := match tmpDir? with | some d => (d / "equiv").toString | none => ""
        match ← compileProveInputToLl ep eqWorkDir defines with
        | .ok p => pure (some p)
        | .error (ec, e) =>
          return (ec, Json.mkObj [("ok", .bool false), ("error", .str e)])
    let cad ← match jStr? argsJson "cadical" with
      | some c => pure c
      | none => LeanEval.cadicalPath
    let sliceOpt : Option Bool :=
      if jBoolD argsJson "slice" false then some true
      else if jBoolD argsJson "no_slice" false then some false
      else none
    let o : AIRLean.Cmd.ProveCheck.ProveCheck.Opts := {
      spec, air := airLl, cadical := cad
      timeout := (jNat? argsJson "timeout").getD 60
      conflicts := jNat? argsJson "conflicts"
      samples := (jNat? argsJson "samples").getD 16
      seed := (jNat? argsJson "seed").getD 1
      maxSteps := (jNat? argsJson "max_steps").getD 100000
      maxUnroll := (jNat? argsJson "max_unroll").getD 32
      jobs := (jNat? argsJson "jobs").getD 4
      slice := sliceOpt
      only := onlyList
      fcs := fcs
      equiv := equivLl?
      kernel2 := jStr? argsJson "kernel2"
      uncompared := jStrList argsJson "uncompared"
      equivTier := jStrD argsJson "equiv_tier" "bit-exact"
      cert := cert?
      checkCert := checkCert?
      allowUnprovenSat := jBoolD argsJson "allow_unproven_sat" false
    }
    let r ← try
        (match o.equiv with
         | some air2 => AIRLean.Cmd.ProveCheck.ProveCheck.runEquiv o air2
         | none => AIRLean.Cmd.ProveCheck.ProveCheck.run o).run
      catch e =>
        pure (.error (Json.mkObj [("status", .str "error"), ("reason", .str (toString e))]))
    let outJson := match r with | .ok j => j | .error j => j
    let ec : UInt32 := match jStrD outJson "status" with
      | "proved" => 0
      | "refuted" => 1
      | "unknown" => 3
      | "partial" => 3
      | _ => 4
    pure (ec, outJson)
  finally
    match tmpDir? with
    | some d => try IO.FS.removeDirAll d catch _ => pure ()
    | none => pure ()

/-! ## 7. Direct `WaveCheck` handlers -/

/-- Verify determinism certificate via `WaveCheck` (`determinism_cert`). -/
def runVerifyDetIO (argsJson : Json) : IO (UInt32 × Json) :=
  callWaveCheck "determinism_cert" argsJson

/-- Run WebGPU/Naga/Tint portability & UB gate via `WaveCheck` (`portability_check`, or `op` override). -/
def runWebgpuGateIO (argsJson : Json) : IO (UInt32 × Json) :=
  let op := jStrD argsJson "op" "portability_check"
  callWaveCheck op argsJson

/-- Run constant-time cryptographic taint checker via `WaveCheck` (`const_time`). -/
def runConstTimeIO (argsJson : Json) : IO (UInt32 × Json) :=
  callWaveCheck "const_time" argsJson

/-- Run AIR delta reducer via `WaveCheck` (`air_reduce`). -/
def runAirReduceIO (argsJson : Json) : IO (UInt32 × Json) :=
  callWaveCheck "air_reduce" argsJson

/-- Run batch-invariance checker via `WaveCheck` (`batch_inv`). -/
def runCheckBatchInvariantIO (argsJson : Json) : IO (UInt32 × Json) :=
  callWaveCheck "batch_inv" argsJson

/-! ## 8. Report / Engine / Rec / Explain / Util / Nan / Cert handlers -/

/-- Diff two `findings-v1` JSON files directly via `AIRLean.Verdict.DiffCheck`. -/
def runDiffIO (oldPath newPath : String) (optsJson : Json := Json.mkObj []) :
    IO (UInt32 × Json) := do
  match ← readJsonFile oldPath with
  | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
  | .ok oldJson =>
    match ← readJsonFile newPath with
    | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
    | .ok newJson =>
      match AIRLean.Verdict.DiffCheck.FindingsDoc.ofJson oldJson,
            AIRLean.Verdict.DiffCheck.FindingsDoc.ofJson newJson with
      | .error e, _ => return (2, Json.mkObj [("ok", .bool false), ("error", .str s!"{oldPath}: {e}")])
      | _, .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str s!"{newPath}: {e}")])
      | .ok oldDoc, .ok newDoc =>
        let includeSuppressed := jBoolD optsJson "include_suppressed" false
        let failOnCoverageDrop := jBoolD optsJson "fail_on_coverage_drop" false
        let rawTiers :=
          let arr := jStrList optsJson "fail_on"
          if !arr.isEmpty then arr
          else match jStr? optsJson "fail_on" with
            | some s => (s.splitOn ",").filterMap fun p =>
              let t := p.trimAscii.toString
              if t.isEmpty then none else some t
            | none => []
        let failOnTiers :=
          if rawTiers.isEmpty then AIRLean.Verdict.DiffCheck.defaultFailOnTiers
          else rawTiers.map AIRLean.Verdict.DiffCheck.Tier.ofString
        let res := AIRLean.Verdict.DiffCheck.diffDocs oldDoc newDoc includeSuppressed
        let exitNat := AIRLean.Verdict.DiffCheck.decideDiffExit failOnTiers failOnCoverageDrop res
        pure (clampCheckExitCode exitNat, res.toJson exitNat)

/-- Report rendering, linting, receipt verification, assumptions-diff, and diagnostics
    directly via `AIRLean.Cmd.ReportCmd`, `AIRLean.Verdict.ReportLint`, and `AIRLean.Verdict.DiffCheck`. -/
def runReportIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" "render_markdown"
  if op == "report_lint" then
    if let (some fp, some rp) := (jStr? argsJson "findings_path", jStr? argsJson "report_path") then
      match ← readJsonFile fp with
      | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok doc =>
        let reportText ← try IO.FS.readFile rp catch e =>
          return (2, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])
        let res ← AIRLean.Cmd.ReportCmd.handleRequest (Json.mkObj [
          ("op", .str "report_lint"), ("doc", doc), ("report", .str reportText)
        ])
        return (exitFromRespJson res, res)
  if op == "verify_receipt" then
    if let some rp := jStr? argsJson "receipt_path" then
      match ← readJsonFile rp with
      | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok receipt =>
        let res ← AIRLean.Cmd.ReportCmd.handleRequest (Json.mkObj [
          ("op", .str "verify_receipt"), ("receipt", receipt)
        ])
        return (exitFromRespJson res, res)
  let req ← match jStr? argsJson "doc_path" with
    | some dp =>
      match ← readJsonFile dp with
      | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      | .ok doc =>
        match withOp op argsJson with
        | .obj kv => pure (.obj (kv.insert "doc" doc))
        | other => pure other
    | none => pure (withOp op argsJson)
  let res ← AIRLean.Cmd.ReportCmd.handleRequest req
  pure (exitFromRespJson res, res)

/-- OSV 1.6.0 export & installed-version check directly via `AIRLean.Cmd.ReportCmd`. -/
def runOsvIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" (if (argsJson.getObjVal? "installed").isOk then "osv_check" else "osv_export")
  let res ← AIRLean.Cmd.ReportCmd.handleRequest (withOp op argsJson)
  pure (exitFromRespJson res, res)

/-- Recording validate/info/kernels/redact/stream-plan directly via `AIRLean.Cmd.RecCmd`. -/
def runRecIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" "rec_info_file"
  let res ← AIRLean.Cmd.RecCmd.handleRequest (withOp op argsJson)
  pure (exitFromRespJson res, res)

/-- Witness causal slicing, advisory patch generation, CPU-IR normalization, and perf diff
    directly via `AIRLean.Cmd.ExplainPerfCmd`. -/
def runExplainIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" "explain_slice"
  let res ← AIRLean.Cmd.ExplainPerfCmd.handleRequest (withOp op argsJson)
  pure (exitFromRespJson res, res)

/-- Merge sharded `findings-v1` reports directly via `AIRLean.Cmd.EngineCmd` (`shard_merge`). -/
def runMergeIO (argsJson : Json) : IO (UInt32 × Json) := do
  let req ← match jStrList argsJson "paths" with
    | [] => pure (withOp "shard_merge" argsJson)
    | paths => do
      let mut loaded : Array Json := #[]
      for p in paths do
        match ← readJsonFile p with
        | .ok j => loaded := loaded.push j
        | .error e => return (2, Json.mkObj [("ok", .bool false), ("error", .str e)])
      let failOn := jGet argsJson "fail_on"
      pure (Json.mkObj [("op", .str "shard_merge"), ("reports", .arr loaded), ("fail_on", failOn)])
  let res ← AIRLean.Cmd.EngineCmd.handleRequest req
  pure (exitFromRespJson res, res)

/-- Project detection, `.airlean.toml` generation, and CI workflow generation directly via
    `AIRLean.Cmd.UtilCmd` (`init_detect`, `init_toml`, `init_ci`). -/
def runInitIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" "init_detect"
  let req ← match jStr? argsJson "dir" with
    | none => pure (withOp op argsJson)
    | some dirPath =>
      try
        let entries ← (System.FilePath.mk dirPath).readDir
        let names := entries.toList.map (·.fileName)
        let base := withOp op argsJson
        pure (match base with
          | .obj kv => .obj (kv.insert "files" (.arr (names.map .str).toArray))
          | _ => base)
      catch _ => pure (withOp op argsJson)
  let res ← AIRLean.Cmd.UtilCmd.handleRequest req
  pure (exitFromRespJson res, res)

/-- Native environment and toolchain diagnostics (`xcrun metal`, `airlean-metal-host`, `cadical`, Lean). -/
def runDoctorIO (argsJson : Json := Json.mkObj []) : IO (UInt32 × Json) := do
  let xcrunOk ← try
      let out ← IO.Process.output { cmd := "xcrun", args := #["-sdk", "macosx", "metal", "--version"] }
      pure (out.exitCode == 0, out.stdout.trimAscii.toString)
    catch e => pure (false, toString e)
  let hostRes ← runMetalHostInfo (jStr? argsJson "host_bin")
  let hostOk := hostRes.isOk
  let cad ← LeanEval.cadicalPath
  let cadOk ← try
      let out ← IO.Process.output { cmd := cad, args := #["--version"] }
      pure (out.exitCode == 0, out.stdout.trimAscii.toString)
    catch e => pure (false, toString e)
  let allOk := xcrunOk.1
  let doc := Json.mkObj [
    ("ok", .bool allOk),
    ("runtime", .str "pure-lean4-native"),
    ("checks", Json.mkObj [
      ("metal_compiler", Json.mkObj [("ok", .bool xcrunOk.1), ("detail", .str xcrunOk.2)]),
      ("metal_host", Json.mkObj [
        ("ok", .bool hostOk),
        ("detail", match hostRes with | .ok j => j | .error e => .str e)
      ]),
      ("cadical", Json.mkObj [("ok", .bool cadOk.1), ("path", .str cad), ("detail", .str cadOk.2)])
    ])
  ]
  pure (if allOk then 0 else 1, doc)

/-- Cache eviction planner & artifact cleaner directly via `AIRLean.Cmd.UtilCmd` (`cache_evict_plan`). -/
def runCleanIO (argsJson : Json) : IO (UInt32 × Json) := do
  if (argsJson.getObjVal? "entries").isOk then
    let res ← AIRLean.Cmd.UtilCmd.handleRequest (withOp "cache_evict_plan" argsJson)
    return (exitFromRespJson res, res)
  let doDelete := jBoolD argsJson "yes" false
  let targetDirs :=
    let explicit := jStrList argsJson "dirs"
    if !explicit.isEmpty then explicit
    else ["out/recordings", "out/cache", "out/results"]
  let mut removed : Array Json := #[]
  let mut existing : Array Json := #[]
  for d in targetDirs do
    let fp : System.FilePath := d
    if ← fp.pathExists then
      existing := existing.push (.str d)
      if doDelete then
        try
          IO.FS.removeDirAll fp
          removed := removed.push (.str d)
        catch _ => pure ()
  pure (0, Json.mkObj [
    ("ok", .bool true),
    ("dry_run", .bool (!doDelete)),
    ("existing", .arr existing),
    ("removed", .arr removed)
  ])

private def locateRecorderDylib (explicit? : Option String := none) : IO String := do
  match explicit? with
  | some p => pure p
  | none =>
    match ← IO.getEnv "AIRLEAN_RECORDER_DYLIB" with
    | some p => if !p.isEmpty then return p
    | none => pure ()
    let defaultPath : System.FilePath := "out/bin/libmtlrec.dylib"
    if ← defaultPath.pathExists then
      return defaultPath.toString
    let sibling? : Option System.FilePath ← try
        match (← IO.appPath).parent with
        | some dir =>
          let cand := dir / "libmtlrec.dylib"
          if ← cand.pathExists then pure (some cand) else pure none
        | none => pure none
      catch _ => pure none
    match sibling? with
    | some p => pure p.toString
    | none => pure "out/bin/libmtlrec.dylib"

/-- Emit shell `export` lines setting `DYLD_INSERT_LIBRARIES` and `MTLREC_OUT`. -/
def runEnvIO (outPath? : Option String := none) (dylibPath? : Option String := none) :
    IO (UInt32 × String) := do
  let outPath ← match outPath? with
    | some p =>
      if !p.endsWith ".jsonl" then
        return (2, s!"error: --out {p}: a recording's name must end in .jsonl\n")
      pure p
    | none =>
      let tag ← IO.monoMsNow
      pure s!"out/recordings/env-{tag}.jsonl"
  let dylibPath ← locateRecorderDylib dylibPath?
  pure (0, renderEnvScript dylibPath outPath)

/-- Generate shell completion script (`bash`, `zsh`, or `fish`). -/
def runCompletionIO (shell : String) : IO (UInt32 × String) := do
  match generateCompletionScript shell with
  | some script => pure (0, script)
  | none =>
    pure (2, s!"unsupported shell '{shell}' (expected one of: bash, zsh, fish)\n")

/-- Verify native binary setup (`airlean-bin`, `airlean-metal-host`, `libmtlrec.dylib`, `xcrun metal`). -/
def runSetupIO (argsJson : Json := Json.mkObj []) : IO (UInt32 × Json) := do
  let appPath ← IO.appPath
  let host? ← locateMetalHost (jStr? argsJson "host_bin")
  let dylibPath : System.FilePath := System.FilePath.mk (← locateRecorderDylib (jStr? argsJson "dylib"))
  let dylibExists ← dylibPath.pathExists
  let xcrunOk ← try
      let out ← IO.Process.output { cmd := "xcrun", args := #["-sdk", "macosx", "metal", "--version"] }
      pure (out.exitCode == 0)
    catch _ => pure false
  let ready := xcrunOk
  pure (if ready then 0 else 1, Json.mkObj [
    ("ok", .bool ready),
    ("binary", .str appPath.toString),
    ("metal_compiler", .bool xcrunOk),
    ("metal_host", match host? with | some p => .str p.toString | none => .null),
    ("recorder_dylib", .bool dylibExists)
  ])

/-- Direct in-process NaN-origin, nonfinite byte-count, birth-cause, and shadow-precision handler
    via `AIRLean.Cmd.NanCheck`. -/
def runNanOriginIO (argsJson : Json) : IO (UInt32 × Json) := do
  let op := jStrD argsJson "op" "origin"
  let req := withOp op argsJson
  if op == "nonfinite" then
    try
      let res ← AIRLean.Cmd.NanCheck.nonfiniteAnswer req
      return (0, res)
    catch e =>
      return (4, Json.mkObj [("ok", .bool false), ("error", .str (toString e))])
  match AIRLean.Cmd.NanCheck.answer req with
  | .ok res => pure (0, res)
  | .error e => pure (2, Json.mkObj [("ok", .bool false), ("error", .str e)])

/-- Direct in-process witness certificate verifier via `AIRLean.Cmd.AirCheck.checkCertPath`. -/
def runVerifyCertIO (certPath : String) (recPath? : Option String := none)
    (optsJson : Json := Json.mkObj []) : IO (UInt32 × Json) := do
  let lim : AIRLean.Check.Replay.Limits := {
    maxBytes := (jNat? optsJson "max_bytes").getD ({} : AIRLean.Check.Replay.Limits).maxBytes
    stepCap := (jNat? optsJson "max_steps").getD ({} : AIRLean.Check.Replay.Limits).stepCap
    moveCap := (jNat? optsJson "max_moves").getD ({} : AIRLean.Check.Replay.Limits).moveCap
    traceCap := (jNat? optsJson "max_trace").getD ({} : AIRLean.Check.Replay.Limits).traceCap
    releaseCap := (jNat? optsJson "max_releases").getD ({} : AIRLean.Check.Replay.Limits).releaseCap
  }
  let (verdict, reason, seal?) ← AIRLean.Cmd.AirCheck.checkCertPath none none certPath recPath? lim
  let ec := clampCheckExitCode verdict.exit.toNat
  pure (ec, Json.mkObj [
    ("ok", .bool (verdict == .verified)),
    ("verdict", .str verdict.text),
    ("exit_code", .num verdict.exit.toNat),
    ("reason", .str reason),
    ("sealed", .bool seal?.isSome)
  ])

end AIRLean.Cmd.NativeChecks
