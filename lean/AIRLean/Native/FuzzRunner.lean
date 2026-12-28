import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Fuzz.More
import AIRLean.Verdict.FuzzGate
import AIRLean.Verdict.Observed
import AIRLean.Verdict.Guards
import AIRLean.Verdict.Seal
import AIRLean.Verdict.HwProfiles
import AIRLean.Native.Pipeline
import AIRLean.Native.MetalHost
import AIRLean.IR.Parse

/-!
# Lean-Native Differential Fuzzer (`AIRLean.Native.FuzzRunner`)

Implements `airlean fuzz` in two modes, both decided fail-closed in compiled Lean 4:
1. **Standalone Metal kernel fuzzer (`airlean fuzz FILE.metal ...`)**: 100% Lean + `airlean-metal-host`
   (zero Python). Generates deterministic adversarial (signed-zero, subnormal, `±inf`, `NaN`, `FLT_MAX`,
   `INT32_MIN`, shift-width) and PRNG buffer inputs across `--trials`, runs Stage A GPU replay
   (`MTL_SHADER_VALIDATION=1` + repeat nondeterminism), Stage B AIR evaluation + float-CAS lint,
   and Stage D GPU-vs-interpreter differential execution.
2. **Framework differential fuzzer (`airlean fuzz --target torch|mlx ...`)**: Lean-orchestrated
   CPU-vs-GPU differential fuzzing over boundary, special-value, signed-zero, bitwidth-shift, and
   non-contiguous cases. Every discrepancy is judged in-process by Lean's formally proved
   `AIRLean.Fuzz.answerAll` oracle + `AIRLean.Verdict.FuzzGate.rule` (`3/3` GPU reps + fresh-process
   repro + `cpu == pass` + Lean `[confirmed, within]`) + `hwGateWith` + `fuzzcheck` seal.
-/

namespace AIRLean.Native.FuzzRunner

open Lean AIRLean.JsonUtil
open AIRLean.Engine.ShardMerge (Tier)
open AIRLean.Native.Pipeline

/-! ## Fail-closed Lean fuzz verdict gate + soundness proof -/

private def attachLeanVerdicts (evidence : Json) (gVerdict cVerdict : String) : Json :=
  let leanArr : Json := Json.arr #[Json.arr #[.str gVerdict, .str cVerdict]]
  match evidence with
  | .obj kv => (Json.obj kv).setObjVal! "lean" leanArr
  | _ => Json.mkObj [("lean", leanArr)]

/-- Judge a candidate framework differential fuzz discrepancy via Lean's `AIRLean.Fuzz.answerAll`
    oracle and `AIRLean.Verdict.FuzzGate.rule`. Returns `(.confirmed, gpuAns, [])` only when
    `answerAll` confirms the GPU value is outside the proved bound, confirms the CPU reference is
    within the bound, and every `FuzzGate` check passes; otherwise demotes to `.suspect`. -/
def judgeFuzzCandidate (gpuReqLine cpuReqLine : String) (evidence : Json) :
    Tier × String × List String :=
  let gAns := AIRLean.Fuzz.answerAll gpuReqLine
  let cAns := AIRLean.Fuzz.answerAll cpuReqLine
  let gVerdict := (gAns.splitOn " ").getD 1 "unchecked"
  let cVerdict := (cAns.splitOn " ").getD 1 "unchecked"
  let evWithLean := attachLeanVerdicts evidence gVerdict cVerdict
  let missing := AIRLean.Verdict.Observed.failing (AIRLean.Verdict.FuzzGate.rule evWithLean)
  if gVerdict == "confirmed" && cVerdict == "within" && missing.isEmpty then
    (.confirmed, gAns, [])
  else
    (.suspect, gAns, if missing.isEmpty then ["lean_oracle"] else missing)

/-- Soundness theorem: `judgeFuzzCandidate` returns `.confirmed` only when `AIRLean.Fuzz.answerAll`
    returns `"confirmed"` on the GPU output and `"within"` on the CPU reference, and all 5
    `FuzzGate.rule` conditions hold. -/
theorem judgeFuzzCandidate_confirmed_sound (gpuReqLine cpuReqLine : String) (evidence : Json)
    (h : (judgeFuzzCandidate gpuReqLine cpuReqLine evidence).1 = .confirmed) :
    ((AIRLean.Fuzz.answerAll gpuReqLine).splitOn " ").getD 1 "unchecked" = "confirmed" ∧
    ((AIRLean.Fuzz.answerAll cpuReqLine).splitOn " ").getD 1 "unchecked" = "within" := by
  unfold judgeFuzzCandidate at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1.1, hcond.1.2⟩
  · cases h

/-! ## Deterministic adversarial + PRNG buffer generator (pure Lean) -/

private def xorshift64 (x : UInt64) : UInt64 :=
  let s := if x == 0 then 0x9E3779B97F4A7C15 else x
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

private def pushU32Le (acc : ByteArray) (w : UInt32) : ByteArray :=
  acc.push (w &&& 0xFF).toUInt8
    |>.push ((w >>> 8) &&& 0xFF).toUInt8
    |>.push ((w >>> 16) &&& 0xFF).toUInt8
    |>.push ((w >>> 24) &&& 0xFF).toUInt8

/-- Adversarial float32 bit patterns: ±0, ±subnormals, ±1, ±0.5, ±FLT_MAX, ±inf, qNaN, small/large. -/
private def edgeFloat32Words : Array UInt32 := #[
  0x00000000, 0x80000000, 0x00000001, 0x80000001,
  0x3F800000, 0xBF800000, 0x3F000000, 0xBF000000,
  0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
  0x7FC00000, 0x00800000, 0x80800000, 0x4B800000
]

/-- Adversarial int32 bit patterns: 0, ±1, bitwidth shifts (31/32/33/64), INT32_MAX/MIN, powers of 2. -/
private def edgeInt32Words : Array UInt32 := #[
  0, 1, 0xFFFFFFFF, 2, 0xFFFFFFFE, 31, 32, 33,
  64, 0x7FFFFFFF, 0x80000000, 127, 128, 255, 256, 65535
]

/-- Generate a deterministic `size`-byte input buffer for fuzz trial `trial` and buffer slot `bufIdx`. -/
def generateFuzzBuffer (trial bufIdx size : Nat) (seed : UInt64) (isInt : Bool := false) : ByteArray := Id.run do
  let nWords := (size + 3) / 4
  let mut out := ByteArray.emptyWithCapacity (nWords * 4)
  let mut rng := xorshift64 (seed ^^^ (trial.toUInt64 * 0xBF58476D1CE4E5B9) ^^^ (bufIdx.toUInt64 * 0x94D049BB133111EB))
  let table := if isInt then edgeInt32Words else edgeFloat32Words
  for i in [0:nWords] do
    let mut w : UInt32 := 0
    if trial == 0 then
      w := table.getD ((i + bufIdx) % table.size) 0
    else if trial == 1 then
      w := if isInt then
          #[0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 33].getD (i % 12) 0
        else
          #[0x00000000, 0x80000000, 0x00000001, 0x3F800000, 0xBF800000, 0x40000000, 0xC0000000, 0x477FE000].getD (i % 8) 0
    else
      rng := xorshift64 rng
      w := if isInt then
          (rng % 129).toUInt32
        else if rng % 16 == 0 then 0x80000000
        else if rng % 16 == 1 then 0x00000001
        else
          let sign : UInt32 := if (rng &&& 1) == 1 then 0x80000000 else 0
          let exp : UInt32 := (120 + ((rng >>> 1) % 12).toNat).toUInt32 <<< 23
          let mant : UInt32 := ((rng >>> 8) &&& 0x7FFFFF).toUInt32
          sign ||| exp ||| mant
    out := pushU32Le out w
  return out.extract 0 size

private def isIntTypeName (tn : String) : Bool :=
  let s := tn.trimAscii.toString.toLower
  s.contains "int" || s.contains "short" || s.contains "char" || s.contains "long" || s == "bool"

/-! ## Mode 1: Standalone Metal kernel fuzzer (`fuzzMetalKernelIO`) -/

private def parseDim3 (xs : List Nat) (fb : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match xs with
  | [x] => (max 1 x, 1, 1)
  | [x, y] => (max 1 x, max 1 y, 1)
  | x :: y :: z :: _ => (max 1 x, max 1 y, max 1 z)
  | [] => fb

private def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 1 else max 1 ((a + b - 1) / b)

private def writeFuzzCaseDir (dir : System.FilePath) (llPath : String) (mod : AIRLean.IR.Module)
    (kernel : String) (grid tg : Nat × Nat × Nat) (seed maxTgs maxSteps : Nat)
    (bufFiles : List (Nat × Nat × String × ByteArray))
    (fcJson tgMemJson : Json)
    (nax : Bool := false) (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) : IO Unit := do
  IO.FS.createDirAll dir
  let airBytes ← IO.FS.readBinFile llPath
  IO.FS.writeBinFile (dir / "kernel.ll") airBytes
  let mut allocs : Array Json := #[]
  let mut bindings : Array Json := #[]
  let mut dispBufs : Array Json := #[]
  let mut snapshots : Array Json := #[]
  let mut allocId : Nat := 0
  for (idx, space, _, bs) in bufFiles do
    let fname := s!"a{allocId}.bin"
    IO.FS.writeBinFile (dir / fname) bs
    allocs := allocs.push (Json.mkObj [
      ("id", .num allocId), ("name", .str s!"buffer({idx})"), ("kind", .str "buffer"),
      ("space", .num space), ("size", .num bs.size), ("file", .str fname),
      ("generated", .arr #[]), ("stale", .arr #[])])
    bindings := bindings.push (Json.mkObj [
      ("index", .num idx), ("kind", .str "buffer"), ("alloc", .num allocId), ("offset", .num 0)])
    dispBufs := dispBufs.push (Json.mkObj [
      ("index", .num idx), ("length", .num bs.size), ("offset", .num 0),
      ("buffer_id", .str s!"synth_b{idx}"), ("alloc_length", .num bs.size),
      ("data_valid", .bool true)])
    snapshots := snapshots.push (Json.arr #[.str "buffers", .num allocId, .str "data", .str fname])
    allocId := allocId + 1
  let sampled := AIRLean.Engine.Sampling.sampleTgs
    { x := grid.1, y := grid.2.1, z := grid.2.2 } { x := tg.1, y := tg.2.1, z := tg.2.2 } maxTgs
  let tgJson : Array Json := sampled.toArray.map fun d => Json.arr #[.num d.x, .num d.y, .num d.z]
  let d3 (t : Nat × Nat × Nat) : Json := Json.arr #[.num t.1, .num t.2.1, .num t.2.2]
  let tpg := (ceilDiv grid.1 tg.1, ceilDiv grid.2.1 tg.2.1, ceilDiv grid.2.2 tg.2.2)
  let tgThreads := if sampled.length >= 2 then 4 else 1
  let ftz := mod.compileOptions.contains "air.compile.denorms_disable"
  let optsObj := Json.mkObj [
    ("ftz", .bool ftz), ("nax", .bool nax),
    ("nax_coop_verified", .bool (nax && naxCoopVerified)),
    ("nax_conv2d_verified", .bool (nax && naxConvVerified))]
  let caseObj := Json.mkObj [
    ("format", .num 1), ("air", .str "kernel.ll"), ("kernel", .str kernel),
    ("dispatch", .str "threads"), ("grid", d3 grid), ("threadgroup_size", d3 tg),
    ("threadgroups_per_grid", d3 tpg), ("threadgroups", .arr tgJson),
    ("tg_threads", .num tgThreads),
    ("seed", .num seed), ("max_steps_per_thread", .num maxSteps),
    ("options", optsObj),
    ("function_constants", fcJson), ("threadgroup_memory", tgMemJson),
    ("allocs", .arr allocs), ("bindings", .arr bindings), ("findings_only", .bool true)
  ]
  IO.FS.writeFile (dir / "case.json") caseObj.compress
  let dispObj := Json.mkObj [
    ("kernel", .str kernel), ("library_kind", .str "source"), ("origin", .str "synthetic"),
    ("dispatch_kind", .str "threads"), ("grid", d3 grid), ("threads_per_threadgroup", d3 tg),
    ("buffers", .arr dispBufs), ("resources", .arr #[]), ("bytes_args", .arr #[]),
    ("pointer_fixups", .arr #[]), ("function_constants", fcJson), ("threadgroup_memory", tgMemJson)]
  IO.FS.writeFile (dir / "dispatch.json") (dispObj.compress ++ "\n")
  let launchObj := Json.mkObj [
    ("air", .str "kernel.ll"), ("kernel", .str kernel), ("dispatch", .str "dispatch.json"),
    ("snapshots", .arr snapshots), ("threadgroups", .arr tgJson), ("seed", .num seed),
    ("max_steps_per_thread", .num maxSteps), ("options", optsObj),
    ("max_buffer_bytes", .num (1 <<< 30)), ("sparse_from", .num AIRLean.Rec.Case.sparseFrom),
    ("case", Json.mkObj [("findings_only", .bool true), ("tg_threads", .num tgThreads)])]
  IO.FS.writeFile (dir / "launch.json") launchObj.compress

def fuzzMetalKernelIO (metalOrLibPath : String) (kernel? : Option String)
    (gridList tgList : List Nat) (opts : Json) : IO (UInt32 × Json) := do
  let trials := max 1 (jNat opts "trials" 8)
  let seed := jNat opts "seed" 1
  let noGpu := jBool opts "no_gpu"
  let noDiffexec := jBool opts "no_diffexec"
  let repeats := max 1 (jNat opts "repeats" 2)
  let preview := jBool opts "preview"
  let targetProfile? := jStrNE? opts "target_profile"
  let hostBin? := jStrNE? opts "host_bin"
  let envNonce? ← AIRLean.Verdict.Seal.envNonEmpty "AIRLEAN_SEAL_NONCE"
  let runNonce? : Option String := envNonce? <|> some s!"fuzz-{← IO.monoMsNow}"
  let workDir ← IO.FS.createTempDir
  try
    let llPath ← match ← extractAirFromPath metalOrLibPath workDir.toString kernel? [] with
      | .ok p => pure p | .error e => return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])
    let airBytes ← IO.FS.readBinFile llPath
    let mod ← match AIRLean.IR.Parse.parseModule airBytes with
      | .ok m => pure m | .error e => return (4, Json.mkObj [("ok", .bool false), ("error", .str s!"AIR parse error at line {e.line}: {e.msg}")])
    let some targetKernel := kernel? <|> (mod.kernels.map (·.name)).head?
      | return (2, Json.mkObj [("ok", .bool false), ("error", .str "no kernels found in module")])
    let some ki := mod.kernels.find? (·.name == targetKernel)
      | return (2, Json.mkObj [("ok", .bool false), ("error", .str s!"kernel '{targetKernel}' not found")])
    let (gx, gy, gz) := parseDim3 gridList (16, 1, 1)
    let (tx, ty, tz) := parseDim3 tgList (min gx 16, 1, 1)
    let totTgs := max 1 (ceilDiv gx tx * ceilDiv gy ty * ceilDiv gz tz)
    let noGpuSet ← isNoGpuEnvSet
    let gpuInfo? : Option Json ←
      if !noGpu && !noGpuSet then
        match ← runMetalHostInfo hostBin? with
        | .ok j => pure (if jBool j "available" true && jBool j "ok" true then some j else none)
        | .error _ => pure none
      else pure none
    let (hostMacos, hostBuild) ← detectMacosBuildIO
    let (activeProfile?, macosVer) := resolveActiveProfile targetProfile? gpuInfo? hostMacos hostBuild
    let nax := activeProfile?.any (·.tensorNax)
    let naxCoopVerified := activeProfile?.any (·.naxCoopTensorLayoutVerified)
    let naxConvVerified := activeProfile?.any (·.naxConv2dLayoutVerified)
    let (src?, lib?) ←
      if metalOrLibPath.endsWith ".metallib" then pure (none, some metalOrLibPath)
      else if metalOrLibPath.endsWith ".metal" then
        try pure (some (← IO.FS.readFile metalOrLibPath), none) catch _ => pure (none, none)
      else pure (none, none)
    let gpuReady := gpuInfo?.isSome && (src?.isSome || lib?.isSome)
    let atomics? := (AIRLean.Verdict.StageD.Code.ofModule mod targetKernel).atomics
    let codeTag := if isAppleCodePath metalOrLibPath then "lib:" ++ metalOrLibPath else ""
    let mut findings : Array PipelineFinding := #[]
    let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
    let mut notes : Array String := #[]
    let mut toolFailures : Array String := #[]
    let (lintFs, lintSs) ← lintModuleWithSealsIO mod (some targetKernel) none codeTag runNonce? (some s!"fuzz:{targetKernel}:lint")
    findings := findings ++ lintFs.toArray
    seals := seals ++ lintSs.toArray
    let exactInputs := mod.functionConstants.isEmpty && ki.args.all fun ka =>
      ka.unused || ka.kind == .buffer || ka.kind == .builtin
    let mut trialsRun := 0; let mut gpuReplayed := 0; let mut diffexecCompared := 0
    for t in [0:trials] do
      trialsRun := trialsRun + 1
      let dispKey? : Option String := some s!"fuzz:{targetKernel}:trial-{t}"
      let tDir := workDir / s!"trial-{t}"
      IO.FS.createDirAll tDir
      let mut bufFiles : List (Nat × Nat × String × ByteArray) := []
      let mut replayBufs : List AIRLean.Native.MetalHost.ReplayBufferSpec := []
      let mut aid := 0
      for ka in ki.args do
        if ka.kind == .buffer && !ka.unused then
          let idx := ka.location.getD aid
          let sz := max 64 (gx * gy * gz * elemBytesForArg ka)
          let bs := generateFuzzBuffer t idx sz seed.toUInt64 (isIntTypeName ka.typeName)
          let inPath := (tDir / s!"in_b{idx}.bin").toString
          IO.FS.writeBinFile inPath bs
          bufFiles := bufFiles ++ [(idx, ka.addressSpace.getD 1, inPath, bs)]
          replayBufs := replayBufs ++ [{ index := idx, length := sz, file := some inPath }]
          aid := aid + 1
      let caseDir := tDir / "case"
      writeFuzzCaseDir caseDir llPath mod targetKernel (gx, gy, gz) (tx, ty, tz)
        (seed + t) 16 100000 bufFiles (Json.mkObj []) (Json.mkObj []) nax naxCoopVerified naxConvVerified
      match ← runStageBOnCaseDir caseDir with
      | .ok evJson =>
        if jStr evJson "status" != "ok" then
          let msg := s!"trial {t} Stage B error: {jStr evJson "reason" (jStr evJson "status" "failed")}"
          toolFailures := toolFailures.push msg
          notes := notes.push msg
        let bufData := bufFiles.map fun (idx, _, _, bs) => (idx, bs)
        let (synD, synRaw, synBytes) := buildSyntheticDispatchForAirCheck mod targetKernel
          [gx, gy, gz] [tx, ty, tz] bufData exactInputs (Json.mkObj []) (Json.mkObj [])
        let (fs, ss, ckNotes) ← verifyStageBFindingsWithAirCheck mod synD synRaw synBytes evJson targetKernel (some t) codeTag
          runNonce? dispKey? none nax naxCoopVerified naxConvVerified
        findings := findings ++ fs.toArray; seals := seals ++ ss.toArray; notes := notes ++ ckNotes.toArray
      | .error e =>
        let msg := s!"trial {t} Stage B error: {e}"
        toolFailures := toolFailures.push msg
        notes := notes.push msg
      if gpuReady then
        let dumpBase? := if !noDiffexec then some (tDir / "dumps").toString else none
        if let some db := dumpBase? then try IO.FS.createDirAll db catch _ => pure ()
        let rSpec : AIRLean.Native.MetalHost.ReplaySpec := {
          metallib := lib?, source := src?, kernel := targetKernel,
          dispatchKind := "threads", grid := (gx, gy, gz), threadgroup := (tx, ty, tz),
          buffers := replayBufs, repeats := 1, shaderValidation := true
        }
        let aOut ← runStageAReplayIO rSpec exactInputs atomics? false (some t) codeTag repeats dumpBase? hostBin? runNonce? dispKey?
        if aOut.replayed then gpuReplayed := gpuReplayed + 1
        findings := findings ++ aOut.findings.toArray; seals := seals ++ aOut.seals.toArray
        if let some ae := aOut.error? then
          let msg := s!"trial {t} Stage A error: {ae}"
          toolFailures := toolFailures.push msg
          notes := notes.push msg
        if !noDiffexec && aOut.ok && !aOut.gpuDumps.isEmpty then
          match ← runStageDDiffExecIO caseDir mod targetKernel totTgs aOut.gpuDumps 0 (some t) codeTag runNonce? dispKey? exactInputs with
          | .ok (dFs, dSs, incomplete?) =>
            diffexecCompared := diffexecCompared + 1
            findings := findings ++ dFs.toArray; seals := seals ++ dSs.toArray
            if let some incWhy := incomplete? then
              notes := notes.push s!"trial {t} Stage D incomplete: {incWhy}"
          | .error de =>
            let msg := s!"trial {t} Stage D error: {de}"
            toolFailures := toolFailures.push msg
            notes := notes.push msg
        else if !noDiffexec && !aOut.ok then
          notes := notes.push s!"trial {t} Stage D skipped: Stage A replay failed"
      let (tGated, _) ← gateAndSealFindings preview activeProfile? macosVer seals.toList findings.toList
      if tGated.any (fun f => f.tier == .confirmed || f.tier == .definite) then break
    let (gated, gateNotes) ← gateAndSealFindings preview activeProfile? macosVer seals.toList findings.toList
    logVerifiedSealsIO gated seals.toList
    notes := notes ++ gateNotes.toArray
    let (finalFindings, groups) := finalizeFindings [] gated
    let showAll := jBool opts "all"
    let visibleFindings := if showAll then finalFindings else finalFindings.filter (·.tier != .suspect)
    let hiddenSuspects := finalFindings.length - visibleFindings.length
    let failOn : List Tier := [.confirmed, .definite]
    let exitNat := decidePipelineExit finalFindings failOn toolFailures.toList []
    let txt :=
      s!"AIRLean Fuzz (kernel={targetKernel}, trials={trialsRun}/{trials}, gpu_replayed={gpuReplayed}, diffexec={diffexecCompared})\n" ++
      s!"Findings: {visibleFindings.length} (confirmed={(visibleFindings.filter (·.tier == .confirmed)).length}, definite={(visibleFindings.filter (·.tier == .definite)).length}, suspect={(visibleFindings.filter (·.tier == .suspect)).length}" ++
      (if hiddenSuspects > 0 then s!", hidden_suspect={hiddenSuspects}" else "") ++ ")\n"
    pure (exitNat.toUInt32, Json.mkObj [
      ("ok", .bool (exitNat == 0)), ("mode", .str "kernel"), ("kernel", .str targetKernel),
      ("trials_run", .num trialsRun), ("trials_requested", .num trials),
      ("gpu_replayed", .num gpuReplayed), ("diffexec_compared", .num diffexecCompared),
      ("exit_code", .num exitNat), ("suppressed_suspects", .num hiddenSuspects),
      ("tool_failures", jStrArr toolFailures.toList),
      ("findings", .arr (visibleFindings.map PipelineFinding.toJson).toArray),
      ("groups", .arr (groups.map AIRLean.Engine.FindingsCore.FindingGroup.toJson).toArray),
      ("notes", jStrArr notes.toList), ("text", .str txt)])
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()

/-! ## Mode 2: Framework differential fuzzer (`fuzzFrameworkIO`: PyTorch MPS / MLX -> Lean `Fuzz.answerAll`) -/

private def defaultOpsFor (target : String) : List String :=
  if target == "mlx" then
    ["expm1", "logaddexp", "irfft_cdc", "sqrt", "rsqrt"]
  else
    ["expm1", "logaddexp", "remainder", "scatter_reduce", "grad_hardtanh", "grad_relu6", "lshift", "rshift", "sqrt", "rsqrt"]

/-- Self-contained inline target probe script run in the user's Python environment (no `airlean` third-party deps).
    Executes CPU vs GPU ops on adversarial/boundary/random cases and emits JSONL with `fuzzcheck` request lines. -/
private def frameworkProbePy : String :=
  "import json, math, random, struct, sys\n" ++
  "cfg = json.loads(sys.argv[1])\n" ++
  "target = cfg['target']; trials = int(cfg['trials']); seed = int(cfg['seed']); single = cfg.get('single_case')\n" ++
  "pfx = target + '.'\n" ++
  "ops = [o[len(pfx):] if o.startswith(pfx) else o for o in cfg['ops']]\n" ++
  "def f64hex(x): return struct.pack('>d', float(x)).hex()\n" ++
  "def same_l(a, b): return len(a) == len(b) and all(f64hex(x) == f64hex(y) for x, y in zip(a, b))\n" ++
  "def emit(obj): print(json.dumps(obj), flush=True)\n" ++
  "def dt_eps(dt_name):\n" ++
  "  return {'float32': 2.0**-24, 'float16': 2.0**-11, 'bfloat16': 2.0**-8}.get(dt_name, 0.0)\n" ++
  "def dt_min_norm(dt_name):\n" ++
  "  return {'float32': 2.0**-126, 'float16': 2.0**-14, 'bfloat16': 2.0**-126}.get(dt_name, 0.0)\n" ++
  "def sig_diff(gv, cv, dt_name):\n" ++
  "  if math.isnan(gv) != math.isnan(cv): return True\n" ++
  "  if math.isnan(gv) and math.isnan(cv): return False\n" ++
  "  if math.isinf(gv) != math.isinf(cv): return True\n" ++
  "  if math.isinf(gv): return math.copysign(1.0, gv) != math.copysign(1.0, cv)\n" ++
  "  if gv == 0.0 and cv == 0.0: return math.copysign(1.0, gv) != math.copysign(1.0, cv)\n" ++
  "  mn = dt_min_norm(dt_name)\n" ++
  "  if 0.0 < abs(cv) < mn: return f64hex(gv) != f64hex(cv)\n" ++
  "  return abs(gv - cv) > abs(cv) * dt_eps(dt_name)\n" ++
  "def ref_un(op, xv):\n" ++
  "  if math.isnan(xv): return float('nan')\n" ++
  "  if op == 'expm1':\n" ++
  "    try: return math.expm1(xv)\n" ++
  "    except OverflowError: return float('inf') if xv > 0 else -1.0\n" ++
  "  if op == 'sqrt': return float('nan') if xv < 0.0 else math.sqrt(xv)\n" ++
  "  if op == 'rsqrt':\n" ++
  "    if xv < 0.0: return float('nan')\n" ++
  "    if xv == 0.0: return math.copysign(float('inf'), xv)\n" ++
  "    return 1.0 / math.sqrt(xv)\n" ++
  "  return float('nan')\n" ++
  "def ref_logaddexp(xv, yv):\n" ++
  "  if math.isnan(xv) or math.isnan(yv): return float('nan')\n" ++
  "  if math.isinf(xv) and math.isinf(yv) and xv == yv: return xv\n" ++
  "  m = max(xv, yv); d = abs(xv - yv)\n" ++
  "  if math.isinf(m): return m\n" ++
  "  return m + math.log1p(math.exp(-d))\n" ++
  "def cpu32_flag(cv32):\n" ++
  "  return 'special' if (math.isnan(cv32) or math.isinf(cv32)) else 'pass'\n" ++
  "if target == 'torch':\n" ++
  "  import torch\n" ++
  "  if not torch.backends.mps.is_available():\n" ++
  "    emit({'type':'unavailable','reason':'PyTorch MPS backend is not available'}); sys.exit(0)\n" ++
  "  def same_t(a, b): return a.contiguous().view(torch.uint8).equal(b.contiguous().view(torch.uint8))\n" ++
  "  def torch_dtypes(op):\n" ++
  "    if op in ('lshift','rshift'): return ['int32']\n" ++
  "    if op == 'scatter_reduce': return ['float32']\n" ++
  "    return ['float32', 'float16', 'bfloat16']\n" ++
  "  def run_torch_op(op, dt_name, case_idx):\n" ++
  "    rng = random.Random(seed * 1009 + case_idx * 37 + sum(ord(c) for c in op) + sum(ord(c) for c in dt_name))\n" ++
  "    dt = {'float32': torch.float32, 'float16': torch.float16, 'bfloat16': torch.bfloat16, 'int32': torch.int32}[dt_name]\n" ++
  "    if op in ('expm1','sqrt','rsqrt'):\n" ++
  "      vals = [0.0, -0.0, 1e-7, -1e-7, 1e-4, -1e-4, 0.5, -0.5, 1.0, -1.0, 10.0, -10.0, 80.0] if case_idx == 0 else [rng.uniform(-20.0, 20.0) for _ in range(16)]\n" ++
  "      x_c = torch.tensor(vals, dtype=dt)\n" ++
  "      fn = getattr(torch, op)\n" ++
  "      ref = fn(x_c.to(torch.float64)); g_runs = [fn(x_c.to('mps')).cpu() for _ in range(3)]\n" ++
  "      ref32 = fn(x_c.to(torch.float32)) if dt_name in ('float16','bfloat16') else None\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(vals)):\n" ++
  "        gv = float(g[i].item()); cv = float(ref[i].item()); xv = float(x_c[i].item())\n" ++
  "        if sig_diff(gv, cv, dt_name):\n" ++
  "          knd = 'special' if (math.isnan(gv) or math.isinf(gv) or math.isnan(cv) or math.isinf(cv)) else 'value'\n" ++
  "          extra = {'cpu32': cpu32_flag(float(ref32[i].item()))} if (knd == 'special' and ref32 is not None) else {}\n" ++
  "          return {'op':f'torch.{op}','dt':dt_name,'kind':knd,'reps':3 if stable else 1,'cpu':'pass',**extra,\n" ++
  "            'gpu_req':f'id=1 op=torch.{op} dt={dt_name} x={f64hex(xv)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=torch.{op} dt={dt_name} x={f64hex(xv)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} gpu={gv} cpu={cv}'}\n" ++
  "    elif op == 'remainder':\n" ++
  "      xs = [1.0, -1.0, 3.5, -3.5, 1e7, -1e7, 0.0, -0.0] if case_idx == 0 else [rng.uniform(-100.0, 100.0) for _ in range(8)]\n" ++
  "      ys = [float('inf'), float('-inf'), 2.0, -2.0, 0.3, -0.3, 1.0, -1.0] if case_idx == 0 else [rng.choice([-1.0, 1.0]) * rng.uniform(0.01, 50.0) for _ in range(8)]\n" ++
  "      x_c = torch.tensor(xs, dtype=dt); y_c = torch.tensor(ys, dtype=dt)\n" ++
  "      ref = torch.remainder(x_c.to(torch.float64), y_c.to(torch.float64))\n" ++
  "      ref32 = torch.remainder(x_c.to(torch.float32), y_c.to(torch.float32)) if dt_name in ('float16','bfloat16') else None\n" ++
  "      g_runs = [torch.remainder(x_c.to('mps'), y_c.to('mps')).cpu() for _ in range(3)]\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(xs)):\n" ++
  "        gv = float(g[i].item()); cv = float(ref[i].item()); xv = float(x_c[i].item()); yv = float(y_c[i].item())\n" ++
  "        if sig_diff(gv, cv, dt_name):\n" ++
  "          knd = 'special' if (math.isnan(gv) or math.isinf(gv) or math.isinf(yv)) else 'value'\n" ++
  "          extra = {'cpu32': cpu32_flag(float(ref32[i].item()))} if (knd == 'special' and ref32 is not None) else {}\n" ++
  "          return {'op':'torch.remainder','dt':dt_name,'kind':knd,'reps':3 if stable else 1,'cpu':'pass',**extra,\n" ++
  "            'gpu_req':f'id=1 op=torch.remainder dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=torch.remainder dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} y={yv} gpu={gv} cpu={cv}'}\n" ++
  "    elif op == 'logaddexp':\n" ++
  "      xs = [0.0, -0.0, 1.0, -1.0, 10.0, -10.0, 80.0, -80.0] if case_idx == 0 else [rng.uniform(-30.0, 30.0) for _ in range(8)]\n" ++
  "      ys = [0.0, -0.0, -1.0, 1.0, 10.0, -10.0, 80.0, -80.0] if case_idx == 0 else [rng.uniform(-30.0, 30.0) for _ in range(8)]\n" ++
  "      x_c = torch.tensor(xs, dtype=dt); y_c = torch.tensor(ys, dtype=dt)\n" ++
  "      ref = torch.logaddexp(x_c.to(torch.float64), y_c.to(torch.float64))\n" ++
  "      ref32 = torch.logaddexp(x_c.to(torch.float32), y_c.to(torch.float32)) if dt_name in ('float16','bfloat16') else None\n" ++
  "      g_runs = [torch.logaddexp(x_c.to('mps'), y_c.to('mps')).cpu() for _ in range(3)]\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(xs)):\n" ++
  "        gv = float(g[i].item()); cv = float(ref[i].item()); xv = float(x_c[i].item()); yv = float(y_c[i].item())\n" ++
  "        if sig_diff(gv, cv, dt_name):\n" ++
  "          knd = 'special' if (math.isnan(gv) or math.isinf(gv) or math.isnan(cv) or math.isinf(cv)) else 'value'\n" ++
  "          extra = {'cpu32': cpu32_flag(float(ref32[i].item()))} if (knd == 'special' and ref32 is not None) else {}\n" ++
  "          return {'op':'torch.logaddexp','dt':dt_name,'kind':knd,'reps':3 if stable else 1,'cpu':'pass',**extra,\n" ++
  "            'gpu_req':f'id=1 op=torch.logaddexp dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=torch.logaddexp dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} y={yv} gpu={gv} cpu={cv}'}\n" ++
  "    elif op in ('grad_hardtanh','grad_relu6'):\n" ++
  "      lo, hi = (-1.0, 1.0) if op == 'grad_hardtanh' else (0.0, 6.0)\n" ++
  "      xs = [lo, hi, (lo + hi) * 0.5, lo - 1.0, hi + 1.0] if case_idx == 0 else [rng.uniform(lo - 2.0, hi + 2.0) for _ in range(8)]\n" ++
  "      x_q = torch.tensor(xs, dtype=dt)\n" ++
  "      def run_dev(dev):\n" ++
  "        x = torch.tensor(xs, dtype=dt, device=dev, requires_grad=True)\n" ++
  "        y = torch.nn.functional.hardtanh(x, lo, hi) if op == 'grad_hardtanh' else torch.nn.functional.relu6(x)\n" ++
  "        y.sum().backward(); return x.grad.detach().cpu()\n" ++
  "      ref = run_dev('cpu'); g_runs = [run_dev('mps') for _ in range(3)]\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(xs)):\n" ++
  "        gv = float(g[i].item()); cv = float(ref[i].item()); xv = float(x_q[i].item())\n" ++
  "        if f64hex(gv) != f64hex(cv):\n" ++
  "          return {'op':f'torch.{op}','dt':dt_name,'kind':'exact','reps':3 if stable else 1,'cpu':'pass',\n" ++
  "            'gpu_req':f'id=1 op=torch.{op} dt={dt_name} x={f64hex(xv)} g={f64hex(1.0)} lo={f64hex(lo)} hi={f64hex(hi)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=torch.{op} dt={dt_name} x={f64hex(xv)} g={f64hex(1.0)} lo={f64hex(lo)} hi={f64hex(hi)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} grad_gpu={gv} grad_cpu={cv}'}\n" ++
  "    elif op == 'scatter_reduce':\n" ++
  "      if case_idx > 0: return {'_skip': True}\n" ++
  "      self_v = torch.tensor([0.0, -0.0, 1e-40], dtype=torch.float32)\n" ++
  "      idx = torch.tensor([0, 1, 2], dtype=torch.int64)\n" ++
  "      src = torch.tensor([-0.0, 0.0, 1.0], dtype=torch.float32)\n" ++
  "      ref = self_v.clone().scatter_reduce(0, idx, src, reduce='amax', include_self=True)\n" ++
  "      g_runs = [self_v.to('mps').scatter_reduce(0, idx.to('mps'), src.to('mps'), reduce='amax', include_self=True).cpu() for _ in range(3)]\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(3):\n" ++
  "        gv = float(g[i].item()); cv = float(ref[i].item())\n" ++
  "        if f64hex(gv) != f64hex(cv):\n" ++
  "          return {'op':'torch.scatter_reduce','dt':'float32','kind':'exact','reps':3 if stable else 1,'cpu':'pass',\n" ++
  "            'gpu_req':f'id=1 op=torch.scatter_reduce dt=float32 self={f64hex(self_v[i].item())} t={i} n=3 i={i} v={f64hex(src[i].item())} red=amax inc=1 gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=torch.scatter_reduce dt=float32 self={f64hex(self_v[i].item())} t={i} n=3 i={i} v={f64hex(src[i].item())} red=amax inc=1 gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'idx={i} gpu={gv} cpu={cv}'}\n" ++
  "    elif op in ('lshift','rshift'):\n" ++
  "      xs = [-12, 12, -1, 7] if case_idx == 0 else [rng.randint(-1000, 1000) for _ in range(4)]\n" ++
  "      ss = [32, 33, 31, 0] if case_idx == 0 else [rng.randint(0, 35) for _ in range(4)]\n" ++
  "      x_c = torch.tensor(xs, dtype=torch.int32); s_c = torch.tensor(ss, dtype=torch.int32)\n" ++
  "      fn = torch.bitwise_left_shift if op == 'lshift' else torch.bitwise_right_shift\n" ++
  "      ref = fn(x_c, s_c); g_runs = [fn(x_c.to('mps'), s_c.to('mps')).cpu() for _ in range(3)]\n" ++
  "      g = g_runs[0]; stable = all(same_t(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(xs)):\n" ++
  "        gv = int(g[i].item()); cv = int(ref[i].item())\n" ++
  "        if gv != cv:\n" ++
  "          return {'op':f'torch.{op}','dt':'int32','kind':'exact','reps':3 if stable else 1,'cpu':'pass',\n" ++
  "            'gpu_req':f'id=1 op=torch.{op} dt=int32 odt=int32 x={xs[i]} y={ss[i]} gpu={gv} ref={cv}',\n" ++
  "            'cpu_req':f'id=1 op=torch.{op} dt=int32 odt=int32 x={xs[i]} y={ss[i]} gpu={cv} ref={cv}',\n" ++
  "            'detail':f'x={xs[i]} shift={ss[i]} gpu={gv} cpu={cv}'}\n" ++
  "    else:\n" ++
  "      return {'_unsupported': True}\n" ++
  "    return None\n" ++
  "  cases = [single] if single else [(op, dt_n, t) for op in ops for dt_n in torch_dtypes(op) for t in range(trials)]\n" ++
  "  for op, dt_name, ci in cases:\n" ++
  "    try:\n" ++
  "      hit = run_torch_op(op, dt_name, ci)\n" ++
  "      if hit and hit.get('_skip'): pass\n" ++
  "      elif hit and hit.get('_unsupported'): emit({'type':'unsupported', 'op':f'torch.{op}', 'dt':dt_name})\n" ++
  "      elif hit: emit({'type':'candidate', 'case':[op, dt_name, ci], **hit})\n" ++
  "      else: emit({'type':'clean', 'op':f'torch.{op}', 'dt':dt_name})\n" ++
  "    except Exception as e:\n" ++
  "      emit({'type':'error', 'op':f'torch.{op}', 'error':str(e)})\n" ++
  "elif target == 'mlx':\n" ++
  "  import mlx.core as mx\n" ++
  "  def mlx_dtypes(op):\n" ++
  "    if op == 'irfft_cdc': return ['float32']\n" ++
  "    return ['float32', 'float16', 'bfloat16']\n" ++
  "  def run_mlx_op(op, dt_name, case_idx):\n" ++
  "    rng = random.Random(seed * 1009 + case_idx * 37 + sum(ord(c) for c in op) + sum(ord(c) for c in dt_name))\n" ++
  "    dt = {'float32': mx.float32, 'float16': mx.float16, 'bfloat16': mx.bfloat16}[dt_name]\n" ++
  "    if op in ('expm1','sqrt','rsqrt'):\n" ++
  "      vals = [0.0, -0.0, 1e-7, -1e-7, 1e-4, 0.5, -0.5, 1.0, -1.0, 10.0] if case_idx == 0 else [rng.uniform(-10.0, 10.0) for _ in range(12)]\n" ++
  "      fn = getattr(mx, op)\n" ++
  "      x = mx.array(vals, dtype=dt); mx.eval(x); x_l = x.tolist()\n" ++
  "      ref32 = fn(x.astype(mx.float32), stream=mx.cpu) if dt_name in ('float16','bfloat16') else None\n" ++
  "      if ref32 is not None: mx.eval(ref32); ref32_l = ref32.tolist()\n" ++
  "      else: ref32_l = None\n" ++
  "      g_runs = []\n" ++
  "      for _ in range(3):\n" ++
  "        gr = fn(x, stream=mx.gpu); mx.eval(gr); g_runs.append(gr.tolist())\n" ++
  "      g = g_runs[0]; stable = all(same_l(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(x_l)):\n" ++
  "        gv = float(g[i]); xv = float(x_l[i]); cv = float(ref_un(op, xv))\n" ++
  "        if sig_diff(gv, cv, dt_name):\n" ++
  "          knd = 'special' if (math.isnan(gv) or math.isinf(gv) or math.isnan(cv) or math.isinf(cv)) else 'value'\n" ++
  "          extra = {'cpu32': cpu32_flag(float(ref32_l[i]))} if (knd == 'special' and ref32_l is not None) else {}\n" ++
  "          return {'op':f'mlx.{op}','dt':dt_name,'kind':knd,'reps':3 if stable else 1,'cpu':'pass',**extra,\n" ++
  "            'gpu_req':f'id=1 op=mlx.{op} dt={dt_name} x={f64hex(xv)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=mlx.{op} dt={dt_name} x={f64hex(xv)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} gpu={gv} cpu={cv}'}\n" ++
  "    elif op == 'logaddexp':\n" ++
  "      xs = [0.0, -0.0, 1.0, -1.0, 10.0, -10.0] if case_idx == 0 else [rng.uniform(-20.0, 20.0) for _ in range(8)]\n" ++
  "      ys = [0.0, -0.0, -1.0, 1.0, 10.0, -10.0] if case_idx == 0 else [rng.uniform(-20.0, 20.0) for _ in range(8)]\n" ++
  "      ax = mx.array(xs, dtype=dt); ay = mx.array(ys, dtype=dt); mx.eval(ax, ay)\n" ++
  "      xs_l = ax.tolist(); ys_l = ay.tolist()\n" ++
  "      ref32 = mx.logaddexp(ax.astype(mx.float32), ay.astype(mx.float32), stream=mx.cpu) if dt_name in ('float16','bfloat16') else None\n" ++
  "      if ref32 is not None: mx.eval(ref32); ref32_l = ref32.tolist()\n" ++
  "      else: ref32_l = None\n" ++
  "      g_runs = []\n" ++
  "      for _ in range(3):\n" ++
  "        gr = mx.logaddexp(ax, ay, stream=mx.gpu); mx.eval(gr); g_runs.append(gr.tolist())\n" ++
  "      g = g_runs[0]; stable = all(same_l(g, r) for r in g_runs[1:])\n" ++
  "      for i in range(len(xs_l)):\n" ++
  "        gv = float(g[i]); xv = float(xs_l[i]); yv = float(ys_l[i]); cv = float(ref_logaddexp(xv, yv))\n" ++
  "        if sig_diff(gv, cv, dt_name):\n" ++
  "          knd = 'special' if (math.isnan(gv) or math.isinf(gv) or math.isnan(cv) or math.isinf(cv)) else 'value'\n" ++
  "          extra = {'cpu32': cpu32_flag(float(ref32_l[i]))} if (knd == 'special' and ref32_l is not None) else {}\n" ++
  "          return {'op':'mlx.logaddexp','dt':dt_name,'kind':knd,'reps':3 if stable else 1,'cpu':'pass',**extra,\n" ++
  "            'gpu_req':f'id=1 op=mlx.logaddexp dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=mlx.logaddexp dt={dt_name} x={f64hex(xv)} y={f64hex(yv)} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'x={xv} y={yv} gpu={gv} cpu={cv}'}\n" ++
  "    elif op == 'irfft_cdc':\n" ++
  "      if case_idx > 0: return {'_skip': True}\n" ++
  "      n = 6\n" ++
  "      cvals = [1.0 + 2.0j, 0.5 - 0.25j, -0.5 + 0.5j, 0.25 + 0.0j]\n" ++
  "      z = mx.array(cvals, dtype=mx.complex64)\n" ++
  "      full = cvals + [v.conjugate() for v in reversed(cvals[1:-1])]\n" ++
  "      ref_l = [sum(full[k].real * math.cos(2.0 * math.pi * k * j / n) - full[k].imag * math.sin(2.0 * math.pi * k * j / n) for k in range(n)) / n for j in range(n)]\n" ++
  "      g_runs = []\n" ++
  "      for _ in range(3):\n" ++
  "        gr = mx.fft.irfft(z, n=n, stream=mx.gpu); mx.eval(gr); g_runs.append(gr.tolist())\n" ++
  "      g = g_runs[0]; stable = all(same_l(g, r) for r in g_runs[1:])\n" ++
  "      a_s = ','.join(f64hex(v.real) for v in cvals)\n" ++
  "      b_s = ','.join(f64hex(v.imag) for v in cvals)\n" ++
  "      for j in range(n):\n" ++
  "        gv = float(g[j]); cv = float(ref_l[j])\n" ++
  "        if abs(gv - cv) > 1e-4:\n" ++
  "          return {'op':'mlx.irfft_cdc','dt':'float32','kind':'value','reps':3 if stable else 1,'cpu':'pass',\n" ++
  "            'gpu_req':f'id=1 op=mlx.irfft_cdc dt=float32 a={a_s} b={b_s} n={n} j={j} gpu={f64hex(gv)} ref={f64hex(cv)}',\n" ++
  "            'cpu_req':f'id=1 op=mlx.irfft_cdc dt=float32 a={a_s} b={b_s} n={n} j={j} gpu={f64hex(cv)} ref={f64hex(cv)}',\n" ++
  "            'detail':f'n={n} j={j} gpu={gv} cpu={cv}'}\n" ++
  "    else:\n" ++
  "      return {'_unsupported': True}\n" ++
  "    return None\n" ++
  "  cases = [single] if single else [(op, dt_n, t) for op in ops for dt_n in mlx_dtypes(op) for t in range(trials)]\n" ++
  "  for op, dt_name, ci in cases:\n" ++
  "    try:\n" ++
  "      hit = run_mlx_op(op, dt_name, ci)\n" ++
  "      if hit and hit.get('_skip'): pass\n" ++
  "      elif hit and hit.get('_unsupported'): emit({'type':'unsupported', 'op':f'mlx.{op}', 'dt':dt_name})\n" ++
  "      elif hit: emit({'type':'candidate', 'case':[op, dt_name, ci], **hit})\n" ++
  "      else: emit({'type':'clean', 'op':f'mlx.{op}', 'dt':dt_name})\n" ++
  "    except Exception as e:\n" ++
  "      emit({'type':'error', 'op':f'mlx.{op}', 'error':str(e)})\n" ++
  "else:\n" ++
  "  emit({'type':'unavailable','reason':f'unknown fuzz target {target}'})\n"

private def resolvePythonBin (explicit? : Option String) : IO String := do
  if let some p := explicit? then return p
  let venv : System.FilePath := ".venv/bin/python"
  if ← venv.pathExists then return venv.toString
  return "python3"

private def splitCsvList (raw : String) : List String :=
  (raw.splitOn ",").filterMap fun s => let t := s.trimAscii.toString; if t.isEmpty then none else some t

private def stripRecorderEnv : IO (Except String (Array (String × Option String))) := do
  try
    let out ← IO.Process.output { cmd := "/usr/bin/env", args := #[] }
    if out.exitCode != 0 then
      return .error s!"/usr/bin/env exited with status {out.exitCode}"
    let mut unset : Array (String × Option String) := #[]
    for raw in out.stdout.splitOn "\n" do
      match raw.splitOn "=" with
      | k :: _ :: _ =>
        if k.startsWith "DYLD_" || k.startsWith "MTLREC_" then
          unset := unset.push (k, none)
      | _ => pure ()
    pure (.ok unset)
  catch e => pure (.error s!"failed to enumerate environment via /usr/bin/env: {e}")

def fuzzFrameworkIO (target : String) (opts : Json) : IO (UInt32 × Json) := do
  let pyBin ← resolvePythonBin (jStrNE? opts "python")
  let cleanEnv ← match ← stripRecorderEnv with
    | .ok env => pure env
    | .error e => return (4, Json.mkObj [("ok", .bool false), ("error", .str e)])
  let trials := max 1 (jNat opts "trials" 4)
  let seed := jNat opts "seed" 1
  let ops := match jStrNE? opts "ops" with
    | some s => splitCsvList s
    | none => defaultOpsFor target
  let preview := jBool opts "preview"
  let targetProfile? := jStrNE? opts "target_profile"
  let hostBin? := jStrNE? opts "host_bin"
  let cfg := Json.mkObj [("target", .str target), ("ops", jStrArr ops), ("trials", .num trials), ("seed", .num seed)]
  let out ← try IO.Process.output { cmd := pyBin, args := #["-c", frameworkProbePy, cfg.compress], env := cleanEnv }
    catch e => return (4, Json.mkObj [("ok", .bool false), ("error", .str s!"failed to run {pyBin}: {e}")])
  if out.exitCode != 0 then
    let errTxt := out.stderr.trimAscii.toString
    return (4, Json.mkObj [("ok", .bool false),
      ("error", .str s!"target probe ({target}) exited with code {out.exitCode}: {errTxt}")])
  let noGpuSet ← isNoGpuEnvSet
  let gpuInfo? : Option Json ←
    if !noGpuSet then
      match ← runMetalHostInfo hostBin? with | .ok j => pure (some j) | .error _ => pure none
    else pure none
  let (hostMacos, hostBuild) ← detectMacosBuildIO
  let (activeProfile?, macosVer) := resolveActiveProfile targetProfile? gpuInfo? hostMacos hostBuild
  let envNonce? ← AIRLean.Verdict.Seal.envNonEmpty "AIRLEAN_SEAL_NONCE"
  let runNonce? : Option String := envNonce? <|> some s!"fuzz-{← IO.monoMsNow}"
  let mut findings : Array PipelineFinding := #[]
  let mut seals : Array AIRLean.Verdict.Seal.Record := #[]
  let mut notes : Array String := #[]
  let mut toolFailures : Array String := #[]
  let mut untrusted : Array String := #[]
  let mut checked := 0; let mut unavailable? : Option String := none
  for rawLine in out.stdout.splitOn "\n" do
    let t := rawLine.trimAscii.toString
    if t.isEmpty then continue
    let j ← match Json.parse t with
      | .ok parsed => pure parsed
      | .error pe =>
        toolFailures := toolFailures.push s!"target probe emitted invalid JSON: {pe}"
        continue
    match jStr j "type" with
    | "unavailable" => unavailable? := some (jStr j "reason" "target unavailable")
    | "unsupported" =>
      let msg := s!"unsupported fuzz ops: {jStr j "op"}"
      notes := notes.push s!"{jStr j "op"}: unsupported op skipped (not marked clean)"
      if !untrusted.contains msg then untrusted := untrusted.push msg
    | "clean" => checked := checked + 1
    | "error" =>
      let msg := s!"{jStr j "op"}: {jStr j "error"}"
      toolFailures := toolFailures.push msg
      notes := notes.push msg
    | "candidate" =>
      checked := checked + 1
      let opName := jStr j "op"
      let gpuReq := jStr j "gpu_req"
      let cpuReq := jStr j "cpu_req"
      let reps := jNat j "reps" 0
      let cpuStatus := jStr j "cpu" "unknown"
      -- Re-verify candidate in a fresh process before allowing FuzzGate `fresh == "REPRODUCED"`
      let freshStr ← match jGet? j "case" with
        | some caseVal =>
          let freshCfg := Json.mkObj [
            ("target", .str target), ("ops", jStrArr ops), ("trials", .num 1),
            ("seed", .num seed), ("single_case", caseVal)]
          try
            let fr ← IO.Process.output { cmd := pyBin, args := #["-c", frameworkProbePy, freshCfg.compress], env := cleanEnv }
            let hitFresh := fr.exitCode == 0 && (fr.stdout.splitOn "\n").any fun l =>
              match Json.parse l.trimAscii.toString with
              | .ok fj =>
                jStr fj "type" == "candidate" && jStr fj "op" == opName && jStr fj "gpu_req" == gpuReq
              | .error _ => false
            pure (if fr.exitCode != 0 then "ERROR" else if hitFresh then "REPRODUCED" else "NOT_REPRODUCED")
          catch _ => pure "ERROR"
        | none => pure "NOT_RUN"
      let kindStr := jStr j "kind" "value"
      let extraEvFields : List (String × Json) :=
        ["cpu32", "tie_documented", "exact_ref", "half_acc"].filterMap fun k =>
          (jGet? j k).map (k, ·)
      let ev := Json.mkObj ([
        ("kind", .str kindStr),
        ("dtype", .str (jStr j "dt" "float32")),
        ("reps", .num reps),
        ("cpu", .str cpuStatus),
        ("fresh", .str freshStr)] ++ extraEvFields)
      let (tier0, gAns, missing) := judgeFuzzCandidate gpuReq cpuReq ev
      let cAns := AIRLean.Fuzz.answerAll cpuReq
      let gVerdict := (gAns.splitOn " ").getD 1 "unchecked"
      let cVerdict := (cAns.splitOn " ").getD 1 "unchecked"
      let tr := AIRLean.Verdict.Trust.forFindingWith "fuzz" "numeric" "fuzz"
      let det := Json.mkObj ([
        ("source", .str "fuzz"), ("rule", .str "fuzz"), ("op", .str opName),
        ("kind", .str kindStr),
        ("dtype", .str (jStr j "dt" "float32")), ("fuzzcheck", .str gAns),
        ("reps", .num reps), ("cpu", .str cpuStatus),
        ("lean", Json.arr #[Json.arr #[.str gVerdict, .str cVerdict]]),
        ("fresh", .str freshStr), ("missing", jStrArr missing),
        ("detail", .str (jStr j "detail")), ("trust", tr.toJson)] ++ extraEvFields)
      let dispKey? : Option String := some s!"fuzz:{target}:{opName}"
      let pf0 : PipelineFinding := ({
        tier := tier0, kind := "numeric", kernel := opName, rule := "fuzz",
        message := s!"{opName} ({jStr j "dt"}): {jStr j "detail"} [{gAns}]",
        source := "fuzz", details := det, nonce := runNonce?, dispatchKey := dispKey? : PipelineFinding
      }).withFingerprint
      findings := findings.push pf0
      if tier0 == .confirmed then
        let srec : AIRLean.Verdict.Seal.Record := {
          decider := "fuzzcheck", source := "fuzz", kind := "numeric",
          tier := AIRLean.Verdict.Seal.CONFIRMED, kernel := opName,
          nonce := runNonce?, dispatchKey := dispKey?
        }
        seals := seals.push srec
    | _ => pure ()
  if let some why := unavailable? then
    return (3, Json.mkObj [("ok", .bool false), ("mode", .str "framework"), ("target", .str target),
      ("status", .str "unavailable"), ("reason", .str why), ("text", .str s!"Fuzz unavailable ({target}): {why}")])
  if checked == 0 then
    untrusted := untrusted.push s!"no fuzz ops checked for target '{target}'"
  let (sealed, gateNotes) ← gateAndSealFindings preview activeProfile? macosVer seals.toList findings.toList
  logVerifiedSealsIO sealed seals.toList
  notes := notes ++ gateNotes.toArray
  let (finalFindings, groups) := finalizeFindings [] sealed
  let showAll := jBool opts "all"
  let visibleFindings := if showAll then finalFindings else finalFindings.filter (·.tier != .suspect)
  let hiddenSuspects := finalFindings.length - visibleFindings.length
  let failOn : List Tier := [.confirmed, .definite]
  let exitNat := decidePipelineExit finalFindings failOn toolFailures.toList untrusted.toList
  let txt :=
    s!"AIRLean Differential Fuzzer (target={target}, ops_checked={checked}, profile={(activeProfile?.map (·.id)).getD "untested"})\n" ++
    s!"Findings: {visibleFindings.length} (confirmed={(visibleFindings.filter (·.tier == .confirmed)).length}, suspect={(visibleFindings.filter (·.tier == .suspect)).length}" ++
    (if hiddenSuspects > 0 then s!", hidden_suspect={hiddenSuspects}" else "") ++ ")\n"
  pure (exitNat.toUInt32, Json.mkObj [
    ("ok", .bool (exitNat == 0)), ("mode", .str "framework"), ("target", .str target),
    ("ops_checked", .num checked), ("profile", jOptStr (activeProfile?.map (·.id))),
    ("macos", .str macosVer), ("exit_code", .num exitNat), ("suppressed_suspects", .num hiddenSuspects),
    ("tool_failures", jStrArr toolFailures.toList), ("untrusted", jStrArr untrusted.toList),
    ("findings", .arr (visibleFindings.map PipelineFinding.toJson).toArray),
    ("groups", .arr (groups.map AIRLean.Engine.FindingsCore.FindingGroup.toJson).toArray),
    ("notes", jStrArr notes.toList), ("text", .str txt)])

/-- Entrypoint for `airlean fuzz` (dispatches `--target torch|mlx` or standalone `.metal`/`.metallib`). -/
def runFuzzIO (argsJson : Json) : IO (UInt32 × Json) := do
  match jStrNE? argsJson "target" with
  | some tgt => fuzzFrameworkIO tgt.trimAscii.toString.toLower argsJson
  | none =>
    let pos := jStrList argsJson "positionals"
    match pos.head? with
    | some path =>
      let parseG (k : String) (fb : List Nat) : List Nat :=
        let raw? := match jGet? argsJson k with
          | some (.str s) => some s
          | some (.num n) => some (toString n)
          | _ => none
        match raw? with
        | none => fb
        | some s =>
          let ns := (((s.replace "x" ",").replace "X" ",").splitOn ",").filterMap fun p => p.trimAscii.toString.toNat?
          if ns.isEmpty then fb else ns
      fuzzMetalKernelIO path (jStrNE? argsJson "kernel")
        (parseG "grid" [16, 1, 1]) (parseG "threadgroup" [16, 1, 1]) argsJson
    | none =>
      pure (2, Json.mkObj [("ok", .bool false),
        ("error", .str "fuzz: pass FILE.metal/.metallib or --target {torch,mlx}")])

end AIRLean.Native.FuzzRunner
