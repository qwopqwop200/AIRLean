import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Metal Host Bridge (`AIRLean.Native.MetalHost`)

Pure Lean 4 data types, JSON codecs, shader validation diagnostics parser, and
`IO.Process` wrappers for communicating with the standalone Objective-C Metal
host executable (`out/bin/airlean-metal-host`, compiled from `lean/ffi/metal_host.m`).

**TCB boundary**: 100% pure Lean 4 + standard `IO`/`IO.Process` (zero `sorry`,
zero `partial def`, zero FFI attributes, standard axioms `propext`,
`Classical.choice`, and `Quot.sound` only). All Apple Metal / Foundation FFI
lives strictly outside Lean's TCB in the independent `airlean-metal-host` binary.

## Headline proved theorems
* `ReplaySpec.toJson_has_kernel` — serialized replay specs preserve `"kernel"`.
* `ReplayBytesSpec.fromJson_toJson` — exact JSON roundtrip for `ReplayBytesSpec`.
* `ReplayOutput.fromJson_toJson` — JSON roundtrip for `ReplayOutput` (when `dumpPath ≠ some ""`).
* `ReplayResult.ok_of_completed` — `ReplayResult.isCompleted` holds iff `ok = true ∧ status = "completed"`.
* `parseShaderValidationDiagnostics_nonempty_iff` — diagnostics list is nonempty iff
  some trimmed stderr line satisfies `isShaderValidationLine`.
* `parseShaderValidationDiagnostics_sound` — every extracted diagnostic satisfies
  `isShaderValidationLine`.
* `parseShaderValidationDiagnostics_empty` — empty stderr yields no diagnostics.
* `LitmusRunSpec.toJson_has_kernel` — serialized litmus specs preserve `"kernel"`.
* `MetalDeviceInfo.toJson_available` — serialized device info preserves `"available"`.
-/

namespace AIRLean.Native.MetalHost
open Lean
open AIRLean.JsonUtil

/-- Optional Metal source compilation options forwarded to `MTLCompileOptions`. -/
structure CompileOptionsSpec where
  fastMath : Option Bool := none
  languageVersion : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Function constant value bound via `MTLFunctionConstantValues`. -/
inductive FunctionConstantSpec where
  | bool (value : Bool)
  | int (value : Int)
  | uint (value : Nat)
  | float (value : JsonNumber)
  deriving Repr, BEq, Inhabited

/-- Buffer binding specification for `--replay` and `--litmus`. -/
structure ReplayBufferSpec where
  index : Nat
  length : Nat := 0
  dataB64 : Option String := none
  file : Option String := none
  offset : Nat := 0
  dumpPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Inline `setBytes` argument binding for `--replay` and `--litmus`. -/
structure ReplayBytesSpec where
  index : Nat
  dataB64 : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Full JSON dispatch replay specification consumed by `airlean-metal-host --replay`. -/
structure ReplaySpec where
  metallib : Option String := none
  source : Option String := none
  compileOptions : Option CompileOptionsSpec := none
  kernel : String
  dispatchKind : String := "threads"
  grid : Nat × Nat × Nat := (1, 1, 1)
  threadgroup : Nat × Nat × Nat := (1, 1, 1)
  buffers : List ReplayBufferSpec := []
  bytesArgs : List ReplayBytesSpec := []
  threadgroupMemory : List (Nat × Nat) := []
  functionConstants : List (Nat × FunctionConstantSpec) := []
  repeats : Nat := 1
  shaderValidation : Bool := false
  deriving Repr, BEq, Inhabited

/-- Output buffer digest and optional dump path returned by `--replay`. -/
structure ReplayOutput where
  index : Nat
  length : Nat
  sha256 : String
  dumpPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Structured result returned by `airlean-metal-host --replay`. -/
structure ReplayResult where
  ok : Bool
  device : String := ""
  gpuFamily : String := ""
  kernel : String := ""
  status : String := ""
  error : Option String := none
  shaderValidationStderr : String := ""
  elapsedNs : Nat := 0
  maxTotalThreadsPerThreadgroup : Nat := 0
  threadExecutionWidth : Nat := 0
  outputs : List ReplayOutput := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Hardware device metadata returned by `airlean-metal-host --info`. -/
structure MetalDeviceInfo where
  ok : Bool
  available : Bool
  name : String := ""
  registryId : Nat := 0
  gpuFamily : String := ""
  hasUnifiedMemory : Bool := false
  maxThreadsPerThreadgroup : Nat × Nat × Nat := (0, 0, 0)
  maxThreadgroupMemoryLength : Nat := 0
  recommendedMaxWorkingSetSize : Nat := 0
  maxBufferLength : Nat := 0
  error : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Litmus test execution specification consumed by `airlean-metal-host --litmus`. -/
structure LitmusRunSpec where
  source : String
  kernel : String
  compileOptions : Option CompileOptionsSpec := none
  dispatchKind : String := "threadgroups"
  grid : Nat × Nat × Nat := (1, 1, 1)
  threadgroup : Nat × Nat × Nat := (32, 1, 1)
  buffers : List ReplayBufferSpec := []
  bytesArgs : List ReplayBytesSpec := []
  histogramBufferIndex : Option Nat := none
  trials : Nat := 1024
  runs : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Structured result returned by `airlean-metal-host --litmus`. -/
structure LitmusRunResult where
  ok : Bool
  histogram : List Nat := []
  device : String := ""
  gpuFamily : String := ""
  kernel : String := ""
  runs : Nat := 0
  trials : Nat := 0
  elapsedNs : Nat := 0
  error : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Pure JSON helpers -/

private def size3ToJson (sz : Nat × Nat × Nat) : Json :=
  .arr #[.num sz.1, .num sz.2.1, .num sz.2.2]

private def asNatE (j : Json) : Except String Nat :=
  match asNat? j with
  | some n => .ok n
  | none => .error s!"expected non-negative integer, got {j.compress}"

private def parseSize3Json (j : Json) : Except String (Nat × Nat × Nat) :=
  match j with
  | .arr xs =>
    if xs.size == 1 then do
      let a ← asNatE xs[0]!
      pure (a, 1, 1)
    else if xs.size == 2 then do
      let a ← asNatE xs[0]!
      let b ← asNatE xs[1]!
      pure (a, b, 1)
    else if xs.size == 3 then do
      let a ← asNatE xs[0]!
      let b ← asNatE xs[1]!
      let c ← asNatE xs[2]!
      pure (a, b, c)
    else
      .error "expected 1..3 element array for 3D size"
  | _ => .error "expected JSON array for 3D size"

/-! ### Pure JSON encoders & decoders -/

def CompileOptionsSpec.toJson (c : CompileOptionsSpec) : Json :=
  Json.mkObj [
    ("fast_math", jOptBool c.fastMath),
    ("language_version", jOptStr c.languageVersion)
  ]

def CompileOptionsSpec.fromJson (j : Json) : Except String CompileOptionsSpec :=
  match j with
  | .obj _ =>
    .ok { fastMath := jBool? j "fast_math", languageVersion := jStrNE? j "language_version" }
  | _ => .error "CompileOptionsSpec: expected JSON object"

def FunctionConstantSpec.toJson : FunctionConstantSpec → Json
  | .bool b => Json.mkObj [("type", .str "bool"), ("value", .bool b)]
  | .int i => Json.mkObj [("type", .str "int"), ("value", .num (JsonNumber.fromInt i))]
  | .uint n => Json.mkObj [("type", .str "uint"), ("value", .num n)]
  | .float f => Json.mkObj [("type", .str "float"), ("value", .num f)]

def FunctionConstantSpec.fromJson (j : Json) : Except String FunctionConstantSpec := do
  let ty ← reqStr j "type"
  let v ← reqField j "value"
  match ty with
  | "bool" =>
    match asBool? v with
    | some b => .ok (.bool b)
    | none => .error "FunctionConstantSpec: expected bool value"
  | "int" =>
    match asInt? v with
    | some i => .ok (.int i)
    | none => .error s!"expected integer, got {v.compress}"
  | "uint" => do
    let n ← asNatE v
    .ok (.uint n)
  | "float" =>
    match v with
    | .num f => .ok (.float f)
    | _ => .error "FunctionConstantSpec: expected numeric float value"
  | other => .error s!"FunctionConstantSpec: unsupported type '{other}'"

def ReplayBufferSpec.toJson (b : ReplayBufferSpec) : Json :=
  Json.mkObj [
    ("index", .num b.index),
    ("length", .num b.length),
    ("data_b64", jOptStr b.dataB64),
    ("file", jOptStr b.file),
    ("offset", .num b.offset),
    ("dump_path", jOptStr b.dumpPath)
  ]

def ReplayBufferSpec.fromJson (j : Json) : Except String ReplayBufferSpec := do
  let index ← reqNat j "index"
  let length := jNat j "length" 0
  let offset := jNat j "offset" 0
  let dataB64 := jStrNE? j "data_b64"
  let file := jStrNE? j "file"
  let dumpPath := jStrNE? j "dump_path"
  .ok { index, length, dataB64, file, offset, dumpPath }

def ReplayBytesSpec.toJson (b : ReplayBytesSpec) : Json :=
  Json.mkObj [
    ("index", .num b.index),
    ("data_b64", .str b.dataB64)
  ]

def ReplayBytesSpec.fromJson (j : Json) : Except String ReplayBytesSpec := do
  let index ← reqNat j "index"
  let dataB64 ← reqStr j "data_b64"
  .ok { index, dataB64 }

def ReplaySpec.toJson (s : ReplaySpec) : Json :=
  Json.mkObj [
    ("metallib", jOptStr s.metallib),
    ("source", jOptStr s.source),
    ("compile_options", jOpt CompileOptionsSpec.toJson s.compileOptions),
    ("kernel", .str s.kernel),
    ("dispatch_kind", .str s.dispatchKind),
    ("grid", size3ToJson s.grid),
    ("threadgroup", size3ToJson s.threadgroup),
    ("buffers", .arr (s.buffers.map ReplayBufferSpec.toJson).toArray),
    ("bytes_args", .arr (s.bytesArgs.map ReplayBytesSpec.toJson).toArray),
    ("threadgroup_memory", Json.mkObj (s.threadgroupMemory.map fun (k, v) => (toString k, .num v))),
    ("function_constants", Json.mkObj (s.functionConstants.map fun (k, fc) => (toString k, fc.toJson))),
    ("repeats", .num s.repeats),
    ("shader_validation", .bool s.shaderValidation)
  ]

private def parseNatMapEntries : List (String × Json) → Except String (List (Nat × Nat))
  | [] => .ok []
  | (k, v) :: rest =>
    match k.toNat? with
    | none => .error s!"invalid numeric index key '{k}'"
    | some idx => do
      let n ← asNatE v
      let tl ← parseNatMapEntries rest
      pure ((idx, n) :: tl)

private def parseFcMapEntries : List (String × Json) → Except String (List (Nat × FunctionConstantSpec))
  | [] => .ok []
  | (k, v) :: rest =>
    match k.toNat? with
    | none => .error s!"invalid function constant index key '{k}'"
    | some idx => do
      let fc ← FunctionConstantSpec.fromJson v
      let tl ← parseFcMapEntries rest
      pure ((idx, fc) :: tl)

def ReplaySpec.fromJson (j : Json) : Except String ReplaySpec := do
  let kernel ← reqStr j "kernel"
  let metallib := jStrNE? j "metallib"
  let source := jStrNE? j "source"
  let compileOptions ← match jFirst? j ["compile_options"] with
    | none => pure none
    | some v => do pure (some (← CompileOptionsSpec.fromJson v))
  let dispatchKind := jStr j "dispatch_kind" "threads"
  let grid ← match jGet? j "grid" with
    | some v => parseSize3Json v
    | none => pure (1, 1, 1)
  let threadgroup ← match jGet? j "threadgroup" with
    | some v => parseSize3Json v
    | none => pure (1, 1, 1)
  let buffers ← match jFirst? j ["buffers"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM ReplayBufferSpec.fromJson
    | some _ => .error "ReplaySpec.buffers must be an array"
  let bytesArgs ← match jFirst? j ["bytes_args"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM ReplayBytesSpec.fromJson
    | some _ => .error "ReplaySpec.bytes_args must be an array"
  let threadgroupMemory ← match jFirst? j ["threadgroup_memory"] with
    | none => pure []
    | some (.obj kv) => parseNatMapEntries kv.toList
    | some _ => .error "ReplaySpec.threadgroup_memory must be an object"
  let functionConstants ← match jFirst? j ["function_constants"] with
    | none => pure []
    | some (.obj kv) => parseFcMapEntries kv.toList
    | some _ => .error "ReplaySpec.function_constants must be an object"
  let repeats := jNat j "repeats" 1
  let shaderValidation := jBool j "shader_validation" false
  .ok {
    metallib, source, compileOptions, kernel, dispatchKind,
    grid, threadgroup, buffers, bytesArgs, threadgroupMemory,
    functionConstants, repeats, shaderValidation
  }

def ReplayOutput.toJson (o : ReplayOutput) : Json :=
  Json.mkObj [
    ("index", .num o.index),
    ("length", .num o.length),
    ("sha256", .str o.sha256),
    ("dump_path", jOptStr o.dumpPath)
  ]

def ReplayOutput.fromJson (j : Json) : Except String ReplayOutput := do
  let index ← reqNat j "index"
  let length ← reqNat j "length"
  let sha256 ← reqStr j "sha256"
  let dumpPath := jStrNE? j "dump_path"
  .ok { index, length, sha256, dumpPath }

def ReplayResult.toJson (r : ReplayResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok),
    ("device", .str r.device),
    ("gpu_family", .str r.gpuFamily),
    ("kernel", .str r.kernel),
    ("status", .str r.status),
    ("error", jOptStr r.error),
    ("shader_validation_stderr", .str r.shaderValidationStderr),
    ("elapsed_ns", .num r.elapsedNs),
    ("max_total_threads_per_threadgroup", .num r.maxTotalThreadsPerThreadgroup),
    ("thread_execution_width", .num r.threadExecutionWidth),
    ("outputs", .arr (r.outputs.map ReplayOutput.toJson).toArray)
  ]

def ReplayResult.fromJson (j : Json) : Except String ReplayResult := do
  let ok ← reqBool j "ok"
  let device := jStr j "device"
  let gpuFamily := jStr j "gpu_family"
  let kernel := jStr j "kernel"
  let status := jStr j "status" (if ok then "completed" else "error")
  let error := jStrNE? j "error"
  let shaderValidationStderr := jStr j "shader_validation_stderr"
  let elapsedNs := jNat j "elapsed_ns" 0
  let maxTotalThreadsPerThreadgroup := jNat j "max_total_threads_per_threadgroup" 0
  let threadExecutionWidth := jNat j "thread_execution_width" 0
  let outputs ← match jFirst? j ["outputs"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM ReplayOutput.fromJson
    | some _ => .error "ReplayResult.outputs must be an array"
  .ok {
    ok, device, gpuFamily, kernel, status, error,
    shaderValidationStderr, elapsedNs,
    maxTotalThreadsPerThreadgroup, threadExecutionWidth, outputs
  }

/-- Canonical completion predicate for a GPU replay result. -/
def ReplayResult.isCompleted (r : ReplayResult) : Bool :=
  r.ok && (r.status == "completed")

def MetalDeviceInfo.toJson (d : MetalDeviceInfo) : Json :=
  Json.mkObj [
    ("ok", .bool d.ok),
    ("available", .bool d.available),
    ("name", .str d.name),
    ("registry_id", .num d.registryId),
    ("gpu_family", .str d.gpuFamily),
    ("has_unified_memory", .bool d.hasUnifiedMemory),
    ("max_threads_per_threadgroup", Json.mkObj [
      ("width", .num d.maxThreadsPerThreadgroup.1),
      ("height", .num d.maxThreadsPerThreadgroup.2.1),
      ("depth", .num d.maxThreadsPerThreadgroup.2.2)
    ]),
    ("max_threadgroup_memory_length", .num d.maxThreadgroupMemoryLength),
    ("recommended_max_working_set_size", .num d.recommendedMaxWorkingSetSize),
    ("max_buffer_length", .num d.maxBufferLength),
    ("error", jOptStr d.error)
  ]

def MetalDeviceInfo.fromJson (j : Json) : Except String MetalDeviceInfo := do
  let ok ← reqBool j "ok"
  let available := jBool j "available" ok
  let name := jStr j "name"
  let registryId := jNat j "registry_id" 0
  let gpuFamily := jStr j "gpu_family"
  let hasUnifiedMemory := jBool j "has_unified_memory" false
  let tgObj := jGet j "max_threads_per_threadgroup"
  let maxTG : Nat × Nat × Nat :=
    (jNat tgObj "width" 0, jNat tgObj "height" 0, jNat tgObj "depth" 0)
  let maxThreadgroupMemoryLength := jNat j "max_threadgroup_memory_length" 0
  let recommendedMaxWorkingSetSize := jNat j "recommended_max_working_set_size" 0
  let maxBufferLength := jNat j "max_buffer_length" 0
  let error := jStrNE? j "error"
  .ok {
    ok, available, name, registryId, gpuFamily, hasUnifiedMemory,
    maxThreadsPerThreadgroup := maxTG,
    maxThreadgroupMemoryLength, recommendedMaxWorkingSetSize,
    maxBufferLength, error
  }

def LitmusRunSpec.toJson (s : LitmusRunSpec) : Json :=
  Json.mkObj [
    ("source", .str s.source),
    ("kernel", .str s.kernel),
    ("compile_options", jOpt CompileOptionsSpec.toJson s.compileOptions),
    ("dispatch_kind", .str s.dispatchKind),
    ("grid", size3ToJson s.grid),
    ("threadgroup", size3ToJson s.threadgroup),
    ("buffers", .arr (s.buffers.map ReplayBufferSpec.toJson).toArray),
    ("bytes_args", .arr (s.bytesArgs.map ReplayBytesSpec.toJson).toArray),
    ("histogram_buffer_index", jOptNat s.histogramBufferIndex),
    ("trials", .num s.trials),
    ("runs", .num s.runs)
  ]

def LitmusRunSpec.fromJson (j : Json) : Except String LitmusRunSpec := do
  let source ← reqStr j "source"
  let kernel ← reqStr j "kernel"
  let compileOptions ← match jFirst? j ["compile_options"] with
    | none => pure none
    | some v => do pure (some (← CompileOptionsSpec.fromJson v))
  let dispatchKind := jStr j "dispatch_kind" "threadgroups"
  let grid ← match jGet? j "grid" with
    | some v => parseSize3Json v
    | none => pure (1, 1, 1)
  let threadgroup ← match jGet? j "threadgroup" with
    | some v => parseSize3Json v
    | none => pure (32, 1, 1)
  let buffers ← match jFirst? j ["buffers"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM ReplayBufferSpec.fromJson
    | some _ => .error "LitmusRunSpec.buffers must be an array"
  let bytesArgs ← match jFirst? j ["bytes_args"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM ReplayBytesSpec.fromJson
    | some _ => .error "LitmusRunSpec.bytes_args must be an array"
  let histogramBufferIndex := jNat? j "histogram_buffer_index"
  let trials := jNat j "trials" 1024
  let runs := jNat j "runs" 1
  .ok {
    source, kernel, compileOptions, dispatchKind,
    grid, threadgroup, buffers, bytesArgs,
    histogramBufferIndex, trials, runs
  }

def LitmusRunResult.toJson (r : LitmusRunResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok),
    ("histogram", jNatArr r.histogram),
    ("device", .str r.device),
    ("gpu_family", .str r.gpuFamily),
    ("kernel", .str r.kernel),
    ("runs", .num r.runs),
    ("trials", .num r.trials),
    ("elapsed_ns", .num r.elapsedNs),
    ("error", jOptStr r.error)
  ]

def LitmusRunResult.fromJson (j : Json) : Except String LitmusRunResult := do
  let ok ← reqBool j "ok"
  let histogram ← match jFirst? j ["histogram"] with
    | none => pure []
    | some (.arr arr) => arr.toList.mapM asNatE
    | some _ => .error "LitmusRunResult.histogram must be an array"
  let device := jStr j "device"
  let gpuFamily := jStr j "gpu_family"
  let kernel := jStr j "kernel"
  let runs := jNat j "runs" 0
  let trials := jNat j "trials" 0
  let elapsedNs := jNat j "elapsed_ns" 0
  let error := jStrNE? j "error"
  .ok { ok, histogram, device, gpuFamily, kernel, runs, trials, elapsedNs, error }

/-! ### Metal Shader Validation stderr diagnostic extraction -/

/-- Canonical Apple Metal Shader / API Validation diagnostic markers. -/
def shaderValidationMarkers : List String := [
  "Invalid Metal usage",
  "Invalid device",
  "Invalid threadgroup",
  "Invalid store",
  "Invalid load",
  "Invalid texture",
  "Invalid atomic",
  "Stack Overflow",
  "out of bounds",
  "Out of bounds",
  "-[MTLDebug",
  "validateFunctionArguments",
  "validateComputeFunctionArguments",
  "failed assertion",
  "MTLValidation",
  "GPU Validation Error",
  "Shader Validation",
  "Metal API Validation"
]

/-- True when a single trimmed stderr line is a Metal Shader Validation error,
fault, or GPU stack frame (excluding informational `"Validation Enabled"` banners). -/
def isShaderValidationLine (line : String) : Bool :=
  if line.isEmpty then false
  else if line.startsWith "* frame #" then true
  else if line.contains "Validation Enabled" then false
  else shaderValidationMarkers.any (fun m => line.contains m)

/-- Split `stderr` on newlines and trim ASCII whitespace on each line. -/
def normalizedStderrLines (stderr : String) : List String :=
  if stderr.isEmpty then []
  else (stderr.splitOn "\n").map (fun line => line.trimAscii.toString)

/-- Extract Metal Shader Validation error/fault/frame lines from captured stderr. -/
def parseShaderValidationDiagnostics (stderr : String) : List String :=
  (normalizedStderrLines stderr).filter isShaderValidationLine

/-! ### Proved properties and roundtrip invariants -/

/-- Every serialized `ReplaySpec` preserves its `"kernel"` field verbatim. -/
theorem ReplaySpec.toJson_has_kernel (spec : ReplaySpec) :
    spec.toJson.getObjVal? "kernel" = .ok (.str spec.kernel) := rfl

/-- Exact JSON roundtrip for `ReplayBytesSpec`. -/
theorem ReplayBytesSpec.fromJson_toJson (b : ReplayBytesSpec) :
    ReplayBytesSpec.fromJson b.toJson = .ok b := by
  cases b with
  | mk index dataB64 =>
    have hIdx : (ReplayBytesSpec.mk index dataB64).toJson.getObjVal? "index" = .ok (.num index) := rfl
    have hData : (ReplayBytesSpec.mk index dataB64).toJson.getObjVal? "data_b64" = .ok (.str dataB64) := rfl
    simp [ReplayBytesSpec.fromJson, reqNat, reqStr, reqField, hIdx, hData, asNat?, asInt?, asStr?,
          JsonNumber.fromNat, Bind.bind, Except.bind]

/-- JSON roundtrip for `ReplayOutput` whenever `dumpPath` is not `some ""`. -/
theorem ReplayOutput.fromJson_toJson (o : ReplayOutput) (h : o.dumpPath ≠ some "") :
    ReplayOutput.fromJson o.toJson = .ok o := by
  cases o with
  | mk index length sha256 dumpPath =>
    cases dumpPath with
    | none =>
      have hIdx : (ReplayOutput.mk index length sha256 none).toJson.getObjVal? "index" = .ok (.num index) := rfl
      have hLen : (ReplayOutput.mk index length sha256 none).toJson.getObjVal? "length" = .ok (.num length) := rfl
      have hSha : (ReplayOutput.mk index length sha256 none).toJson.getObjVal? "sha256" = .ok (.str sha256) := rfl
      have hDump : (ReplayOutput.mk index length sha256 none).toJson.getObjVal? "dump_path" = .ok .null := rfl
      simp [ReplayOutput.fromJson, reqNat, reqStr, reqField, hIdx, hLen, hSha, hDump,
            asNat?, asInt?, asStr?, jStrNE?, jStr?, jGet?, Except.toOption,
            JsonNumber.fromNat, Bind.bind, Except.bind]
    | some p =>
      have hp : p ≠ "" := fun heq => h (by simp [heq])
      have hIdx : (ReplayOutput.mk index length sha256 (some p)).toJson.getObjVal? "index" = .ok (.num index) := rfl
      have hLen : (ReplayOutput.mk index length sha256 (some p)).toJson.getObjVal? "length" = .ok (.num length) := rfl
      have hSha : (ReplayOutput.mk index length sha256 (some p)).toJson.getObjVal? "sha256" = .ok (.str sha256) := rfl
      have hDump : (ReplayOutput.mk index length sha256 (some p)).toJson.getObjVal? "dump_path" = .ok (.str p) := rfl
      simp [ReplayOutput.fromJson, reqNat, reqStr, reqField, hIdx, hLen, hSha, hDump,
            asNat?, asInt?, asStr?, jStrNE?, jStr?, jGet?, Except.toOption,
            JsonNumber.fromNat, Bind.bind, Except.bind, hp]

/-- `ReplayResult.isCompleted` holds if and only if `ok = true` and `status = "completed"`. -/
theorem ReplayResult.ok_of_completed (r : ReplayResult) :
    r.isCompleted = true ↔ r.ok = true ∧ r.status = "completed" := by
  simp [ReplayResult.isCompleted, Bool.and_eq_true]

/-- `parseShaderValidationDiagnostics` is nonempty iff some normalized stderr line
matches `isShaderValidationLine`. -/
theorem parseShaderValidationDiagnostics_nonempty_iff (stderr : String) :
    (parseShaderValidationDiagnostics stderr).isEmpty = false ↔
      ∃ l ∈ normalizedStderrLines stderr, isShaderValidationLine l = true := by
  unfold parseShaderValidationDiagnostics
  cases hf : (normalizedStderrLines stderr).filter isShaderValidationLine with
  | nil =>
    simp only [List.isEmpty_nil, Bool.true_eq_false, false_iff, not_exists, not_and]
    intro l hl hpred
    have hmem : l ∈ (normalizedStderrLines stderr).filter isShaderValidationLine :=
      List.mem_filter.mpr ⟨hl, hpred⟩
    rw [hf] at hmem
    cases hmem
  | cons x xs =>
    simp only [List.isEmpty_cons, true_iff]
    have hmem : x ∈ (normalizedStderrLines stderr).filter isShaderValidationLine := by
      rw [hf]; exact List.mem_cons_self
    exact ⟨x, (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2⟩

/-- Soundness of `parseShaderValidationDiagnostics`: every returned line satisfies
`isShaderValidationLine`. -/
theorem parseShaderValidationDiagnostics_sound (stderr l : String)
    (h : l ∈ parseShaderValidationDiagnostics stderr) :
    isShaderValidationLine l = true :=
  (List.mem_filter.mp h).2

/-- Empty stderr produces zero shader validation diagnostics. -/
theorem parseShaderValidationDiagnostics_empty :
    parseShaderValidationDiagnostics "" = [] := rfl

/-- Every serialized `LitmusRunSpec` preserves its `"kernel"` field verbatim. -/
theorem LitmusRunSpec.toJson_has_kernel (spec : LitmusRunSpec) :
    spec.toJson.getObjVal? "kernel" = .ok (.str spec.kernel) := rfl

/-- Every serialized `MetalDeviceInfo` preserves its `"available"` field verbatim. -/
theorem MetalDeviceInfo.toJson_available (info : MetalDeviceInfo) :
    info.toJson.getObjVal? "available" = .ok (.bool info.available) := rfl

/-! ### `IO.Process` wrappers (strictly outside Lean's TCB) -/

private def findExistingPath : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do
    if ← p.pathExists then pure (some p)
    else findExistingPath ps

/-- Locate the standalone `airlean-metal-host` executable.
Checks `explicit?`, then `AIRLEAN_METAL_HOST`, then standard repo output locations. -/
def locateMetalHost (explicit? : Option String) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← fp.pathExists then pure (some fp) else pure none
  | none =>
    let envPath? ← IO.getEnv "AIRLEAN_METAL_HOST"
    let envCandidates : List System.FilePath := match envPath? with
      | some p => if p.isEmpty then [] else [System.FilePath.mk p]
      | none => []
    let appCandidates : List System.FilePath ← try
        match (← IO.appPath).parent with
        | some dir => pure [dir / "airlean-metal-host"]
        | none => pure []
      catch _ => pure []
    let defaultCandidates : List System.FilePath := [
      System.FilePath.mk "out/bin/airlean-metal-host",
      System.FilePath.mk "../out/bin/airlean-metal-host"
    ]
    findExistingPath (envCandidates ++ appCandidates ++ defaultCandidates)

private def missingHostErr : String :=
  "airlean-metal-host binary not found; compile lean/ffi/metal_host.m into out/bin/airlean-metal-host"

private def runHostJson (explicitBin? : Option String) (args : Array String) :
    IO (Except String (Json × String × UInt32)) := do
  match ← locateMetalHost explicitBin? with
  | none => pure (.error missingHostErr)
  | some hostBin =>
    try
      let out ← IO.Process.output {
        cmd := hostBin.toString
        args := args
      }
      let trimmed := out.stdout.trimAscii.toString
      if trimmed.isEmpty then
        let errTxt := out.stderr.trimAscii.toString
        let msg :=
          if errTxt.isEmpty then s!"airlean-metal-host exited with status {out.exitCode}"
          else errTxt
        pure (.error msg)
      else
        match AIRLean.Verdict.JsonLax.parse trimmed with
        | .ok j => pure (.ok (j, out.stderr, out.exitCode))
        | .error e => pure (.error s!"invalid JSON from airlean-metal-host: {e}")
    catch e =>
      pure (.error s!"failed to execute airlean-metal-host: {e}")

/-- Query native Apple Metal device capabilities via `airlean-metal-host --info`. -/
def queryDeviceInfo (explicitBin? : Option String := none) : IO (Except String MetalDeviceInfo) := do
  match ← runHostJson explicitBin? #["--info"] with
  | .error e => pure (.error e)
  | .ok (j, _, _) => pure (MetalDeviceInfo.fromJson j)

/-- Execute a compute dispatch replay via `airlean-metal-host --replay <spec.json>`. -/
def runReplay (spec : ReplaySpec) (explicitBin? : Option String := none) :
    IO (Except String ReplayResult) := do
  match ← locateMetalHost explicitBin? with
  | none => pure (.error missingHostErr)
  | some hostBin =>
    let tmpDir ← IO.FS.createTempDir
    let specPath := tmpDir / "replay_spec.json"
    try
      IO.FS.writeFile specPath (spec.toJson.compress ++ "\n")
      let out ← IO.Process.output {
        cmd := hostBin.toString
        args := #["--replay", specPath.toString]
      }
      let trimmed := out.stdout.trimAscii.toString
      if trimmed.isEmpty then
        let errTxt := out.stderr.trimAscii.toString
        let msg :=
          if errTxt.isEmpty then s!"airlean-metal-host --replay exited with status {out.exitCode}"
          else errTxt
        pure (.error msg)
      else
        match AIRLean.Verdict.JsonLax.parse trimmed with
        | .error e => pure (.error s!"invalid JSON from airlean-metal-host --replay: {e}")
        | .ok j =>
          match ReplayResult.fromJson j with
          | .error e => pure (.error e)
          | .ok res =>
            let mergedSv :=
              if spec.shaderValidation && res.shaderValidationStderr.isEmpty && !out.stderr.isEmpty then
                out.stderr
              else
                res.shaderValidationStderr
            pure (.ok { res with shaderValidationStderr := mergedSv })
    catch e =>
      pure (.error s!"failed to execute airlean-metal-host --replay: {e}")
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Execute an inline MSL weak-memory litmus kernel via `airlean-metal-host --litmus <spec.json>`. -/
def runLitmus (spec : LitmusRunSpec) (explicitBin? : Option String := none) :
    IO (Except String LitmusRunResult) := do
  match ← locateMetalHost explicitBin? with
  | none => pure (.error missingHostErr)
  | some hostBin =>
    let tmpDir ← IO.FS.createTempDir
    let specPath := tmpDir / "litmus_spec.json"
    try
      IO.FS.writeFile specPath (spec.toJson.compress ++ "\n")
      let out ← IO.Process.output {
        cmd := hostBin.toString
        args := #["--litmus", specPath.toString]
      }
      let trimmed := out.stdout.trimAscii.toString
      if trimmed.isEmpty then
        let errTxt := out.stderr.trimAscii.toString
        let msg :=
          if errTxt.isEmpty then s!"airlean-metal-host --litmus exited with status {out.exitCode}"
          else errTxt
        pure (.error msg)
      else
        match AIRLean.Verdict.JsonLax.parse trimmed with
        | .error e => pure (.error s!"invalid JSON from airlean-metal-host --litmus: {e}")
        | .ok j => pure (LitmusRunResult.fromJson j)
    catch e =>
      pure (.error s!"failed to execute airlean-metal-host --litmus: {e}")
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Launch a workload under the interpose recorder via `airlean-metal-host --record`. -/
def runRecord (outPath : String) (dylib? : Option String) (cmd : List String)
    (explicitBin? : Option String := none) : IO (Except String Json) := do
  if cmd.isEmpty then
    pure (.error "runRecord: command must be non-empty")
  else
    let dylibArgs : List String := match dylib? with
      | some d => ["--dylib", d]
      | none => []
    let args : Array String := (["--record", outPath] ++ dylibArgs ++ ["--"] ++ cmd).toArray
    match ← runHostJson explicitBin? args with
    | .error e => pure (.error e)
    | .ok (j, stderr, exitCode) =>
      let isOk := jBool j "ok" false
      if exitCode == 0 && isOk then
        pure (.ok j)
      else
        let errMsg := (jStrNE? j "error").getD <|
          let s := stderr.trimAscii.toString
          if !s.isEmpty then s
          else s!"airlean-metal-host --record exited with status {exitCode}"
        pure (.error errMsg)

end AIRLean.Native.MetalHost
