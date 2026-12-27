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
  allocLength : Option Nat := none
  dataB64 : Option String := none
  file : Option String := none
  beforeB64 : Option String := none
  beforeFile : Option String := none
  offset : Nat := 0
  dumpPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Inline `setBytes` argument binding for `--replay` and `--litmus`. -/
structure ReplayBytesSpec where
  index : Nat
  dataB64 : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Recorded GPU pointer fixup rewritten onto live replay `MTLBuffer.gpuAddress` in `metal_host.m`. -/
structure ReplayFixupSpec where
  holderKind : String := "buffer"
  index : Nat
  offset : Nat
  targetIndex : Nat
  targetOffset : Nat := 0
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
  pointerFixups : List ReplayFixupSpec := []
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

private def jArrMap {α : Type} (f : α → Json) (xs : List α) : Json :=
  .arr (xs.map f).toArray

private def asNatE (j : Json) : Except String Nat :=
  (asNat? j).elim (.error s!"expected non-negative integer, got {j.compress}") .ok

private def parseSize3Json : Json → Except String (Nat × Nat × Nat)
  | .arr xs =>
    match xs.toList with
    | [a] => do pure (← asNatE a, 1, 1)
    | [a, b] => do pure (← asNatE a, ← asNatE b, 1)
    | [a, b, c] => do pure (← asNatE a, ← asNatE b, ← asNatE c)
    | _ => .error "expected 1..3 element array for 3D size"
  | _ => .error "expected JSON array for 3D size"

private def parseSize3Field (j : Json) (k : String) (d : Nat × Nat × Nat) :
    Except String (Nat × Nat × Nat) :=
  match jGet? j k with | some v => parseSize3Json v | none => pure d

private def parseArrField {α : Type} (ctx k : String) (f : Json → Except String α) (j : Json) :
    Except String (List α) :=
  match jFirst? j [k] with
  | none => pure []
  | some (.arr arr) => arr.toList.mapM f
  | some _ => .error s!"{ctx}.{k} must be an array"

private def parseOptObj {α : Type} (k : String) (f : Json → Except String α) (j : Json) :
    Except String (Option α) :=
  match jFirst? j [k] with
  | none => pure none
  | some v => some <$> f v

private def parseNatMapField {α : Type} (ctx k keyLabel : String)
    (f : Json → Except String α) (j : Json) : Except String (List (Nat × α)) :=
  match jFirst? j [k] with
  | none => pure []
  | some (.obj kv) =>
    kv.toList.mapM fun (sk, v) => do
      let idx ← sk.toNat?.elim (.error s!"invalid {keyLabel} index key '{sk}'") .ok
      pure (idx, ← f v)
  | some _ => .error s!"{ctx}.{k} must be an object"

/-! ### Pure JSON encoders & decoders -/

def CompileOptionsSpec.toJson (c : CompileOptionsSpec) : Json :=
  Json.mkObj [("fast_math", jOptBool c.fastMath), ("language_version", jOptStr c.languageVersion)]

def CompileOptionsSpec.fromJson : Json → Except String CompileOptionsSpec
  | j@(.obj _) => .ok { fastMath := jBool? j "fast_math", languageVersion := jStrNE? j "language_version" }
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
  | "bool" => (asBool? v).elim (.error "FunctionConstantSpec: expected bool value") (.ok ∘ .bool)
  | "int" => (asInt? v).elim (.error s!"expected integer, got {v.compress}") (.ok ∘ .int)
  | "uint" => .uint <$> asNatE v
  | "float" => match v with | .num f => .ok (.float f) | _ => .error "FunctionConstantSpec: expected numeric float value"
  | other => .error s!"FunctionConstantSpec: unsupported type '{other}'"

def ReplayBufferSpec.toJson (b : ReplayBufferSpec) : Json :=
  Json.mkObj ([
    ("index", .num b.index), ("length", .num b.length), ("data_b64", jOptStr b.dataB64),
    ("file", jOptStr b.file), ("offset", .num b.offset), ("dump_path", jOptStr b.dumpPath)
  ] ++ jOptField "alloc_length" (fun n => Json.num n) b.allocLength
    ++ jOptField "before_b64" Json.str b.beforeB64
    ++ jOptField "before_file" Json.str b.beforeFile)

def ReplayBufferSpec.fromJson (j : Json) : Except String ReplayBufferSpec := do
  let index ← reqNat j "index"
  .ok {
    index, length := jNat j "length" 0, allocLength := jNat? j "alloc_length",
    offset := jNat j "offset" 0,
    dataB64 := jStrNE? j "data_b64", file := jStrNE? j "file",
    beforeB64 := jStrNE? j "before_b64", beforeFile := jStrNE? j "before_file",
    dumpPath := jStrNE? j "dump_path"
  }

def ReplayBytesSpec.toJson (b : ReplayBytesSpec) : Json :=
  Json.mkObj [("index", .num b.index), ("data_b64", .str b.dataB64)]

def ReplayBytesSpec.fromJson (j : Json) : Except String ReplayBytesSpec := do
  let index ← reqNat j "index"
  let dataB64 ← reqStr j "data_b64"
  .ok { index, dataB64 }

def ReplayFixupSpec.toJson (f : ReplayFixupSpec) : Json :=
  Json.mkObj [
    ("holder_kind", .str f.holderKind), ("index", .num f.index),
    ("offset", .num f.offset), ("target_index", .num f.targetIndex),
    ("target_offset", .num f.targetOffset)
  ]

def ReplayFixupSpec.fromJson (j : Json) : Except String ReplayFixupSpec := do
  .ok {
    holderKind := jStr j "holder_kind" "buffer",
    index := ← reqNat j "index",
    offset := ← reqNat j "offset",
    targetIndex := ← reqNat j "target_index",
    targetOffset := jNat j "target_offset" 0
  }

private def commonDispatchFields (compileOptions : Option CompileOptionsSpec) (dispatchKind : String)
    (grid threadgroup : Nat × Nat × Nat) (buffers : List ReplayBufferSpec)
    (bytesArgs : List ReplayBytesSpec) : List (String × Json) := [
  ("compile_options", jOpt CompileOptionsSpec.toJson compileOptions),
  ("dispatch_kind", .str dispatchKind),
  ("grid", size3ToJson grid), ("threadgroup", size3ToJson threadgroup),
  ("buffers", jArrMap ReplayBufferSpec.toJson buffers),
  ("bytes_args", jArrMap ReplayBytesSpec.toJson bytesArgs)
]

def ReplaySpec.toJson (s : ReplaySpec) : Json :=
  Json.mkObj ([("metallib", jOptStr s.metallib), ("source", jOptStr s.source)] ++
    commonDispatchFields s.compileOptions s.dispatchKind s.grid s.threadgroup s.buffers s.bytesArgs ++ [
    ("pointer_fixups", jArrMap ReplayFixupSpec.toJson s.pointerFixups),
    ("threadgroup_memory", Json.mkObj (s.threadgroupMemory.map fun (k, v) => (toString k, .num v))),
    ("function_constants", Json.mkObj (s.functionConstants.map fun (k, fc) => (toString k, fc.toJson))),
    ("repeats", .num s.repeats), ("shader_validation", .bool s.shaderValidation),
    ("kernel", .str s.kernel)
  ])

def ReplaySpec.fromJson (j : Json) : Except String ReplaySpec := do
  .ok {
    kernel := ← reqStr j "kernel",
    metallib := jStrNE? j "metallib",
    source := jStrNE? j "source",
    compileOptions := ← parseOptObj "compile_options" CompileOptionsSpec.fromJson j,
    dispatchKind := jStr j "dispatch_kind" "threads",
    grid := ← parseSize3Field j "grid" (1, 1, 1),
    threadgroup := ← parseSize3Field j "threadgroup" (1, 1, 1),
    buffers := ← parseArrField "ReplaySpec" "buffers" ReplayBufferSpec.fromJson j,
    bytesArgs := ← parseArrField "ReplaySpec" "bytes_args" ReplayBytesSpec.fromJson j,
    pointerFixups := ← parseArrField "ReplaySpec" "pointer_fixups" ReplayFixupSpec.fromJson j,
    threadgroupMemory := ← parseNatMapField "ReplaySpec" "threadgroup_memory" "numeric" asNatE j,
    functionConstants := ← parseNatMapField "ReplaySpec" "function_constants" "function constant" FunctionConstantSpec.fromJson j,
    repeats := jNat j "repeats" 1,
    shaderValidation := jBool j "shader_validation" false
  }

def ReplayOutput.toJson (o : ReplayOutput) : Json :=
  Json.mkObj [
    ("index", .num o.index), ("length", .num o.length),
    ("sha256", .str o.sha256), ("dump_path", jOptStr o.dumpPath)
  ]

def ReplayOutput.fromJson (j : Json) : Except String ReplayOutput := do
  let index ← reqNat j "index"
  let length ← reqNat j "length"
  let sha256 ← reqStr j "sha256"
  let dumpPath := jStrNE? j "dump_path"
  .ok { index, length, sha256, dumpPath }

def ReplayResult.toJson (r : ReplayResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok), ("device", .str r.device), ("gpu_family", .str r.gpuFamily),
    ("kernel", .str r.kernel), ("status", .str r.status), ("error", jOptStr r.error),
    ("shader_validation_stderr", .str r.shaderValidationStderr),
    ("elapsed_ns", .num r.elapsedNs),
    ("max_total_threads_per_threadgroup", .num r.maxTotalThreadsPerThreadgroup),
    ("thread_execution_width", .num r.threadExecutionWidth),
    ("outputs", jArrMap ReplayOutput.toJson r.outputs)
  ]

def ReplayResult.fromJson (j : Json) : Except String ReplayResult := do
  let ok ← reqBool j "ok"
  .ok {
    ok, device := jStr j "device", gpuFamily := jStr j "gpu_family", kernel := jStr j "kernel",
    status := jStr j "status" (if ok then "completed" else "error"),
    error := jStrNE? j "error",
    shaderValidationStderr := jStr j "shader_validation_stderr",
    elapsedNs := jNat j "elapsed_ns" 0,
    maxTotalThreadsPerThreadgroup := jNat j "max_total_threads_per_threadgroup" 0,
    threadExecutionWidth := jNat j "thread_execution_width" 0,
    outputs := ← parseArrField "ReplayResult" "outputs" ReplayOutput.fromJson j
  }

/-- Canonical completion predicate for a GPU replay result. -/
def ReplayResult.isCompleted (r : ReplayResult) : Bool :=
  r.ok && (r.status == "completed")

def MetalDeviceInfo.toJson (d : MetalDeviceInfo) : Json :=
  Json.mkObj [
    ("ok", .bool d.ok), ("available", .bool d.available), ("name", .str d.name),
    ("registry_id", .num d.registryId), ("gpu_family", .str d.gpuFamily),
    ("has_unified_memory", .bool d.hasUnifiedMemory),
    ("max_threads_per_threadgroup", Json.mkObj [
      ("width", .num d.maxThreadsPerThreadgroup.1),
      ("height", .num d.maxThreadsPerThreadgroup.2.1),
      ("depth", .num d.maxThreadsPerThreadgroup.2.2)
    ]),
    ("max_threadgroup_memory_length", .num d.maxThreadgroupMemoryLength),
    ("recommended_max_working_set_size", .num d.recommendedMaxWorkingSetSize),
    ("max_buffer_length", .num d.maxBufferLength), ("error", jOptStr d.error)
  ]

def MetalDeviceInfo.fromJson (j : Json) : Except String MetalDeviceInfo := do
  let ok ← reqBool j "ok"
  let tgObj := jGet j "max_threads_per_threadgroup"
  .ok {
    ok, available := jBool j "available" ok, name := jStr j "name",
    registryId := jNat j "registry_id" 0, gpuFamily := jStr j "gpu_family",
    hasUnifiedMemory := jBool j "has_unified_memory" false,
    maxThreadsPerThreadgroup := (jNat tgObj "width" 0, jNat tgObj "height" 0, jNat tgObj "depth" 0),
    maxThreadgroupMemoryLength := jNat j "max_threadgroup_memory_length" 0,
    recommendedMaxWorkingSetSize := jNat j "recommended_max_working_set_size" 0,
    maxBufferLength := jNat j "max_buffer_length" 0, error := jStrNE? j "error"
  }

def LitmusRunSpec.toJson (s : LitmusRunSpec) : Json :=
  Json.mkObj ([("source", .str s.source), ("kernel", .str s.kernel)] ++
    commonDispatchFields s.compileOptions s.dispatchKind s.grid s.threadgroup s.buffers s.bytesArgs ++ [
    ("histogram_buffer_index", jOptNat s.histogramBufferIndex),
    ("trials", .num s.trials), ("runs", .num s.runs)
  ])

def LitmusRunSpec.fromJson (j : Json) : Except String LitmusRunSpec := do
  .ok {
    source := ← reqStr j "source", kernel := ← reqStr j "kernel",
    compileOptions := ← parseOptObj "compile_options" CompileOptionsSpec.fromJson j,
    dispatchKind := jStr j "dispatch_kind" "threadgroups",
    grid := ← parseSize3Field j "grid" (1, 1, 1),
    threadgroup := ← parseSize3Field j "threadgroup" (32, 1, 1),
    buffers := ← parseArrField "LitmusRunSpec" "buffers" ReplayBufferSpec.fromJson j,
    bytesArgs := ← parseArrField "LitmusRunSpec" "bytes_args" ReplayBytesSpec.fromJson j,
    histogramBufferIndex := jNat? j "histogram_buffer_index",
    trials := jNat j "trials" 1024, runs := jNat j "runs" 1
  }

def LitmusRunResult.toJson (r : LitmusRunResult) : Json :=
  Json.mkObj [
    ("ok", .bool r.ok), ("histogram", jNatArr r.histogram), ("device", .str r.device),
    ("gpu_family", .str r.gpuFamily), ("kernel", .str r.kernel),
    ("runs", .num r.runs), ("trials", .num r.trials),
    ("elapsed_ns", .num r.elapsedNs), ("error", jOptStr r.error)
  ]

def LitmusRunResult.fromJson (j : Json) : Except String LitmusRunResult := do
  .ok {
    ok := ← reqBool j "ok",
    histogram := ← parseArrField "LitmusRunResult" "histogram" asNatE j,
    device := jStr j "device", gpuFamily := jStr j "gpu_family", kernel := jStr j "kernel",
    runs := jNat j "runs" 0, trials := jNat j "trials" 0,
    elapsedNs := jNat j "elapsed_ns" 0, error := jStrNE? j "error"
  }

/-! ### Metal Shader Validation stderr diagnostic extraction -/

/-- Canonical Apple Metal Shader / API Validation diagnostic markers. -/
def shaderValidationMarkers : List String := [
  "Invalid Metal usage", "Invalid device", "Invalid threadgroup", "Invalid store",
  "Invalid load", "Invalid texture", "Invalid atomic", "Stack Overflow",
  "out of bounds", "Out of bounds", "-[MTLDebug", "validateFunctionArguments",
  "validateComputeFunctionArguments", "failed assertion", "MTLValidation",
  "GPU Validation Error", "Shader Validation", "Metal API Validation"
]

/-- True when a single trimmed stderr line is a Metal Shader Validation error,
fault, or GPU stack frame (excluding informational `"Validation Enabled"` banners). -/
def isShaderValidationLine (line : String) : Bool :=
  if line.isEmpty then false
  else if line.startsWith "* frame #" then true
  else if line.contains "Validation Enabled" then false
  else shaderValidationMarkers.any (line.contains ·)

/-- Split `stderr` on newlines and trim ASCII whitespace on each line. -/
def normalizedStderrLines (stderr : String) : List String :=
  if stderr.isEmpty then []
  else (stderr.splitOn "\n").map (·.trimAscii.toString)

/-- Extract Metal Shader Validation error/fault/frame lines from captured stderr. -/
def parseShaderValidationDiagnostics (stderr : String) : List String :=
  (normalizedStderrLines stderr).filter isShaderValidationLine

/-! ### Proved properties and roundtrip invariants -/

/-- Every serialized `ReplaySpec` preserves its `"kernel"` field verbatim. -/
theorem ReplaySpec.toJson_has_kernel (spec : ReplaySpec) :
    spec.toJson.getObjVal? "kernel" = .ok (.str spec.kernel) := by
  unfold ReplaySpec.toJson commonDispatchFields
  generalize jOptStr spec.metallib = v1
  generalize jOptStr spec.source = v2
  generalize jOpt CompileOptionsSpec.toJson spec.compileOptions = v3
  generalize size3ToJson spec.grid = v4
  generalize size3ToJson spec.threadgroup = v5
  generalize jArrMap ReplayBufferSpec.toJson spec.buffers = v6
  generalize jArrMap ReplayBytesSpec.toJson spec.bytesArgs = v7
  generalize jArrMap ReplayFixupSpec.toJson spec.pointerFixups = v8
  generalize Json.mkObj (spec.threadgroupMemory.map fun (k, v) => (toString k, .num v)) = v9
  generalize Json.mkObj (spec.functionConstants.map fun (k, fc) => (toString k, fc.toJson)) = v10
  rfl

/-- Exact JSON roundtrip for `ReplayBytesSpec`. -/
theorem ReplayBytesSpec.fromJson_toJson (b : ReplayBytesSpec) :
    ReplayBytesSpec.fromJson b.toJson = .ok b := by
  cases b with | mk index dataB64 =>
    have hIdx : (ReplayBytesSpec.mk index dataB64).toJson.getObjVal? "index" = .ok (.num index) := rfl
    have hData : (ReplayBytesSpec.mk index dataB64).toJson.getObjVal? "data_b64" = .ok (.str dataB64) := rfl
    simp [ReplayBytesSpec.fromJson, reqNat, reqStr, reqField, hIdx, hData, asNat?, asInt?, asStr?,
          JsonNumber.fromNat, Bind.bind, Except.bind]

/-- JSON roundtrip for `ReplayOutput` whenever `dumpPath` is not `some ""`. -/
theorem ReplayOutput.fromJson_toJson (o : ReplayOutput) (h : o.dumpPath ≠ some "") :
    ReplayOutput.fromJson o.toJson = .ok o := by
  cases o with | mk index length sha256 dumpPath =>
    have h1 : (ReplayOutput.mk index length sha256 dumpPath).toJson.getObjVal? "index" = .ok (.num index) := rfl
    have h2 : (ReplayOutput.mk index length sha256 dumpPath).toJson.getObjVal? "length" = .ok (.num length) := rfl
    have h3 : (ReplayOutput.mk index length sha256 dumpPath).toJson.getObjVal? "sha256" = .ok (.str sha256) := rfl
    have h4 : (ReplayOutput.mk index length sha256 dumpPath).toJson.getObjVal? "dump_path" = .ok (jOptStr dumpPath) := rfl
    cases dumpPath with
    | none =>
      simp [ReplayOutput.fromJson, reqNat, reqStr, reqField, h1, h2, h3, h4, jOptStr, jOpt,
            asNat?, asInt?, asStr?, jStrNE?, jStr?, jGet?, Except.toOption, JsonNumber.fromNat, Bind.bind, Except.bind]
    | some p =>
      have hp : p ≠ "" := fun heq => h (by simp [heq])
      simp [ReplayOutput.fromJson, reqNat, reqStr, reqField, h1, h2, h3, h4, jOptStr, jOpt,
            asNat?, asInt?, asStr?, jStrNE?, jStr?, jGet?, Except.toOption, JsonNumber.fromNat, Bind.bind, Except.bind, hp]

/-- `ReplayResult.isCompleted` holds if and only if `ok = true` and `status = "completed"`. -/
theorem ReplayResult.ok_of_completed (r : ReplayResult) :
    r.isCompleted = true ↔ r.ok = true ∧ r.status = "completed" := by
  simp [ReplayResult.isCompleted, Bool.and_eq_true]

/-- `parseShaderValidationDiagnostics` is nonempty iff some normalized stderr line
matches `isShaderValidationLine`. -/
theorem parseShaderValidationDiagnostics_nonempty_iff (stderr : String) :
    (parseShaderValidationDiagnostics stderr).isEmpty = false ↔
      ∃ l ∈ normalizedStderrLines stderr, isShaderValidationLine l = true := by
  simp [parseShaderValidationDiagnostics, List.isEmpty_eq_false_iff, List.filter_eq_nil_iff]

/-- Soundness of `parseShaderValidationDiagnostics`: every returned line satisfies
`isShaderValidationLine`. -/
theorem parseShaderValidationDiagnostics_sound (stderr l : String)
    (h : l ∈ parseShaderValidationDiagnostics stderr) :
    isShaderValidationLine l = true := (List.mem_filter.mp h).2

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
  | p :: ps => do if ← p.pathExists then pure (some p) else findExistingPath ps

/-- Locate the standalone `airlean-metal-host` executable.
Checks `explicit?`, then `AIRLEAN_METAL_HOST`, then standard repo output locations. -/
def locateMetalHost (explicit? : Option String := none)
    (extraCandidates : List System.FilePath := []) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← fp.pathExists then pure (some fp) else pure none
  | none =>
    let envCandidates : List System.FilePath := match ← IO.getEnv "AIRLEAN_METAL_HOST" with
      | some p => if p.isEmpty then [] else [System.FilePath.mk p]
      | none => []
    let appCandidates : List System.FilePath ← try
        pure <| match (← IO.appPath).parent with | some dir => [dir / "airlean-metal-host"] | none => []
      catch _ => pure []
    let defaults : List System.FilePath :=
      [System.FilePath.mk "out/bin/airlean-metal-host", System.FilePath.mk "../out/bin/airlean-metal-host"] ++
      extraCandidates
    findExistingPath (envCandidates ++ appCandidates ++ defaults)

private def missingHostErr : String :=
  "airlean-metal-host binary not found; compile lean/ffi/metal_host.m into out/bin/airlean-metal-host"

/-- Parse JSON object emitted by `airlean-metal-host` on stdout. If stray non-JSON lines precede
the final JSON object line, parse that final line; fail closed otherwise. -/
def parseHostJsonStdout (stdout : String) : Except String Json :=
  let trimmed := stdout.trimAscii.toString
  match AIRLean.Verdict.JsonLax.parse trimmed with
  | .ok j => .ok j
  | .error firstErr =>
    let revLines := (trimmed.splitOn "\n").reverse.map (fun l => l.trimAscii.toString)
    match revLines.find? (!·.isEmpty) with
    | some lastLine =>
      if lastLine.startsWith "{" then
        match AIRLean.Verdict.JsonLax.parse lastLine with
        | .ok j@(.obj _) => .ok j
        | _ => .error firstErr
      else .error firstErr
    | none => .error firstErr

/-- Invoke `airlean-metal-host` with `args` and parse its stdout as JSON. -/
def runHostJson (explicitBin? : Option String) (args : Array String)
    (label : String := "") (extraCandidates : List System.FilePath := []) :
    IO (Except String (Json × String × UInt32)) := do
  match ← locateMetalHost explicitBin? extraCandidates with
  | none => pure (.error missingHostErr)
  | some hostBin =>
    try
      let out ← IO.Process.output { cmd := hostBin.toString, args }
      let trimmed := out.stdout.trimAscii.toString
      if trimmed.isEmpty then
        let errTxt := out.stderr.trimAscii.toString
        pure (.error (if errTxt.isEmpty then s!"airlean-metal-host{label} exited with status {out.exitCode}" else errTxt))
      else match parseHostJsonStdout trimmed with
        | .ok j => pure (.ok (j, out.stderr, out.exitCode))
        | .error e => pure (.error s!"invalid JSON from airlean-metal-host{label}: {e}")
    catch e =>
      pure (.error s!"failed to execute airlean-metal-host{label}: {e}")

/-- Parse a `{"0": {"type": "bool", "value": true}, ...}` JSON object into `FunctionConstantSpec` pairs. -/
def functionConstantsOfJsonMap (j : Json) : List (Nat × FunctionConstantSpec) :=
  match j with
  | .obj kv =>
    kv.toList.filterMap fun (k, v) =>
      match k.toNat?, FunctionConstantSpec.fromJson v with
      | some idx, .ok fc => some (idx, fc)
      | _, _ => none
  | _ => []

/-- Parse a `{"0": 128, ...}` JSON object into `(index, bytes)` threadgroup-memory pairs. -/
def tgMemOfJsonMap (j : Json) : List (Nat × Nat) :=
  match j with
  | .obj kv =>
    kv.toList.filterMap fun (k, v) =>
      match k.toNat?, asNat? v with
      | some idx, some sz => some (idx, sz)
      | _, _ => none
  | _ => []

/-- Execute a Metal compute dispatch on the GPU via `airlean-metal-host --replay <spec.json>`. -/
def runReplay (spec : ReplaySpec) (explicitBin? : Option String := none)
    (extraCandidates : List System.FilePath := []) : IO (Except String ReplayResult) := do
  let tmpDir ← IO.FS.createTempDir
  let specPath := tmpDir / "replay_spec.json"
  try
    IO.FS.writeFile specPath (spec.toJson.compress ++ "\n")
    match ← runHostJson explicitBin? #["--replay", specPath.toString] " --replay" extraCandidates with
    | .error e => pure (.error e)
    | .ok (j, stderr, _) =>
      match ReplayResult.fromJson j with
      | .error e => pure (.error e)
      | .ok res =>
        let trimErr := stderr.trimAscii.toString
        let mergedStderr :=
          if !res.shaderValidationStderr.isEmpty && !trimErr.isEmpty then
            res.shaderValidationStderr ++ "\n" ++ trimErr
          else if !res.shaderValidationStderr.isEmpty then res.shaderValidationStderr
          else trimErr
        pure (.ok { res with shaderValidationStderr := mergedStderr })
  catch e =>
    pure (.error s!"failed to execute airlean-metal-host --replay: {e}")
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Execute an inline MSL weak-memory litmus kernel via `airlean-metal-host --litmus <spec.json>`. -/
def runLitmus (spec : LitmusRunSpec) (explicitBin? : Option String := none) :
    IO (Except String LitmusRunResult) := do
  let tmpDir ← IO.FS.createTempDir
  let specPath := tmpDir / "litmus_spec.json"
  try
    IO.FS.writeFile specPath (spec.toJson.compress ++ "\n")
    match ← runHostJson explicitBin? #["--litmus", specPath.toString] " --litmus" with
    | .error e => pure (.error e)
    | .ok (j, _, _) => pure (LitmusRunResult.fromJson j)
  catch e =>
    pure (.error s!"failed to execute airlean-metal-host --litmus: {e}")
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Launch a workload under the interpose recorder via `airlean-metal-host --record`. -/
def runRecord (outPath : String) (dylib? : Option String) (cmd : List String)
    (explicitBin? : Option String := none) : IO (Except String Json) := do
  if cmd.isEmpty then return .error "runRecord: command must be non-empty"
  let dylibArgs : List String := dylib?.elim [] (fun d => ["--dylib", d])
  let args : Array String := (["--record", outPath] ++ dylibArgs ++ ["--"] ++ cmd).toArray
  match ← runHostJson explicitBin? args with
  | .error e => pure (.error e)
  | .ok (j, stderr, exitCode) =>
    if exitCode == 0 && jBool j "ok" false then pure (.ok j)
    else
      let s := stderr.trimAscii.toString
      pure (.error ((jStrNE? j "error").getD <|
        if !s.isEmpty then s else s!"airlean-metal-host --record exited with status {exitCode}"))

end AIRLean.Native.MetalHost
